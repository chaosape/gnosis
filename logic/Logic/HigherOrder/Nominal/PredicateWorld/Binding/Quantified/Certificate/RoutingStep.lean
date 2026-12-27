import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.PureShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.GenericShape
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Consumer

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

namespace Skeleton

def reusableTags : Skeleton -> Option (List Bool)
  | .promote bs _ => some bs
  | .facts n => some (List.replicate n false)
  | _ => none

/-- A consumer determines which demand, if any, can reach a producer.
    Routing uses positions even when the selected formulas coincide. -/
def consume (p : Skeleton) (t : Skeleton) (i : Nat) : Skeleton :=
  match t with
  | .id => p
  | .exchange r q =>
    let (j, s) := r.pull i
    .exchange (.under p.width s) (consume p q j)
  | .topR n => .topR (p.width + (n - 1))
  | .zeroL n =>
    match i with
    | 0 => produce (.mk .same (.zeroL 0)) p t
    | _ + 1 => .exchange (.reverse (.front p.width)) (.zeroL (p.width + (n - 1)))
  | .lolliR q => .lolliR (.exchange (.front p.width) (consume p q (i + 1)))
  | .plusR1 q => .plusR1 (consume p q i)
  | .plusR2 q => .plusR2 (consume p q i)
  | .exR q => .exR (consume p q i)
  | .exPredR q => .exPredR (consume p q i)
  | .allR q => .allR (consume p q i)
  | .allPredR q => .allPredR (consume p q i)
  | .factR q => .factR (consume p q i)
  | .oneL q =>
    match i with
    | 0 => produce (.mk .same (.oneL .oneR)) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.oneL (consume p q j))
  | .tensorL q =>
    match i with
    | 0 => produce (.mk .tensor (.tensorL (.tensorR .id .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.tensorL (.exchange (.swapBlocks p.width 2) (consume p q (j + 2))))
  | .withL1 q =>
    match i with
    | 0 => produce (.mk .conj (.withR (.withL1 .id) (.withL2 .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.withL1 (.exchange (.front p.width) (consume p q (j + 1))))
  | .derelict q =>
    match i with
    | 0 => produce (.mk .bang (.promote [true] (.derelict .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.derelict (.exchange (.front p.width) (consume p q (j + 1))))
  | .allL q =>
    match i with
    | 0 => produce (.mk .all (.allR (.allL .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.allL (.exchange (.front p.width) (consume p q (j + 1))))
  | .allPredL q =>
    match i with
    | 0 => produce (.mk .allPred (.allPredR (.allPredL .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.allPredL (.exchange (.front p.width) (consume p q (j + 1))))
  | .exL q =>
    match i with
    | 0 => produce (.mk .ex (.exL (.exR .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.exL (.exchange (.front p.width) (consume p q (j + 1))))
  | .exPredL q =>
    match i with
    | 0 => produce (.mk .exPred (.exPredL (.exPredR .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.exPredL (.exchange (.front p.width) (consume p q (j + 1))))
  | .withL2 q =>
    match i with
    | 0 => produce (.mk .conj (.withR (.withL1 .id) (.withL2 .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.withL2 (.exchange (.front p.width) (consume p q (j + 1))))
  | .weaken q =>
    match i with
    | 0 => produce (.mk .bang (.promote [true] (.derelict .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.weaken (consume p q j))
  | .contract q =>
    match i with
    | 0 => produce (.mk .bang (.promote [true] (.derelict .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.contract (.exchange (.swapBlocks p.width 2) (consume p q (j + 2))))
  | .factL q =>
    match i with
    | 0 => pure p (fun n => weakenList (List.replicate n false) q) 1 0
    | j + 1 => .exchange (.reverse (.front p.width))
        (.factL (consume p q j))
  | .contractFact q =>
    match i with
    | 0 => duplicateFact p q
    | j + 1 => .exchange (.reverse (.front p.width))
        (.contractFact (.exchange (.swapBlocks p.width 2) (consume p q (j + 2))))
  | .withR q r => .withR (consume p q i) (consume p r i)
  | .plusL q r =>
    match i with
    | 0 => produce (.mk .plus (.plusL (.plusR1 .id) (.plusR2 .id))) p t
    | j + 1 => .exchange (.reverse (.front p.width))
        (.plusL (.exchange (.front p.width) (consume p q (j + 1)))
          (.exchange (.front p.width) (consume p r (j + 1))))
  | .tensorR q r =>
    if i < q.width then .tensorR (consume p q i) r
    else .exchange (.swapBlocks q.width p.width) (.tensorR q (consume p r (i - q.width)))
  | .lolliL q r =>
    match i with
    | 0 => produce (.mk .lolli (.lolliR (.exchange .swap (.lolliL .id .id)))) p t
    | j + 1 =>
      if j < q.width then .exchange (.reverse (.front p.width)) (.lolliL (consume p q j) r)
      else .exchange (.swapBlocks (q.width + 1) p.width)
        (.lolliL q (.exchange (.front p.width) (consume p r (j - q.width + 1))))
  | .promote bs q =>
    match p.reusableTags with
    | some tags => .promote (tags ++ bs.eraseIdx i) (consume p q i)
    | none => produce (Focus.reuseDemand bs[i]?) p (.exchange (.front i) t)
  | .rewrite n q =>
    if i < n then pure p (fun k => .rewrite k q) n i
    else .exchange (.swapBlocks n p.width) (.rewrite n (consume p q (i - n)))
  | .absurdFacts n k =>
    if i < n then pure p (fun j => .absurdFacts j k) n i
    else .exchange (.swapBlocks n p.width) (.absurdFacts n (p.width + (k - 1)))
  | .blockR n q =>
    if i < n then generic .blockR p q n i
    else .exchange (.swapBlocks n p.width)
      (.blockR n (.exchange (.swapBlocks p.width n) (consume p q (n + (i - n)))))
  | .blockL n q =>
    if i < n then generic .blockL p q n i
    else .exchange (.swapBlocks n p.width)
      (.blockL n (.exchange (.swapBlocks p.width n) (consume p q (n + (i - n)))))
  | .facts n => pure p facts n i
  | .oneR | .cut _ _ => .cut p t
termination_by structural t

end Skeleton

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
