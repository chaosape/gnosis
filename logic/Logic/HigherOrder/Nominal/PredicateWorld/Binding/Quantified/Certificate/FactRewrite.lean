import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactCongruence
import Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.FactSplice

namespace Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
variable {S : Signature} {N : List (Ty S.arity)}

/-- A computational action on finite pure evidence. The prefix holds the
    equality assumptions; the source evidence retains its own assumptions. -/
structure FactRewrite {G} (h : Scoped.History S N G) (fs : List (Equational.Fact S N G))
    (a b : Equational.Fact S N G) (ok : Bool) where
  run : {pre : List (Equational.Fact S N G)} -> (p : FactTree h pre a) ->
    {out : FactTree h (fs ++ pre) b // ok = true -> p.check = true -> out.check = true}

def FactRewrite.equal {G s} {h : Scoped.History S N G} {fs ok} {t t' u u' : Term S G s}
    (left : {out : FactTree h fs (.equal t t') // ok = true -> out.check = true})
    (right : {out : FactTree h fs (.equal u u') // ok = true -> out.check = true}) :
    FactRewrite h fs (.equal t u) (.equal t' u') ok where
  run := fun {pre} source =>
    let l := left.val.bind (fun pos => .hyp (pos.appendRight pre))
    let r := right.val.bind (fun pos => .hyp (pos.appendRight pre))
    let p := source.bind (fun pos => .hyp (pos.appendLeft fs))
    .mk (.trans (.symm l) (.trans p r)) (fun accepted hp =>
      Bool.and_eq_true_iff.mpr (.intro (left.val.bindAccepted _ (left.property accepted) (fun _ => rfl))
        (Bool.and_eq_true_iff.mpr (.intro (source.bindAccepted _ hp (fun _ => rfl))
          (right.val.bindAccepted _ (right.property accepted) (fun _ => rfl))))))

def FactRewrite.fresh {G s t} {h : Scoped.History S N G} {fs ok} {allowed : List.Mem s N}
    {n n' : Term S G s} {v v' : Term S G t}
    (names : {out : FactTree h fs (.equal n n') // ok = true -> out.check = true})
    (values : {out : FactTree h fs (.equal v v') // ok = true -> out.check = true}) :
    FactRewrite h fs (.fresh allowed n v) (.fresh allowed n' v') ok where
  run := fun {pre} source =>
    let l := names.val.bind (fun pos => .hyp (pos.appendRight pre))
    let r := values.val.bind (fun pos => .hyp (pos.appendRight pre))
    let p := source.bind (fun pos => .hyp (pos.appendLeft fs))
    .mk (.freshCongr l r p) (fun accepted hp =>
      Bool.and_eq_true_iff.mpr (.intro
        (Bool.and_eq_true_iff.mpr (.intro (names.val.bindAccepted _ (names.property accepted) (fun _ => rfl))
          (values.val.bindAccepted _ (values.property accepted) (fun _ => rfl))))
        (source.bindAccepted _ hp (fun _ => rfl))))

end Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate
