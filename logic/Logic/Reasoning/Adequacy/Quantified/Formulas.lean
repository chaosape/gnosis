import Logic.Reasoning.Specification.Indexed.Formulas
import Logic.Reasoning.Adequacy.Quantified.History
import Logic.Reasoning.Adequacy.Quantified.Terms

/-! Raw formula formation, including the opaque positive grammar.
The interpretation below reconstructs typed syntax, not proofs. -/
namespace Logic.Reasoning.Adequacy.Quantified.Formulas
open Logic.HigherOrder
open Logic.HigherOrder.Nominal
open Logic.HigherOrder.Nominal.PredicateWorld
open Logic.HigherOrder.Nominal.PredicateWorld.Binding.Quantified.Certificate.Witness
open Logic.HigherOrder.Nominal.Inductive.Kernel.Predicate (Slot)
open Logic.HigherOrder.Nominal.Inductive.Positive (Pattern)
open Specification.Indexed Specification.Indexed.Formulas
open Specification.Propositional.Internal (num next count)
open BinderTrial (Bits)
open Theory (mark)
set_option maxHeartbeats 2000000

variable {S : Logic.HigherOrder.Signature} {N G K : List (Ty S.arity)}
  {P T : List (List (Ty S.arity))} {x y s g k n p b : Bits}

local notation "Tm" => Logic.HigherOrder.Term
local notation "Su" => Logic.HigherOrder.Substitution
local notation "Legacy" => Logic.HigherOrder.Nominal.Inductive.Positive.Formula


def sign (b : Bool) : Bits := if b then leaf 1 else leaf 0

abbrev Equations (S : Logic.HigherOrder.Signature) (N : List (Ty S.arity))
    (P T : List (List (Ty S.arity))) :=
  {J : List (Ty S.arity)} -> Slot T J -> Pattern S N P true J

def table (f : Equations S N P T) := tree (packSlots T (fun j => putPattern (f j)))

def args (f : Su S K G) := data (X := Su S K G) (@f)

def ArgsOK (S : Logic.HigherOrder.Signature) (g k xs : Bits) :=
  forall G K : List (Ty S.arity), g = data G -> k = data K ->
    exists f : Su S K G, xs = args f

def OldOK (S : Logic.HigherOrder.Signature) (n g x : Bits) :=
  forall N G : List (Ty S.arity), n = data N -> g = data G ->
    exists a : Legacy S N G, x = data a

def EquationsOK (S : Logic.HigherOrder.Signature) (n p k xs : Bits) :=
  forall N P K, n = data N -> p = data P -> k = data K ->
    exists f : Equations S N P K, xs = table f

def PartOK (S : Logic.HigherOrder.Signature) (n p b g x : Bits) :=
  forall N P v G, n = data N -> p = data P -> b = sign v -> g = data G ->
    exists a : Pattern S N P v G, x = tree (putPattern a)

def FormOK (S : Logic.HigherOrder.Signature) (n p g x : Bits) :=
  forall N P G, n = data N -> p = data P -> g = data G ->
    exists a : Binding.Formula S N P G, x = data a

def ContextOK (S : Logic.HigherOrder.Signature) (n p g xs : Bits) :=
  forall N P G, n = data N -> p = data P -> g = data G ->
    exists l : List (Binding.Formula S N P G), xs = data l

def meaning (S : Logic.HigherOrder.Signature) : Bits -> Prop
  | .pair t x =>
    match count t, x with
    | 0, v => exists j, v = num j
    | 1, v => exists l : List (Ty S.arity), v = data l
    | 2, v => exists l : List (List (Ty S.arity)), v = data l
    | 3, .pair g (.pair k xs) => ArgsOK S g k xs
    | 4, .pair n (.pair g a) => OldOK S n g a
    | 5, .pair n (.pair p (.pair k xs)) => EquationsOK S n p k xs
    | 6, .pair n (.pair p (.pair b (.pair g a))) => PartOK S n p b g a
    | 7, .pair n (.pair p (.pair g a)) => FormOK S n p g a
    | 8, .pair n (.pair p (.pair g xs)) => ContextOK S n p g xs
    | _, _ => False
  | _ => False

private theorem typed {t : Ty S.arity}
    (h : Specification.Indexed.Terms.Typed (Terms.signature S) (data G) (data t) x) :
    exists u : Tm S G t, x = data u := by
  let .intro s (.intro u (.intro eq he)) := Terms.recoverTerm S h G rfl
  cases Basics.data_inj eq
  exact .intro u he

private theorem pos {i : Bits} (h : Specification.Indexed.Terms.meaning (Terms.signature S) (Specification.Indexed.Terms.look (data P) i k)) :
    exists K, exists j : Slot P K, k = data K /\ i = data j :=
  (Lookup.slot_iff (m := .free)).mp h

private theorem permitted {i : Bits}
    (h : Specification.Indexed.Terms.meaning (Terms.signature S) (Specification.Indexed.Terms.look (data N) i s)) :
    exists t, List.Mem t N /\ s = data t := by
  let .intro t (.intro j (.intro a _)) := (Lookup.slot_iff (m := .free) (P := N) (s := s) (i := i)).mp h
  refine .intro t (.intro ?_ a)
  suffices mem : forall {l : List (Ty S.arity)} {x}, Slot l x -> List.Mem x l from mem j
  intro l x z
  induction z with
  | here => exact .head _
  | there _ ih => exact .tail _ ih

private theorem vector_iff {r : Nat} (f : Fin r -> Ty S.arity) :
    ArgsOK S (data G) (data f) x <->
      exists ts : (i : Fin r) -> Tm S G (f i), x = data ts := by
  have listCode : forall {m} (d : Fin m -> Ty S.arity), data d = data (List.ofFn d) := by
    intro m d
    induction m with
    | zero => rw [List.ofFn_zero]; rfl
    | succ m ih =>
      rw [List.ofFn_succ]
      exact congrArg (fork (data (d 0))) (ih (fun i => d i.succ))
  have bridge : forall {m} (d : Fin m -> Ty S.arity) (z : Bits),
      (exists sig : Su S (List.ofFn d) G, z = args sig) <->
      exists ts : (i : Fin m) -> Tm S G (d i), z = data ts := by
    intro m d z
    induction m generalizing z with
    | zero =>
      rw [List.ofFn_zero]
      exact .intro (fun h => by let .intro _ e := h; exact .intro (fun i => nomatch i) e)
        (fun h => by let .intro _ e := h; exact .intro (fun i => nomatch i) e)
    | succ m ih =>
      rw [List.ofFn_succ]
      constructor
      . intro h
        let .intro sig eq := h
        let tail : Su S (List.ofFn (fun i : Fin m => d i.succ)) G := fun i => sig (.there i)
        let .intro ts e := (ih _ _).mp (.intro tail rfl)
        refine .intro (Fin.cases (sig .here) ts) ?_
        exact eq.trans (congrArg (fork (data (sig .here))) e)
      . intro h
        let .intro ts eq := h
        let .intro tail e := (ih (fun i => d i.succ) _).mpr (.intro (fun i => ts i.succ) rfl)
        let sig : Su S (d 0 :: List.ofFn (fun i : Fin m => d i.succ)) G :=
          fun i => match i with | .here => ts 0 | .there j => tail j
        exact .intro sig (eq.trans (congrArg (fork (data (ts 0))) e))
  rw [listCode, <- bridge]
  constructor
  . exact fun h => h _ _ rfl rfl
  . intro h g k he ke
    cases Basics.data_inj he
    cases Basics.data_inj ke
    exact h

private theorem soundLaws (S : Logic.HigherOrder.Signature) :
    Local.Laws (Theory.both (Specification.Indexed.Terms.meaning (Terms.signature S))
      (meaning S)) := by
  refine {
    numberZero := ?_
    numberSucc := ?_
    scopeNil := ?_
    scopeCons := ?_
    groupNil := ?_
    groupCons := ?_
    argsNil := ?_
    argsCons := ?_
    oldAtom := ?_
    oldEq := ?_
    oldFresh := ?_
    oldOne := ?_
    oldTop := ?_
    oldZero := ?_
    oldMu := ?_
    equationsNil := ?_
    equationsCons := ?_
    partRecur := ?_
    partFixed := ?_
    formFixed := ?_
    formPred := ?_
    oldTensor := ?_
    oldLolli := ?_
    oldConj := ?_
    oldPlus := ?_
    oldBang := ?_
    oldAll := ?_
    oldEx := ?_
    oldNabla := ?_
    partTensor := ?_
    domain1 := ?_
    domain0 := ?_
    partConj := ?_
    partPlus := ?_
    partBang := ?_
    partAll := ?_
    partEx := ?_
    partNabla := ?_
    formTensor := ?_
    formLolli := ?_
    formConj := ?_
    formPlus := ?_
    formBang := ?_
    formAll := ?_
    formEx := ?_
    formNabla := ?_
    formAllPred := ?_
    formExPred := ?_
    contextNil := ?_
    contextCons := ?_ }
  . exact .intro 0 rfl
  . intro x h
    let .intro j eq := h
    subst x
    exact .intro (j+1) rfl
  . exact .intro [] rfl
  . intro s g ty t
    let .intro x eq := (Terms.type_iff S.arity s).mp ty
    let .intro xs e := t
    subst s g
    exact .intro (x :: xs) rfl
  . exact .intro [] rfl
  . intro k p t ts
    let .intro x eq := t
    let .intro xs e := ts
    subst k p
    exact .intro (x :: xs) rfl
  . intro g G K _ ke
    cases K with
    | nil => exact .intro (fun i => nomatch i) rfl
    | cons => cases ke
  . intro g s k x xs h tail G K ge ke
    let .intro t (.intro ts (.intro eq (.intro se te))) := Basics.uncons ke
    subst_vars
    let .intro u e := typed (S := S) (G := G) (t := t) (x := x) h
    let .intro f ef := tail G ts rfl rfl
    subst x xs
    exact .intro (fun i => match i with | .here => u | .there j => f j) rfl
  . intro n g id ar k xs i j vk ax N G ne ge
    let .intro name ie := i
    let .intro len je := j
    subst_vars
    let .intro f eq := (Terms.args_iff S.arity len k).mp vk
    subst k
    let .intro ts e := (vector_iff (S := S) (G := G) (x := xs) f).mp ax
    subst xs
    exact .intro (.atom (.mk name len f) ts) rfl
  . intro n g s x y h l N G ne ge
    subst_vars
    let .intro t (.intro u (.intro es ex)) := Terms.recoverTerm S
      (g := data G) (a := s) (x := x) h G rfl
    subst s x
    let .intro v ey := typed (S := S) (G := G) (t := t) (x := y) l
    subst y
    exact .intro (.equal u v) rfl
  . intro n g s t x y i pr h l N G ne ge
    subst_vars
    let .intro u (.intro m e) := permitted (S := S) (N := N) (s := s) (i := i) pr
    subst s
    let .intro a ea := typed (S := S) (G := G) (t := u) (x := x) h
    let .intro v (.intro b (.intro et eb)) := Terms.recoverTerm S
      (g := data G) (a := t) (x := y) l G rfl
    subst_vars
    exact .intro (.fresh u m a b) rfl
  . intro n g N G _ _; exact .intro .one rfl
  . intro n g N G _ _; exact .intro .top rfl
  . intro n g N G _ _; exact .intro .zero rfl
  . intro n g p k bs i xs pg atSlot allBodies arg N G ne ge
    let .intro P eq := pg
    subst_vars
    let .intro K (.intro j (.intro ek ei)) := pos (S := S) (P := P) (i := i) (k := k) atSlot
    subst k i
    let .intro block eb := allBodies N P P rfl rfl rfl
    let .intro substTable ea := arg G K rfl rfl
    subst bs xs
    exact .intro (.mu block j substTable) rfl
  . intro n p N P T _ _ te
    cases T with
    | nil => exact .intro (fun j => nomatch j) rfl
    | cons => cases te
  . intro n p k ks x xs head rest N P T ne pe te
    let .intro J (.intro tail (.intro eq (.intro ek es))) := Basics.uncons te
    subst_vars
    let .intro a ea := head N P true J rfl rfl rfl rfl
    let .intro f ef := rest N P tail rfl rfl rfl
    subst x xs
    exact .intro (fun j => match j with | .here => a | .there i => f i) rfl
  . intro n p g k i xs atSlot arg N P v G ne pe ve ge
    cases v with
    | false => cases ve
    | true =>
      subst_vars
      let .intro K (.intro j (.intro ek ei)) := pos (S := S) (P := P) (i := i) (k := k) atSlot
      subst k i
      let .intro f ef := arg G K rfl rfl
      subst xs
      exact .intro (.recur j f) rfl
  . intro n p b g x old N P v G en _ _ eg
    let .intro a e := old N G en eg
    subst x
    exact .intro (.fixed a) rfl
  . intro n p g x old N P G en _ eg
    let .intro a e := old N G en eg
    subst x
    exact .intro (.fixed a) rfl
  . intro n p g k i xs atSlot arg N P G ne pe ge
    subst_vars
    let .intro K (.intro j (.intro ek ei)) := pos (S := S) (P := P) (i := i) (k := k) atSlot
    subst k i
    let .intro f ef := arg G K rfl rfl
    subst xs
    exact .intro (.pred j f) rfl
  . intro n g x y h l N G ne ge
    let .intro lhs ea := h N G ne ge
    let .intro rhs eb := l N G ne ge
    subst x y
    exact .intro (.tensor lhs rhs) rfl
  . intro n g x y h l N G ne ge
    let .intro lhs ea := h N G ne ge
    let .intro rhs eb := l N G ne ge
    subst x y
    exact .intro (.lolli lhs rhs) rfl
  . intro n g x y h l N G ne ge
    let .intro lhs ea := h N G ne ge
    let .intro rhs eb := l N G ne ge
    subst x y
    exact .intro (.conj lhs rhs) rfl
  . intro n g x y h l N G ne ge
    let .intro lhs ea := h N G ne ge
    let .intro rhs eb := l N G ne ge
    subst x y
    exact .intro (.plus lhs rhs) rfl
  . intro n g x h N G ne ge
    let .intro lhs ea := h N G ne ge
    subst x
    exact .intro (.bang lhs) rfl
  . intro n g s x test h N G ne ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N (t :: G) rfl rfl
    subst x
    exact .intro (.all t a) rfl
  . intro n g s x test h N G ne ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N (t :: G) rfl rfl
    subst x
    exact .intro (.ex t a) rfl
  . intro n g s x i test h N G ne ge
    subst_vars
    let .intro t (.intro m eq) := permitted (S := S) (N := N) (i := i) (s := s) test
    subst s
    let .intro a e := h N (t :: G) rfl rfl
    subst x
    exact .intro (.nabla t m a) rfl
  . intro n p b g x y h l N P v G ne pe ve ge
    let .intro lhs ea := h N P v G ne pe ve ge
    let .intro rhs eb := l N P v G ne pe ve ge
    subst x y
    exact .intro (.tensor lhs rhs) rfl
  . intro n p g x y h l N P v G ne pe ve ge
    cases v with
    | false => cases ve
    | true =>
      let .intro a ea := h N P false G ne pe rfl ge
      let .intro b eb := l N P true G ne pe rfl ge
      subst x y
      exact .intro (.lolli a b) rfl
  . intro n p g x y h l N P v G ne pe ve ge
    cases v with
    | true => cases ve
    | false =>
      let .intro a ea := h N P true G ne pe rfl ge
      let .intro b eb := l N P false G ne pe rfl ge
      subst x y
      exact .intro (.lolli a b) rfl
  . intro n p b g x y h l N P v G ne pe ve ge
    let .intro lhs ea := h N P v G ne pe ve ge
    let .intro rhs eb := l N P v G ne pe ve ge
    subst x y
    exact .intro (.conj lhs rhs) rfl
  . intro n p b g x y h l N P v G ne pe ve ge
    let .intro lhs ea := h N P v G ne pe ve ge
    let .intro rhs eb := l N P v G ne pe ve ge
    subst x y
    exact .intro (.plus lhs rhs) rfl
  . intro n p b g x h N P v G ne pe ve ge
    let .intro lhs ea := h N P v G ne pe ve ge
    subst x
    exact .intro (.bang lhs) rfl
  . intro n p b g s x test h N P v G ne pe ve ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N P v (t :: G) rfl rfl rfl rfl
    subst x
    exact .intro (.all t a) rfl
  . intro n p b g s x test h N P v G ne pe ve ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N P v (t :: G) rfl rfl rfl rfl
    subst x
    exact .intro (.ex t a) rfl
  . intro n p b g s x i test h N P v G ne pe ve ge
    subst_vars
    let .intro t (.intro m eq) := permitted (S := S) (N := N) (i := i) (s := s) test
    subst s
    let .intro a e := h N P v (t :: G) rfl rfl rfl rfl
    subst x
    exact .intro (.nabla t m a) rfl
  . intro n p g x y h l N P G ne pe ge
    let .intro lhs ea := h N P G ne pe ge
    let .intro rhs eb := l N P G ne pe ge
    subst x y
    exact .intro (.tensor lhs rhs) rfl
  . intro n p g x y h l N P G ne pe ge
    let .intro lhs ea := h N P G ne pe ge
    let .intro rhs eb := l N P G ne pe ge
    subst x y
    exact .intro (.lolli lhs rhs) rfl
  . intro n p g x y h l N P G ne pe ge
    let .intro lhs ea := h N P G ne pe ge
    let .intro rhs eb := l N P G ne pe ge
    subst x y
    exact .intro (.conj lhs rhs) rfl
  . intro n p g x y h l N P G ne pe ge
    let .intro lhs ea := h N P G ne pe ge
    let .intro rhs eb := l N P G ne pe ge
    subst x y
    exact .intro (.plus lhs rhs) rfl
  . intro n p g x h N P G ne pe ge
    let .intro lhs ea := h N P G ne pe ge
    subst x
    exact .intro (.bang lhs) rfl
  . intro n p g s x test h N P G ne pe ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N P (t :: G) rfl rfl rfl
    subst x
    exact .intro (.all t a) rfl
  . intro n p g s x test h N P G ne pe ge
    subst_vars
    let .intro t eq := (Terms.type_iff S.arity s).mp test
    subst s
    let .intro a e := h N P (t :: G) rfl rfl rfl
    subst x
    exact .intro (.ex t a) rfl
  . intro n p g s x i test h N P G ne pe ge
    subst_vars
    let .intro t (.intro m eq) := permitted (S := S) (N := N) (i := i) (s := s) test
    subst s
    let .intro a e := h N P (t :: G) rfl rfl rfl
    subst x
    exact .intro (.nabla t m a) rfl
  . intro n p g k x test h N P G ne pe ge
    subst_vars
    let .intro K ek := test
    subst k
    let .intro a e := h N (K :: P) G rfl rfl rfl
    subst x
    exact .intro (.allPred K a) rfl
  . intro n p g k x test h N P G ne pe ge
    subst_vars
    let .intro K ek := test
    subst k
    let .intro a e := h N (K :: P) G rfl rfl rfl
    subst x
    exact .intro (.exPred K a) rfl
  . intro n p g N P G _ _ _
    exact .intro [] rfl
  . intro n p g x xs h l N P G ne pe ge
    let .intro a ea := h N P G ne pe ge
    let .intro tail et := l N P G ne pe ge
    subst x xs
    exact .intro (a :: tail) rfl

abbrev Check (S : Logic.HigherOrder.Signature) := Query (Terms.signature S)

theorem recoverScope (ok : Check S (scope x)) :
    exists l : List (Ty S.arity), x = data l :=
  reflect (soundLaws S) ok

theorem recoverGroup (ok : Check S (group x)) :
    exists l : List (List (Ty S.arity)), x = data l :=
  reflect (soundLaws S) ok

theorem recover (ok : Check S (form (data N) (data P) (data G) x)) :
    exists a : Binding.Formula S N P G, x = data a :=
  reflect (soundLaws S) ok N P G rfl rfl rfl

theorem recoverContext (ok : Check S (context (data N) (data P) (data G) x)) :
    exists l : List (Binding.Formula S N P G), x = data l :=
  reflect (soundLaws S) ok N P G rfl rfl rfl

private abbrev laws (S : Logic.HigherOrder.Signature) := rules (Terms.signature S)

private theorem typeProof (S : Logic.HigherOrder.Signature) (t : Ty S.arity) :
    Check S (typeTest (data t)) :=
  includeTerms (Specification.Indexed.Terms.liftTypes _
    ((Terms.type_iff S.arity _).mpr (.intro t rfl)))

private theorem numberProof (S : Logic.HigherOrder.Signature) (m : Nat) :
    Check S (numeral (num m)) := by
  induction m with
  | zero => exact (laws S).numberZero
  | succ m ih => exact (laws S).numberSucc _ ih

theorem scopeProof (S : Logic.HigherOrder.Signature) (K : List (Ty S.arity)) :
    Check S (scope (data K)) := by
  induction K with
  | nil => exact (laws S).scopeNil
  | cons s k ih => exact (laws S).scopeCons _ _ (typeProof S s) ih

theorem groupProof (S : Logic.HigherOrder.Signature) (P : List (List (Ty S.arity))) :
    Check S (group (data P)) := by
  induction P with
  | nil => exact (laws S).groupNil
  | cons k p ih => exact (laws S).groupCons _ _ (scopeProof S k) ih

private theorem indexProof (S : Logic.HigherOrder.Signature) {X : Type} [Codec X]
    [DecidableEq X] {xs : List X} {t : X} (i : Slot xs t) :
    Check S (position (data xs) (data i) (data t)) := by
  apply includeTerms
  apply Specification.Indexed.Terms.liftLookup
  induction i with
  | here => exact .head _ _
  | there _ ih => exact .tail _ ih

private theorem permissionProof {t : Ty S.arity} (m : List.Mem t N) :
    exists i, Check S (position (data N) i (data t)) := by
  have hit : exists j : Slot N t, True := by
    induction m with
    | head => exact .intro .here trivial
    | tail _ _ ih => let .intro i _ := ih; exact .intro (.there i) trivial
  let .intro i _ := hit
  exact .intro _ (indexProof S i)

theorem recoverTerm {t : Ty S.arity} (h : Check S (termTest (data G) (data t) x)) :
    exists u : Tm S G t, x = data u := by
  refine typed (Theory.holds_iff.mp h _
    (Theory.includeBoth (Specification.Indexed.Terms.closed _)
      ((Local.laws_iff _).mpr (soundLaws S))) ?_)
  intro _ eq
  let .intro v (.intro m e) := eq
  subst_vars
  exact Specification.Indexed.Terms.inputs _ m

theorem termProof {t : Ty S.arity} (u : Tm S G t) :
    Check S (termTest (data G) (data t) (data u)) :=
  includeTerms ((Specification.Indexed.Terms.typed_iff _).mpr (Terms.encodeTerm u))

theorem argumentsProof (f : Su S K G) :
    Check S (arguments (data G) (data K) (args f)) := by
  induction K with
  | nil => exact (laws S).argsNil _
  | cons s k ih =>
    exact (laws S).argsCons _ _ _ _ _ (termProof (f .here)) (ih (fun v => f (.there v)))

private theorem vectorProof {r : Nat} {ts : Fin r -> Ty S.arity}
    (v : (i : Fin r) -> Tm S G (ts i)) :
    Check S (arguments (data G) (data ts) (data v)) := by
  induction r with
  | zero => exact (laws S).argsNil _
  | succ r ih =>
    exact (laws S).argsCons _ _ _ _ _ (termProof (v 0))
      (ih (ts := fun i => ts i.succ) (fun i => v i.succ))

private theorem tableProof (f : Equations S N P T)
    (ih : forall {K} (j : Slot T K),
      Check S (part (data N) (data P) (sign true) (data K) (tree (putPattern (f j))))) :
    Check S (equations (data N) (data P) (data T) (table f)) := by
  induction T with
  | nil => exact (laws S).equationsNil _ _
  | cons k ts rest =>
    exact (laws S).equationsCons _ _ _ _ _ _ (ih .here)
      (rest (fun j => f (.there j)) (fun j => ih (.there j)))

theorem legacy (a : Legacy S N G) :
    Check S (old (data N) (data G) (data a)) := by
  let r := laws S
  induction a using Logic.HigherOrder.Nominal.Inductive.Positive.Formula.rec
      (motive_2 := fun P b G x =>
        Check S (part (data N) (data P) (sign b) (data G) (tree (putPattern x))))
  next p xs =>
    exact r.oldAtom _ _ _ _ _ _ (numberProof S p.name) (numberProof S p.arity)
      (includeTerms (Specification.Indexed.Terms.liftTypes _
        ((Terms.args_iff S.arity p.arity _).mpr (.intro p.domain rfl)))) (vectorProof xs)
  next x y => exact r.oldEq _ _ _ _ _ (termProof x) (termProof y)
  next s m x y =>
    let .intro i pr := permissionProof (S := S) m
    exact r.oldFresh _ _ _ _ _ _ i pr (termProof x) (termProof y)
  next _ _ l h => exact r.oldTensor _ _ _ _ l h
  next _ _ l h => exact r.oldLolli _ _ _ _ l h
  next _ _ l h => exact r.oldConj _ _ _ _ l h
  next _ _ l h => exact r.oldPlus _ _ _ _ l h
  next => exact r.oldOne _ _
  next => exact r.oldTop _ _
  next => exact r.oldZero _ _
  next _ h => exact r.oldBang _ _ _ h
  next s _ h => exact r.oldAll _ _ _ _ (typeProof S s) h
  next s _ h => exact r.oldEx _ _ _ _ (typeProof S s) h
  next s m _ h =>
    let .intro i pr := permissionProof (S := S) m
    exact r.oldNabla _ _ _ _ i pr h
  next bodies j xs ih =>
    exact r.oldMu _ _ _ _ _ _ _ (groupProof S _) (indexProof S j) (tableProof bodies ih)
      (argumentsProof xs)
  next j xs => exact r.partRecur _ _ _ _ _ _ (indexProof S j) (argumentsProof xs)
  next a ih => exact r.partFixed _ _ _ _ _ ih
  next => intro l h; exact r.partTensor _ _ _ _ _ _ l h
  next polarity _ _ =>
    intro l h
    cases polarity
    . exact r.domain0 _ _ _ _ _ l h
    . exact r.domain1 _ _ _ _ _ l h
  next => intro l h; exact r.partConj _ _ _ _ _ _ l h
  next => intro l h; exact r.partPlus _ _ _ _ _ _ l h
  next => intro _ h; exact r.partBang _ _ _ _ _ h
  next s => intro _ h; exact r.partAll _ _ _ _ _ _ (typeProof S s) h
  next s => intro _ h; exact r.partEx _ _ _ _ _ _ (typeProof S s) h
  next s m =>
    intro _ h
    let .intro i pr := permissionProof (S := S) m
    exact r.partNabla _ _ _ _ _ _ i pr h

theorem encode (a : Binding.Formula S N P G) :
    Check S (form (data N) (data P) (data G) (data a)) := by
  let r := laws S
  induction a with
  | fixed x => exact r.formFixed _ _ _ _ (legacy x)
  | pred j xs => exact r.formPred _ _ _ _ _ _ (indexProof S j) (argumentsProof xs)
  | tensor _ _ l h => exact r.formTensor _ _ _ _ _ l h
  | lolli _ _ l h => exact r.formLolli _ _ _ _ _ l h
  | conj _ _ l h => exact r.formConj _ _ _ _ _ l h
  | plus _ _ l h => exact r.formPlus _ _ _ _ _ l h
  | bang _ h => exact r.formBang _ _ _ _ h
  | all t _ h => exact r.formAll _ _ _ _ _ (typeProof S t) h
  | ex t _ h => exact r.formEx _ _ _ _ _ (typeProof S t) h
  | nabla t m _ h =>
    let .intro i pr := permissionProof (S := S) m
    exact r.formNabla _ _ _ _ _ i pr h
  | allPred k _ h => exact r.formAllPred _ _ _ _ _ (scopeProof S k) h
  | exPred k _ h => exact r.formExPred _ _ _ _ _ (scopeProof S k) h

theorem encodeContext (l : List (Binding.Formula S N P G)) :
    Check S (context (data N) (data P) (data G) (data l)) := by
  induction l with
  | nil => exact (laws S).contextNil _ _ _
  | cons a l ih => exact (laws S).contextCons _ _ _ _ _ (encode a) ih

theorem form_iff :
    Check S (form (data N) (data P) (data G) x) <->
      exists a : Binding.Formula S N P G, x = data a := by
  refine .intro recover ?_
  intro hit
  let .intro a e := hit
  subst x
  exact encode a

theorem context_iff :
    Check S (context (data N) (data P) (data G) x) <->
      exists l : List (Binding.Formula S N P G), x = data l := by
  refine .intro recoverContext ?_
  intro hit
  let .intro l e := hit
  subst x
  exact encodeContext l

end Logic.Reasoning.Adequacy.Quantified.Formulas
