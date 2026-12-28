import Logic.Reasoning.Adequacy.Propositional.Reference

/-! Build actual R proofs of every quoted SL tree, in either encoded
mode, without cut in R. Exchange carries finite side evidence. -/

namespace Logic.Reasoning.Specification.Propositional.Internal

open Higher.Horn Higher.Horn.Algebra BinderTrial

open Logic.Certificate.CutElimination
open Logic (Context Mode)

variable {m : Mode} {g d : Context} {a : Logic.Formula} {i n : Nat}

theorem qAppend (g d : Context) : Holds (append (qG g) (qG d) (qG (g ++ d))) := by
  unfold qG
  rw [List.map_append]
  exact appendIntro _ _

theorem qPerm (p : g.Perm d) : exists w, Holds (perm (qG g) (qG d) w) :=
  permIntro (p.map fromSL)

theorem qReuse (r : Logic.Reusable g) : Holds (reuse (qG g)) := by
  induction g with
  | nil => exact rules.reuseNil
  | cons a g ih =>
    have h := r List.mem_cons_self
    cases h; rename_i b eq
    subst a
    exact rules.reuseCons _ _ (rules.outerBang _ (formulaIntro (fromSL b))) (ih r.tail)

theorem qMode (m : Mode) : Holds (isMode (qM m)) := by
  cases m with
  | full => exact rules.fullMode
  | free => exact rules.freeMode

def ValidAt (m : Mode) (g : Context) (a : Logic.Formula) (n : Nat) :=
  exists t, Holds (valid (qM m) (qG g) (qF a) t (num n))

theorem encodeProof (p : Proof m g a) : ValidAt m g a p.height := by
  induction p with
  | @id a => exact Exists.intro _ (rules.id _ _ (qMode m) (formulaIntro (fromSL a)))
  | @exchange g d c perm _ ih =>
    cases ih; rename_i t h
    cases qPerm perm; rename_i w hw
    exact Exists.intro _ (rules.exchange _ _ _ _ _ _ _ h hw)
  | oneR => exact Exists.intro _ (rules.oneR _ (qMode m))
  | oneL _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.oneL _ _ _ _ _ h)
  | @tensorR g d a b p q ih jh =>
    cases ih; cases jh; rename_i t h u k
    exact Exists.intro _ (rules.tensorR _ _ _ _ _ _ _ _ _ _ _ h k (qAppend g d)
      (maxIntro p.height q.height))
  | @tensorL g a b c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.tensorL _ (qF a) (qF b) (qG g) _ _ _ h)
  | @lolliR g a b _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.lolliR _ (qF a) (qG g) _ _ _ h)
  | @lolliL g d a b c p q ih jh =>
    cases ih; cases jh; rename_i t h u k
    exact Exists.intro _ (rules.lolliL _ _ _ _ _ (qF b) (qG d) _ _ _ _ _ h k
      (qAppend g d) (maxIntro p.height q.height))
  | withR p q ih jh =>
    cases ih; cases jh; rename_i t h u k
    exact Exists.intro _ (rules.withR _ _ _ _ _ _ _ _ _ h k (maxIntro p.height q.height))
  | @withL1 g a b c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.withL1 _ (qF a) (qG g) _ _ _ _ h (formulaIntro (fromSL b)))
  | @withL2 g a b c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.withL2 _ (qF b) (qG g) _ _ _ _ h (formulaIntro (fromSL a)))
  | @plusR1 g a b _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.plusR1 _ _ _ _ _ _ h (formulaIntro (fromSL b)))
  | @plusR2 g a b _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.plusR2 _ _ _ _ _ _ h (formulaIntro (fromSL a)))
  | @plusL g a b c p q ih jh =>
    cases ih; cases jh; rename_i t h u k
    exact Exists.intro _ (rules.plusL _ (qF a) (qG g) _ _ _ (qF b) _ _ _ h k
      (maxIntro p.height q.height))
  | @topR g => exact Exists.intro _ (rules.topR _ _ (qMode m) (contextIntro (g.map fromSL)))
  | @zeroL g c =>
    exact Exists.intro _ (rules.zeroL _ _ _ (qMode m) (contextIntro (g.map fromSL))
      (formulaIntro (fromSL c)))
  | promote reuse _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.promote _ _ _ _ _ h (qReuse reuse))
  | @derelict g a c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.derelict _ (qF a) (qG g) _ _ _ h)
  | @weaken g a c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.weaken _ _ _ _ _ _ h (formulaIntro (fromSL a)))
  | @contract g a c _ ih =>
    cases ih; rename_i t h
    exact Exists.intro _ (rules.contract _ (qF a) (qG g) _ _ _ h)
  | @cut g d a c full p q ih jh =>
    subst m
    cases ih; cases jh; rename_i t h u k
    exact Exists.intro _ (rules.cut _ _ _ _ (qG d) _ _ _ _ _ h k
      (qAppend g d) (maxIntro p.height q.height))

theorem exact_iff : ValidAt m g a n <-> Exact m g a n := by
  constructor
  next =>
    intro h
    cases h; rename_i t ht
    have k : Exact (slMode (qM m)) (slG (qG g)) (slF (qF a)) (count (num n)) :=
      inductionRule referenceClosed ht
    rwa [mode_round, context_round, formula_round, count_num] at k
  next =>
    intro h
    cases h; rename_i p hp
    rw [<- hp]
    exact encodeProof p

theorem bound_iff : Holds (bound (qM m) (num n) (qG g) (qF a)) <-> Within m n g a := by
  constructor
  next =>
    intro h
    have k : Within (slMode (qM m)) (count (num n)) (slG (qG g)) (slF (qF a)) :=
      inductionRule referenceClosed h
    rwa [mode_round, count_num, context_round, formula_round] at k
  next =>
    intro h
    cases h; rename_i p hp
    cases encodeProof p; rename_i t ht
    exact rules.boundI _ _ _ _ _ _ ht (leIntro hp)

theorem withinR_iff : Holds (withinR (qM m) (num n) (qG g) (qG d) (qF a)) <->
    Within m n (g ++ d) a := by
  constructor
  next =>
    intro h
    have k : Within (slMode (qM m)) (count (num n))
        (slG (qG g) ++ slG (qG d)) (slF (qF a)) := inductionRule referenceClosed h
    rwa [mode_round, count_num, context_round, context_round, formula_round] at k
  next => exact fun h => rules.display _ _ _ _ _ _ (qAppend g d) (bound_iff.mpr h)

theorem derivable_iff : Holds (derivable (qM m) (qG g) (qF a)) <-> Logic.Derives m g a := by
  rw [<- within_iff]
  constructor
  next =>
    intro h
    have k : exists i, Within (slMode (qM m)) i (slG (qG g)) (slF (qF a)) :=
      inductionRule referenceClosed h
    rwa [mode_round, context_round, formula_round] at k
  next =>
    intro h
    cases h; rename_i n h
    exact rules.hideBound _ _ _ _ (bound_iff.mpr h)

theorem derivableR_iff : Holds (derivableR (qM m) (qG g) (qG d) (qF a)) <->
    Logic.Derives m (g ++ d) a := by
  rw [<- within_iff]
  constructor
  next =>
    intro h
    have k : exists i, Within (slMode (qM m)) i
        (slG (qG g) ++ slG (qG d)) (slF (qF a)) := inductionRule referenceClosed h
    rwa [mode_round, context_round, context_round, formula_round] at k
  next =>
    intro h
    cases h; rename_i n h
    exact rules.forget _ _ _ _ _ (withinR_iff.mpr h)

end Logic.Reasoning.Specification.Propositional.Internal
