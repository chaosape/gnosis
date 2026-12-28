import Logic.Reasoning.Higher.Replay
import Logic.Reasoning.Higher.Cut
import Logic.Reasoning.Higher.Soundness

/-! A finite sequence of independently checked theorem proofs. References
use a reverse index and the expected original claim. Substitution follows
typed variable positions, including multiple variables of the same sort.
A checked lemma has no open assumptions. Cycles and forward references
are impossible because an entry can only see its predecessors. -/

namespace Logic.Reasoning.Higher

open BinderTrial
variable {V W U K : List Ty} {s a b : Ty}

namespace Wire
open Raw

def Known (m : RMode) (db : List Claim) :=
  forall c, List.Mem c db -> Derives m [] c.goal

def resolve (db : List Claim) (V : List Ty) : Raw -> Option (Formula V)
  | pair (num n) (pair expected args) => do
    let c <- db[n]?
    if c.encode != expected then none
    let ts <- getRows (T := Tm V) (fun a => getTerm V a) c.scope args
    return c.goal.sub (fun _ i => ts.get i)
  | _ => none

theorem resolve_sound {m : RMode} {db : List Claim} (known : Known m db)
    {r : Raw} {A : Formula V} (ok : resolve db V r = some A) :
    Derives m [] A := by
  unfold resolve at ok
  split at ok
  next n expected args =>
    cases e : db[n]? with
    | none => simp [e] at ok
    | some c =>
      simp only [e] at ok
      by_cases stale : c.encode = expected
      next =>
        cases inst : getRows (T := Tm V) (fun a => getTerm V a) c.scope args with
        | none => simp [stale, inst] at ok
        | some ts =>
          simp [stale, inst] at ok
          subst A
          exact (known c (List.mem_of_getElem? e)).sub (fun _ i => ts.get i)
      next => simp [stale] at ok
  next => contradiction

theorem discharge {m : RMode} {H L : Context V} {A : Formula V}
    (proof : Derives m (L ++ H) A)
    (lemmas : forall B, List.Mem B L -> Derives m [] B) :
    Derives m H A := by
  induction L with
  | nil => exact proof
  | cons B L ih =>
    apply ih
    next =>
      have p : Derives m (L ++ H) B :=
        Inclusion.transport (lemmas B (.head _)) (by intro _ h; cases h)
      cases m with
      | free => exact p.admissible proof
      | full => exact .cut B A .full p proof
    next => exact fun C h => lemmas C (.tail B h)

def usingRefs (db : List Claim) (c : Claim) (refs evidence : Raw) : Bool :=
  match getSeq (resolve db c.scope) refs with
  | none => false
  | some L => replay { c with assumptions := L ++ c.assumptions } evidence

theorem usingRefs_sound {db : List Claim} {c : Claim} {refs evidence : Raw}
    (known : Known c.mode db) (ok : usingRefs db c refs evidence = true) : c.provable := by
  unfold usingRefs at ok
  split at ok
  next => contradiction
  next L h =>
    apply discharge (L := L) (replay_sound ok)
    intro B member
    clear ok
    induction refs generalizing L with
    | num n =>
      cases n <;> simp [getSeq] at h
      subst L; cases member
    | pair r rest _ ih =>
      cases first : resolve db c.scope r with
      | none => simp [getSeq, first] at h
      | some f =>
        cases tail : getSeq (resolve db c.scope) rest with
        | none => simp [getSeq, first, tail] at h
        | some xs =>
          simp [getSeq, first, tail] at h
          subst L
          cases member with
          | head => exact resolve_sound known first
          | tail _ k => exact ih xs tail k

def extend (m : RMode) (db : List Claim) : Raw -> Option (List Claim)
  | pair raw (pair refs treeData) => do
    let c <- getClaim raw
    if c.mode = m /\ c.assumptions = [] /\ usingRefs db c refs treeData = true
      then some (c :: db) else none
  | _ => none

theorem extend_sound {m : RMode} {db out : List Claim} (known : Known m db)
    {r : Raw} (ok : extend m db r = some out) : Known m out := by
  unfold extend at ok
  split at ok
  next raw refs t =>
    cases h : getClaim raw with
    | none => simp [h] at ok
    | some c =>
      rw [h] at ok
      change (if c.mode = m /\ c.assumptions = [] /\ usingRefs db c refs t = true
        then some (c :: db) else none) = some out at ok
      split at ok
      next accept =>
        cases ok
        intro b p
        cases p with
        | head =>
          obtain mode := accept.1
          subst m
          have proof : Derives c.mode c.assumptions c.goal :=
            usingRefs_sound known accept.2.2
          rw [accept.2.1] at proof
          exact proof
        | tail _ k => exact known _ k
      next => contradiction
  next => contradiction

def library (m : RMode) (db : List Claim) : Raw -> Option (List Claim)
  | num 0 => some db
  | pair r rest => do library m (<- extend m db r) rest
  | _ => none

theorem library_sound {m : RMode} {db out : List Claim} (known : Known m db)
    {r : Raw} (ok : library m db r = some out) : Known m out := by
  induction r generalizing db with
  | num n =>
    cases n <;> simp [library] at ok
    subst db
    exact known
  | pair r rest _ ih =>
    cases h : extend m db r with
    | none => simp [library, h] at ok
    | some nextDB =>
      simp [library, h] at ok
      exact ih (extend_sound known h) ok

/-- A package has a list of earlier lemmas and a final proof. The final
claim comes from the caller, never from the proof file. -/
def verify (c : Claim) : Raw -> Bool
  | pair entries (pair refs evidence) =>
    match library c.mode [] entries with
    | none => false
    | some db => usingRefs db c refs evidence
  | _ => false

theorem verify_sound {c : Claim} {raw : Raw} (ok : verify c raw = true) :
    c.provable := by
  unfold verify at ok
  split at ok
  next =>
    split at ok
    next => contradiction
    next _ h => exact usingRefs_sound (library_sound (by intro _ k; cases k) h) ok
  next => contradiction

def direct (t : Tree V) : Raw := pair (num 0) (pair (num 0) (tree t))

theorem verify_iff (c : Claim) : (exists raw, verify c raw = true) <-> c.provable := by
  constructor
  next => intro h; cases h; exact verify_sound (by assumption)
  next =>
    intro h
    cases Tree.complete h; rename_i t ok
    refine Exists.intro (direct t) ?_
    simp [verify, direct, library, usingRefs, replay, get_tree, getSeq, ok]

end Wire
end Logic.Reasoning.Higher
