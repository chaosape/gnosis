import Prover.Reasoning

/-! A client picks labels, proof order, local theorems and derivations.
The semantic interface fixes each required formula and the contracts
available for deriving it. Extra conclusions must hold unconditionally. -/
namespace Gnosis.Prover.Reasoning
open Logic.Reasoning.Higher.Wire (Raw)

structure Export where
  name : String
  goal : Form
  rules : Context

structure Submission where
  helpers : Library
  items : List (Prod String Term)

def Submission.isEmpty (s : Submission) := s.items.isEmpty

def Export.rename (e : Export) (gs : Context) : Export :=
  {e with name := ((gs.find? (fun g => decide (g.2 = e.goal))).map Prod.fst).getD ""}

def goals (es : List Export) : Context := es.map (fun e => (e.name,e.goal))

def obligations (es : List Export) (gs : Context) : List Export :=
  es.map (fun e => e.rename gs) ++
    ((gs.filter fun g => !(es.any fun e => decide (e.goal = g.2))).map fun g => .mk g.1 g.2 [])

def elaborateExport (e : Export) (lib : Library) (terms : Submission) : Except String Raw := do
  let some t := terms.items.lookup e.name | throw s!"missing proof '{e.name}'"
  if let .certificate raw := t then return raw
  encode (terms.helpers ++ lib) e.rules e.goal t

structure Evidence (e : Export) (lib : Library) (terms : Submission) where
  raw : Raw
  source : elaborateExport e lib terms = .ok raw
  replay : Replayed e.rules e.goal raw

def replay (scope : String) (e : Export) (lib : Library) (terms : Submission) :
    Except String (Evidence e lib terms) := do
  match h : elaborateExport e lib terms with
  | .error msg => throw s!"proof: {scope} '{e.name}': {msg}"
  | .ok raw =>
    if valid : Logic.Reasoning.Higher.Wire.replay (claim e.rules e.goal) raw then
      return .mk raw h valid
    throw s!"proof: R rejected {scope} '{e.name}'"

def covers (es : List Export) (lib : Library) (terms : Submission) :=
  forall e, List.Mem e es -> Nonempty (Evidence e lib terms)

private def all (scope : String) (lib : Library) (terms : Submission) :
    (es : List Export) -> Except String (PLift (covers es lib terms))
  | [] => .ok (.up (by intro _ bad; cases bad))
  | x :: xs => do
    let cert <- replay scope x lib terms
    let .up rest <- all scope lib terms xs
    return .up (by
      intro e m
      cases m with
      | head => exact .intro cert
      | tail _ member => exact rest _ member)

structure Checked (expected : Except String Context) (submitted : Except String Submission)
    (es : List Export) where
  gs : Context
  lib : Library
  terms : Submission
  reviewed : expected = .ok gs
  supplied : submitted = .ok terms
  required : gs.Perm (goals (obligations es gs))
  unique : (gs.map Prod.fst).Nodup
  names : (terms.items.map Prod.fst).Perm (gs.map Prod.fst)
  verified : covers (obligations es gs) lib terms

def check (scope : String) (expected : Except String Context) (submitted : Except String Submission)
    (es : List Export) (lib : Library) : Except String (Checked expected submitted es) := do
  match h : expected with
  | .error msg => throw s!"spec: {msg}"
  | .ok gs =>
    if es.isEmpty && !gs.isEmpty then throw s!"spec: unexpected {scope} claims"
    if mandatory : gs.Perm (goals (obligations es gs)) then
      if unique : (gs.map Prod.fst).Nodup then
        match k : submitted with
        | .error msg => throw s!"proof: {msg}"
        | .ok terms =>
          if names : (terms.items.map Prod.fst).Perm (gs.map Prod.fst) then
            let .up verified <- all scope lib terms (obligations es gs)
            return .mk gs lib terms h k mandatory unique names verified
          throw s!"proof: expected {scope} proofs {gs.map Prod.fst}"
      throw s!"spec: duplicate {scope} claim"
    throw s!"spec: expected {scope} claims {es.map Export.name}"

variable {expected : Except String Context} {submitted : Except String Submission} {es : List Export}

theorem Checked.use (h : Checked expected submitted es) (e : Export)
    (mem : List.Mem e es) (facts : Nat -> Prop) : (close e.rules e.goal).holds facts := by
  let .intro cert := h.verified (e.rename h.gs)
    (List.mem_append_left _ (List.mem_map_of_mem mem))
  exact cert.replay.sound facts

theorem Checked.declared (h : Checked expected submitted es) (x : String) (f : Form)
    (mem : List.Mem (x,f) h.gs) :
    exists e, List.Mem e (obligations es h.gs) /\ (e.name,e.goal) = (x,f) /\
      forall facts, (close e.rules f).holds facts := by
  let .intro e (.intro hit eq) := List.mem_map.mp (h.required.mem_iff.mp mem)
  let .intro cert := h.verified e hit
  refine .intro e (.intro hit (.intro eq ?_))
  rw [<- show e.goal = f from congrArg Prod.snd eq]
  exact cert.replay.sound

end Gnosis.Prover.Reasoning
