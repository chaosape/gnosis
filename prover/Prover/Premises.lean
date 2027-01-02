import Prover.Sections

/-! Independent replay of ground certificates. The client supplies the
theory and the checker for one fact. The untrusted packet supplies a
witness for each selected fact and a direct R tree for each goal. -/
namespace Gnosis.Prover.Reasoning.Ground
open Logic.Reasoning.Higher.Wire (decode decode_iff)

structure Packet (D : Type) where
  premises : List (Prod String D)
  conclusions : List (Prod String (List Nat))

variable {A D : Type} {t : Theory A} {rel : A -> D -> Prop} {pkt : Packet D}

/-- Every antecedent comes from a named declaration and its actual
submitted evidence. Neither the goal nor the slot numbers come from
the evidence. -/
inductive Established (t : Theory A) (rel : A -> D -> Prop) :
    List (Prod String D) -> Context -> Prop where
  | nil : Established t rel [] []
  | cons {i name a d rest ctx} : (t.atoms.map Prod.fst).idxOf? name = some i ->
      t.atoms[i]? = some (name,a) -> rel a d ->
      Established t rel rest ctx ->
      Established t rel ((name,d) :: rest) ((name,.atom i) :: ctx)

theorem Established.supportAt {xs ctx} (ok : Established t rel xs ctx) {p : A -> Prop}
    (lift : forall e, List.Mem e t.atoms -> forall d, rel e.2 d -> p e.2) : Supported (t.meaning p) ctx := by
  induction ok with
  | nil => exact fun _ h => nomatch h
  | @cons i name a d rest ctx _ hit fact _ ih =>
    intro e inside
    cases inside with
    | head =>
      change t.meaning p i
      unfold Theory.meaning
      rw [hit]
      exact lift _ (List.mem_of_getElem? hit) d fact
    | tail _ h => exact ih _ h

theorem Established.support {xs ctx} (ok : Established t rel xs ctx) {p : A -> Prop}
    (lift : forall a d, rel a d -> p a) : Supported (t.meaning p) ctx :=
  ok.supportAt (fun _ _ _ h => lift _ _ h)

structure Receipt (t : Theory A) (rel : A -> D -> Prop) (pkt : Packet D) where
  ctx : Context
  selected : Established t rel pkt.premises ctx
  trees : Trees ctx t.claims
  submitted : trees.items.map (fun e => (e.name,e.evidence)) = pkt.conclusions
  positive : t.positiveClaim = true

/-- Discharge the entire R proof under the client's interpretation.
One positive conclusion rules out success by empty implications alone. -/
theorem Receipt.soundAt (r : Receipt t rel pkt) {p : A -> Prop}
    (lift : forall e, List.Mem e t.atoms -> forall d, rel e.2 d -> p e.2) :
    Supported (t.meaning p) t.claims /\ exists e, List.Mem e t.atoms /\ p e.2 := by
  have valid := r.trees.transfer (r.selected.supportAt lift)
  refine .intro valid ?_
  let .intro e (.intro hit pos) := List.any_eq_true.mp r.positive
  let .intro n h := positive_witness pos (valid e hit)
  unfold Theory.meaning at h
  split at h
  . rename_i _ _ _ he
    exact .intro _ (.intro (List.mem_of_getElem? he) h)
  . contradiction

theorem Receipt.sound (r : Receipt t rel pkt) {p : A -> Prop}
    (lift : forall a d, rel a d -> p a) :
    Supported (t.meaning p) t.claims /\ exists e, List.Mem e t.atoms /\ p e.2 :=
  r.soundAt (fun _ _ _ h => lift _ _ h)

abbrev Check (rel : A -> D -> Prop) := (a : A) -> (d : D) -> Except String (PLift (rel a d))

private def establishEvidence (t : Theory A) (check : Check rel) :
    (xs : List (Prod String D)) -> Except String {ctx : Context // Established t rel xs ctx}
  | [] => .ok (.mk [] .nil)
  | (name,d) :: rest => do
    match idx : (t.atoms.map Prod.fst).idxOf? name with
    | none => throw s!"unknown premise '{name}'"
    | some i =>
      match hit : t.atoms[i]? with
      | none => throw "invalid premise index"
      | some (key,a) =>
        if same : key = name then
          let .up ok <- (check a d).mapError (fun msg => s!"premise '{name}': {msg}")
          let .mk ctx tail <- establishEvidence t check rest
          return .mk ((name,.atom i) :: ctx) (.cons idx (by rw [same] at hit; exact hit) ok tail)
        throw "premise name mismatch"

private def readTrees (ctx : Context) :
    (gs : Context) -> (rows : List (Prod String (List Nat))) ->
      Except String {ts : Trees ctx gs // ts.items.map (fun e => (e.name,e.evidence)) = rows}
  | [],[] => .ok (.mk .nil rfl)
  | (name,g) :: gs,(key,tokens) :: rows => do
    if same : key = name then
      match dec : decode tokens with
      | some (.pair (.num 0) (.pair (.num 0) raw)) =>
        if ok : Logic.Reasoning.Higher.Wire.replay (claim ctx g) raw then
          let .mk rest exactRows <- readTrees ctx gs rows
          return .mk (.cons raw ok rest) (by
            change (name,portable raw) :: rest.items.map (fun e => (e.name,e.evidence)) = _
            rw [exactRows,same]
            have eq : portable raw = tokens := (decode_iff.mp dec).symm
            rw [eq])
        throw s!"R rejected claim '{name}'"
      | _ => throw s!"invalid direct tree for '{name}'"
    throw s!"expected claim '{name}', got '{key}'"
  | _,_ => throw "wrong number of R trees"

def checkPacket (t : Theory A) (check : Check rel) (pkt : Packet D) :
    Except String (Receipt t rel pkt) := do
  if !(t.atoms.map Prod.fst).Nodup || !(t.claims.map Prod.fst).Nodup ||
      !(pkt.premises.map Prod.fst).Nodup then throw "duplicate premise or claim"
  if positive : t.positiveClaim then
    let .mk ctx selected <- establishEvidence t check pkt.premises
    let .mk trees exactRows <- readTrees ctx t.claims pkt.conclusions
    return .mk ctx selected trees exactRows positive
  throw "expected a positive claim"

/-- Pair interpretations at the actual premises, before using any R
connectives. Independently proving two disjunctions would allow them
to depend on different alternatives. -/
theorem Established.combine {q : A -> D -> Prop} {xs ctx other}
    (a : Established t rel xs ctx) (b : Established t q xs other) :
    Established t (fun x d => rel x d /\ q x d) xs ctx := by
  induction a generalizing other with
  | nil => exact .nil
  | cons idx hit proof _ ih =>
    cases b with
    | cons jdx found valid tail =>
      cases Option.some.inj (idx.symm.trans jdx)
      cases Option.some.inj (hit.symm.trans found)
      exact .cons idx hit (.intro proof valid) (ih tail)

def Receipt.combine {q : A -> D -> Prop} (r : Receipt t rel pkt) (s : Receipt t q pkt) :
    Receipt t (fun x d => rel x d /\ q x d) pkt :=
  .mk r.ctx (r.selected.combine s.selected) r.trees r.submitted r.positive

/-- Strengthen each established premise under an additional interpretation.
The new evidence must use exactly the selected names and arguments. The
original R trees and positive goal are retained without a second replay. -/
def Receipt.extend {q : A -> D -> Prop} (r : Receipt t rel pkt) (check : Check q) :
    Except String (Receipt t (fun x d => rel x d /\ q x d) pkt) := do
  let .mk _ extra <- establishEvidence t check pkt.premises
  return .mk r.ctx (r.selected.combine extra) r.trees r.submitted r.positive

end Gnosis.Prover.Reasoning.Ground
