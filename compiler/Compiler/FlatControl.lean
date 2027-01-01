import Compiler.FlatSafety
import Compiler.NamedExecution

/-! Run a scalar segment directly on a finite frame. Branches resolve
labels in the enclosing function and pass the actual suffix to the
continuation. Stores and internal calls are boundaries of the segment. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Blocks.Frames (Bank view)
open Scalar (Output Memory)

def localMemory (x : Fragment) (frame : Bank) : Memory := fun name => do
  let (_,i) <- x.locals.zipIdx.find? (fun pair => pair.1.pointer == name)
  view frame i

variable {x : Fragment} {frame : Bank} {mem : Memory}

theorem localRead (rep : Storage.Represents x frame mem) {i : Nat} {c : Local}
    (hit : x.locals[i]? = some c) : localMemory x frame c.pointer = mem c.pointer := by
  unfold localMemory
  cases eq : x.locals.zipIdx.find? (fun pair => pair.1.pointer == c.pointer) with
  | none =>
    have found : Membership.mem x.locals.zipIdx (c,i) := List.mem_zipIdx_iff_getElem?.mpr hit
    exact False.elim (List.find?_eq_none.mp eq _ found (by simp))
  | some pair =>
    have yes := List.find?_some eq
    have same : pair.1.pointer = c.pointer := beq_iff_eq.mp yes
    rw [<- same]
    exact rep.slots _ _ (List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some eq))

theorem evalLine (ok : Safe x) (rep : Storage.Represents x frame mem)
    {op : Scalar.Line} (hit : List.Mem (.scalar op) x.lines) (b : Scalar.Bank) :
    op.rhs.eval (localMemory x frame) b = op.rhs.eval mem b := by
  cases op with
  | mk name rhs =>
    cases rhs with
    | load c =>
      let .intro _ loc := ok.access _ hit c rfl
      simp only [Scalar.RHS.eval,localRead rep loc.1]
    | un | bin | call => rfl

abbrev Continue := List Line -> Trace Word
abbrev Boundary := Line -> List Line -> Scalar.Bank -> Trace Word

def jumpTo (x : Fragment) (next : Continue) (n : Nat) :=
  match seek n x.lines with
  | none => Trace.fault
  | some rest => next rest

def segment (x : Fragment) (frame : Bank) (next : Continue) (stop : Boundary) :
    List Line -> Scalar.Bank -> Trace Word
  | [], _ => .fault
  | .scalar op :: rest, b => do
    let w <- op.rhs.eval (localMemory x frame) b
    segment x frame next stop rest (Scalar.write b op.id w)
  | .ret v :: _, b => Trace.read (v.read b)
  | .jump n :: _, _ => jumpTo x next n
  | .branch v a d :: _, b => do
    let w <- Trace.read (v.read b)
    choose w (fun _ => jumpTo x next a) (fun _ => jumpTo x next d)
  | l :: rest, b => stop l rest b

variable {n : Nat} {pre rest : List Line}

theorem resolve (ok : Safe x) (atLabel : x.lines = pre ++ .label n :: rest) :
    seek n x.lines = some rest := by
  have uniq := ok.unique
  unfold Fragment.labels at uniq
  rw [atLabel] at uniq |-
  clear atLabel
  induction pre with
  | nil => simp [seek,Line.anchor]
  | cons l ls ih =>
    rw [List.cons_append,seek]
    split
    . rename_i yes
      rw [List.cons_append,List.filterMap_cons,yes] at uniq
      have absent := (List.nodup_cons.mp uniq).1
      simp [List.filterMap_append,Line.anchor] at absent
    . apply ih
      rw [List.cons_append,List.filterMap_cons] at uniq
      cases eq : l.anchor with
      | none => rw [eq] at uniq; exact uniq
      | some a => rw [eq] at uniq; exact (List.nodup_cons.mp uniq).2

theorem jump (ok : Safe x) (atLabel : x.lines = pre ++ .label n :: rest) (next : Continue) :
    jumpTo x next n = next rest := by rw [jumpTo,resolve ok atLabel]

theorem chunk (ok : Safe x) (rep : Storage.Represents x frame mem)
    (next : Continue) (stop : Boundary) (ops : List Scalar.Line)
    (found : forall op, List.Mem op ops -> List.Mem (Line.scalar op) x.lines)
    (after : List Line) (b : Scalar.Bank) :
    segment x frame next stop (ops.map Line.scalar ++ after) b =
      Scalar.run mem ops b (segment x frame next stop after) := by
  induction ops generalizing b with
  | nil => rfl
  | cons op ops ih =>
    rw [List.map_cons,List.cons_append,segment,Scalar.run,evalLine ok rep (found _ (.head _))]
    exact congrArg (fun f => op.rhs.eval mem b >>= f)
      (funext fun _ => ih (fun z m => found _ (.tail _ m)) _)

theorem branch (ok : Safe x) (rep : Storage.Represents x frame mem)
    {o : Output} {yes no : Nat} {beforeYes beforeNo onYes onNo : List Line}
    (atCode : x.lines = pre ++ (scalar o ++ .branch o.result yes no :: rest))
    (y : x.lines = beforeYes ++ .label yes :: onYes)
    (z : x.lines = beforeNo ++ .label no :: onNo)
    (next : Continue) (stop : Boundary) :
    segment x frame next stop (scalar o ++ .branch o.result yes no :: rest) (fun _ => none) =
      Named.eval mem o (fun w => choose w (fun _ => next onYes) (fun _ => next onNo)) := by
  have found : forall op, List.Mem op o.code -> List.Mem (Line.scalar op) x.lines := by
    intro op m
    rw [atCode]
    exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m))
  rw [scalar,chunk ok rep next stop o.code found,Named.eval]
  congr 1
  funext b
  simp only [segment,jump ok y,jump ok z]

theorem conditional (ok : Safe x) (rep : Storage.Represents x frame mem)
    {o : Output} {a b : Body}
    (code : x.lines = pre ++ (lower (.cond o a b) n).lines ++ rest)
    (next : Continue) (stop : Boundary) :
    let yes := lower a (n+3)
    let no := lower b yes.nextLabel
    let tail := (if a.returns && b.returns then [] else [Line.label (n+2)]) ++ rest
    let onNo := no.lines ++ fall b (n+2) ++ tail
    let onYes := yes.lines ++ fall a (n+2) ++ .label (n+1) :: onNo
    segment x frame next stop ((lower (.cond o a b) n).lines ++ rest) (fun _ => none) =
      Named.eval mem o (fun w => choose w (fun _ => next onYes) (fun _ => next onNo)) /\
    ((a.returns && b.returns) = false -> jumpTo x next (n+2) = next rest) := by
  let yes := lower a (n+3)
  let no := lower b yes.nextLabel
  let tail := (if a.returns && b.returns then [] else [Line.label (n+2)]) ++ rest
  let onNo := no.lines ++ fall b (n+2) ++ tail
  let onYes := yes.lines ++ fall a (n+2) ++ .label (n+1) :: onNo
  have eq : (lower (.cond o a b) n).lines ++ rest =
      scalar o ++ .branch o.result n (n+1) :: .label n :: onYes := by
    simp only [lower,onYes,onNo,tail,yes,no,List.append_assoc,List.cons_append,List.nil_append]
  rw [List.append_assoc,eq] at code
  dsimp only
  rw [eq]
  refine .intro (branch ok rep (beforeYes := pre ++ scalar o ++ [.branch o.result n (n+1)])
    (beforeNo := pre ++ scalar o ++ [.branch o.result n (n+1),.label n] ++ yes.lines ++ fall a (n+2))
    (onYes := onYes) (onNo := onNo) code ?_ ?_ next stop) ?_
  . simp only [code,List.append_assoc,List.cons_append,List.nil_append]
  . simp only [code,onYes,List.append_assoc,List.cons_append,List.nil_append]
  . intro live
    apply jump ok (pre := pre ++ scalar o ++ [.branch o.result n (n+1),.label n] ++
      yes.lines ++ fall a (n+2) ++ [.label (n+1)] ++ no.lines ++ fall b (n+2))
    simp only [code,onYes,onNo,tail,live,Bool.false_eq_true,ite_false,
      List.append_assoc,List.cons_append,List.nil_append]

/-- The initial jump and a falling-through body use the same guard.
The proof accepts arbitrary frame values at each visit to that guard. -/
theorem loop (ok : Safe x) (rep : Storage.Represents x frame mem)
    {o : Output} {a b : Body}
    (code : x.lines = pre ++ (lower (.loop o a b) n).lines ++ rest)
    (next : Continue) (stop : Boundary) :
    let body := lower a (n+3)
    let after := (lower b body.nextLabel).lines ++ rest
    let enter := body.lines ++ fall a n ++ .label (n+2) :: after
    let guard := scalar o ++ .branch o.result (n+1) (n+2) :: .label (n+1) :: enter
    jumpTo x next n = next guard /\
    segment x frame next stop guard (fun _ => none) =
      Named.eval mem o (fun w => choose w (fun _ => next enter) (fun _ => next after)) /\
    (a.returns = false ->
      segment x frame next stop (fall a n ++ .label (n+2) :: after) (fun _ => none) = next guard) := by
  let body := lower a (n+3)
  let after := (lower b body.nextLabel).lines ++ rest
  let enter := body.lines ++ fall a n ++ .label (n+2) :: after
  let guard := scalar o ++ .branch o.result (n+1) (n+2) :: .label (n+1) :: enter
  let head := pre ++ [.jump n,.label n]
  have placed : x.lines = head ++ guard := by
    simp only [code,head,guard,enter,body,after,lower,List.append_assoc,List.cons_append,List.nil_append]
  have first : jumpTo x next n = next guard := by
    apply jump ok (pre := pre ++ [.jump n])
    simp only [placed,head,List.append_assoc,List.cons_append,List.nil_append]
  refine .intro first (.intro ?_ ?_)
  . apply branch ok rep (pre := head)
      (beforeYes := head ++ scalar o ++ [.branch o.result (n+1) (n+2)])
      (beforeNo := head ++ scalar o ++ [.branch o.result (n+1) (n+2),.label (n+1)] ++
        body.lines ++ fall a n)
    . exact placed
    . simp only [placed,guard,enter,body,after,List.append_assoc,List.cons_append,List.nil_append]
    . simp only [placed,guard,enter,after,body,List.append_assoc,List.cons_append,List.nil_append]
  . intro h
    change segment x frame next stop (fall a n ++ .label (n+2) :: after) (fun _ => none) = next guard
    rw [fall,h,ite_eq_right Bool.false_ne_true]
    exact first

theorem returning (ok : Safe x) (rep : Storage.Represents x frame mem)
    {o : Output} (code : x.lines = pre ++ (lower (.ret o) n).lines ++ rest)
    (next : Continue) (stop : Boundary) :
    segment x frame next stop ((lower (.ret o) n).lines ++ rest) (fun _ => none) =
      Named.eval mem o Trace.done := by
  simp only [lower,scalar,List.append_assoc,List.cons_append,List.nil_append] at code |-
  have found : forall op, List.Mem op o.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ m => by rw [code]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m))
  rw [chunk ok rep next stop o.code found,Named.eval]
  congr 1
  funext b
  rw [segment]
  cases o.result.read b <;> rfl

def address (x : Fragment) (name : String) :=
  (x.locals.zipIdx.find? (fun pair => pair.1.pointer == name)).map Prod.snd

theorem addressOf (ok : Safe x) {i : Nat} {c : Local} (loc : Located x c i) :
    address x c.pointer = some i := by
  unfold address
  cases eq : x.locals.zipIdx.find? (fun pair => pair.1.pointer == c.pointer) with
  | none =>
    have found : Membership.mem x.locals.zipIdx (c,i) := List.mem_zipIdx_iff_getElem?.mpr loc.1
    exact False.elim (List.find?_eq_none.mp eq _ found (by simp))
  | some pair =>
    have yes := List.find?_some eq
    have same : pair.1.pointer = c.pointer := beq_iff_eq.mp yes
    have hit := List.mem_zipIdx_iff_getElem?.mp (List.mem_of_find?_eq_some eq)
    by_cases h : pair.2 = i
    . exact congrArg some h
    . exact False.elim (Scalar.apart ok.distinct hit loc.1 h same)

def storing (x : Fragment) (frame : Bank) (resume : Bank -> Continue) (other : Boundary) : Boundary
  | .store c v, tail, regs =>
    match address x c.pointer with
    | none => .fault
    | some i => do
      let w <- Trace.read (v.read regs)
      resume (Blocks.Frames.set frame i w) tail
  | line, tail, regs => other line tail regs

/-- Entry into either a binding or an assignment. Every result word is
written to the unique slot for this name and every other slot survives. -/
theorem storeChunk (ok : Safe x) (rep : Storage.Represents x frame mem)
    {o : Output} {c : Local}
    (code : x.lines = pre ++ (scalar o ++ .store c o.result :: rest))
    (next : Continue) (resume : Bank -> Continue) (stop : Boundary) :
    exists i, Located x c i /\
      segment x frame next (storing x frame resume stop)
        (scalar o ++ .store c o.result :: rest) (fun _ => none) =
        Named.eval mem o (fun w => resume (Blocks.Frames.set frame i w) rest) /\
      forall w, Storage.Represents x (Blocks.Frames.set frame i w) (Scalar.put mem c w) := by
  have atStore : List.Mem (.store c o.result) x.lines := by
    rw [code]
    exact List.mem_append_right _ (List.mem_append_right _ (.head _))
  let .intro i loc := ok.access _ atStore c rfl
  have found : forall op, List.Mem op o.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ m => by rw [code]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem m))
  refine .intro i (.intro loc (.intro ?_ (Storage.assign ok rep loc)))
  rw [scalar,chunk ok rep _ _ o.code found,Named.eval]
  congr 1
  funext b
  simp only [segment,storing,addressOf ok loc]

end Gnosis.Compiler.Machine.Named.Flat
