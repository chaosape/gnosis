import Compiler.IRPattern

/-! Validate a slice of decoded IR up to the next visit to a label
or a return. The fuel bounds a single validation, never the number of
visits. A helper has its own frame and cannot stop at the caller's label. -/
namespace Gnosis.Compiler.Machine.IR.Pattern
open Blocks.Frames (Bank view)

inductive Exit where
  | finish (v : Value)
  | visit (cells : Slots)

abbrev Writes := Nat -> Bool
def unrestricted : Writes := fun _ => true

def Preserved (writes : Writes) (before after : Bank) :=
  forall i, writes i = false -> after[i]? = before[i]?

theorem Preserved.trans {writes : Writes} {a b c : Bank} (l : Preserved writes a b)
    (r : Preserved writes b c) : Preserved writes a c :=
  fun i h => (r i h).trans (l i h)

def Reached (writes : Writes) (before : Bank) (m : Module) (x : Layout) (cut : Option Nat) (r : Env) (n : Nat)
    (tr : Trace Word) (out : Exit) : Prop :=
  match out with
  | .finish v => tr = .done (value r v)
  | .visit cells => exists label code b k, cut = some label /\ seek label x.code = some code /\
      Aligned x r cells b /\ Preserved writes before b /\ n <= k /\ tr = executeFrom m k x b code

def Arrives (writes : Writes) (before : Bank) (m : Module) (x : Layout) (cut : Option Nat) (r : Env) (n : Nat)
    (tr : Trace Word) (used : List Event) (out : Exit) :=
  exists u, tr.follow used = some u /\ Reached writes before m x cut r n u out

theorem Arrives.store {writes : Writes} {before : Bank} {i : Nat} {v : Word}
    {m : Module} {x : Layout} {cut : Option Nat} {r : Env} {n : Nat} {tr used out}
    (step : Arrives writes (Blocks.Frames.set before i v) m x cut r n tr used out)
    (_inside : i < before.size) (permitted : writes i = true) :
    Arrives writes before m x cut r n tr used out := by
  let .intro t (.intro path h) := step
  refine .intro t (.intro path ?_)
  cases out with
  | finish => exact h
  | visit cells =>
    let .intro l (.intro ls (.intro b (.intro k (.intro a (.intro p (.intro frame
      (.intro keep rest))))))) := h
    refine .intro l (.intro ls (.intro b (.intro k (.intro a (.intro p (.intro frame
      (.intro (Preserved.trans ?_ keep) rest)))))))
    intro j denied
    have ne : Ne j i := by intro eq; rw [eq,permitted] at denied; contradiction
    simp [Blocks.Frames.set,Ne.symm ne]

structure Slice (writes : Writes) (m : Module) (x : Layout) (cut : Option Nat) (gas : Nat)
    (cells regs : Slots) (ls : List Line) (input : List Request) where
  used : List Request
  rest : List Request
  out : Exit
  split : input = used ++ rest
  sound : forall r b f n k, Aligned x r cells b -> Models r regs f -> n + gas <= k ->
    Arrives writes b m x cut r n (segment m (executeFrom m k) x b ls f) (used.map (Request.event r)) out

abbrev Check (writes : Writes) (m : Module) (gas : Nat) :=
  (x : Layout) -> (cut : Option Nat) -> (cells regs : Slots) -> (ls : List Line) ->
    (input : List Request) -> Except String (Slice writes m x cut gas cells regs ls input)

variable {writes : Writes} {m : Module} {x : Layout} {cut : Option Nat} {gas : Nat} {cells regs : Slots}
    {ls : List Line} {input : List Request}

theorem bindAfter {tr : Trace Word} {used : List Event} {v : Word}
    (ok : tr.follow used = some (.done v)) (f : Word -> Trace Word) :
    (Trace.bind tr f).follow used = some (f v) := by
  induction used generalizing tr with
  | nil => simp [Trace.follow] at ok; subst tr; simp [Trace.follow,Trace.bind]
  | cons e es ih =>
    cases tr <;> simp [Trace.follow] at ok
    simp [Trace.bind,Trace.follow,ok.1,ih ok.2]

private def assign (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (dst : Option Nat) (rhs : RHS) (ls : List Line) (input : List Request)
    (v : Value) (ok : forall r b f, Aligned x r cells b -> Models r regs f ->
      evaluate x b f rhs = .done (value r v)) :
    Except String (Slice writes m x cut (gas+1) cells regs (.assign dst rhs :: ls) input) := do
  let next <- go x cut cells (update regs dst v) ls input
  return .mk next.used next.rest next.out next.split (by
    intro r b f n k frame rs fuel
    rw [segment,ok r b f frame rs]
    exact next.sound r b _ n k frame (rs.writeAt dst v) (by omega))

private def service (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (dst : Option Nat) (sym : String) (ty : Gnosis.Language.Ty) (args : Args)
    (ls : List Line) (input : List Request) :
    Except String (Slice writes m x cut (gas+1) cells regs (.assign dst (.service sym ty args) :: ls) input) := do
  let .mk ws ready <- argumentsAt regs args
  match hi : input with
  | [] => throw s!"unexpected request for {sym}"
  | .mk name values reply :: es =>
    if same : sym = name /\ ws = values then
      let next <- go x cut cells (update regs dst reply) ls es
      return .mk (.mk name values reply :: next.used) next.rest next.out
        (hi.trans (congrArg (List.cons _) next.split)) (by
          intro r b f n k frame rs fuel
          have continuation := next.sound r b _ n k frame (rs.writeAt dst reply) (by omega)
          let .intro t (.intro path endAt) := continuation
          refine .intro t (.intro ?_ endAt)
          simpa only [segment,evaluate,ready r f rs,same.1,same.2,Bind.bind,Trace.bind,
            List.map_cons,Request.event,Trace.follow,decide_true,Bool.and_self,ite_true] using path)
    throw s!"wrong request at {sym}"

private def branching (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (ls : List Line) (input : List Request) (label : Nat)
    (ok : forall b f k r, Models r regs f -> segment m (executeFrom m k) x b ls f =
      jump x (executeFrom m k x b) label) :
    Except String (Slice writes m x cut (gas+1) cells regs ls input) := do
  match pos : seek label x.code with
  | none => throw "missing label"
  | some code =>
    if same : cut = some label then
      return .mk [] input (.visit cells) rfl (by
        intro r b f n k frame rs fuel
        rw [ok b f k r rs,jump,pos]
        exact .intro _ (.intro (by simp [Trace.follow]) (.intro label (.intro code (.intro b (.intro k
          (.intro same (.intro pos (.intro frame (.intro (fun _ _ => rfl) (.intro (by omega) rfl)))))))))))
    let next <- go x cut cells empty code input
    return .mk next.used next.rest next.out next.split (by
      intro r b f n k frame rs fuel
      rw [ok b f k r rs,jump,pos]
      cases k with
      | zero => omega
      | succ j => exact next.sound r b (fun _ => none) n j frame (by intro _ _ h; contradiction) (by omega))

private def permit (writes : Writes) (i : Nat) (name : String) :
    Except String (PLift (writes i = true)) :=
  if h : writes i then .ok (.up h) else .error s!"write outside frame at {name}"

private def storeLine (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (slot : Slot) (a : Atom) (ls : List Line) (input : List Request) :
    Except String (Slice writes m x cut (gas+1) cells regs (.store slot a :: ls) input) := do
  let .mk i (.intro found inside) <- position x slot.1
  let .up allowed <- permit writes i slot.1
  let .mk v ok <- fetch regs a
  let next <- go x cut (put cells i v) empty ls input
  return .mk next.used next.rest next.out next.split (by
    intro r b f n k frame rs fuel
    rw [segment,storeResult,found] <;> try solve | intros; contradiction
    simp only [Trace.read,ok r f rs,Bind.bind,Trace.bind]
    cases k with
    | zero => omega
    | succ j =>
      exact (next.sound r _ (fun _ => none) n j (frame.storeAt inside v)
        (by intro _ _ h; contradiction) (by omega)).store (by rw [frame.1]; exact inside) allowed)

private def invoke (callee : Check unrestricted m gas) (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (name : String) (binary : Bool) (a v : Atom) (dst : Nat) (slot : Slot) (arg : Atom)
    (ls : List Line) (input : List Request) :
    Except String (Slice writes m x cut (gas+1) cells regs
      (.call name binary a v dst :: .store slot arg :: ls) input) := do
  let .mk u left <- fetch regs a
  let .mk w right <- fetch regs v
  match found : lookup m name with
  | none => throw s!"unknown helper '{name}'"
  | some fn =>
    let args := if binary then [u,w] else [u]
    let init <- initial fn args
    let code := fn.layout.code.drop (fn.args.length+1)
    let body <- callee fn.layout none init.cells empty code input
    match outEq : body.out with
    | .visit _ => throw "helper escaped its frame"
    | .finish result =>
      let .mk i (.intro addr inside) <- position x slot.1
      let .up allowed <- permit writes i slot.1
      let .mk stored loaded <- fetch (update regs (some dst) result) arg
      let next <- go x cut (put cells i stored) empty ls body.rest
      return .mk (body.used ++ next.used) next.rest next.out
        (body.split.trans ((congrArg (List.append body.used) next.split).trans
          (List.append_assoc ..).symm)) (by
        intro r b f n k frame rs fuel
        cases k with
        | zero => omega
        | succ j =>
          let .intro fresh (.intro startAt aligned) := init.valid r
          let .intro tr (.intro path finish) :=
            body.sound r fresh (fun _ => none) n j aligned (by intro _ _ h; contradiction) (by omega)
          rw [outEq] at finish
          change tr = .done (value r result) at finish
          subst tr
          have callee : (start (executeFrom m (j+1)) fn (args.map (value r))).follow (body.used.map (Request.event r)) =
              some (.done (value r result)) := by
            rw [start,startAt]; exact path
          have argumentsEq : (if binary then [value r u,value r w] else [value r u]) =
              args.map (value r) := by simp [args]; split <;> rfl
          have argEq := loaded r _ (rs.writeAt (some dst) result)
          let .intro t (.intro endEq final) := (next.sound r _ (fun _ => none) n j
            (frame.storeAt inside stored) (by intro _ _ h; contradiction) (by omega)).store
              (by rw [frame.1]; exact inside) allowed
          refine .intro t (.intro ?_ final)
          rw [segment]
          simp only [left r f rs,right r f rs,Trace.read,Bind.bind,Trace.bind,argumentsEq,
            dispatch,found,List.map_append,Trace.follow_append,bindAfter callee,Option.bind_some,
            storeResult,addr,argEq]
          exact endEq)

private def readLocal (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (dst : Option Nat) (slot : Slot) (ls : List Line) (input : List Request) :
    Except String (Slice writes m x cut (gas+1) cells regs (.assign dst (.load slot) :: ls) input) := do
  let .mk i (.intro addr _) <- position x slot.1
  match read : cells i with
  | none => throw s!"unconstrained slot '{slot.1}'"
  | some v =>
    assign go x cut cells regs dst (.load slot) ls input v (by
      intro r b f aligned _
      simp [evaluate,addr,aligned.2 i v read,Trace.read])

private def operation (go : Check writes m gas) (x : Layout) (cut : Option Nat) (cells regs : Slots)
    (dst : Option Nat) (op : Op) (a b : Atom) (ls : List Line) (input : List Request) :
    Except String (Slice writes m x cut (gas+1) cells regs (.assign dst (.op op a b) :: ls) input) := do
  let .mk u left <- fetch regs a
  let .mk w right <- fetch regs b
  let .mk v result <- arithmetic op u w
  assign go x cut cells regs dst (.op op a b) ls input v (by
    intro r bank f _ known
    simp [evaluate,left r f known,right r f known,result,Trace.read])

def slice (m : Module) : (gas : Nat) -> (writes : Writes) -> Check writes m gas
  | 0 => fun _ _ _ _ _ _ _ => .error "IR slice fuel exhausted"
  | gas+1 => fun writes x cut cells regs ls input =>
    let go := slice m gas writes
    match ls with
    | .assign dst (.op op a b) :: tail => operation go x cut cells regs dst op a b tail input
    | .assign dst (.load slot) :: tail => readLocal go x cut cells regs dst slot tail input
    | .assign dst (.service name ty args) :: tail =>
      service go x cut cells regs dst name ty args tail input
    | .store slot a :: tail => storeLine go x cut cells regs slot a tail input
    | .call name binary a b dst :: .store slot arg :: tail =>
      invoke (slice m gas unrestricted) go x cut cells regs name binary a b dst slot arg tail input
    | .ret ty a :: tail => do
      let .mk v h <- fetch regs a
      return .mk [] input (.finish v) rfl (by
        intro r b f n k _ known _
        refine .intro (.done (value r v)) (.intro ?_ rfl)
        simp [segment,Trace.read,h r f known,Trace.follow])
    | .jump i :: tail =>
      branching go x cut cells regs (.jump i :: tail) input i (by intros; rw [segment])
    | .branch a i j :: tail => do
      let .mk w read <- concrete regs a
      match h : w with
      | .bit v =>
        branching go x cut cells regs (.branch a i j :: tail) input
          (if v == 1 then i else j) (by
            intro b f k r rs
            simp only [segment,read r f rs,h,Trace.read,Bind.bind,Trace.bind]
            split <;> rfl)
      | _ => throw "expected Boolean branch condition"
    | _ => .error "invalid IR segment"

end Gnosis.Compiler.Machine.IR.Pattern
