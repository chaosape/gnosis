import Compiler.IRExecution
import Compiler.FlatSimulation

/-! Agreement of decoded and flat execution. The induction visits
actual suffixes in the decoded module, including branches reached from
other blocks and calls using fresh banks. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language
open Named.Flat (Fragment plan)
open Blocks.Frames (Bank)

def registers (b : Scalar.Bank) : Registers := fun i => b (.temp i)

theorem read {a : Scalar.Ref} (ok : visible a) (b : Scalar.Bank) :
    (operand a).read (registers b) = a.read b := by
  cases a with
  | lit => rfl
  | reg t k => cases k <;> first | rfl | contradiction

theorem registersWrite (b : Scalar.Bank) (i : Scalar.Key) (w : Word) :
    write (registers b) (dest i) w = registers (Scalar.write b i w) := by
  funext j
  cases i <;> simp [write,registers,dest,Scalar.write]

theorem argsRead (b : Scalar.Bank) {xs : List Scalar.Ref} (ok : xs.all visible) :
    arguments (registers b) (xs.map argument) = Scalar.readArgs b xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    simp only [List.all_cons,Bool.and_eq_true] at ok
    simp only [List.map_cons,argument,arguments,Scalar.readArgs,read ok.1,ih ok.2]

theorem addresses (x : Fragment) (p : String) :
    address (lower x) p = Named.Flat.address x p := by
  suffices aux : forall cs : List Local, forall n,
      (((cs.map slot).zipIdx n).find? (fun t => t.1.1 == p)).map Prod.snd =
      ((cs.zipIdx n).find? (fun t => t.1.pointer == p)).map Prod.snd from aux x.locals 0
  intro cs
  induction cs with
  | nil => intro; rfl
  | cons c cs ih =>
    intro n
    simp only [List.map_cons,List.zipIdx_cons,List.find?_cons,slot]
    split <;> first | rfl | exact ih _

theorem localLoad (x : Fragment) (bank : Bank) (p : String) :
    (address (lower x) p).bind (Blocks.Frames.view bank) = Named.Flat.localMemory x bank p := by
  rw [addresses,Named.Flat.address,Named.Flat.localMemory]
  cases x.locals.zipIdx.find? (fun t => t.1.pointer == p) <;> rfl

theorem addressLabel (i : Nat) (ls : List Named.Flat.Line) :
    seek i (ls.map project) = (Named.Flat.seek i ls).map (List.map project) := by
  induction ls with
  | nil => rfl
  | cons l ls ih =>
    have label : (project l).labelId = l.anchor := by cases l <;> rfl
    rw [List.map_cons,seek,label,Named.Flat.seek]
    split <;> first | rfl | exact ih

theorem lookupImage (q : Named.Module) (name : String) :
    lookup (image q) name = (Named.find q name).map proc := by
  unfold lookup image Named.find
  induction q.table with
  | nil => rfl
  | cons f fs ih =>
    simp only [List.map_cons,List.find?_cons,show (proc f).name = f.name from rfl]
    split <;> first | rfl | exact ih

theorem instruction (x : Fragment) (bank : Bank) (b : Scalar.Bank)
    {rhs : Scalar.RHS} (ok : observable rhs) :
    evaluate (lower x) bank (registers b) (expression rhs) =
      rhs.eval (Named.Flat.localMemory x bank) b := by
  cases rhs with
  | load c => exact congrArg Trace.read (localLoad x bank c.pointer)
  | call op xs =>
    simp only [expression,evaluate,argsRead b (show xs.all visible from ok),Scalar.RHS.eval]
    cases Scalar.readArgs b xs <;> rfl
  | un op a =>
    have hit := read (a := a) ok b
    cases op <;> simp only [expression,unary,operation,evaluate,hit,Scalar.RHS.eval]
    all_goals cases a.read b <;> try rfl
    all_goals rename_i w; cases w <;> rfl
  | bin op a v =>
    simp only [observable,Bool.and_eq_true] at ok
    cases op <;> simp only [expression,binary,operation,evaluate,read ok.1,read ok.2,Scalar.RHS.eval]
    all_goals cases a.read b <;> cases v.read b <;> try rfl
    all_goals rename_i w z; cases w <;> cases z <;> rfl

theorem setupImage (x : Fragment) (ls : List Named.Flat.Line) (n : Nat)
    (ws : List Word) (bank : Bank) :
    setup (lower x) (ls.map project) n ws bank = Named.Flat.setup x ls n ws bank := by
  induction ls generalizing bank ws n with
  | nil => cases ws <;> rfl
  | cons l ls ih =>
    cases l <;> cases ws <;> try rfl
    simp only [List.map_cons,project,slot,setup,Named.Flat.setup,addresses,ih]

theorem enterImage (f : Named.Function) (ws : List Word) :
    enter (proc f) ws = Named.Flat.entry f ws := by
  let x := plan f
  let scratch := Local.mk .i32 "%rng.scratch"
  let ls := Named.Flat.params (Named.cells f.params).reverse 0 ++ (Named.Flat.lower f.body 0).lines
  have eq : (plan f).lines = .store scratch (.lit .i32 (.w32 0)) :: ls := rfl
  have size : (Named.cells f.params).length = f.params.length := by simp [Named.cells]
  have p : (proc f).layout.code =
      .store (slot scratch) (.imm (.w32 0)) :: ls.map project := rfl
  rw [enter,Named.Flat.entry]
  simp only [p,eq,size,show (proc f).args.length = f.params.length by simp [proc]]
  change ((address (lower (plan f)) scratch.pointer).bind fun i =>
    setup (lower (plan f)) ((ls.map project).take f.params.length) 0 ws
      (Blocks.Frames.set (Array.replicate (lower (plan f)).slots.length none) i (.w32 0))) =
    ((Named.Flat.address (plan f) scratch.pointer).bind fun i =>
      Named.Flat.setup (plan f) (ls.take f.params.length) 0 ws
        (Blocks.Frames.set (Named.Flat.Storage.empty (plan f)) i (.w32 0)))
  rw [addresses,<- List.map_take]
  simp only [setupImage]
  simp only [lower,List.length_map,Named.Flat.Storage.empty]

variable {q : Named.Module} {x : Fragment} {runIR : Runner} {runFlat : Named.Flat.Runner}
  {bank : Bank} {ls : List Named.Flat.Line} {f : Named.Function}

def Related (q : Named.Module) (a : Runner) (b : Named.Flat.Runner) :=
  forall {x : Fragment} {ls : List Named.Flat.Line}, x.lines.all (plain q) -> ls.all (plain q) ->
    forall mem, a (lower x) mem (ls.map project) = b x mem ls

theorem jumpImage (rel : Related q runIR runFlat) (ok : x.lines.all (plain q))
    (b : Bank) (n : Nat) :
    jump (lower x) (runIR (lower x) b) n = Named.Flat.jumpTo x (runFlat x b) n := by
  have all : forall ls : List Named.Flat.Line, ls.all (plain q) ->
      forall rest, Named.Flat.seek n ls = some rest -> rest.all (plain q) := by
    intro body
    induction body with
    | nil => intro _ _ hit; cases hit
    | cons l body ih =>
      intro valid rest hit
      rw [Named.Flat.seek] at hit
      have tail := (Bool.and_eq_true_iff.mp valid).2
      split at hit
      . cases hit; exact tail
      exact ih tail rest hit
  unfold jump Named.Flat.jumpTo
  rw [show (lower x).code = x.lines.map project from rfl,addressLabel]
  cases hit : Named.Flat.seek n x.lines with
  | none => rfl
  | some rest => exact rel ok (all _ ok rest hit) b

theorem bodyImage (fn : Named.Function) :
    (proc fn).layout.code.drop ((proc fn).args.length+1) =
      (Named.Flat.lower fn.body 0).lines.map project := by
  let fields := (Named.cells fn.params).reverse
  let init := Named.Flat.params fields 0
  let scratch := Local.mk .i32 "%rng.scratch"
  have eq : (plan fn).lines = .store scratch (.lit .i32 (.w32 0)) ::
      (init ++ (Named.Flat.lower fn.body 0).lines) := rfl
  have n : (proc fn).args.length = (init.map project).length := by
    simp [init,fields,Named.cells,Named.Flat.params,proc]
  rw [n,show (proc fn).layout.code = (plan fn).lines.map project from rfl,eq,List.map_cons,
    List.map_append,List.drop_succ_cons,List.drop_left]

theorem startImage (rel : Related q runIR runFlat) (ok : (plan f).lines.all (plain q))
    (ws : List Word) :
    start runIR (proc f) ws = Named.Flat.start runFlat f ws := by
  have good : (Named.Flat.lower f.body 0).lines.all (plain q) := by
    simp only [plan,List.cons_append,List.all_cons,List.all_append,Bool.and_eq_true] at ok
    exact ok.2.2
  rw [start,Named.Flat.start,enterImage,bodyImage]
  cases Named.Flat.entry f ws with
  | none => rfl
  | some b => exact rel ok good b

theorem callable (sup : supported q) {name : String} (hit : Named.find q name = some f)
    (nonvoid : Not (f.result = .unit)) : (plan f).lines.all (plain q) := by
  have h := List.all_eq_true.mp sup _ (List.mem_of_find?_eq_some hit)
  simpa only [Bool.or_eq_true,beq_iff_eq,nonvoid,false_or] using h

theorem callImage (sup : supported q) (rel : Related q runIR runFlat)
    {sym : Callee} (hit : (Named.find q sym.name).any (fun g => g.result == .i32))
    (a b : Word) (k : Word -> Trace Word) :
    dispatch (image q) runIR sym.name (if sym.binary then [a,b] else [a]) k =
      Named.Flat.dispatch q runFlat sym a b k := by
  rw [dispatch,lookupImage,Named.Flat.dispatch,Callee.args]
  cases h : Named.find q sym.name with
  | none => rfl
  | some fn =>
    rw [h] at hit
    have result : fn.result = .i32 := beq_iff_eq.mp hit
    simp only [Option.map_some,startImage rel (callable sup h (by rw [result]; decide))]

theorem storeImage (rel : Related q runIR runFlat) (ok : x.lines.all (plain q))
    {l : Named.Flat.Line} (hit : plain q l) (tail : ls.all (plain q))
    (b : Bank) (r : Scalar.Bank) :
    storeResult runIR (lower x) b (registers r) (project l) (ls.map project) =
      Named.Flat.storing x b (runFlat x) (Named.Flat.storing x b (runFlat x) Named.Flat.reject) l ls r := by
  cases l with
  | store c v =>
    simp only [storeResult,project,slot,addresses,Named.Flat.storing,
      read (a := v) hit,rel ok tail]
    cases Named.Flat.address x c.pointer <;> rfl
  | _ => rfl

theorem segmentImage (sup : supported q) (rel : Related q runIR runFlat)
    (ok : x.lines.all (plain q)) (body : ls.all (plain q)) (b : Bank) (r : Scalar.Bank) :
    segment (image q) runIR (lower x) b (ls.map project) (registers r) =
    Named.Flat.segment x b (runFlat x b) (Named.Flat.boundary q runFlat x b) ls r := by
  induction ls generalizing r with
  | nil => rfl
  | cons l ls ih =>
    let .intro head tail := Bool.and_eq_true_iff.mp body
    rw [List.map_cons]
    cases l with
    | scalar op =>
      rw [project,segment,Named.Flat.segment,instruction x b r (rhs := op.rhs) head]
      exact congrArg (fun k => op.rhs.eval (Named.Flat.localMemory x b) r >>= k)
        (funext fun w => by rw [registersWrite]; exact ih tail _)
    | ret v => rw [project,segment,Named.Flat.segment,read (a := v) head]
    | jump n => exact jumpImage rel ok b n
    | branch a i j =>
      rw [project,segment,Named.Flat.segment,read (a := a) head]
      cases a.read r with
      | none => rfl
      | some w =>
        cases w <;> try rfl
        simp only [Bind.bind,Trace.read,Trace.bind,Named.choose,jumpImage rel ok]
    | store c v =>
      exact storeImage rel ok (l := .store c v) head tail b r
    | parameter | label => rfl
    | invoke sym a v dst =>
      cases ls with
      | nil => rfl
      | cons l ls =>
        simp only [plain,Bool.and_eq_true] at head
        let .intro hit rest := Bool.and_eq_true_iff.mp tail
        rw [project,List.map_cons,segment,Named.Flat.segment,Named.Flat.boundary,Named.Flat.calling,
          read head.1.1,read head.1.2]
        congr 1
        funext u
        congr 1
        funext w
        rw [callImage sup rel (sym := sym) head.2]
        congr 1
        funext value
        rw [show some dst = dest (.temp dst) from rfl,registersWrite]
        exact storeImage rel ok hit rest b _
        all_goals simp

theorem related (sup : supported q) (fuel : Nat) :
    Related q (executeFrom (image q) fuel) (Named.Flat.executeFrom q fuel) := by
  induction fuel with
  | zero => intro _ _ _ _ _; rfl
  | succ n ih =>
    intro frag body ok rest b
    exact segmentImage sup ih ok rest b (fun _ => none)

theorem execution (sup : supported q) (hit : Named.find q q.entry = some f)
    (nonvoid : Not (f.result = .unit)) (ws : List Word) (fuel : Nat) :
    execute (image q) q.entry ws fuel = Named.Flat.execute q ws fuel := by
  rw [execute,lookupImage,Named.Flat.execute,hit]
  exact startImage (related sup fuel) (callable sup hit nonvoid) ws

theorem replay {s : String} (emitted : Named.text q = .ok s)
    (hit : Named.find q q.entry = some f) (nonvoid : Not (f.result = .unit))
    (ws : List Word) (fuel : Nat) :
    run s q.entry ws fuel = some (Named.Flat.execute q ws fuel) := by
  have h := Named.decoded emitted
  rw [run,h.2]
  exact congrArg some (execution h.1 hit nonvoid ws fuel)


/-- One file for every script and fuel value. No external object or
native ABI semantics are used to interpret its procedures. -/
structure Certified (q : Named.Module) (ir : String) : Prop where
  decoded : decode ir = some (image q)
  checked : forall fn, List.Mem fn (image q) -> valid (image q) fn
  same : forall ws fuel, run ir q.entry ws fuel = some (Named.Flat.execute q ws fuel)
  safe : forall n fuel, Scalar.Safe .i32 (execute (image q) q.entry [.w32 n] fuel)

theorem certified {ir : String} (printed : Named.text q = .ok ir)
    (safe : forall n r, Scalar.Safe .i32 (Named.Flat.execute q [.w32 n] r))
    (entry : exists fn, Named.find q q.entry = some fn /\ fn.result = .i32) :
    Certified q ir := by
  let .intro fn (.intro hit result) := entry
  have nonvoid : Not (fn.result = .unit) := by rw [result]; decide
  let .intro good decoded := Named.decoded printed
  refine .mk decoded (validated decoded).2 (replay printed hit nonvoid) ?_
  intro n r
  rw [execution good hit nonvoid]
  exact safe n r

/-- A successful checked build gives equality of complete observations
at the input of the machine backend and at the output file. -/
theorem checked {source : Program} {ir name : String} {s : Stmt}
    (h : Machine.checked source = .ok ir)
    (entry : lookupFunction source source.entry =
      some (.mk source.entry [(name,.i32)] .i32 s)) :
    exists q, Certified q ir /\ q.entry = source.entry /\
      forall n events w,
        (exists r, (Machine.execute (Machine.lower source) [.w32 n] r).follow events = some (.done w)) <->
        (exists r, (run ir source.entry [.w32 n] r).bind (fun t => t.follow events) = some (.done w)) := by
  let .intro m (.intro printed (.intro same (.intro runs (.intro _ (.intro sim (.intro safe validEntry)))))) :=
    Named.Flat.safeEntry h entry
  have cert := certified printed safe validEntry
  refine .intro m (.intro cert (.intro same ?_))
  intro n events w
  have eq (r : Nat) : run ir source.entry [.w32 n] r =
      some (Named.Flat.execute m [.w32 n] r) := by rw [<- same,cert.same]
  simp only [eq,Option.bind_some,<- runs]
  exact (sim n).complete events w

end Gnosis.Compiler.Machine.IR
