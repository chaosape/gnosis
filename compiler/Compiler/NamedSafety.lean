import Compiler.ScalarSafety
import Compiler.NamedAgreement

/-! Every executed load is justified by a live initialized slot.
The interface requires correctly typed entry words and replies. -/
namespace Gnosis.Compiler.Machine.Named
open Gnosis.Language
open Scalar (Output Memory Ready Inputs distinct Has Safe put expressionSafe)

def Input (f : Function) (ws : List Word) := Inputs (cells f.params).reverse ws

variable {p : Code} {q : Module} {t result : Ty}
  {slots : List Local} {m : Store} {mem : Memory} {f : Function}

theorem ready (sep : distinct (cells f.params) = true) {ws : List Word}
    (args : Input f ws) : Ready (cells f.params) (frame ws) (arguments f ws) := by
  have old := Scalar.enter (fun _ => none) (cells f.params).reverse ws
    (by simpa using sep) args
  rw [List.reverse_reverse] at old
  exact .mk sep (enter sep ws) old.init

private theorem parameters {ps : List (Prod String Ty)} {ts : List Ty} {ws : List Word}
    (types : ps.map Prod.snd = ts) (fits : Inputs (ts.map (fun t => .mk t "")) ws) :
    Inputs (cells ps).reverse ws := by
  have same (a b : List Local) (vs : List Word) (ty : a.map Local.ty = b.map Local.ty)
      (ok : Inputs a vs) : Inputs b vs := by
    induction a generalizing b vs with
    | nil => cases b <;> first | exact ok | cases ty
    | cons x xs ih =>
      cases b with
      | nil => cases ty
      | cons y ys =>
        cases vs with
        | nil => cases ok
        | cons v vs =>
          have eq := List.cons.inj ty
          exact .intro (by rw [<- eq.1]; exact ok.1) (ih ys vs eq.2 ok.2)
  apply same _ _ _ _ fits
  subst ts
  simpa only [cells,List.map_map,Function.comp_def,List.reverse_reverse] using
    congrArg (List.map Prod.snd) (List.zipIdx_map_fst 0 ps).symm

theorem arguments_fit {sym : Callee} {a b : Ty} {x y : Word}
    (h : linked q sym a b = true) (hx : Has a x) (hy : Has b y) :
    exists callee, find q sym.name = some callee /\ callee.result = .i32 /\
      Input callee (sym.args x y) := by
  unfold linked at h
  cases eq : find q sym.name with
  | none => rw [eq] at h; cases h
  | some fn =>
    rw [eq] at h
    simp only [Bool.and_eq_true,beq_iff_eq] at h
    refine .intro fn (.intro rfl (.intro h.1 ?_))
    cases arity : sym.binary
    . simp only [arity,Bool.false_eq_true,ite_false,Bool.and_eq_true,beq_iff_eq] at h
      rw [h.2.1.1] at hx
      rw [Callee.args,arity]
      exact parameters h.2.2 (.intro (hx.fits (by decide)) trivial)
    simp only [arity,ite_true,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.2.1.1] at hx
    rw [h.2.1.2] at hy
    rw [Callee.args,arity]
    exact parameters h.2.2 (.intro (hx.fits (by decide)) (.intro (hy.fits (by decide)) trivial))

private theorem covered (ok : valid q = true) {name : String} (found : find q name = some f) :
    f.body.typed q f.result = true /\ f.body.returns = true :=
  Bool.and_eq_true_iff.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
    (List.mem_of_find?_eq_some found))

private theorem selected (links : Links p.table q.table) {name : String} (found : find q name = some f) :
    distinct (cells f.params) = true /\ exists cmd, Matches (cells f.params) cmd f.body := by
  have a := lookup links name
  rw [found] at a
  cases h : Machine.find p name with
  | none => rw [h] at a; cases a
  | some m =>
    rw [h] at a
    exact .intro a.1 (.intro m.body a.2)

def Fall (slots : List Local) (result : Ty) (returns : Bool) (next : Next) :=
  returns = false -> forall store mem, Ready slots store mem -> Safe result (next mem)

def Yields (result t : Ty) (ret : Return) :=
  forall w, Has t w -> Safe result (ret w)

def Sound (q : Module) (fuel : Nat) :=
  forall {slots cmd body m mem result t next ret}, Matches slots cmd body ->
    body.typed q t = true -> Ready slots m mem ->
    Fall slots result body.returns next -> Yields result t ret ->
    Safe result (run q fuel mem body next ret)

private theorem choice {w : Word} {a b : Unit -> Trace Word} (ok : Has .bool w)
    (yes : Safe result (a ())) (no : Safe result (b ())) :
    Safe result (choose w a b) := by
  cases w <;> simp [Has,Scalar.Fits] at ok
  simp only [choose]
  split <;> assumption

private theorem repeatSafe {f : Nat} (ih : Sound q f)
    {a b : Cmd} {x y : Body} {next : Next} {ret : Return} {e : Term} {o : Output}
    (guard : Selected slots e o) (test : o.result.ty = .bool)
    (body : Matches slots a x) (after : Matches slots b y)
    (left : x.typed q t = true) (right : y.typed q t = true)
    (h : Ready slots m mem) (k : Fall slots result y.returns next) (r : Yields result t ret)
    (n : Nat) : Safe result (run.repeatWhile q f next ret o x y n mem) := by
  induction n generalizing m mem with
  | zero => rw [run.repeatWhile.eq_1]; exact .timeout
  | succ n again =>
    rw [run.repeatWhile.eq_2]
    apply expressionSafe h guard
    intro w val
    rw [test] at val
    exact choice val (ih body left h (fun _ _ _ st => again st) r) (ih after right h k r)

theorem sound (links : Links p.table q.table) (ok : valid q = true) (fuel : Nat) :
    Sound q fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _ _ _
    rw [run]
    exact .timeout
  | succ f ih =>
    intro slots cmd body m mem result t next ret code types h k r
    cases code <;>
      simp only [Body.typed,Bool.and_eq_true,beq_iff_eq,bne_iff_ne,Body.returns] at types k <;>
      rw [run]
    case init value sep rest =>
      apply expressionSafe h value
      intro w val
      rw [types.1.2] at val
      exact ih rest types.2 (h.extend sep (val.fits types.1.1))
        (fun done _ _ st => k done _ _ st.leave) r
    case put hit value =>
      apply expressionSafe h value
      intro w val
      rw [types.2] at val
      exact k rfl _ _ (h.assign hit (val.fits types.1))
    case discard value => exact expressionSafe h value (fun _ _ => k rfl _ _ h)
    case effect value rest => exact expressionSafe h value (fun _ _ => ih rest types h k r)
    case ret value =>
      apply expressionSafe h value
      rw [types]
      exact r
    case cond test yes no =>
      apply expressionSafe h test
      intro word flag
      rw [types.1.1] at flag
      apply choice flag
      . exact ih yes types.1.2 h (fun stop => k (by simp [stop])) r
      exact ih no types.2 h (fun stop => k (by simp [stop])) r
    case loop guard x y =>
      exact repeatSafe ih guard types.1.1 x y types.1.2 types.2 h k r f
    case seq a b =>
      apply ih a types.1 h _ r
      intro left _ _ st
      exact ih b types.2 st (fun right => k (by simp [left,right])) r
    case invoke pair sep rest =>
      let .intro i (.intro ax byEq) := pair
      have a : Selected _ _ _ := .intro i ax
      have b : Selected _ _ _ := .intro _ byEq
      apply expressionSafe h a
      intro x hx
      apply expressionSafe h b
      intro y hy
      let .intro callee (.intro found (.intro width args)) := arguments_fit types.1.2 hx hy
      rw [found]
      let .intro separate (.intro body matchCode) := selected links found
      have funOk := covered ok found
      apply ih matchCode funOk.1 (ready separate args)
      . intro fall
        rw [funOk.2] at fall
        contradiction
      intro w hw
      rw [width,<- types.1.1] at hw
      have fit := hw.fits (by rw [types.1.1]; decide)
      exact ih rest types.2 (h.extend sep fit) (fun done _ _ st => k done _ _ st.leave) r

theorem interface (links : Links p.table q.table) (name : String) :
    (find q name).map (fun f => (f.params,f.result)) =
    (Machine.find p name).map (fun f => (f.params,f.result)) := by
  unfold find Machine.find
  generalize p.table = fs, q.table = gs at *
  induction links with
  | nil => rfl
  | @cons sym _ _ _ _ _ _ _ _ _ ih =>
    by_cases same : sym = name
    . simp [same]
    simpa [same] using ih

theorem execution (links : Links p.table q.table) (ok : valid q = true)
    (entry : find q q.entry = some f) {ws : List Word} (args : Input f ws) (fuel : Nat) :
    Safe f.result (execute q ws fuel) := by
  rw [execute,entry]
  have info := covered ok entry
  let .intro sep (.intro body code) := selected links entry
  refine sound links ok fuel code info.1 (ready sep args) ?_ (fun _ h => .done h)
  intro falls
  rw [info.2] at falls
  contradiction

theorem text_valid {ir : String} (printed : text q = .ok ir) : valid q = true := by
  cases h : valid q with
  | true => rfl
  | false => simp [text,h,bind,Except.bind,throw] at printed

theorem safeImage {source : Gnosis.Language.Program} {ir x : String} {s : Stmt}
    (h : Machine.checked source = .ok ir)
    (entry : lookupFunction source source.entry =
      some (.mk source.entry [(x,.i32)] .i32 s)) :
    exists img : Image (Machine.lower source), build (Machine.lower source) = .ok img /\
      text img.code = .ok ir /\ exists f, find img.code img.code.entry = some f /\
      (f.params = [(x,.i32)] /\ f.result = .i32) /\ forall n fuel, Safe .i32 (execute img.code [.w32 n] fuel) := by
  have emitted := (checked_ok h).2
  cases eq : build (Machine.lower source) with
  | error => simp [render,eq,bind,Except.bind] at emitted
  | ok img =>
    simp [render,eq,bind,Except.bind] at emitted
    refine .intro img (.intro rfl (.intro emitted ?_))
    have sig := interface img.linked source.entry
    rw [Machine.lookup,entry] at sig
    cases found : find img.code img.code.entry with
    | none =>
      rw [show img.code.entry = source.entry from img.entry] at found
      rw [found] at sig
      contradiction
    | some f =>
      have hit := found
      rw [show img.code.entry = source.entry from img.entry] at hit
      rw [hit] at sig
      have same : (f.params,f.result) = ([(x,Ty.i32)],Ty.i32) := Option.some.inj sig
      refine .intro f (.intro rfl (.intro (Prod.mk.inj same) ?_))
      intro n fuel
      have args : Input f [.w32 n] := by
        unfold Input
        rw [(Prod.mk.inj same).1]
        exact .intro trivial trivial
      have safe := execution img.linked (text_valid emitted) found args fuel
      rw [(Prod.mk.inj same).2] at safe
      exact safe

/-- Under the public stream entry signature, no further entry typing
premise is needed. This ranges over all argument words, not just the
counts for which a client has supplied a proof. -/
theorem safeEntry {source : Gnosis.Language.Program} {ir x : String} {s : Stmt}
    (h : Machine.checked source = .ok ir)
    (entry : lookupFunction source source.entry =
      some (.mk source.entry [(x,.i32)] .i32 s)) :
    exists target, text target = .ok ir /\ target.entry = source.entry /\
      (forall args fuel, execute target args fuel = Machine.execute (Machine.lower source) args fuel) /\
      forall n fuel, Safe .i32 (execute target [.w32 n] fuel) := by
  let .intro img (.intro _ (.intro rendered (.intro _ (.intro _ (.intro _ ok))))) := safeImage h entry
  exact .intro img.code (.intro rendered (.intro img.entry (.intro img.execution ok)))

end Gnosis.Compiler.Machine.Named

namespace Gnosis.Compiler.Machine.Scalar
open Gnosis.Language

def Answers (es : List Event) :=
  forall e, List.Mem e es -> forall op : StreamOp,
    op.signature.symbol = e.symbol -> Has op.signature.result e.answer

theorem Safe.follow {result : Ty} {t rest : Trace Word} {es : List Event}
    (ok : Safe result t) (typed : Answers es) (run : Trace.follow t es = some rest) :
    Safe result rest := by
  induction es generalizing t with
  | nil =>
    rw [Trace.follow] at run
    cases run
    exact ok
  | cons e es ih =>
    cases ok with
    | timeout | done => cases run
    | ask op _ next =>
      rw [Trace.follow] at run
      split at run
      . rename_i matchCall
        have valid := typed _ (.head _) op (eq_of_beq (Bool.and_eq_true_iff.mp matchCall).1)
        exact ih (next _ valid) (fun x hit => typed _ (.tail _ hit)) run
      contradiction

theorem Safe.noFault {result : Ty} {t : Trace Word} {es : List Event}
    (ok : Safe result t) (typed : Answers es) :
    Not (Trace.follow t es = some .fault) := by
  intro run
  cases ok.follow typed run

end Gnosis.Compiler.Machine.Scalar
