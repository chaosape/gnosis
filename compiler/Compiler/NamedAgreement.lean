import Compiler.NamedExecution

/-! Whole-program agreement for the selected instruction tree.
The observation is the entire fuel-indexed interaction tree, including
faults, timeouts and continuations for every external answer word. -/
namespace Gnosis.Compiler.Machine.Named
open Scalar (Output Memory Frame distinct put)

variable {slots : List Local} {m : Store} {mem : Memory} {i : Nat} {c : Local}
  {e : Term} {out : Output} {p : Code} {q : Module}

private theorem frameAt (args : List Word) (i : Nat) : frame args i = args.reverse[i]? := by
  induction args with
  | nil => simp [frame]
  | cons v vs ih =>
    rw [frame,store,List.reverse_cons]
    by_cases lt : i < vs.length
    . rw [List.getElem?_append_left (by simpa using lt),ite_eq_right (Nat.ne_of_lt lt),ih]
    rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt lt), List.length_reverse]
    by_cases eq : i = vs.length
    . simp [eq]
    simp [eq, ih,List.getElem?_eq_none (show vs.reverse.length <= i by simp; omega),
      List.getElem?_eq_none (show [v].length <= i-vs.length by simp; omega)]

private theorem initRead (sep : distinct slots = true) (ws : List Word)
    (hit : slots[i]? = some c) :
    Scalar.install (fun _ => none) slots ws c.pointer = ws[i]? := by
  induction slots generalizing i ws with
  | nil => cases hit
  | cons x xs ih =>
    cases ws with
    | nil => simp [Scalar.install]
    | cons v vs =>
      cases i with
      | zero => simp at hit; subst x; simp [Scalar.install,put]
      | succ i =>
        have ne := Scalar.apart sep hit (i := i+1) (j := 0) (d := x) rfl (by omega)
        simp [distinct] at sep
        simp only [List.getElem?_cons_succ] at hit
        simpa [Scalar.install,put,ne] using ih (by simpa [distinct] using sep.2) vs hit

theorem enter {f : Function} (sep : distinct (cells f.params) = true) (args : List Word) :
    Frame (cells f.params) (frame args) (arguments f args) := by
  intro i c hit
  rw [arguments, frameAt, initRead sep _ hit]

theorem assign (h : Frame slots m mem) (sep : distinct slots = true) (hit : slots[i]? = some c)
    (w : Word) : Frame slots (store m i w) (put mem c w) := by
  intro j d hd
  by_cases eq : j = i
  . subst j
    rw [hd] at hit
    cases hit
    simp [store, put]
  simp [store, put, eq, Scalar.apart sep hd hit eq, h j d hd]

theorem extend (h : Frame slots m mem) (sep : distinct (slots ++ [c]) = true)
    (w : Word) : Frame (slots ++ [c]) (store m slots.length w) (put mem c w) := by
  intro j d hj
  have last : (slots ++ [c])[slots.length]? = some c := List.getElem?_concat_length
  have lt := (List.getElem?_eq_some_iff.mp hj).choose
  simp at lt
  by_cases eq : j = slots.length
  . subst j
    rw [last] at hj
    cases hj
    simp [put, store]
  have diff := Scalar.apart sep hj last eq
  rw [List.getElem?_append_left (by omega)] at hj
  simp [put, store, eq, diff, h _ _ hj]

theorem leave (h : Frame (slots ++ [c]) m mem) : Frame slots m mem := by
  intro j d hj
  exact h j d (by rw [List.getElem?_append_left (List.getElem?_eq_some_iff.mp hj).choose, hj])

theorem Selected.eval_eq (h : Selected slots e out) (f : Frame slots m mem) (k : Return) :
    eval mem out k = (Machine.eval m e >>= k) := by
  let .intro _ eq := h
  exact Scalar.expression f eq _ k

def Aligned (x : Option Proc) (y : Option Function) : Prop :=
  match x,y with
  | none,none => True
  | some a,some b => distinct (cells b.params) = true /\ Matches (cells b.params) a.body b.body
  | _,_ => False

theorem lookup (links : Links p.table q.table) (sym : String) :
    Aligned (Machine.find p sym) (find q sym) := by
  unfold find Machine.find
  generalize p.table = fs, q.table = gs at *
  induction links with
  | nil => trivial
  | @cons name params result cmd body fs gs sep h _ ih =>
    by_cases same : name = sym
    . simpa [same,Aligned] using And.intro sep h
    simpa [same] using ih

structure Continues (slots : List Local) (next : Next) (ret : Return) (k : Exit -> Trace Word) : Prop where
  fall : forall m mem, Frame slots m mem -> next mem = k (.next m)
  returned : forall w, ret w = k (.ret w)

def Simulates (p : Code) (q : Module) (fuel : Nat) :=
  forall {slots m mem cmd body next ret k}, Matches slots cmd body ->
    distinct slots = true -> Frame slots m mem -> Continues slots next ret k ->
    run q fuel mem body next ret = (Machine.run p fuel m cmd >>= k)

private theorem choice (v : Word) {yes no : Unit -> Trace Exit}
    {a b : Unit -> Trace Word} {k : Exit -> Trace Word}
    (l : a () = (yes () >>= k)) (r : b () = (no () >>= k)) :
    choose v a b = (branch v yes no >>= k) := by
  cases v <;> try rfl
  simp only [choose, branch]
  split <;> assumption

private theorem loop {f : Nat} (ih : Simulates p q f)
    {a b : Cmd} {x y : Body} {next : Next} {ret : Return} {k : Exit -> Trace Word}
    (guard : Selected slots e out) (body : Matches slots a x) (after : Matches slots b y)
    (sep : distinct slots = true) (h : Frame slots m mem) (ok : Continues slots next ret k) (n : Nat) :
    run.repeatWhile q f next ret out x y n mem =
      (Machine.run.repeatWhile p f e a b n m >>= k) := by
  induction n generalizing m mem with
  | zero => rw [run.repeatWhile.eq_1,Machine.run.repeatWhile.eq_1]; rfl
  | succ n again =>
    rw [run.repeatWhile.eq_2,Machine.run.repeatWhile.eq_2,guard.eval_eq h,Blocks.assoc]
    congr 1
    funext word
    apply choice
    . rw [Blocks.assoc]
      exact ih body sep h (.mk (fun _ _ hh => again hh) ok.returned)
    exact ih after sep h ok

theorem simulation (links : Links p.table q.table) (fuel : Nat) : Simulates p q fuel := by
  induction fuel with
  | zero =>
    intro _ _ _ _ _ _ _ _ _ _ _ _
    rw [run,Machine.run]
    rfl
  | succ f ih =>
    intro slots m mem cmd body next ret k code sep h ok
    cases code with
    | init value free rest =>
      rw [run,Machine.run,value.eval_eq h,Blocks.assoc]
      congr 1
      funext w
      exact ih rest free (extend h free w) (.mk (fun _ _ hh => ok.fall _ _ (leave hh)) ok.returned)
    | put hit value =>
      rw [run,Machine.run,value.eval_eq h,Blocks.assoc]
      congr 1
      funext w
      exact ok.fall _ _ (assign h sep hit w)
    | discard value =>
      rw [run,Machine.run,value.eval_eq h,Blocks.assoc]
      congr 1
      funext _
      exact ok.fall _ _ h
    | effect value rest =>
      rw [run,Machine.run,value.eval_eq h,Blocks.assoc]
      congr 1
      funext _
      exact ih rest sep h ok
    | ret value =>
      rw [run,Machine.run,value.eval_eq h,Blocks.assoc]
      congr 1
      exact funext ok.returned
    | cond test yes no =>
      rw [run,Machine.run,test.eval_eq h,Blocks.assoc]
      congr 1
      funext word
      exact choice word (ih yes sep h ok) (ih no sep h ok)
    | loop test x y =>
      rw [run,Machine.run]
      exact loop ih test x y sep h ok f
    | seq a b =>
      rw [run,Machine.run,Blocks.assoc]
      exact ih a sep h (.mk (fun _ _ hh => ih b sep hh ok) ok.returned)
    | @invoke _ sym _ _ _ _ _ _ _ pair free rest =>
      let .intro i (.intro ax byEq) := pair
      have a : Selected _ _ _ := .intro i ax
      have b : Selected _ _ _ := .intro _ byEq
      rw [run,Machine.run,a.eval_eq h,Blocks.assoc]
      congr 1
      funext x
      rw [b.eval_eq h,Blocks.assoc]
      congr 1
      funext y
      have eq := lookup links sym.name
      cases mfn : Machine.find p sym.name <;> cases nfn : find q sym.name <;>
        rw [mfn,nfn] at eq <;> first | contradiction | rfl | skip
      rw [Blocks.assoc]
      exact ih eq.2 eq.1 (enter eq.1 _) (.mk (fun _ _ _ => rfl)
        (fun w => ih rest free (extend h free w)
          (.mk (fun _ _ hh => ok.fall _ _ (leave hh)) ok.returned)))

theorem Image.execution (img : Image p) (args : List Word) (fuel : Nat) :
    execute img.code args fuel = Machine.execute p args fuel := by
  rw [execute,img.entry,Machine.execute]
  have eq := lookup img.linked p.entry
  cases mfn : Machine.find p p.entry <;> cases nfn : find img.code p.entry <;>
    rw [mfn,nfn] at eq <;> first | contradiction | rfl | skip
  exact simulation img.linked fuel eq.2 eq.1 (enter eq.1 args)
    (.mk (fun _ _ _ => rfl) (fun _ => rfl))

/-- A single selected module prints the agreed text and realizes the
whole interaction tree for every argument list and budget. -/
def Preserved (p : Code) (ir : String) :=
  exists target, text target = .ok ir /\ target.entry = p.entry /\
    forall args fuel, execute target args fuel = Machine.execute p args fuel

theorem rendered {ir : String} (h : render p = .ok ir) : Preserved p ir := by
  cases eq : build p with
  | error msg => simp [render,eq,bind,Except.bind] at h
  | ok img =>
    simp [render,eq,bind,Except.bind] at h
    exact .intro img.code (.intro h (.intro img.entry img.execution))

theorem checked {source : Gnosis.Language.Program} {ir : String}
    (h : Machine.checked source = .ok ir) :
    compileProgram source = .ok ir /\ Preserved (Machine.lower source) ir :=
  .intro (checked_ok h).1 (rendered (checked_ok h).2)

end Gnosis.Compiler.Machine.Named
