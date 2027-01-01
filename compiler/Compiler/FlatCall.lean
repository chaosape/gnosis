import Compiler.FlatControl

/-! A flat call evaluates both operand chunks in the same register bank.
The first result must survive every instruction of the second chunk,
even across arbitrary replies from external services. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Gnosis.Language
open Scalar (Key Ref Bank Output Definitions Known Ordered Memory)

def Earlier (n : Nat) : Ref -> Prop
  | .lit .. => True
  | .reg _ (.temp k) => k < n
  | .reg _ (.effect _) => False

def Present (ds : Definitions) (b : Bank) :=
  forall key t, List.Mem (key,t) ds -> exists w, b key = some w

variable {slots : List Local} {n finish : Nat} {ds final : Definitions}
  {code : List Scalar.Line} {v : Ref} {mem : Memory}

private theorem earlier (ok : Ordered slots n ds code finish final)
    (old : forall key t, List.Mem (key,t) ds -> Not (t = .unit) -> Earlier n (.reg t key))
    (known : Known final v) (typed : Not (v.ty = .unit)) : Earlier finish v := by
  induction ok with
  | done => cases v with
    | lit => trivial
    | reg t k => exact old k t known typed
  | @more n ds k c ops endName final legal fresh layout tail ih =>
    refine ih ?_ known
    intro key t m nonvoid
    cases m with
    | head =>
      rw [ite_eq_right nonvoid] at layout
      rw [layout,ite_eq_right nonvoid]
      exact Nat.lt_succ_self _
    | tail _ hit =>
      have h := old key t hit nonvoid
      cases key <;> simp only [Earlier] at * <;> first | contradiction | split <;> omega

theorem presentCongr (ok : Ordered slots n ds code finish final) (b : Bank)
    (full : Present ds b) {f g : Bank -> Trace Word}
    (eq : forall regs, Present final regs -> f regs = g regs) :
    Scalar.run mem code b f = Scalar.run mem code b g := by
  induction ok generalizing b with
  | done => exact eq _ full
  | @more n ds k c ops endName final _ fresh _ _ ih =>
    rw [Scalar.run,Scalar.run]
    congr 1
    funext w
    apply ih _ _ eq
    intro j t hit
    cases hit with
    | head => exact .intro w (by simp [Scalar.write])
    | tail _ m =>
      have ne : Not (j = k) := by intro same; subst j; exact fresh t m
      simpa [Scalar.write,ne] using full j t m

private theorem savedCongr (ok : Ordered slots n ds code finish final) (early : Earlier n v)
    (b : Bank) {f g : Bank -> Trace Word}
    (eq : forall regs, v.read regs = v.read b -> f regs = g regs) :
    Scalar.run mem code b f = Scalar.run mem code b g := by
  induction ok generalizing b with
  | done => exact eq _ rfl
  | @more n ds k c ops endName final _ _ layout _ ih =>
    rw [Scalar.run,Scalar.run]
    congr 1
    funext w
    have keep : v.read (Scalar.write b k w) = v.read b := by
      cases v with
      | lit => rfl
      | reg t key =>
        cases key with
        | effect => contradiction
        | temp i =>
          have ne : Not (Key.temp i = k) := by
            split at layout
            . let .intro _ h := layout
              rw [h]; simp
            . rw [layout]; exact fun h => Nat.ne_of_lt early (Key.temp.inj h)
          simp [Ref.read,Scalar.write,ne]
    apply ih _ _ (fun regs h => eq regs (h.trans keep))
    cases v with
    | lit => trivial
    | reg t key =>
      cases key <;> simp only [Earlier] at * <;> first | contradiction | split <;> omega

theorem adjacent {m : Store} {a b : Output} {u w : Term}
    (frame : Scalar.Frame slots m mem)
    (first : Scalar.compile slots n u = some a)
    (second : Scalar.compile slots a.next w = some b)
    (arg : Not (a.result.ty = .unit)) (initial : Bank) (k : Word -> Word -> Trace Word) :
    Scalar.run mem a.code initial (fun mid => Scalar.run mem b.code mid (fun regs => do
      let x <- Trace.read (a.result.read regs)
      let y <- Trace.read (b.result.read regs)
      k x y)) =
      Named.eval mem a (fun x => Named.eval mem b (k x)) := by
  let .intro da (.intro oa ka) := Scalar.ordered first
  let .intro db (.intro ob _) := Scalar.ordered second
  have early := earlier oa (fun _ _ h => nomatch h) ka arg
  rw [Named.eval,Scalar.expression frame first,<- Scalar.expression frame first initial]
  refine presentCongr oa initial (fun _ _ h => nomatch h) ?_
  intro mid full
  have available (ref : Ref) (known : Known da ref) : exists val, ref.read mid = some val := by
    cases ref with
    | lit _ w => exact .intro w rfl
    | reg t key => exact full key t known
  let .intro val hit := available _ ka
  rw [hit]
  change _ = Named.eval mem b (k val)
  rw [Named.eval,Scalar.expression frame second,<- Scalar.expression frame second mid]
  refine savedCongr ob early mid ?_
  intro regs kept
  rw [kept,hit]
  rfl

abbrev Call := Callee -> Word -> Word -> Return -> Trace Word

def calling (x : Fragment) (frame : Blocks.Frames.Bank) (run : Call)
    (resume : Blocks.Frames.Bank -> Continue) (other : Boundary) : Boundary
  | .invoke sym a b dst, l :: tail, regs => do
    let u <- Trace.read (a.read regs)
    let v <- Trace.read (b.read regs)
    run sym u v (fun w =>
      storing x frame resume other l tail (Scalar.write regs (.temp dst) w))
  | l, tail, regs => other l tail regs

theorem invoke {x : Fragment} {frame : Blocks.Frames.Bank} {m : Store}
    {pre tail : List Line} {c : Local} {sym : Callee} {a b : Output} {u w : Term}
    (safe : Safe x) (rep : Storage.Represents x frame mem) (slotsOk : Scalar.Frame slots m mem)
    (first : Scalar.compile slots n u = some a)
    (second : Scalar.compile slots a.next w = some b)
    (arg : Not (a.result.ty = .unit))
    (atCall : x.lines = pre ++ (scalar a ++ (scalar b ++
      .invoke sym a.result b.result b.next :: .store c (.reg .i32 (.temp b.next)) :: tail)))
    (next : Continue) (call : Call) (resume : Blocks.Frames.Bank -> Continue)
    (other : Boundary) (initial : Bank) :
    exists i, Located x c i /\
      segment x frame next (calling x frame call resume other)
        (scalar a ++ (scalar b ++ .invoke sym a.result b.result b.next ::
          .store c (.reg .i32 (.temp b.next)) :: tail)) initial =
        Named.eval mem a (fun left => Named.eval mem b (fun right =>
          call sym left right (fun result => resume (Blocks.Frames.set frame i result) tail))) /\
      forall result, Storage.Represents x (Blocks.Frames.set frame i result) (Scalar.put mem c result) := by
  have store : List.Mem (.store c (.reg .i32 (.temp b.next))) x.lines := by
    rw [atCall]
    exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ (.tail _ (.head _))))
  let .intro i loc := safe.access _ store c rfl
  have left : forall op, List.Mem op a.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ h => by rw [atCall]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))
  have right : forall op, List.Mem op b.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ h => by
      rw [atCall]
      exact List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h)))
  refine .intro i (.intro loc (.intro ?_ (Storage.assign safe rep loc)))
  rw [scalar,scalar,chunk safe rep _ _ a.code left,<- adjacent slotsOk first second arg initial
    (fun lhs rhs => call sym lhs rhs (fun result => resume (Blocks.Frames.set frame i result) tail))]
  congr 1
  funext mid
  rw [chunk safe rep _ _ b.code right]
  congr 1
  funext regs
  simp only [segment,calling,storing,addressOf safe loc,Ref.read,Scalar.write,ite_true]
  rfl

end Gnosis.Compiler.Machine.Named.Flat
