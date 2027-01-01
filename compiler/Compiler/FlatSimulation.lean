import Compiler.FlatExecution
import Compiler.NamedSafety
import Compiler.BlockAgreement

/-! The two machines charge different amounts of fuel. Compare their
finite interaction trees in both directions, allowing only a timeout
on the smaller side to hide further behavior. -/
namespace Gnosis.Compiler.Machine.Named.Flat
open Blocks.Frames (Bank set)
open Scalar (Frame Memory Output put distinct)
open Gnosis.Language

def depth : Body -> Nat
  | .init _ _ k | .effect _ k | .invoke _ _ _ _ k => depth k + 1
  | .seq a b | .cond _ a b | .loop _ a b => depth a + depth b + 1
  | _ => 1

def stride (q : Module) := (q.table.map (fun f => depth f.body)).sum + 1

theorem depthBound {q : Module} {f : Function} (found : List.Mem f q.table) :
    depth f.body < stride q := by
  suffices h : forall fs : List Function, List.Mem f fs ->
      depth f.body <= (fs.map fun fn => depth fn.body).sum from Nat.lt_succ_of_le (h _ found)
  intro fs
  induction fs with
  | nil => intro h; cases h
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    intro h
    cases h with
    | head => omega
    | tail _ l => have := ih l; omega

/-- The bound charges for both children of a sequence and all
iterations of a loop. It is a proof bound, not a recommended budget. -/
def cost : Nat -> Nat
  | 0 => 0
  | f+1 => 2 * cost f + 4 + f * (cost f + 2)

inductive Direction where
  | forward
  | backward

def Compare : Direction -> Trace Word -> Trace Word -> Prop
  | .forward, t, u => Below t u
  | .backward, t, u => Below u t

def Enough (d : Direction) (q : Module) (f j h : Nat) :=
  match d with
  | .forward => cost f <= j
  | .backward => j = 0 \/ j * stride q + h <= f

def Spent (d : Direction) (f j r : Nat) :=
  r <= j /\ (d = .forward -> j <= r + cost f)

variable {d : Direction} {p : Code} {q : Module} {f j : Nat}
  {slots : List Local} {mem : Memory} {x : Fragment} {bank : Bank} {m : Store}
  {n : Nat} {pre tail : List Line} {o : Output} {e : Term}
  {k : Exit -> Trace Word} {post : Return}

theorem sameBind {t : Trace Word} {a b : Return} (eq : forall w, Compare d (a w) (b w)) :
    Compare d (t >>= a) (t >>= b) := by
  cases d <;> exact (Below.refl _).bind eq

theorem sameChoice {a b : Unit -> Trace Exit} {u v : Unit -> Trace Word} (w : Word)
    (yes : Compare d (a () >>= k) (u () >>= post))
    (no : Compare d (b () >>= k) (v () >>= post)) :
    Compare d (Machine.branch w a b >>= k) (choose w u v >>= post) := by
  cases w <;> try (cases d <;> exact Below.fault)
  simp only [Machine.branch,choose]
  split <;> assumption

def resume (q : Module) (j : Nat) (x : Fragment) (bank : Bank) (ls : List Line)
    (regs : Scalar.Bank) : Trace Word :=
  match j with
  | 0 => .timeout
  | r+1 => segment x bank (executeFrom q r x bank) (boundary q (executeFrom q r) x bank) ls regs

theorem emptyRegs (q : Module) (j : Nat) (x : Fragment) (bank : Bank) (ls : List Line) :
    executeFrom q j x bank ls = resume q j x bank ls (fun _ => none) := by
  cases j <;> rfl

/-- The continuation receives the actual suffix, including any
register contents left by an expression whose value is discarded. -/
def FallThrough (d : Direction) (q : Module) (f j : Nat) (slots : List Local)
    (b : Body) (x : Fragment) (tail : List Line) (k : Exit -> Trace Word) (post : Return) :=
  b.returns = false -> forall {m mem bank r}, Frame slots m mem ->
    Storage.Represents x bank mem -> Spent d f j r -> forall regs,
      Compare d (k (.next m)) (resume q r x bank tail regs >>= post)

def Simulation (d : Direction) (p : Code) (q : Module) (f : Nat) :=
  forall {slots cmd b t j m mem bank x pre n tail k post}, Matches slots cmd b ->
    b.typed q t = true -> distinct slots -> Frame slots m mem -> Safe x ->
    Storage.Represents x bank mem -> x.lines = pre ++ (lower b n).lines ++ tail ->
    Enough d q f j (depth b) -> FallThrough d q f j slots b x tail k post ->
    (forall w, Compare d (k (.ret w)) (post w)) -> forall regs,
      Compare d (Machine.run p f m cmd >>= k)
        (resume q j x bank ((lower b n).lines ++ tail) regs >>= post)

theorem chunkEval (ok : Safe x) (rep : Storage.Represents x bank mem)
    (frame : Frame slots m mem) (sel : Selected slots e o)
    (code : x.lines = pre ++ (scalar o ++ tail)) (next : Continue) (stop : Boundary)
    (regs : Scalar.Bank) (cont : Return)
    (eq : forall b w, o.result.read b = some w -> segment x bank next stop tail b = cont w) :
    segment x bank next stop (scalar o ++ tail) regs = (Machine.eval m e >>= cont) := by
  let .intro _ compiled := sel
  have found : forall op, List.Mem op o.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ h => by rw [code]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))
  rw [scalar,chunk ok rep _ _ _ found,<- Scalar.expression frame compiled regs]
  let .intro defs (.intro order result) := Scalar.ordered compiled
  refine presentCongr order regs (fun _ _ h => nomatch h) ?_
  intro b full
  have hit : exists w, o.result.read b = some w := by
    cases hv : o.result with
    | lit _ w => exact .intro w rfl
    | reg t key => rw [hv] at result; exact full key t result
  let .intro w h := hit
  rw [h]
  exact eq b w h

theorem skipChunk (ok : Safe x) (rep : Storage.Represents x bank mem)
    (frame : Frame slots m mem) (sel : Selected slots e o)
    (code : x.lines = pre ++ (scalar o ++ tail)) (next : Continue) (stop : Boundary)
    (regs : Scalar.Bank) {a : Return}
    (cont : forall b w, Compare d (a w) (segment x bank next stop tail b >>= post)) :
    Compare d (Machine.eval m e >>= a)
      (segment x bank next stop (scalar o ++ tail) regs >>= post) := by
  let .intro _ compiled := sel
  have found : forall op, List.Mem op o.code -> List.Mem (Line.scalar op) x.lines :=
    fun _ h => by rw [code]; exact List.mem_append_right _ (List.mem_append_left _ (List.mem_map_of_mem h))
  rw [scalar,chunk ok rep _ _ _ found,<- Scalar.expression frame compiled regs]
  let .intro defs (.intro order result) := Scalar.ordered compiled
  suffices go : forall {ds start ops} (ord : Scalar.Ordered slots start ds ops o.next defs)
      (b : Scalar.Bank), Present ds b ->
      Compare d (Scalar.run mem ops b (fun s => Trace.read (o.result.read s) >>= a))
        (Scalar.run mem ops b (segment x bank next stop tail) >>= post) from
    go order regs (fun _ _ h => nomatch h)
  intro ds start ops ord b full
  generalize o.next = limit at ord
  induction ord generalizing b with
  | done =>
    have hit : exists w, o.result.read b = some w := by
      cases hv : o.result with
      | lit _ w => exact .intro w rfl
      | reg t key => rw [hv] at result; exact full key t result
    let .intro w h := hit
    rw [Scalar.run,Scalar.run,h]
    exact cont b w
  | @more n ds key c ops endName final _ fresh _ _ ih =>
    rw [Scalar.run,Scalar.run,Blocks.assoc]
    apply sameBind
    intro w
    apply ih order result
    intro i t hit
    cases hit with
    | head => exact .intro w (by simp [Scalar.write])
    | tail _ hd =>
      have ne : Not (i = key) := by intro h; subst i; exact fresh t hd
      simpa [Scalar.write,ne] using full i t hd

theorem Enough.child {a b r : Nat}
    (h : Enough d q (f+1) (j+1) a) (smaller : b < a)
    (spent : r <= j+1) (left : d = .forward -> j+1 <= r + cost f + 2) :
    Enough d q f r b := by
  have := Nat.mul_le_mul_right (stride q) spent
  cases d <;> simp only [Enough,cost] at h |- <;> first | omega | specialize left rfl; omega

theorem Spent.more {a b : Nat} (h : Spent d f a b)
    (le : a <= j+1) (left : d = .forward -> j+1 <= a + cost f + 2) :
    Spent d (f+1) (j+1) b := by
  refine .intro (Nat.le_trans h.1 le) (fun e => ?_)
  have := h.2 e
  have := left e
  rw [cost]
  omega

theorem noFuel {r : Nat} {t : Trace Word} (h : d = .forward -> 0 < r)
    (zero : r = 0) : Compare d t (.timeout : Trace Word) := by
  cases d
  . have := h rfl; omega
  exact Below.timeout

theorem jumpFall {a : Body} {r : Nat} {t : Trace Word} {idx : Nat} {extra : List Line}
    (safe : Safe x) (placed : x.lines = pre ++ .label idx :: tail)
    (live : a.returns = false) (pos : d = .forward -> 0 < r)
    (back : forall s, r = s+1 ->
      Compare d t (executeFrom q s x bank tail >>= post)) (regs : Scalar.Bank) :
    Compare d t (resume q r x bank (fall a idx ++ extra) regs >>= post) := by
  cases r with
  | zero => exact noFuel pos rfl
  | succ s =>
    simp only [resume,fall,live,Bool.false_eq_true,ite_false,List.cons_append,List.nil_append,
      segment,jump safe placed]
    exact back s rfl

private theorem guardLoop (ih : Simulation d p q f)
    {a b : Cmd} {u v : Body} {ty : Ty} {r : Nat}
    (test : Selected slots e o) (body : Matches slots a u) (after : Matches slots b v)
    (yes : u.typed q ty = true) (no : v.typed q ty = true)
    (sep : distinct slots) (fr : Frame slots m mem)
    (safe : Safe x) (rep : Storage.Represents x bank mem)
    (code : x.lines = pre ++ (lower (.loop o u v) n).lines ++ tail)
    (bound : Enough d q (f+1) (j+1) (depth (.loop o u v)))
    (falls : FallThrough d q (f+1) (j+1) slots (.loop o u v) x tail k post)
    (returns : forall w, Compare d (k (.ret w)) (post w))
    (iters : Nat) (le : iters <= f) (room : r <= j)
    (fuel : d = .forward -> j <= r + (f - iters) * (cost f + 2))
    (rev : d = .backward -> r <= iters) :
    let work := lower u (n+3)
    let exitCode := (lower v work.nextLabel).lines ++ tail
    let enterCode := work.lines ++ fall u n ++ .label (n+2) :: exitCode
    let guardCode := scalar o ++ .branch o.result (n+1) (n+2) :: .label (n+1) :: enterCode
    Compare d (Machine.run.repeatWhile p f e a b iters m >>= k)
      (executeFrom q r x bank guardCode >>= post) := by
  let work := lower u (n+3)
  let exitCode := (lower v work.nextLabel).lines ++ tail
  let enterCode := work.lines ++ fall u n ++ .label (n+2) :: exitCode
  let guardCode := scalar o ++ .branch o.result (n+1) (n+2) :: .label (n+1) :: enterCode
  have atGuard : x.lines = (pre ++ [.jump n]) ++ .label n :: guardCode := by
    simp only [code,guardCode,enterCode,exitCode,work,lower,List.append_assoc,List.cons_append,List.nil_append]
  have revBound (s : Nat) (h : s <= j) : d = .backward ->
      s * stride q + (depth u + depth v) <= f := by
    intro hd
    subst d
    have := Nat.mul_le_mul_right (stride q) (show s <= j+1 from by omega)
    simp only [Enough,depth] at bound
    omega
  have fwdBound : d = .forward -> 2 * cost f + 4 + f * (cost f+2) <= j+1 := by
    intro hd
    subst d
    simpa only [Enough,cost] using bound
  dsimp only
  induction iters generalizing r m mem bank with
  | zero =>
    rw [Machine.run.repeatWhile.eq_1]
    cases d
    . exact Below.timeout
    have := rev rfl
    have h : r = 0 := by omega
    subst r
    exact Below.timeout
  | succ i again =>
    have charge : (f - (i+1)) * (cost f+2) + (cost f+2) = (f-i) * (cost f+2) := by
      rw [<- Nat.succ_mul,show (f-(i+1)).succ = f-i from by omega]
    have left : d = .forward -> cost f + 2 < r := by
      intro hd
      have := fuel hd
      have := fwdBound hd
      have := Nat.mul_le_mul_right (cost f+2) (Nat.sub_le f i)
      omega
    cases r with
    | zero => exact noFuel (fun hd => Nat.lt_trans (by omega) (left hd)) rfl
    | succ s =>
      rw [Machine.run.repeatWhile.eq_2,Blocks.assoc,emptyRegs,resume]
      have turn := (loop safe rep code (executeFrom q s x bank)
        (boundary q (executeFrom q s) x bank)).2.1
      rw [turn,test.eval_eq fr,Blocks.assoc]
      apply sameBind
      intro w
      apply sameChoice
      . rw [Blocks.assoc,emptyRegs,List.append_assoc]
        have pos : x.lines = (pre ++ [.jump n,.label n] ++ scalar o ++
            [.branch o.result (n+1) (n+2),.label (n+1)]) ++ work.lines ++
            (fall u n ++ .label (n+2) :: exitCode) := by
          simp only [atGuard,guardCode,enterCode,List.append_assoc,List.cons_append,List.nil_append]
        refine ih body yes sep fr safe rep pos ?_ ?_ ?_ _
        . cases d
          . have := left rfl; simp only [Enough]; omega
          have := revBound s (by omega) rfl
          simp only [Enough]; omega
        intro live state memory bs t fr' rep' spent regs
        have small := spent.1
        apply jumpFall safe atGuard live _ _ regs
        . intro hd
          have := spent.2 hd
          have := left hd
          omega
        intro z size
        apply again fr' rep' (by omega) (by omega)
        . intro hd
          have := spent.2 hd
          have := fuel hd
          omega
        intro hd
        have := rev hd
        omega
        exact returns
      rw [emptyRegs]
      have pos : x.lines = (pre ++ [.jump n,.label n] ++ scalar o ++
          [.branch o.result (n+1) (n+2),.label (n+1)] ++ work.lines ++ fall u n ++
          [.label (n+2)]) ++ (lower v work.nextLabel).lines ++ tail := by
        simp only [atGuard,guardCode,enterCode,exitCode,List.append_assoc,List.cons_append,List.nil_append]
      refine ih after no sep fr safe rep pos ?_ ?_ returns _
      . cases d
        . have := left rfl; simp only [Enough]; omega
        have := revBound s (by omega) rfl
        simp only [Enough]; omega
      intro live state memory bs t fr' rep' spent regs
      refine falls live fr' rep' (.intro (by have := spent.1; omega) ?_) regs
      intro hd
      rw [cost]
      have := spent.2 hd
      have := fuel hd
      have := Nat.mul_le_mul_right (cost f+2) (Nat.sub_le f i)
      omega

private theorem conditionalCase (ih : Simulation d p q f)
    {a b : Cmd} {u v : Body} {ty : Ty}
    (test : Selected slots e o) (yes : Matches slots a u) (no : Matches slots b v)
    (tyYes : u.typed q ty = true) (tyNo : v.typed q ty = true)
    (sep : distinct slots) (fr : Frame slots m mem)
    (safe : Safe x) (rep : Storage.Represents x bank mem)
    (code : x.lines = pre ++ (lower (.cond o u v) n).lines ++ tail)
    (bound : Enough d q (f+1) (j+1) (depth (.cond o u v)))
    (falls : FallThrough d q (f+1) (j+1) slots (.cond o u v) x tail k post)
    (returns : forall w, Compare d (k (.ret w)) (post w))
    (regs : Scalar.Bank) :
    Compare d (Machine.run p (f+1) m (.cond e a b) >>= k)
      (resume q (j+1) x bank ((lower (.cond o u v) n).lines ++ tail) regs >>= post) := by
  let y := lower u (n+3)
  let z := lower v y.nextLabel
  let join := (if u.returns && v.returns then [] else [Line.label (n+2)]) ++ tail
  let onNo := z.lines ++ (fall v (n+2) ++ join)
  let onYes := y.lines ++ (fall u (n+2) ++ .label (n+1) :: onNo)
  let head := pre ++ scalar o ++ [.branch o.result n (n+1)]
  let mid := head ++ [.label n] ++ y.lines ++ fall u (n+2)
  have eq : (lower (.cond o u v) n).lines ++ tail =
      scalar o ++ .branch o.result n (n+1) :: .label n :: onYes := by
    simp only [lower,onYes,onNo,join,y,z,List.append_assoc,List.cons_append,List.nil_append]
  rw [List.append_assoc,eq] at code
  have first : x.lines = head ++ .label n :: onYes := by
    simp only [code,head,List.append_assoc,List.cons_append,List.nil_append]
  have second : x.lines = mid ++ .label (n+1) :: onNo := by
    simp only [first,mid,onYes,List.append_assoc,List.cons_append,List.nil_append]
  have merge (live : (u.returns && v.returns) = false) :
      x.lines = (mid ++ [.label (n+1)] ++ z.lines ++ fall v (n+2)) ++ .label (n+2) :: tail := by
    simp only [second,onNo,join,live,Bool.false_eq_true,ite_false,
      List.append_assoc,List.cons_append,List.nil_append]
  rw [Machine.run,Blocks.assoc,eq,resume,chunkEval safe rep fr test code _ _ _
    (fun w => choose w (fun _ => executeFrom q j x bank onYes)
      (fun _ => executeFrom q j x bank onNo)) (by
        intro b w hit
        simp only [segment,hit,jump safe first,jump safe second]
        rfl),Blocks.assoc]
  have enough : d = .forward -> 2 * cost f + 4 <= j+1 := by
    intro hd; subst d
    simp only [Enough,cost] at bound
    omega
  have onFall {r : Nat} (spent : Spent d f j r) : d = .forward -> 0 < r := by
    intro h
    have := enough h
    have := spent.2 h
    omega
  have trans {r s : Nat} (spent : Spent d f j r) (size : r = s+1) :
      Spent d (f+1) (j+1) s := by
    refine .intro (by have := spent.1; omega) (fun h => ?_)
    rw [cost]
    have := spent.2 h
    omega
  apply sameBind
  intro w
  apply sameChoice
  . rw [emptyRegs]
    have pos : x.lines = (head ++ [.label n]) ++ y.lines ++
        (fall u (n+2) ++ .label (n+1) :: onNo) := by
      simp only [first,onYes,List.append_assoc,List.cons_append,List.nil_append]
    refine ih yes tyYes sep fr safe rep pos
      (bound.child (by simp only [depth]; omega) (by omega) (by intros; omega)) ?_ returns _
    intro live _ _ bs r fr' rep' spent bank'
    have hit : (u.returns && v.returns) = false := by simp [live]
    refine jumpFall safe (merge hit) live (onFall spent) ?_ bank'
    intro s size
    rw [emptyRegs]
    exact falls hit fr' rep' (trans spent size) _
  rw [emptyRegs]
  have pos : x.lines = (mid ++ [.label (n+1)]) ++ z.lines ++ (fall v (n+2) ++ join) := by
    simp only [second,onNo,List.append_assoc,List.cons_append,List.nil_append]
  refine ih no tyNo sep fr safe rep pos
    (bound.child (by simp only [depth]; omega) (by omega) (by intros; omega)) ?_ returns _
  intro live _ _ bs r fr' rep' spent bank'
  have hit : (u.returns && v.returns) = false := by simp [live]
  refine jumpFall safe (merge hit) live (onFall spent) ?_ bank'
  intro s size
  rw [emptyRegs]
  exact falls hit fr' rep' (trans spent size) _

theorem functionCase (links : Links p.table q.table) {ir : String} (rendered : text q = .ok ir)
    (ih : Simulation d p q f) {name : String} {fn : Function} {proc : Proc}
    (left : Machine.find p name = some proc) (right : find q name = some fn)
    {args : List Word} (arity : args.length = fn.params.length)
    (bound : Enough d q f j (depth fn.body))
    (returns : forall w, Compare d (k (.ret w)) (post w)) :
    Compare d (Machine.run p f (frame args) proc.body >>= k)
      (start (executeFrom q j) fn args >>= post) := by
  have matchCode := lookup links name
  rw [left,right] at matchCode
  have hit := List.mem_of_find?_eq_some right
  have ok := (printed rendered).2 _ hit
  have info := Bool.and_eq_true_iff.mp
    (List.all_eq_true.mp (Bool.and_eq_true_iff.mp (text_valid rendered)).2 _ hit)
  let .intro b (.intro memory (.intro go (.intro rep fr))) :=
    enterFrame (ws := args) ok matchCode.1 (by simp [cells,arity])
  have pos : (plan fn).lines =
      (.store (.mk .i32 "%rng.scratch") (.lit .i32 (.w32 0)) ::
        params (cells fn.params).reverse 0) ++ (lower fn.body 0).lines ++ [] := by
    rw [List.append_nil]; rfl
  rw [start,go]
  simp only [List.append_nil] at pos
  have h := ih matchCode.2 info.1 matchCode.1 fr ok rep (tail := []) (by rw [List.append_nil]; exact pos)
    bound (fun nope => by rw [info.2] at nope; contradiction) returns (fun _ => none)
  simp only [List.append_nil,<- emptyRegs] at h
  exact h

private theorem signature {sym : Callee} {a b : Ty} (typed : linked q sym a b) :
    Not (a = .unit) /\ exists fn, find q sym.name = some fn /\
      forall u v, (sym.args u v).length = fn.params.length := by
  unfold linked at typed
  cases h : find q sym.name <;> rw [h] at typed
  . contradiction
  rename_i fn
  cases arity : sym.binary <;>
    simp only [arity,ite_true,ite_false,Bool.false_eq_true,Bool.and_eq_true,beq_iff_eq] at typed <;>
    refine .intro (by rw [typed.2.1.1]; decide) (.intro fn (.intro rfl ?_)) <;>
    intro u v <;> rw [Callee.args,arity,<- List.length_map (f := Prod.snd),typed.2.2] <;> rfl

private theorem callCase (links : Links p.table q.table) {ir : String} (rendered : text q = .ok ir)
    (ih : Simulation d p q f)
    {a b : Term} {u v : Output} {ty : Ty} {sym : Callee} {s : Nat} {c : Local}
    {after : Cmd} {rest : Body}
    (first : Scalar.compile slots s a = some u) (second : Scalar.compile slots u.next b = some v)
    (free : distinct (slots ++ [c])) (more : Matches (slots ++ [c]) after rest)
    (types : linked q sym u.result.ty v.result.ty) (tyRest : rest.typed q ty)
    (fr : Frame slots m mem) (safe : Safe x) (rep : Storage.Represents x bank mem)
    (code : x.lines = pre ++ (lower (.invoke sym u v c rest) n).lines ++ tail)
    (bound : Enough d q (f+1) (j+1) (depth (.invoke sym u v c rest)))
    (falls : FallThrough d q (f+1) (j+1) slots (.invoke sym u v c rest) x tail k post)
    (returns : forall w, Compare d (k (.ret w)) (post w))
    (regs : Scalar.Bank) :
    Compare d (Machine.run p (f+1) m (.invoke sym a b slots.length after) >>= k)
      (resume q (j+1) x bank ((lower (.invoke sym u v c rest) n).lines ++ tail) regs >>= post) := by
  let .intro arg (.intro fn (.intro target arity)) := signature types
  have eq := lookup links sym.name
  rw [target] at eq
  cases proc : Machine.find p sym.name with
  | none => rw [proc] at eq; contradiction
  | some callee =>
    have depthOk := depthBound (q := q) (f := fn) (List.mem_of_find?_eq_some target)
    have callBound : Enough d q f j (depth fn.body) := by
      cases d <;> simp only [Enough,cost,depth,Nat.add_mul,Nat.one_mul] at bound |- <;> omega
    have contBound : Enough d q f j (depth rest) :=
      bound.child (by simp [depth]) (by omega) (by intros; omega)
    let head := pre ++ scalar u ++ scalar v ++ [.invoke sym u.result v.result v.next,
      .store c (.reg .i32 (.temp v.next))]
    have next : x.lines = head ++ (lower rest n).lines ++ tail := by
      simp only [code,head,lower,List.append_assoc,List.cons_append,List.nil_append]
    simp only [lower,List.append_assoc,List.cons_append,List.nil_append] at code
    let run := executeFrom q j
    let .intro i (.intro _ (.intro both frameOK)) :=
      invoke safe rep fr first second arg code (run x bank) (dispatch q run)
        (run x) (storing x bank (run x) reject) regs
    have ha : Selected slots a u := .intro s first
    have hb : Selected slots b v := .intro _ second
    rw [Machine.run,Blocks.assoc,resume]
    simp only [lower,List.append_assoc,List.cons_append,List.nil_append,boundary]
    rw [both,ha.eval_eq fr,Blocks.assoc]
    apply sameBind
    intro l
    rw [hb.eval_eq fr,Blocks.assoc,Blocks.assoc]
    apply sameBind
    intro r
    simp only [proc,dispatch,target,Blocks.assoc]
    refine functionCase links rendered ih proc target (arity l r) callBound ?_
    intro w
    change Compare d (Machine.run p f (store m slots.length w) after >>= k)
      (executeFrom q j x (set bank i w) ((lower rest n).lines ++ tail) >>= post)
    rw [emptyRegs]
    refine ih more tyRest free (extend fr free w) safe (frameOK w) next contBound ?_ returns _
    intro live _ _ _ _ fr' rep' spent regs'
    exact falls live (leave fr') rep' (spent.more (by omega) (by intros; omega)) regs'

private theorem writeChunk {c : Local}
    (ok : Safe x) (rep : Storage.Represents x bank mem)
    (fr : Frame slots m mem) (sel : Selected slots e o)
    (code : x.lines = pre ++ (scalar o ++ .store c o.result :: tail))
    (q : Module) (j : Nat) (regs : Scalar.Bank) :
    exists i, resume q (j+1) x bank (scalar o ++ .store c o.result :: tail) regs =
      (Machine.eval m e >>= fun w => executeFrom q j x (set bank i w) tail) /\
      forall w, Storage.Represents x (set bank i w) (put mem c w) := by
  have hit : List.Mem (.store c o.result) x.lines :=
    by rw [code]; exact List.mem_append_right _ (List.mem_append_right _ (.head _))
  let .intro i loc := ok.access _ hit c rfl
  refine .intro i (.intro ?_ (Storage.assign ok rep loc))
  rw [resume]
  apply chunkEval ok rep fr sel code
  intro b w got
  simp only [segment,boundary,calling,storing,addressOf ok loc,got]
  rfl

theorem simulation (links : Links p.table q.table) {ir : String} (rendered : text q = .ok ir)
    (d : Direction) (fuel : Nat) : Simulation d p q fuel := by
  induction fuel with
  | zero =>
    intro slots cmd b ty j m mem bank x pre n tail k post matchCode types sep fr safe rep code bound
      falls returns regs
    rw [Machine.run]
    cases d
    . exact Below.timeout
    cases j
    . exact Below.timeout
    simp only [Enough,Nat.succ_mul,stride] at bound
    omega
  | succ f ih =>
    intro slots cmd b ty j m mem bank x pre n tail k post matchCode types sep fr safe rep code bound
      falls returns regs
    cases j with
    | zero =>
      cases d
      . simp only [Enough,cost] at bound; omega
      exact Below.timeout
    | succ j =>
      cases matchCode <;> simp only [Body.typed,Bool.and_eq_true] at types
      case init cell e o k rest val free more =>
        have next := code
        simp only [lower,List.cons_append,List.append_assoc] at code
        let .intro i (.intro eq stored) := writeChunk safe rep fr val code q j regs
        rw [Machine.run,Blocks.assoc]
        simp only [lower,List.append_assoc,List.cons_append,eq,Blocks.assoc]
        apply sameBind
        intro w
        rw [emptyRegs]
        refine ih more types.2 free (extend fr free w) safe (stored w)
          (pre := pre ++ scalar o ++ [.store cell o.result]) (n := n) (tail := tail) ?_
          (bound.child (by simp [depth]) (by omega) (by intros; omega)) ?_ returns _
        . simp only [next,lower,List.append_assoc,List.cons_append,List.nil_append]
        intro live _ _ _ _ fr' rep' spent moreRegs
        exact falls live (leave fr') rep' (spent.more (by omega) (by intros; omega)) moreRegs
      case put hit val =>
        simp only [lower,List.cons_append,List.nil_append,List.append_assoc] at code
        let .intro i (.intro eq stored) := writeChunk safe rep fr val code q j regs
        rw [Machine.run,Blocks.assoc]
        simp only [lower,List.append_assoc,List.cons_append,List.nil_append,eq,Blocks.assoc]
        apply sameBind
        intro w
        rw [emptyRegs]
        exact falls rfl (assign fr sep hit w) (stored w)
          (.intro (by omega) (by intro; rw [cost]; omega)) _
      case discard val =>
        rw [Machine.run,Blocks.assoc,resume]
        simp only [lower,List.append_assoc] at code |-
        exact skipChunk safe rep fr val code _ _ regs
          (fun b _ => falls (r := j+1) rfl fr rep (.intro (by omega) (by intros; omega)) b)
      case effect e o k rest val more =>
        rw [Machine.run,Blocks.assoc,resume]
        simp only [lower,List.append_assoc] at code |-
        apply skipChunk safe rep fr val code
        intro b w
        refine ih more types sep fr safe rep (pre := pre ++ scalar o) (n := n) (tail := tail)
          ?_ (bound.child (r := j+1) (by simp [depth]) (by omega) (by intros; omega)) ?_ returns b
        . simp only [code,List.append_assoc]
        intro live _ _ _ _ fr' rep' spent moreRegs
        exact falls live fr' rep' (spent.more (by omega) (by intros; omega)) moreRegs
      case ret val =>
        rw [Machine.run,Blocks.assoc,resume]
        simp only [lower,List.append_assoc,List.cons_append,List.nil_append] at code |-
        rw [chunkEval safe rep fr val code _ _ _ Trace.done (by
          intro b w h
          rw [segment,h]
          rfl),Blocks.assoc]
        exact sameBind returns
      case cond test a b =>
        exact conditionalCase ih test a b types.1.2 types.2 sep fr safe rep code bound falls returns regs
      case loop test a b =>
        have toGuard := (loop safe rep code (executeFrom q j x bank)
          (boundary q (executeFrom q j) x bank)).1
        rw [Machine.run,resume]
        simp only [lower,List.append_assoc,List.cons_append,List.nil_append] at toGuard |-
        rw [segment,toGuard]
        suffices rev : d = .backward -> j <= f by
          simpa only [List.append_assoc] using guardLoop ih test a b types.1.2 types.2 sep fr safe rep code bound falls returns f
            (Nat.le_refl _) (Nat.le_refl _) (by intro; omega) rev
        intro hd
        subst d
        have := Nat.mul_le_mul_left (j+1) (show 1 <= stride q from Nat.succ_pos _)
        simp only [Enough,depth] at bound
        omega
      case seq ca cb u v a b =>
        rw [Machine.run,Blocks.assoc]
        simp only [lower] at code |-
        split at code <;> rename_i live <;> simp only [live,ite_true,Bool.false_eq_true,ite_false]
        . refine ih a types.1 sep fr safe rep code
            (bound.child (by simp only [depth]; omega) (by omega) (by intros; omega))
            (fun h => by rw [live] at h; contradiction) ?_ regs
          exact returns
        simp only [List.append_assoc] at code |-
        refine ih a types.1 sep fr safe rep (pre := pre) (n := n) (by
            rw [List.append_assoc]; exact code)
          (bound.child (by simp only [depth]; omega) (by omega) (by intros; omega)) ?_ ?_ regs
        . intro _ _ _ _ r fr' rep' spent regs'
          have le := spent.1
          refine ih b types.2 sep fr' safe rep' (pre := pre ++ (lower u n).lines)
            (tail := tail) (by simp only [List.append_assoc]; exact code)
            (bound.child (by simp only [depth]; omega) (by omega) (fun hd => by
              have := spent.2 hd; omega)) ?_ returns regs'
          intro stop _ _ _ _ fr'' rep'' cost' regs''
          exact falls (by simp [Body.returns,live,stop]) fr'' rep''
            (cost'.more le (fun hd => by have := spent.2 hd; omega)) regs''
        exact returns
      case invoke pair free more =>
        let .intro _ (.intro first second) := pair
        exact callCase links rendered ih first second free more types.1.2 types.2 fr safe rep code
          bound falls returns regs

theorem bindDone (t : Trace Word) : (t >>= Trace.done) = t := by
  change Trace.bind t Trace.done = t
  induction t with
  | done | timeout | fault => rfl
  | ask _ _ _ ih =>
    rw [Trace.bind]
    exact congrArg _ (funext ih)

theorem execution (img : Image p) {ir : String} (rendered : text img.code = .ok ir)
    {fn : Function} (found : find img.code img.code.entry = some fn)
    {args : List Word} (arity : args.length = fn.params.length)
    (enough : Enough d img.code f j (depth fn.body)) :
    Compare d (Named.execute img.code args f) (execute img.code args j) := by
  have left := lookup img.linked img.code.entry
  rw [found, img.entry] at left
  rw [img.execution,Machine.execute,execute,found]
  cases proc : Machine.find p p.entry with
  | none => rw [proc] at left; contradiction
  | some func =>
    have proc' : Machine.find p img.code.entry = some func := by rw [img.entry,proc]
    simp only
    rw [<- bindDone (start ..)]
    refine functionCase img.linked rendered (simulation img.linked rendered d f)
      proc' found arity enough ?_
    intro w
    cases d <;> exact Below.done

/-- A return or fault is final. Timeout is the only observation
that a larger simulation may replace by different behavior. -/
structure Corresponds (q : Module) (args : List Word) : Prop where
  forward : forall f j, cost f <= j ->
    Below (Named.execute q args f) (execute q args j)
  backward : forall j f, (j+1) * stride q <= f ->
    Below (execute q args j) (Named.execute q args f)

theorem correspondence (img : Image p) {ir : String} (rendered : text img.code = .ok ir)
    {fn : Function} (found : find img.code img.code.entry = some fn)
    {args : List Word} (arity : args.length = fn.params.length) :
    Corresponds img.code args := by
  refine .mk (fun _ _ h => execution (d := .forward) img rendered found arity h) ?_
  intro r n h
  have := depthBound (q := img.code) (f := fn) (List.mem_of_find?_eq_some found)
  rw [Nat.add_mul,Nat.one_mul] at h
  exact execution (d := .backward) img rendered found arity (.inr (by omega))

theorem Corresponds.complete {args : List Word} (sim : Corresponds q args)
    (cs : List Event) (w : Word) :
    (exists f, (Named.execute q args f).follow cs = some (.done w)) <->
      (exists j, (execute q args j).follow cs = some (.done w)) := by
  constructor
  . intro a; let .intro r h := a
    exact .intro _ ((sim.forward r _ (Nat.le_refl _)).complete h)
  . intro a; let .intro r h := a
    exact .intro _ ((sim.backward r _ (Nat.le_refl _)).complete h)

theorem safety {t u : Trace Word} {ty : Ty} (h : Below t u) (ok : Scalar.Safe ty u) :
    Scalar.Safe ty t := by
  induction h with
  | timeout => exact .timeout
  | done => exact ok
  | fault => cases ok
  | ask _ ih =>
    cases ok with
    | ask op args next => exact .ask op args (fun w hw => ih w (next w hw))

/-- The witness is the actual build result for the source program.
A successful printer check requires an entry, even for zero arguments. -/
theorem checked {source : Program} {ir : String} (h : Machine.checked source = .ok ir) :
    exists img : Image (Machine.lower source), build (Machine.lower source) = .ok img /\
      ir = moduleHeader ++ definitions img.code.table /\
      exists fn, find img.code img.code.entry = some fn /\
        forall args : List Word, args.length = fn.params.length -> Corresponds img.code args := by
  have emitted := (checked_ok h).2
  cases eq : build (Machine.lower source) with
  | error => simp [render,eq,bind,Except.bind] at emitted
  | ok img =>
    simp [render,eq,bind,Except.bind] at emitted
    have someEntry := (Bool.and_eq_true_iff.mp (text_valid emitted)).1
    cases found : find img.code img.code.entry with
    | none => rw [found] at someEntry; contradiction
    | some fn =>
      exact .intro img (.intro rfl (.intro (printed emitted).1
        (.intro fn (.intro found (fun _ arity => correspondence img emitted found arity)))))

theorem safeEntry {source : Program} {ir name : String} {s : Stmt}
    (h : Machine.checked source = .ok ir)
    (entryType : lookupFunction source source.entry =
      some (.mk source.entry [(name,.i32)] .i32 s)) :
    exists target, text target = .ok ir /\ target.entry = source.entry /\
      (forall args fuel, Named.execute target args fuel = Machine.execute (Machine.lower source) args fuel) /\
      (forall n fuel, Scalar.Safe .i32 (Named.execute target [.w32 n] fuel)) /\
      (forall n, Corresponds target [.w32 n]) /\
      (forall n fuel, Scalar.Safe .i32 (execute target [.w32 n] fuel)) /\
      exists fn, find target target.entry = some fn /\ fn.result = .i32 := by
  let .intro img (.intro _ (.intro emitted (.intro fn (.intro found (.intro params ok))))) :=
    Named.safeImage h entryType
  have sim (n : BitVec 32) : Corresponds img.code [.w32 n] :=
    correspondence img emitted found (by rw [params.1]; rfl)
  exact .intro img.code (.intro emitted (.intro img.entry (.intro img.execution
    (.intro ok (.intro sim (.intro (fun n r => safety ((sim n).backward r _ (Nat.le_refl _)) (ok n _))
      (.intro fn (.intro found params.2))))))))

end Gnosis.Compiler.Machine.Named.Flat
