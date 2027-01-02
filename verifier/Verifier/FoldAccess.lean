import Verifier.FoldEffects

/-! Join argument probes and output with the descriptor and buffer paths
of the operand fold. Each label is read from the argument at the current
cursor. Calls remain in program order, including on an early stop. -/
namespace Gnosis.Verifier.Stream.Scan.Fold
open Gnosis.Language Gnosis.Libraries
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Cli (Arg Invocation)
open Gnosis.Verifier.Cli.OptionCode (Remaining Sized)
open Symbolic (World Keys Replies Charge)
variable {k : Policy} {s : Spec} {active : Keys} {many : Bool}
  {st : State} {v : Visit k} {argv : View} {i n : Nat} {bs : Arg}

def routed (e : StreamCall) :=
  tracks e || Symbolic.Resource.memory e || ServiceTrace.probe e || (OutputTrace.request e).isSome

def Protocol (cs : Calls) :=
  Copy.Descriptors (cs.filter tracks) /\ forall e, List.Mem e cs -> routed e = true

structure Good (argv : View) (e : StreamCall) : Prop where
  output : OutputTrace.Good e
  access : e.op = .argByte -> Statement.Argv.Valid argv e
  route : routed e = true

def Valid (argv : View) (cs : Calls) := forall e, List.Mem e cs -> Good argv e

theorem empty : Valid argv [] := fun _ h => nomatch h

theorem cons {cs : Calls} {e : StreamCall} (h : Good argv e) (t : Valid argv cs) :
    Valid argv (e :: cs) := by
  intro x mem
  cases mem with
  | head => exact h
  | tail _ m => exact t _ m

theorem combine {cs ds : Calls} (h : Valid argv cs) (t : Valid argv ds) :
    Valid argv (cs ++ ds) :=
  fun e m => (List.mem_append.mp m).elim (h e) (t e)

theorem byteOK (fd : Int32) (b : UInt8) (bad : Bool) :
    Good argv (.mk .putByte [.i32 fd,.i64 (Int64.ofNat b.toNat)] (.i32 (Echo.reply bad))) := by
  refine .mk (.intro ?_ (.intro ?_ ?_)) (by intro h; cases h) rfl
  . have := b.toNat_lt
    rw [Int64.le_iff_toInt_le,Int64.toInt_zero,Int64.toInt_ofNat_of_lt (by omega)]
    omega
  . have := b.toNat_lt
    rw [Int64.le_iff_toInt_le,Int64.toInt_ofNat_of_lt (by omega)]
    have u : (255 : Int64).toInt = 255 := rfl
    omega
  cases bad <;> decide

def AtWord (argv : View) (idx : Int32) (bs : Arg) :=
  1 <= idx /\ argv.words[idx.toInt.toNat-1]? = some bs /\ bs.length + 2 < 2^63

theorem readOK {idx : Int32} (h : AtWord argv idx bs) (n : Nat) (small : n < 2^63) :
    Good argv (Echo.read idx n (bs.drop n)) := by
  refine .mk trivial (fun _ => Statement.Argv.valid.mpr ?_) rfl
  have pos := h.1
  rw [Int32.le_iff_toInt_le] at pos
  have ok : Not (idx.toInt < 1) := Int.not_lt.mpr pos
  simp only [Statement.Argv.value, Arguments.result, Arguments.get, ok, Int64.toInt_ofNat_of_lt small,
    Int.not_lt.mpr (Int.natCast_nonneg n), decide_false, Bool.false_or, h.2.1,
    Int.toNat_natCast, Bool.false_eq_true, ite_false, Option.bind_eq_bind]
  change Echo.current _ = Int64.ofInt (match bs[n]? with | none => -1 | some b => (b.toNat : Int))
  rw [<- List.head?_drop]
  cases bs.drop n <;> rfl

theorem offersOK (l : Echo.Layout) (idx : Int32) (h : AtWord argv idx bs)
    (bad : Nat -> Bool) (n : Nat) (xs : Arg) (eq : bs.drop n = xs) :
    Valid argv (Echo.offers l idx bad n xs) := by
  induction xs generalizing n with
  | nil => exact empty
  | cons x xs ih =>
    have right : bs.drop (n+1) = xs := by rw [<- List.drop_drop,eq]; rfl
    have room : n+1 < 2^63 := by
      have len := congrArg List.length eq
      rw [List.length_drop,List.length_cons] at len
      have size := h.2.2
      omega
    exact cons (byteOK _ x _) (cons (by simpa only [right] using readOK h _ room) (ih _ right))

theorem echoOK (idx : Int32) (v : Visit k) (h : AtWord argv idx v.arg) :
    Valid argv (emit idx v) :=
  cons (readOK h 0 (by decide))
    (cons (byteOK _ k.print.space _) (offersOK (label k.print) idx h _ 0 v.arg rfl))

theorem probesOK (s : Spec) (hit : AtWord argv st.cursor v.arg)
    (kind : v.b.kind = classify v.arg) :
    Valid argv (Symbolic.calls (world s st v) (probes v.b)) := by
  let w := world s st v
  have cur : cursor.val w = .i32 st.cursor := by
    simp [cursor,w,world, Symbolic.Term.val,Symbolic.parameter,hit.1]
  have a := readOK hit 0 (by decide)
  have b := readOK hit 1 (by decide)
  have eq : Symbolic.calls w (probes v.b) =
      Echo.read st.cursor 0 v.arg :: (if classify v.arg == .path then []
        else [Echo.read st.cursor 1 (v.arg.drop 1)]) := by
    unfold probes
    rw [kind]
    have clean := v.clean
    have val : w.probe = probeValue v.arg := rfl
    generalize v.arg = xs at clean val |-
    cases xs with
    | nil =>
      have value : w.probe = -1 := val
      simp only [classify,probe,Symbolic.calls,List.map_cons,List.map_nil,cur]
      simp [Symbolic.Term.val,value]; rfl
    | cons x xs =>
      by_cases dash : x = 45
      . subst x
        cases xs with
        | nil => simp [classify,probe,Symbolic.calls,cur]; exact .intro rfl rfl
        | cons y ys =>
          have nonneg : Not (Int64.ofNat y.toNat < 0) := by
            have := y.toNat_lt
            rw [Int64.lt_iff_toInt_lt,Int64.toInt_ofNat_of_lt (by omega),Int64.toInt_zero]
            omega
          have value : w.probe = Int64.ofNat y.toNat := val
          simp only [classify,probe,Symbolic.calls,List.map_cons,List.map_nil,cur]
          simp [Symbolic.Term.val,value,nonneg]; exact .intro rfl rfl
      . have ne : Not (Int64.ofNat x.toNat = 45) := by
          intro eq
          have limit := x.toNat_lt
          have t := congrArg Int64.toInt eq
          rw [Int64.toInt_ofNat_of_lt (by omega)] at t
          have z : (45 : Int64).toInt = 45 := rfl
          exact dash (UInt8.toNat_inj.mp (show x.toNat = 45 by omega))
        have cl : classify (x::xs) = .path := by unfold classify; split <;> simp_all
        have value : w.probe = Int64.ofNat x.toNat := by
          rw [val]; unfold probeValue; split <;> first | rfl | grind
        rw [cl]
        simp only [probe,Symbolic.calls,List.map_cons,List.map_nil,cur]
        simp [Symbolic.Term.val,value,ne]; rfl
  rw [eq]
  exact cons a (by split; exact empty; exact cons b empty)


theorem offerOK (w : World) (fd : Int32) (n : Nat) (failed : Bool) (i : Nat) (x : Offer)
    {t : Symbolic.Trace} (tail : Valid argv (Symbolic.calls w t)) :
    Valid argv (Symbolic.calls w (offer fd n failed i x :: t)) := by
  let bit := Symbolic.restrict n failed w.replies i
  have eq : (Symbolic.Term.charge n failed (.bit i)).val w = .i32 (Echo.reply bit) :=
    congrArg Value.i32 (Charge.bit_eq ..)
  cases x with
  | byte b =>
    simp only [offer, Symbolic.calls, eq]
    exact cons (byteOK fd b bit) tail
  | number last name =>
    simp only [offer, Symbolic.calls, eq]
    refine cons ?_ tail
    cases last <;> exact .mk (show Echo.reply bit = 0 \/ Echo.reply bit = -1 by cases bit <;> decide) (by intro h; cases h) rfl

theorem rowOK (w : World) (fd : Int32) (n : Nat) (failed : Bool) (off : Nat)
    (xs : List Offer) : Valid argv (Symbolic.calls w (offers fd n failed off xs)) := by
  induction xs with
  | nil => exact empty
  | cons x xs ih => exact offerOK w _ _ _ _ x ih

theorem displayOK (s : Spec) (st : State) (active : Keys) (v : Visit k)
    (valid : Not (v.b.kind = .finish) -> AtWord argv st.cursor v.arg) :
    Valid argv (Symbolic.calls (world s st v) (display k.print active v.b (bad active v))) := by
  unfold display
  split
  . exact empty
  simp only [Symbolic.append]
  refine combine (combine (combine (rowOK _ _ _ _ _ _) ?_) ?_) ?_
  . split
    . exact empty
    rename_i ne
    change Valid argv (emit st.cursor v ++ [])
    rw [List.append_nil]
    exact echoOK _ _ (valid (by simpa using ne))
  . exact offerOK _ _ _ _ _ _ (t := []) empty
  split
  . exact cons (.mk trivial (by intro h; cases h) rfl) empty
  exact empty

theorem otherOK (s : Spec) (st : State) (v : Visit k) :
    Valid argv (Symbolic.calls (world s st v) (acquire v.b ++ process v.b)) := by
  rw [Symbolic.append]
  apply combine
  . unfold acquire
    split
    . exact cons (.mk trivial (by intro h; cases h) rfl) empty
    exact empty
  unfold process
  split
  . exact cons (.mk trivial (by intro h; cases h) rfl) empty
  split
  . rw [Symbolic.append,Symbolic.append]
    apply combine
    . apply combine
      . change Valid argv (v.cs ++ [])
        rw [List.append_nil]
        intro e hit
        rw [<- (v.run.preserve []).1] at hit
        have good := (List.mem_filter.mp hit).2
        cases e with
        | mk op args ret =>
          cases op <;> first | contradiction | exact .mk trivial (by intro h; cases h) rfl
      split
      . exact cons (.mk trivial (by intro h; cases h) rfl) empty
      exact empty
    split
    . rw [Symbolic.append]
      refine combine ?_ ?_
      . exact cons (.mk trivial (by intro h; cases h) rfl) empty
      split
      . exact cons (.mk trivial (by intro h; cases h) rfl) empty
      exact empty
    exact empty
  exact empty

theorem recordOK (s : Spec) (active : Keys) (st : State) (v : Visit k)
    (ok : v.b.kind = .finish \/ (AtWord argv st.cursor v.arg /\ v.b.kind = classify v.arg)) :
    Valid argv (record s active st v) := by
  unfold record events
  rw [List.append_assoc (probes v.b),Symbolic.append,Symbolic.append]
  refine combine (combine ?_ (otherOK _ _ _)) (displayOK s st active v (fun h => (ok.resolve_left h).1))
  rcases ok with eq | h
  . unfold probes
    rw [eq]
    exact empty
  exact probesOK s h.1 h.2

theorem accessRun (s : Spec) (active : Keys) (many : Bool) (fin : Replies) (st : State) (vs : List (Visit k))
    (sized : Sized argv) (rest : Remaining argv n (vs.map Visit.arg))
    (pos : st.cursor = Int32.ofNat (n+1)) (kind : forall v, List.Mem v vs -> v.b.kind = classify v.arg) :
    Valid argv (run s k active many fin st vs).1 := by
  induction vs generalizing n st with
  | nil =>
    cases many
    . exact empty
    exact recordOK s active st (footer k fin) (.inl rfl)
  | cons v vs ih =>
    have correct := kind v (.head _)
    have hit : AtWord argv st.cursor v.arg := by
      have room := rest.count
      have cap := sized.1
      unfold Gnosis.Verifier.Cli.fits at cap
      simp only [List.length_map,List.length_cons] at room
      rw [pos]
      refine .intro (positive _ (by omega) (by omega)) (.intro ?_ ?_)
      . rw [Int32.toInt_ofNat_of_lt (by omega),Int.toNat_natCast,Nat.add_sub_cancel,
          <- List.head?_drop,rest.words]
        rfl
      exact sized.2 v.arg (List.mem_of_mem_drop (i := n) (by rw [rest.words]; exact .head _))
    simp only [run]
    split
    . exact recordOK s active st v (.inr (.intro hit correct))
    apply combine (recordOK s active st v (.inr (.intro hit correct)))
    apply ih _ rest.next _ (fun x m => kind x (.tail _ m))
    have ne : Not (v.b.kind = .finish) := fun h => notFinal v.arg (correct.symm.trans h)
    simp [advance,ne,pos]

theorem protocol {cs : Calls} (valid : Valid argv cs) (desc : Copy.Descriptors (cs.filter tracks))
    (pre : Calls) (checked : Statement.Argv.Checks argv pre) : Protocol (pre ++ cs) := by
  have silent : pre.filter tracks = [] := by
    induction pre with
    | nil => rfl
    | cons e pre ih =>
      let .intro _ (.intro _ eq) := checked e (.head _)
      rw [eq]
      exact ih (fun x h => checked x (.tail _ h))
  refine .intro (by rw [List.filter_append, silent, List.nil_append]; exact desc) ?_
  intro e mem
  rcases List.mem_append.mp mem with h | h
  . let .intro _ (.intro _ eq) := checked e h
    rw [eq]; rfl
  exact (valid e h).route

def Services (argv : View) (k : Policy) (cs : Calls) (vs : List (Visit k)) :=
  (forall limit, k.channel.capacity <= limit -> Symbolic.Every vs canonical ->
    ServiceTrace.CompleteBy Protocol argv limit cs (inputBytes vs)) /\
  Resources k cs vs /\ ServiceTrace.Access argv cs /\ OutputTrace.Guarantee cs /\
  forall d, OutputTrace.Permitted (OutputTrace.requests cs) d <->
    exists log, d = OutputTrace.encode log /\ OutputTrace.Path OutputTrace.Outcome (OutputTrace.requests cs) log

theorem services {cmd : Cli.Command} {path : List String} {r : Gnosis.Verifier.Cli.Result}
    (s : Spec) (sized : Sized argv) (ok : Invocation cmd argv.words (path,r))
    (handle : k.channel.handle = 1) (fin : Replies) (vs : List (Visit k)) (matchArgs : matchesArgs vs r.operands) :
    Services argv k (target s k cmd argv r fin vs).calls
      (attempted (Gnosis.Verifier.Cli.OptionCode.Paths.flags
        (Gnosis.Verifier.Cli.OptionCode.options cmd) r) vs) := by
  let .intro _ (.intro _ (.intro _ (.intro eq _))) := ok.accounting
  have rest : Remaining argv (argv.words.length - r.operands.length) (vs.map Visit.arg) := by
    rw [matchArgs.1]
    rw [eq, List.length_append, Nat.add_sub_cancel]
    exact .mk (by simp only [eq, List.length_append]) (by rw [eq, List.drop_left])
  have good : Valid argv (target s k cmd argv r fin vs).calls := by
    refine cons ?_ (combine ?_ ?_)
    . exact .mk trivial (by intro h; cases h) rfl
    . exact accessRun _ _ _ fin _ _ sized rest rfl matchArgs.2
    exact cons (.mk trivial (by intro h; cases h) rfl) empty
  have res := resources s (Gnosis.Verifier.Cli.OptionCode.Paths.flags
    (Gnosis.Verifier.Cli.OptionCode.options cmd) r) (decide (1 < r.operands.length)) fin
    (initial (indexAt argv r) r.operands.length) vs handle
  have out := OutputTrace.Valid.guarantee (cs := (target s k cmd argv r fin vs).calls)
    (fun e m => (good e m).output)
  refine .intro (fun limit room codes => ServiceTrace.compose (protocol good res.1)
    (fun e h => (good e h).access) out (res.2 limit room codes)) ?_
  refine .intro res (.intro ((ServiceTrace.access ..).mpr ?_)
    (.intro out (fun _ => OutputTrace.decode ..)))
  intro e hit
  let .intro m test := List.mem_filter.mp hit
  exact (good e m).access (beq_iff_eq.mp test)

end Gnosis.Verifier.Stream.Scan.Fold
