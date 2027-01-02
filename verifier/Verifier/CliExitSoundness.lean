import Verifier.CliExitServices

/-! Discharge all symbolic assumptions from actual option-loop exits. -/
namespace Gnosis.Verifier.Cli.OptionCode.Exit
open Gnosis.Language Gnosis.Verifier.Stream
open Gnosis.Language.Cli (Command Library)
open Gnosis.Libraries.Arguments (View)
open Symbolic (World Replies Term Assumes)

def seen (hits : List Hit) (name : String) := (recent name hits).isSome

def page (hits : List Hit) : Option Reason :=
  if seen hits "help" || seen hits "usage" then some (.page (seen hits "help") (seen hits "usage"))
  else none

def finish (c : Command) (r : Result) :=
  (page r.hits).or (if r.operands.length < c.minimum then some (.missing r.operands.length)
    else if !c.unlimited && decide (c.operands.length < r.operands.length) then some .excess else none)

def refuse (f : Fault) (key : Int64) :=
  (page f.hits).getD (.invalid key (forecast f.ahead == 2))

variable {c : Command} {argv : View} {ws : Values} {p : Program} {g : EvalEnv}
  {k : Policy} {tail : Stmt} {r : Result} {z : Reason} {f : Fault}

def world (g : EvalEnv) (argv : View) (ws : Values) (i n j : Int32) (err q : Replies) : World :=
  {base := g, ints := ws, params := fun x => if x = "cursor" then i else n,
   bits := fun _ => false, longs := fun _ => 0, replies := err, segment := Quote.calls argv j q}

private theorem idx {i : Int32} (live : 1 <= i) (n j : Int32) (err q : Replies) :
    Quote.index.val (world g argv ws i n j err q) = .i32 i := by
  simp [Quote.index,Term.val,world,Symbolic.parameter,live]

private theorem indexAtExit {i : Int32} (live : 1 <= i) (n : Int32) (err q : Replies) :
    (quoteIndex c z).val (world g argv ws i n (quotedAt c i z) err q) = .i32 (quotedAt c i z) := by
  cases z <;> first | exact idx live _ _ _ _ | skip
  simp [quoteIndex,quotedAt,Term.val,world,Symbolic.parameter,live,Int32.sub_eq_add_neg]

private theorem presence {hits : List Hit} (track : Tracks argv blank hits ws) (name : String) :
    decide (0 < ws name) = seen hits name := by
  have last := track name
  unfold seen
  cases h : recent name hits with
  | none => rw [h] at last; rw [last]; rfl
  | some arg =>
    rw [h] at last
    exact decide_eq_true (by rw [Int32.lt_iff_toInt_lt,Int32.toInt_zero]; exact last.1)

private theorem assume {hits : List Hit} {inner : EvalEnv} {w : World}
    (l : Layout (options c)) (tr : Tracks argv blank hits ws)
    (frame : w.base = slots (options c) inner ws) (vars : w.ints = ws)
    (help : z.help = seen hits "help") (usage : z.usage = seen hits "usage")
    (control : Assumes (z.controls c) w) : Assumes (base c z) w := by
  intro row mem
  rcases List.mem_append.mp mem with test | ctl
  . let .intro d (.intro hit eq) := List.mem_map.mp test
    subst row
    have yes := List.mem_filter.mp hit
    have flag : (if d.long == "help" then z.help else z.usage) = seen hits d.long := by
      have display := yes.2
      simp [Command.isDisplay] at display
      rcases display with eq | eq <;> simp [help,usage,eq]
    simp only [frame, slotGet l yes.1, Term.val, Symbolic.signed,vars,flag,presence tr,ite_true]
  exact control _ ctl

private theorem pageFacts {hits : List Hit} {w : World} (h : page hits = some z) (c : Command) :
    Membership.mem (casesOf c) z /\ z.help = seen hits "help" /\ z.usage = seen hits "usage" /\
      Assumes (z.controls c) w := by
  have test : Membership.mem [Reason.page true true,.page true false,.page false true] z /\
      z.help = seen hits "help" /\ z.usage = seen hits "usage" /\ Assumes (z.controls c) w := by
    unfold page at h
    cases e : seen hits "help" <;> cases u : seen hits "usage" <;> simp [e,u] at h
    all_goals subst z; simp [Reason.help,Reason.usage,Reason.controls,Assumes,Symbolic.Satisfies]
    all_goals intro _ _ m; cases m
  exact .intro (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_left _ test.1))) test.2

private theorem noPage {hits : List Hit} (h : page hits = none) :
    seen hits "help" = false /\ seen hits "usage" = false := by
  simpa [page] using h

theorem parsedFacts {xs : List Arg} {off : Nat} (l : Layout (options c)) (tr : Tracks argv blank r.hits ws)
    (h : finish c r = some z) (pos : Int64) (size : Sized argv) (ok : Parsed (options c) xs [] r)
    (start : Remaining argv off xs) (callerEnv : EvalEnv) (err q : Replies) :
    let i := firstOperand argv r
    let w := world (state (options c) callerEnv (finished (argv.words.length - r.operands.length) r.operands.length pos) ws) argv ws i (Int32.ofNat r.operands.length)
      (quotedAt c i z) err q
    1 <= i /\ Membership.mem (casesOf c) z /\ Assumes (base c z) w := by
  have bound := size.1
  unfold fits at bound
  let .intro taken (.intro eq _) := ok.accounting
  have total := start.count
  have len := congrArg List.length eq
  rw [List.length_append] at len
  have live : 1 <= firstOperand argv r := by
    rw [Int32.le_iff_toInt_le,firstOperand,Int32.toInt_ofNat_of_lt (by omega)]
    change (1 : Int) <= _
    omega
  refine .intro live ?_
  let env := state (options c) callerEnv (finished (argv.words.length - r.operands.length) r.operands.length pos) ws
  let w := world env argv ws (firstOperand argv r) (Int32.ofNat r.operands.length)
    (quotedAt c (firstOperand argv r) z) err q
  have invalid : env.lookup? "cli_invalid" = some (.bool false) := by
    unfold env state
    rw [slotsGet l (by decide)]
    rfl
  have left : env.lookup? "cli_left" = some (.i32 (Int32.ofNat r.operands.length)) := leftAt l
  have cursor : env.lookup? "cli_index" = some (.i32 (firstOperand argv r)) := indexAt l
  unfold finish at h
  cases showPage : page r.hits with
  | some x =>
    rw [showPage] at h
    cases h
    have all := pageFacts (w := w) showPage c
    exact .intro all.1 (assume l tr rfl rfl all.2.1 all.2.2.1 all.2.2.2)
  | none =>
    rw [showPage, Option.or] at h
    have no := noPage showPage
    split at h
    . rename_i less
      cases h
      refine .intro (by simp [casesOf,less]) (assume l tr rfl rfl no.1.symm no.2.symm ?_)
      intro row hit
      cases hit with
      | head => exact invalid
      | tail _ hit => cases hit with
        | head => exact left
        | tail _ hit => cases hit
    split at h
    . rename_i extra
      cases h
      simp at extra
      have enough : Int32.ofNat (c.operands.length+1) <= Int32.ofNat r.operands.length := by
        rw [Int32.le_iff_toInt_le,Int32.toInt_ofNat_of_lt (by omega),Int32.toInt_ofNat_of_lt (by omega)]
        omega
      refine .intro (by simp [casesOf,extra.1]) (assume l tr rfl rfl no.1.symm no.2.symm ?_)
      intro row hit
      cases hit with
      | head => exact invalid
      | tail _ hit => cases hit with
        | head =>
          simp at enough
          simpa [Term.val,world,Symbolic.parameter,enough] using left
        | tail _ hit => cases hit with
          | head => exact cursor.trans (congrArg some (idx live _ _ _ _).symm)
          | tail _ hit => cases hit
    contradiction

theorem rejectedFacts (l : Layout (options c)) (tr : Tracks argv blank f.hits ws)
    (o : Offense argv (options c) f) (err q : Replies) :
    let z := refuse f o.key
    let i := o.cursor.index
    let w := world (o.env g ws) argv ws i o.cursor.left (quotedAt c i z) err q
    1 <= i /\ Membership.mem (casesOf c) z /\ Assumes (base c z) w := by
  have live : 1 <= o.cursor.index := by
    rw [Int32.le_iff_toInt_le]
    have := o.live
    change (1 : Int) <= _
    omega
  refine .intro live ?_
  let w := world (o.env g ws) argv ws o.cursor.index o.cursor.left
    (quotedAt c o.cursor.index (refuse f o.key)) err q
  cases showPage : page f.hits with
  | some x =>
    have eq : refuse f o.key = x := by simp [refuse,showPage]
    have all := pageFacts (w := w) showPage c
    change Membership.mem (casesOf c) (refuse f o.key) /\ Assumes (base c (refuse f o.key)) w
    rw [eq]
    exact .intro all.1 (assume l tr rfl rfl all.2.1 all.2.2.1 all.2.2.2)
  | none =>
    have no := noPage showPage
    have key : Membership.mem (0 :: (options c).map (fun d => Int64.ofNat d.number)) o.key := by
      generalize h : o.key = key
      have ok := o.matchesKey
      rw [h] at ok
      generalize f.item = sym at ok
      cases ok with
      | operand | terminator | unknown => exact .head _
      | option m => exact .tail _ (List.mem_map.mpr (.intro _ (.intro m rfl)))
    have eq : refuse f o.key = .invalid o.key (forecast f.ahead == 2) := by simp [refuse,showPage]
    change Membership.mem (casesOf c) (refuse f o.key) /\ Assumes (base c (refuse f o.key)) w
    rw [eq]
    refine .intro (List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _
      (List.mem_flatMap.mpr (.intro o.key (.intro key ?_))))))
      (assume l tr rfl rfl no.1.symm no.2.symm ?_)
    . cases forecast f.ahead == 2 <;> simp
    intro row hit
    cases hit with
    | head => unfold w world Offense.env failed; dsimp only; rw [slotsGet l (by decide)]; rfl
    | tail _ hit => cases hit with
      | head => unfold w world Offense.env failed; dsimp only; rw [slotsGet l (by decide)]; rfl
      | tail _ hit => cases hit with
        | head => unfold w world Offense.env failed; dsimp only; rw [slotsGet l (by decide)]; rfl
        | tail _ hit => cases hit with
          | head =>
            have cursor : w.base.lookup? "cli_index" = some (.i32 o.cursor.index) := by
              unfold w world Offense.env failed
              dsimp only
              rw [slotsGet l (by decide)]
              rfl
            exact cursor.trans (congrArg some (idx live _ _ _ _).symm)
          | tail _ hit => cases hit

theorem returns {path : List String} (covered : Covered path p tail c k) {i : Int32} (live : 1 <= i)
    (hit : Membership.mem (casesOf c) z) (n : Int32) (err q : Replies)
    (pre : Assumes (base c z) (world g argv ws i n (quotedAt c i z) err q)) :
    let row := (messageAt path k c z).expected argv (quotedAt c i z) err q
    Runs p tail g row.calls (.returned (.i32 row.status)) [] := by
  let m := messageAt path k c z
  let w := world g argv ws i n (quotedAt c i z) err q
  have path := covered z hit (Symbolic.failed m.width err) w pre
    (Quote.valid argv q w (indexAtExit live n err q) rfl)
  change Runs p tail w.base (Symbolic.calls w (m.trace (Symbolic.failed m.width w.replies))) _ [] at path
  rw [Message.concrete] at path
  exact path

/-- Exact whole-entry obligations, independent of the symbolic checker.
Only argv probes may precede these requests. A display flag recorded
before the first bad option takes precedence over the diagnostic. -/
def ExecutesUsing (run : EntryCase -> Prop) (c : Command) (k : Policy) (argv : View) (i : Int32) (z : Reason) :=
  forall err quoted,
    let row := (message k c z).expected argv (quotedAt c i z) err quoted
    run row /\ forall limit, ServiceTrace.Complete argv limit row.calls []

def Executes (p : Program) := ExecutesUsing (EntryCase.Realized p)

structure GuaranteeUsing (run : EntryCase -> Prop) (c : Command) (k : Policy) : Prop where
  parsed : forall argv r z, Sized argv -> Parsed (options c) argv.words [] r ->
    finish c r = some z -> ExecutesUsing run c k argv (firstOperand argv r) z
  rejected : forall argv f, Sized argv -> Rejected (options c) argv.words [] f ->
    exists o : Offense argv (options c) f,
      StopsAt (options c) argv.words [] 0 o.cursor.index /\
      (forall j, Key (options c) f.item j -> o.key = j) /\
      ExecutesUsing run c k argv o.cursor.index (refuse f o.key)

abbrev Guarantee (p : Program) := GuaranteeUsing (EntryCase.Realized p)

theorem sound {li ls lb lp : String} (lib : Verified li ls lb lp)
    (e : Linked lib.lib p p.entry c) (typed : checkProgram p = .ok ())
    (scope : Statement.covers p) (checked : Covered [c.name] p e.tail c k) : Guarantee p c k := by
  constructor
  . intro argv r z size parsed why err q
    let .intro pos (.intro ws (.intro reads reached)) := e.parsed lib size parsed
    have h := parsedFacts e.layout reached.last why pos size parsed
      (off := 0) (.mk (Nat.zero_add _) rfl) (caller e.name argv.words.length) err q
    refine .intro ?_ (fun _ => Message.services _ _ _ _ _ _)
    exact Paths.realized typed scope e.actual reached.valid
      (reached.resume _ _ _ (returns checked h.1 h.2.1 _ err q h.2.2))
  intro argv f size bad
  let .intro o (.intro ws (.intro atIndex (.intro tr (.intro reads (.intro valid path))))) :=
    rejectLoop (off := 0) (k := 0) (p := p) (base := caller e.name argv.words.length)
      e.layout lib (temps (options c)) size bad (.mk (Nat.zero_add _) rfl) rfl blank
  refine .intro o (.intro atIndex (.intro (fun _ => Key.unique e.layout o.matchesKey) ?_))
  intro err q
  have h := rejectedFacts (g := caller e.name argv.words.length) e.layout tr o err q
  refine .intro ?_ (fun _ => Message.services _ _ _ _ _ _)
  exact Paths.realized typed scope e.actual valid
    (enter e.param (.seq (path _) (returns checked h.1 h.2.1 _ err q h.2.2)))

private theorem unseen {hits : List Hit} {name : String} (no : seen hits name = false) :
    forall h, List.Mem h hits -> Not (h.1 = name) := by
  induction hits with
  | nil => intro _ m; cases m
  | cons h hs ih =>
    cases h with | mk x v =>
    have absent : seen hs name = false /\ Not (x = name) := by
      unfold seen at *
      cases eq : recent name hs <;> simp [recent,eq] at no
      exact .intro rfl (Ne.symm no)
    intro h m
    cases m with
    | head => exact absent.2
    | tail _ m => exact ih absent.1 h m

theorem accepted {args : List Arg} (leaf : c.children = []) (parse : Parsed (options c) args [] r)
    (ok : finish c r = none) : Invocation c args ([],r) := by
  have no : page r.hits = none := by
    cases eq : page r.hits with
    | none => rfl
    | some x => simp [finish,eq] at ok
  have flags := noPage no
  have ordinary : r.hits.any (fun h => Command.isDisplay h.1) = false := by
    apply Bool.eq_false_iff.mpr
    intro h
    let .intro x (.intro mem d) := List.any_eq_true.mp h
    simp [Command.isDisplay,unseen flags.1 x mem,unseen flags.2 x mem] at d
  simp [finish,no] at ok
  split at ok
  . contradiction
  rename_i enough
  split at ok
  . contradiction
  rename_i limit
  exact .leaf leaf parse ordinary (by omega) (by cases eq : c.unlimited <;> simp_all)

theorem GuaranteeUsing.total {run : EntryCase -> Prop} (proof : GuaranteeUsing run c k) (leaf : c.children = []) (size : Sized argv) :
    (exists r, Invocation c argv.words ([],r)) \/
    (exists i z, ExecutesUsing run c k argv i z) := by
  rcases outcomes (options c) argv.words with ok | bad
  . let .intro r parse := ok
    cases h : finish c r with
    | none => exact .inl (.intro _ (accepted leaf parse h))
    | some z => exact .inr (.intro _ (.intro z (proof.parsed _ _ _ size parse h)))
  let .intro f rejected := bad
  let .intro o (.intro _ (.intro _ run)) := proof.rejected argv f size rejected
  exact .inr (.intro _ (.intro _ run))

theorem Guarantee.total (proof : Guarantee p c k) (leaf : c.children = []) (size : Sized argv) :
    (exists r, Invocation c argv.words ([],r)) \/
    (exists i z, Executes p c k argv i z) :=
  GuaranteeUsing.total proof leaf size

end Gnosis.Verifier.Cli.OptionCode.Exit
