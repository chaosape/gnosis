import Verifier.FileCommand

/-! Compare two decoded programs under the same reference option semantics.
Their initial argument reads can differ. Compare all modeled buffer and
output outcomes of the full traces, including those initial reads. -/
namespace Gnosis.Verifier.FileProof.Reader
open Gnosis.Compiler.Machine Gnosis.Verifier.Stream
open Gnosis.Verifier.Cli (Arg Grammar policy Parsed walk)
open Gnosis.Verifier.Cli.OptionCode.Paths (Matches flags)
open Scan.Paths (Plan)
open Symbolic (Family Domain Every)

variable {l : Leaf} {args : List Arg} {a b : Command}

theorem Match.same (ma : Match l args a) (mb : Match l args b) :
    a.view = b.view /\ a.result = b.result := by
  have ext : forall v w : Gnosis.Libraries.Arguments.View, v.words = w.words -> v = w := by
    intro v w h
    cases v; cases w; cases h; rfl
  exact .intro (ext _ _ (ma.1.trans mb.1.symm))
    (congrArg Prod.snd (Option.some.inj (ma.2.2.symm.trans mb.2.2)))

theorem Match.parsed (ma : Match l args a) : Parsed l.opts args [] a.result := by
  have h := ma.2.2
  simp only [Leaf.grammar, Grammar.run] at h
  cases run : walk policy l.opts args [] with
  | none => rw [run] at h; contradiction
  | some r =>
    rw [run] at h
    simp only [Option.filter] at h
    split at h
    . cases h; exact Gnosis.Verifier.Cli.sound run
    . contradiction

def SameServices (a b : Command) (calls : Calls) (limit : Nat) :=
  (exists u d, ServiceTrace.Linked a.view limit (a.probes ++ calls) u d) /\
  forall u d, ServiceTrace.Linked a.view limit (a.probes ++ calls) u d <->
    ServiceTrace.Linked b.view limit (b.probes ++ calls) u d

def Together (ir other : String) (s : Scan.Spec) (p : Plan) (f : Family)
    (d : Domain) (active : List String) (a b : Command) :=
  forall (choose : String -> Bool) err cs xs, Scan.Reads p.channel.input cs xs err ->
    xs.length < 2^63 ->
    let extra := d.tags ++ f.choices.filter choose
    let actual := Scan.Paths.row p s f a.view a.result active extra err xs cs
    Runs ir a actual.calls actual.status /\ Runs other b actual.calls actual.status /\
    forall limit, p.channel.input.capacity <= limit ->
      (err = true -> Scan.Canonical p.channel.input cs) -> SameServices a b actual.calls limit

variable {ir other : String} {s : Scan.Spec} {p : Plan} {f : Family} {d : Domain}
  {active : List String}

theorem together (ma : Match l args a) (mb : Match l args b)
    (left : Satisfies ir s p f d active a) (right : Satisfies other s p f d active b) :
    Together ir other s p f d active a b := by
  intro choose err cs xs reads size
  have same := ma.same mb
  have h := left choose err cs xs reads size
  have r := right choose err cs xs reads size
  dsimp only at r
  rw [<- same.1, <- same.2] at r
  refine .intro h.1 (.intro r.1 ?_)
  intro limit room canonical
  have complete := (h.2.2.2 limit room canonical).2.2
  have first := complete a.probes a.checked
  have second := complete b.probes (by rw [same.1]; exact b.checked)
  refine .intro first.1 ?_
  intro u out
  rw [<- same.1]
  exact (first.2.1 u out).trans (second.2.1 u out).symm

def Equivalent (ir other : String) (s : Scan.Spec) (p : Plan) (l : Leaf)
    (f : Family) : Query -> Prop
  | .combinations =>
    Every f.domains fun d => Every (Symbolic.subsets p.switches) fun active =>
      Every (examples l d active) fun args =>
        exists a b, Match l args a /\ Match l args b /\ Parsed l.opts args [] a.result /\
          flags l.opts a.result = active /\ Together ir other s p f d active a b
  | .input args =>
    exists a b, Match l args a /\ Match l args b /\ Parsed l.opts args [] a.result /\
      (exists d, List.Mem d f.domains /\ Matches d a.result) /\
      Every f.domains fun d => Matches d a.result ->
        Together ir other s p f d (flags l.opts a.result) a b

variable {spec cert alt : String} {q : Query}

theorem equivalent (left : Coverage ir s p l f q) (right : Coverage other s p l f q) :
    Equivalent ir other s p l f q := by
  cases q with
  | combinations =>
    intro d mem active hit args exampleArg
    let .intro a (.intro ma (.intro selected first)) := (left.2 d mem active hit).2 args exampleArg
    let .intro b (.intro mb (.intro _ second)) := (right.2 d mem active hit).2 args exampleArg
    exact .intro a (.intro b (.intro ma (.intro mb (.intro ma.parsed
      (.intro selected (together ma mb first.2.1 second.2.1))))))
  | input args =>
    let .intro a (.intro ma (.intro reach first)) := left
    let .intro b (.intro mb (.intro _ second)) := right
    refine .intro a (.intro b (.intro ma (.intro mb (.intro ma.parsed (.intro reach ?_)))))
    intro d mem matchesDomain
    have eq := (ma.same mb).2
    have h := (second d mem (by rw [<- eq]; exact matchesDomain)).2.1
    rw [<- eq] at h
    exact together ma mb (first d mem matchesDomain).2.1 h

theorem Commands.replacement (x : Commands spec ir cert q) (y : Commands spec other alt q)
    (eq : x.core.packet.claims.premises = y.core.packet.claims.premises) :
    Supported x.core (fun f => Claim ir x.core.contract.spec x.core.plan x.leaf q f /\
      Claim other x.core.contract.spec x.core.plan x.leaf q f /\
      Equivalent ir other x.core.contract.spec x.core.plan x.leaf f q) :=
  supportedOf (x.paired y eq) (fun _ h => .intro h.1 (.intro h.2 (equivalent h.1.2 h.2.2)))

end Gnosis.Verifier.FileProof.Reader
