import Verifier.OptionArgumentPaths

/-! Each coverage claim must have a real admitted vector. A generated
candidate is only a hint. The reference grammar checks the candidate,
the exact operand domain, the active flags and the size bounds. -/
namespace Gnosis.Verifier.Cli.OptionCode.Paths
open Gnosis.Language
open Gnosis.Libraries.Arguments (View)
open Gnosis.Verifier.Stream.Symbolic (Domain)
open Gnosis.Language.Cli (Command)

def Populated (spec : String) (cmd : Command) (domain : Domain) (active : List String) :=
  exists (argv : View) (path : List String) (r : Result), Sized argv /\ Grammar.Admits spec argv.words (path,r) /\
    Matches domain r /\ flags (options cmd) r = active

def Reachable (spec : String) (cmd : Command) (f : Stream.Symbolic.Family) :=
  f.domains.isEmpty = false /\ Stream.Symbolic.Every f.domains fun domain =>
    Stream.Symbolic.Every (Stream.Symbolic.subsets (keys (options cmd))) (Populated spec cmd domain)

private def propose (cmd : Command) (domain : Domain) (active : List String) : List Arg :=
  let switches := active.flatMap fun key =>
    let word := ("--" ++ key).toUTF8.data.toList
    if (options cmd).any (fun d => d.long == key && d.required)
      then [word, [120]] else [word]
  let count := domain.count.getD cmd.minimum
  switches ++ [[45,45]] ++ List.replicate count (domain.first.getD [])

def candidate (spec : String) (cmd : Command) (ok : Grammar.Reviewed spec (some cmd))
    (domain : Domain) (active : List String) :
    Except String (PLift (Populated spec cmd domain active)) := do
  let args := propose cmd domain active
  if clean : args.all (fun a => !a.contains 0) then
    let argv := View.mk args (by
      intro w hit
      have h := List.all_eq_true.mp clean w hit
      simp at h; exact h)
    if size : args.length + 1 < 2^31 /\ args.all (fun w => decide (w.length + 2 < 2^63)) then
      match hit : Grammar.run policy (Grammar.project cmd) args with
      | none => throw s!"no admitted argument vector for flags {active} and the specified operands"
      | some (path,r) =>
        if exactMatch : (domain.count = none \/ domain.count = some r.operands.length) /\
            (domain.first = none \/ r.operands.head? = domain.first) /\
            flags (options cmd) r = active then
          return .up (by
            refine .intro argv (.intro path (.intro r (.intro (.intro size.1 ?_)
              (.intro (.intro (Grammar.project cmd) (.intro ok hit))
                (.intro (.intro exactMatch.1 ?_) exactMatch.2.2)))))
            . intro w m; exact of_decide_eq_true (List.all_eq_true.mp size.2 w m)
            intro word h
            rcases exactMatch.2.1 with none | same
            . rw [none] at h; contradiction
            exact same.trans h)
        throw "reference parse missed the required operand or flag case"
  throw "invalid path witness"

def inhabit (spec : String) (cmd : Command) (ok : Grammar.Reviewed spec (some cmd))
    (f : Stream.Symbolic.Family) : Except String (PLift (Reachable spec cmd f)) := do
  if nonempty : f.domains.isEmpty = false then
    let .up all <- Stream.Symbolic.checkAll (fun d =>
      Stream.Symbolic.checkAll (candidate spec cmd ok d)
        (Stream.Symbolic.subsets (keys (options cmd)))) f.domains
    return .up (.intro nonempty all)
  throw "empty path domain"

end Gnosis.Verifier.Cli.OptionCode.Paths
