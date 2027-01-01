import Prover.Contracts

/-! A reusable R proof obligation for applying an inductive summary in
a calling context. The client must justify both implications and all
three premises at their actual meanings. No new R rule is assumed. -/
namespace Gnosis.Prover.Reasoning.LoopRule

def symbols := ["input", "step", "exit", "summary", "result"]

def obligation : Export :=
  .mk "loop" (.atom 4)
    [("input", .atom 0), ("step", .atom 1), ("exit", .atom 2),
     ("induct", .arrow (.both (.atom 1) (.atom 2)) (.atom 3)),
     ("frame", .arrow (.atom 0) (.arrow (.atom 3) (.atom 4)))]

def direct : Term :=
  .mp (.mp (.use "frame" []) (.use "input" []))
    (.mp (.use "induct" []) (.pair (.use "step" []) (.use "exit" [])))

def submission (t : Term) : Submission := .mk [] [("loop", t)]

abbrev Proof (t : Term) := Evidence obligation [] (submission t)

def check (t : Term) : Except String (Proof t) :=
  replay "induction" obligation [] (submission t)

/-- Interpret one replayed proof at arbitrary premises. The induction
and frame implications are proved by the caller for each instance. -/
theorem apply {t : Term} (cert : Proof t) {Input Step Exit Summary Result : Prop}
    (input : Input) (step : Step) (stop : Exit)
    (induction : Step -> Exit -> Summary) (frame : Input -> Summary -> Result) : Result :=
  cert.replay.sound (fun
    | 0 => Input
    | 1 => Step
    | 2 => Exit
    | 3 => Summary
    | 4 => Result
    | _ => False) input step stop (fun p => induction p.1 p.2) frame

end Gnosis.Prover.Reasoning.LoopRule
