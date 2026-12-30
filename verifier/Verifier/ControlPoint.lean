import Verifier.StreamControl

/-! The point of a control path pairs the full result or local
environment with the complete remaining schedule. -/
namespace Gnosis.Verifier.Stream.Copy.Joint
open Gnosis.Language Gnosis.Language.ProgramLogic Gnosis.Libraries

def result : Stack -> Object.Data
  | .continued env => Object.taggedCode 0 (envCode env.locals)
  | .returned v => Object.taggedCode 1 (valueCode v)
  | .saved env inner => Object.taggedCode 2 (.fork (envCode env.locals) (result inner))

def point (x : Point) : Object.Data := .fork (result x.1) (Embedded.calls x.2)

private theorem result_inj {a b} (h : result a = result b) : a = b := by
  induction a generalizing b <;> cases b <;> simp [result, Object.taggedCode, ProgramMachine.tagEq] at h
  . exact congrArg _ (env_injective h)
  . exact congrArg _ (value_injective h)
  . rename_i env inner ih e next
    rw [env_injective h.1, ih h.2]

theorem point_injective : _root_.Function.Injective point := by
  intro x y eq
  let .intro a b := Object.Data.fork.inj eq
  exact Prod.ext (result_inj a) (ApiCode.list_injective Primitive.call_injective b)

end Gnosis.Verifier.Stream.Copy.Joint
