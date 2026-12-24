import Lucifer.HigherOrder.ConversionSoundness
import Lucifer.HigherOrder.Confluence

namespace Lucifer.HigherOrder.Examples

/-- A unary list constructor. Other constructor
    symbols are nullary and interpreted as Unit. -/
def arity : Nat -> Nat
  | 1 => 1
  | _ => 0

def signature : Signature where
  arity := arity
  parameters := fun c => match c with | 0 => 1 | _ => 0
  constantType := fun c => match c with
    | 0 => .arrow (.param 0) (.param 0)
    | _ + 1 => .base 0

def nat : Ty signature.arity := .base 0
def list (A : Ty signature.arity) : Ty signature.arity := .con 1 (fun _ => A)

/-- Constant zero is polymorphic identity; successor-indexed constants are
    natural numerals. The signature is concrete and has a concrete model. -/
def model : Model signature where
  types.base := fun _ => Nat
  types.constructor := fun c args => match c with
    | 0 => Nat
    | 1 => List (args (.mk 0 (by decide)))
    | _ + 2 => Unit
  constant := fun c => match c with
    | 0 => fun _ x => x
    | n + 1 => fun _ => n

def emptyEnv : Environment model [] := fun v => nomatch v

def numeral {G} (n : Nat) : Term signature G nat := .const (S := signature) (n + 1) Fin.elim0
def identity {G} (A : Ty signature.arity) : Term signature G (.arrow A A) := .lam (.var .here)
def polymorphicIdentity {G} (A : Ty signature.arity) : Term signature G (.arrow A A) :=
  .const 0 (fun _ => A)

theorem numeralSeparation {m n : Nat} (different : Not (m = n)) :
    Not (Convert (numeral (G := []) m) (numeral n)) := by
  intro p
  exact different (p.sound model emptyEnv)

theorem identityNotConstant :
    Not (Convert (identity (G := []) nat) (.lam (numeral 0))) := by
  intro p
  have bad : (1 : Nat) = 0 := congrFun (p.sound model emptyEnv) (1 : Nat)
  cases bad

/-- Capturing the older variable would change a constant function into
    identity. The environment and argument below distinguish them. -/
theorem captureChangesMeaning :
    Not (Convert (S := signature) (G := [nat])
      (.lam (A := nat) (.var (.there .here))) (.lam (.var .here))) := by
  intro p
  have bad : (1 : Nat) = 0 := congrFun (p.sound model (emptyEnv.extend (A := nat) (1 : Nat))) (0 : Nat)
  cases bad

end Lucifer.HigherOrder.Examples
