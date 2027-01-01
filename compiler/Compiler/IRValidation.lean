import Compiler.IRReader

/-! Check identifiers and types after reading the file. A value must
come from the current segment. The only values carried across labels
are in private slots declared in the function entry. -/
namespace Gnosis.Compiler.Machine.IR
open Gnosis.Language

abbrev Defs := List (Prod Nat Ty)
def Line.defines : Line -> Option (Prod Nat Ty)
  | .assign (some i) c => some (i,c.result)
  | .call _ _ _ _ i => some (i,.i32)
  | _ => none

def Line.access : Line -> Option Slot
  | .assign _ (.load s) | .store s _ | .parameter s _ => some s
  | _ => none

def Line.operands : Line -> Args
  | .assign _ (.op op a b) => [(op.args.1,a),(op.args.2,b)]
  | .assign _ (.service _ _ xs) => xs
  | .store s v => [(s.2,v)]
  | .call _ true a b _ => [(.i64,a),(.i64,b)]
  | .call _ false a b _ => [(.i32,a),(.unit,b)]
  | .ret t a => [(t,a)]
  | .branch a .. => [(.bool,a)]
  | _ => []

def Line.labelId : Line -> Option Nat
  | .label n => some n
  | _ => none

def Line.targets : Line -> List Nat
  | .jump n => [n]
  | .branch _ a b => [a,b]
  | _ => []

def Line.closes : Line -> Bool
  | .jump .. | .branch .. | .ret .. => true
  | _ => false

def binding (ds : Defs) (l : Line) : Defs :=
  match l with
  | .assign (some n) c => (n,c.result) :: ds
  | .assign none _ => ds
  | .call _ _ _ _ n => [(n,.i32)]
  | _ => []

def accepts (ds : Defs) (t : Ty) : Atom -> Bool
  | .imm w => match t,w with
    | .unit,.void | .bool,.bit _ | .i32,.w32 _ | .i64,.w64 _ | .ptr,.ptr 0 => true
    | _, _ => false
  | .reg i => ds.contains (i,t)

def compatibleWith (api : List Signature) (m : Module) (f : Proc) (l : Line) : Bool :=
  match l with
  | .assign dst (.service name result args) =>
    dst.isNone == (result == .unit) &&
      decide (Membership.mem api (Signature.mk name result (args.map Prod.fst)))
  | .assign dst c => dst.isNone == (c.result == .unit)
  | .call name binary _ _ _ => m.any (fun g =>
    g.name == name && g.result == .i32 && g.args == (if binary then [.i64,.i64] else [.i32]))
  | .parameter s n => f.args[n]? == some s.2
  | .ret t _ => f.result == t
  | _ => true

def scopeWith (api : List Signature) (m : Module) (f : Proc) (ds : Defs) (closed : Bool) : List Line -> Bool
  | [] => closed
  | l :: ls =>
    closed == l.labelId.isSome && compatibleWith api m f l &&
      (l.access.all fun s => f.layout.slots.contains s) &&
      (l.operands.all fun a => accepts ds a.1 a.2) &&
      scopeWith api m f (binding ds l) l.closes ls

def registerName (i : Nat) := "%t" ++ toString i
def names (f : Proc) :=
  (f.layout.slots.map Prod.fst) ++
  ((f.layout.code.filterMap Line.defines).map fun d => registerName d.1)

def validWith (api : List Signature) (m : Module) (f : Proc) :=
  let labels := f.layout.code.filterMap Line.labelId
  decide (names f).Nodup && decide labels.Nodup &&
    (f.layout.code.flatMap Line.targets).all labels.contains &&
    scopeWith api m f [] false f.layout.code

abbrev compatible := compatibleWith services
abbrev scope := scopeWith services
abbrev valid := validWith services

def decodeWith (api : List Signature) (text : String) : Option Module :=
  match Reader.readWith api text with
  | none => none
  | some m => if m.all (validWith api m) then some m else none

abbrev decode := decodeWith services

theorem validatedWith {api : List Signature} {text : String} {m : Module}
    (h : decodeWith api text = some m) :
    Reader.readWith api text = some m /\ forall f, List.Mem f m -> validWith api m f := by
  unfold decodeWith at h
  generalize Reader.readWith api text = opt at *
  cases opt with
  | none => contradiction
  | some fs =>
    change (if fs.all (validWith api fs) then some fs else none) = some m at h
    split at h
    . rename_i ok
      cases h
      exact .intro rfl (List.all_eq_true.mp ok)
    contradiction

theorem validated {text : String} {m : Module} (h : decode text = some m) :
    Reader.read text = some m /\ forall f, List.Mem f m -> valid m f :=
  validatedWith h

end Gnosis.Compiler.Machine.IR
