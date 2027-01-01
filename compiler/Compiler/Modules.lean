import Compiler.LLVM
import Language.Linking

/-! Separate emission for a monomorphic import. Equality
here concerns the actual generated definition texts. It makes no claim
about LLVM execution or native object files. -/
namespace Gnosis.Compiler
open Gnosis.Language

theorem genStmt_fill (t : Target) (f s : Stmt) (locals : List (Prod String Local)) :
    genStmt locals (Linking.fill t f s) = genStmt locals s := by
  induction s generalizing locals <;> simp only [Linking.fill, genStmt, *]

theorem genFunction_install (t : Target) (f : Stmt) (fn : Function) :
    genFunction (Linking.install t f fn) = genFunction fn := by
  simp only [genFunction, Linking.install, genStmt_fill]

theorem definitions_install (t : Target) (f : Stmt) (fs : List Function) :
    definitions (fs.map (Linking.install t f)) = definitions fs := by
  induction fs with
  | nil => rfl
  | cons a as ih => simp only [List.map, definitions, genFunction_install, ih]

theorem definitions_append {xs ys : List Function} {a b : String}
    (left : definitions xs = .ok a) (right : definitions ys = .ok b) :
    definitions (xs ++ ys) = .ok (a ++ b) := by
  induction xs generalizing a with
  | nil => simp [definitions] at left; subst a; simpa using right
  | cons x xs ih =>
    cases eq : genFunction x with
    | error => simp [definitions, eq, bind, Except.bind] at left
    | ok fn =>
      cases more : definitions xs with
      | error => simp [definitions, eq, more, bind, Except.bind] at left
      | ok text =>
        simp [definitions, eq, more, bind, Except.bind, pure, Except.pure] at left
        subst a
        simp [definitions, eq, ih more, bind, Except.bind, pure, Except.pure, String.append_assoc]

def declaration (t : Target) : String :=
  "declare i32 @" ++ symbol t.name ++ (if t.second.isSome then "(i64, i64)\n" else "(i32)\n")

def callerIR (t : Target) (text : String) := moduleHeader ++ declaration t ++ text
def writerIR (text : String) := moduleHeader ++ text

def exportFunction (t : Target) (f : Stmt) := Function.mk t.name t.params .i32 f

theorem separate {p : Program} {t : Target} {body : Stmt} {left right : String}
    (ok : validate (Linking.link p t body) = .ok ())
    (caller : definitions p.functions = .ok left)
    (writer : definitions [exportFunction t body] = .ok right) :
    compileProgram (Linking.link p t body) = .ok (moduleHeader ++ (left ++ right)) := by
  have same := (definitions_install t body p.functions).trans caller
  have all : definitions (Linking.link p t body).functions = .ok (left ++ right) :=
    definitions_append same writer
  rw [compileProgram, ok, all]
  rfl

end Gnosis.Compiler
