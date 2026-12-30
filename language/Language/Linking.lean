import Language.ML

/-! Static resolution of a qualified function. Fill call sites in the
client only. A provider cannot resolve its own missing definitions. -/
namespace Gnosis.Language.Linking

def fill (t : Target) (body : Stmt) : Stmt -> Stmt
  | .invoke u a b x f k =>
    .invoke u a b x (if u = t /\ f = .unresolved then body else f) (fill t body k)
  | .bind x e k => .bind x e (fill t body k)
  | .local x ty e k => .local x ty e (fill t body k)
  | .effect e k => .effect e (fill t body k)
  | .seq a b => .seq (fill t body a) (fill t body b)
  | .ite e a b => .ite e (fill t body a) (fill t body b)
  | .whileDo e a b => .whileDo e (fill t body a) (fill t body b)
  | s => s

def install (t : Target) (body : Stmt) (f : Function) : Function :=
  {f with body := fill t body f.body}

def link (p : Program) (t : Target) (body : Stmt) : Program :=
  {p with functions := p.functions.map (install t body) ++ [.mk t.name t.params .i32 body]}

theorem lookup {p : Program} {name : String} {f : Function}
    (h : lookupFunction p name = some f) (t : Target) (body : Stmt) :
    lookupFunction (link p t body) name = some (install t body f) := by
  unfold lookupFunction link
  unfold lookupFunction at h
  simp only [List.find?_append, List.find?_map, Function.comp_def, install, h]
  <;> rfl

end Gnosis.Language.Linking
