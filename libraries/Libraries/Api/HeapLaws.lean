import Libraries.Api.ServiceLaws

namespace Gnosis.Libraries.Services
open Api Object

def quad (h k a b : Data) : Data := .fork h (.fork k (.fork a b))

theorem lookup_rule (h k a : Data) :
    Holds program lookupSlot (triple h k a) <->
      (exists rest, h = .fork (.fork k a) rest) \/
      exists key v rest, h = .fork (.fork key v) rest /\
        Holds program lookupSlot (triple rest k a) := by
  change Run program (single _) lookupBody <-> _
  simp [lookupBody, exists4, exists6, Run.test, Run.pair, Run.existsValue, Run.choice,
    Run.unit, Run.invoke, fork, pair, cons, pack3, Expr.get, v0, v1, v2, v3, v4, v5, v6,
    Api.bind, single, triple, and_assoc]

theorem updateValue_rule (h k a b : Data) :
    Holds program updateValueSlot (quad h k a b) <->
      (exists rest, h = .fork (.fork k .leaf) rest /\
        b = .fork (.fork k (.fork .leaf a)) rest) \/
      exists key v rest tail, h = .fork (.fork key v) rest /\
        b = .fork (.fork key v) tail /\ Holds program updateValueSlot (quad rest k a tail) := by
  change Run program (single _) updateValueBody <-> _
  simp [updateValueBody, exists5, exists8, Run.test, Run.pair, Run.existsValue, Run.choice,
    Run.invoke, rawNode, valueNode, leaf, fork, pair, cons, pack4, quad, Expr.get, v0, v1,
    v2, v3, v4, v5, v6, v7, v8, Api.bind, single, and_assoc]

theorem updateNext_rule (h k a b : Data) :
    Holds program updateNextSlot (quad h k a b) <->
      (exists v rest, h = .fork (.fork k (.fork .leaf v)) rest /\
        b = .fork (.fork k (.fork (.fork .leaf .leaf) (.fork v a))) rest) \/
      exists key v rest tail, h = .fork (.fork key v) rest /\
        b = .fork (.fork key v) tail /\ Holds program updateNextSlot (quad rest k a tail) := by
  change Run program (single _) updateNextBody <-> _
  simp [updateNextBody, exists6, exists8, Run.test, Run.pair, Run.existsValue, Run.choice,
    Run.invoke, valueNode, readyNode, leaf, fork, pair, cons, pack4, quad, Expr.get, v0, v1,
    v2, v3, v4, v5, v6, v7, v8, Api.bind, single, and_assoc]

theorem remove_rule (h k b : Data) :
    Holds program removeSlot (triple h k b) <->
      (exists v, h = .fork (.fork k v) b) \/
      exists key v rest tail, h = .fork (.fork key v) rest /\
        b = .fork (.fork key v) tail /\ Holds program removeSlot (triple rest k tail) := by
  change Run program (single _) removeBody <-> _
  simp [removeBody, exists5, exists7, Run.test, Run.pair, Run.existsValue, Run.choice,
    Run.invoke, fork, pair, cons, pack3, Expr.get, v0, v1, v2, v3, v4, v5, v6, v7, Api.bind,
    single, triple, and_assoc]

end Gnosis.Libraries.Services
