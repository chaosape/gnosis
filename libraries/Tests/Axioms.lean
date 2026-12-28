import Lean.Elab.Command
import Libraries

#print axioms Gnosis.Libraries.Api.Body.positive
#print axioms Gnosis.Libraries.Api.Program.accepted
#print axioms Gnosis.Libraries.Api.Run.derive
#print axioms Gnosis.Libraries.Api.forward
#print axioms Gnosis.Libraries.Api.World.atUnit
#print axioms Gnosis.Libraries.Api.World.meaning
#print axioms Gnosis.Libraries.Api.adequateMode
#print axioms Gnosis.Libraries.Api.inverse
#print axioms Gnosis.Libraries.Api.adequate
#print axioms Gnosis.Libraries.Api.Run.map
#print axioms Gnosis.Libraries.Api.transport
#print axioms Gnosis.Libraries.Api.linkLeft
#print axioms Gnosis.Libraries.Api.linkRight
#print axioms Gnosis.Libraries.Api.World.withClaims
#print axioms Gnosis.Libraries.Api.World.tokenConsequence
#print axioms Gnosis.Libraries.Api.Store.pcm
#print axioms Gnosis.Libraries.Api.Store.exclusive
#print axioms Gnosis.Libraries.Api.Store.noCopy
#print axioms Gnosis.Libraries.Api.Store.noDiscard
#print axioms Gnosis.Libraries.Api.localStep
#print axioms Gnosis.Libraries.Api.frame
#print axioms Gnosis.Libraries.Api.guarded_iff
#print axioms Gnosis.Libraries.Api.guardedFrame
#print axioms Gnosis.Libraries.Api.framePath
#print axioms Gnosis.Libraries.Services.take_iff
#print axioms Gnosis.Libraries.Services.append_iff
#print axioms Gnosis.Libraries.Services.lookup_rule
#print axioms Gnosis.Libraries.Services.updateValue_rule
#print axioms Gnosis.Libraries.Services.updateNext_rule
#print axioms Gnosis.Libraries.Services.remove_rule
#print axioms Gnosis.Libraries.Services.openShape
#print axioms Gnosis.Libraries.Services.allocShape
#print axioms Gnosis.Libraries.Services.drawShape
#print axioms Gnosis.Libraries.Services.storeValueShape
#print axioms Gnosis.Libraries.Services.storeNextShape
#print axioms Gnosis.Libraries.Services.loadValueShape
#print axioms Gnosis.Libraries.Services.loadNextShape
#print axioms Gnosis.Libraries.Services.releaseShape
#print axioms Gnosis.Libraries.Services.closeShape
#print axioms Gnosis.Libraries.Services.writeShape
#print axioms Gnosis.Libraries.Services.dispatch
#print axioms Gnosis.Libraries.Services.trace_nil
#print axioms Gnosis.Libraries.Services.trace_cons

open Lean in
#eval show Lean.CoreM Unit from do
  let check := fun (allowed : List Name) (names : List Name) => do
    for name in names do
      let deps <- Lean.collectAxioms name
      for dep in deps.toList do
        unless allowed.contains dep do
          throwError "unexpected axiom {dep} in {name}"
  check [``propext]
    [``Gnosis.Libraries.Api.Body.positive,
     ``Gnosis.Libraries.Api.Program.accepted,
     ``Gnosis.Libraries.Api.Store.exclusive]
  check [``propext, ``Quot.sound]
    [``Gnosis.Libraries.Api.Run.derive,
     ``Gnosis.Libraries.Api.forward,
     ``Gnosis.Libraries.Api.World.atUnit,
     ``Gnosis.Libraries.Api.World.tokenConsequence,
     ``Gnosis.Libraries.Api.Store.pcm,
     ``Gnosis.Libraries.Api.Store.noCopy,
     ``Gnosis.Libraries.Api.Store.noDiscard,
     ``Gnosis.Libraries.Services.append_iff,
     ``Gnosis.Libraries.Services.lookup_rule,
     ``Gnosis.Libraries.Services.updateValue_rule,
     ``Gnosis.Libraries.Services.updateNext_rule,
     ``Gnosis.Libraries.Services.remove_rule,
     ``Gnosis.Libraries.Services.openShape,
     ``Gnosis.Libraries.Services.allocShape,
     ``Gnosis.Libraries.Services.storeValueShape,
     ``Gnosis.Libraries.Services.storeNextShape,
     ``Gnosis.Libraries.Services.loadValueShape,
     ``Gnosis.Libraries.Services.loadNextShape,
     ``Gnosis.Libraries.Services.releaseShape,
     ``Gnosis.Libraries.Services.writeShape,
     ``Gnosis.Libraries.Services.dispatch,
     ``Gnosis.Libraries.Services.trace_nil,
     ``Gnosis.Libraries.Services.trace_cons]
  check [``propext, ``Classical.choice, ``Quot.sound]
    [``Gnosis.Libraries.Api.World.meaning,
     ``Gnosis.Libraries.Api.adequateMode,
     ``Gnosis.Libraries.Api.inverse,
     ``Gnosis.Libraries.Api.adequate,
     ``Gnosis.Libraries.Api.transport,
     ``Gnosis.Libraries.Api.linkLeft,
     ``Gnosis.Libraries.Api.linkRight,
     ``Gnosis.Libraries.Api.World.withClaims,
     ``Gnosis.Libraries.Api.guarded_iff,
     ``Gnosis.Libraries.Api.guardedFrame,
     ``Gnosis.Libraries.Services.take_iff,
     ``Gnosis.Libraries.Services.drawShape,
     ``Gnosis.Libraries.Services.closeShape]
  check []
    [``Gnosis.Libraries.Api.Run.map,
     ``Gnosis.Libraries.Api.localStep,
     ``Gnosis.Libraries.Api.frame,
     ``Gnosis.Libraries.Api.framePath]
  logInfo "Checked logical API axiom bounds."
