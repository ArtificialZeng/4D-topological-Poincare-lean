import Lean
import I4VFrontierSplit
import I4VSideCollarHomotopy
import I4VChartMoveHomotopy
import I4VPathTransport
import I4VHalfBallHomotopy
import I4VJoinedTipsHomotopy
import I4VEndPrepareHomotopy
import I4VEndConnHomotopy
import I4VHomotopicArcSite
import I4VCloseI4

/-! Constant-level environment audit over all 10 `I4V*` modules. -/
open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mods : List Name := [
    `I4VFrontierSplit, `I4VSideCollarHomotopy, `I4VChartMoveHomotopy,
    `I4VPathTransport, `I4VHalfBallHomotopy, `I4VJoinedTipsHomotopy,
    `I4VEndPrepareHomotopy, `I4VEndConnHomotopy, `I4VHomotopicArcSite,
    `I4VCloseI4
  ]
  let allowedAxioms : List Name := [``propext, ``Classical.choice, ``Quot.sound]
  let mut bad : List String := []
  let mut totalConsts : Nat := 0
  for modName in mods do
    let some modIdx := env.getModuleIdx? modName
      | throwError s!"Module {modName} not found in environment"
    let modData := env.header.moduleData[modIdx.toNat]!
    for cname in modData.constNames do
      totalConsts := totalConsts + 1
      let s := cname.toString
      if s.endsWith "_unsafe_rec" || (s.splitOn "_unsafe_rec").length > 1 then
        bad := bad.concat s!"UNSAFE_REC in {modName}: {cname}"
      if let some cinfo := env.find? cname then
        if cinfo.isUnsafe then
          bad := bad.concat s!"IS_UNSAFE in {modName}: {cname}"
        if (Compiler.getImplementedBy? env cname).isSome then
          bad := bad.concat s!"IMPLEMENTED_BY in {modName}: {cname}"
        match cinfo with
        | .defnInfo v =>
          if v.safety != .safe then
            bad := bad.concat s!"NON_SAFE_DEF ({repr v.safety}) in {modName}: {cname}"
        | .opaqueInfo _ =>
          bad := bad.concat s!"OPAQUE in {modName}: {cname}"
        | .axiomInfo _ =>
          bad := bad.concat s!"AXIOM in {modName}: {cname}"
        | _ => pure ()
        let axioms ← Lean.collectAxioms cname
        for ax in axioms do
          if !allowedAxioms.contains ax then
            bad := bad.concat s!"NONSTANDARD_AXIOM in {modName} ({cname}): {ax}"
  IO.println s!"Checked {mods.length} modules, {totalConsts} constants total."
  if bad.isEmpty then
    IO.println "AUDIT_CONSTANTS_CLEAN: 0 violations"
  else
    for msg in bad do
      IO.println s!"VIOLATION: {msg}"
    throwError s!"AUDIT_CONSTANTS_FAILED: {bad.length} violation(s)"
