import Lean
import I4UStage1R24
import I4UHalfCorePreserve
import I4UBandReflect
import I4UPairedSquareClass
import I4UInteriorDiskPush
import I4UHalfPrepRetract
import I4UPathSubdiv
import I4UDisk2Lift
import I4UDisk1Straighten
import I4UFrontierRelPi1
import I4UFrontierRelPi1Half
import I4UHalfPrepR2
import I4UHomotopicHalfArc

/-! Constant-level environment audit over all 13 `I4U*` modules.
Walks every constant (including `_private.*`) defined in every owned module and rejects:
1. any name ending in or containing `_unsafe_rec`,
2. `cinfo.isUnsafe` or `defnInfo` with `safety != .safe` (covers both `unsafe` and `partial`),
3. `opaqueInfo` or `axiomInfo`,
4. any `implemented_by` attribute (`Compiler.getImplementedBy?`),
5. any axiom outside `[propext, Classical.choice, Quot.sound]` via `Lean.collectAxioms`.
-/
open Lean

#eval show MetaM Unit from do
  let env ← getEnv
  let mods : List Name := [
    `I4UStage1R24, `I4UHalfCorePreserve, `I4UBandReflect, `I4UPairedSquareClass,
    `I4UInteriorDiskPush, `I4UHalfPrepRetract, `I4UPathSubdiv, `I4UDisk2Lift,
    `I4UDisk1Straighten, `I4UFrontierRelPi1, `I4UFrontierRelPi1Half,
    `I4UHalfPrepR2, `I4UHomotopicHalfArc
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
