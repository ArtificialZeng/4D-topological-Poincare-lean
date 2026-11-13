import R34R2Sanity
import Lean

/-! Throwing freeze, declaration-safety, axiom-closure and statement-shape audit. -/
open Lean Elab Command in
run_cmd do
  let root := "/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_thm51_rows34_r2"
  let check ← liftIO <| IO.Process.output {
    cmd := "/usr/bin/shasum", args := #["-a","256","-c",root ++ "/TARGET_FREEZE.sha256"], cwd := some root }
  unless check.exitCode == 0 do throwError "FREEZE_CHANGED {check.stdout} {check.stderr}"
  let manifest ← liftIO <| IO.FS.readFile (root ++ "/TARGET_FREEZE.sha256")
  for f in #["source/R34IntersectionDefs.lean","source/R34Row3R2.lean","source/R34Row4R2.lean"] do
    unless (manifest.splitOn f).length == 2 do throwError "FREEZE_ENTRY_COUNT {f}"
  let env := (← getEnv).setExporting false
  let modules : Array Name := #[`R34IntersectionDefs,`R34Row3R2,`R34Row4R2,`R34R2Sanity]
  let mut owned : Array Name := #[]
  let mut frozen : Array Name := #[]
  for m in modules do
    let mut found := false
    for i in [0:env.header.moduleNames.size] do
      if env.header.moduleNames[i]! == m then
        found := true
        let ns := env.header.moduleData[i]!.constNames
        if ns.isEmpty then throwError "EMPTY_OWNED_MODULE {m}"
        owned := owned ++ ns
        if m != `R34R2Sanity then frozen := frozen ++ ns
    unless found do throwError "MISSING_OWNED_MODULE {m}"
  let allowed : Array Name := #[`propext,`Classical.choice,`Quot.sound]
  for n in owned do
    let some ci := env.find? n | throwError "UNKNOWN_OWNED_CONSTANT {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "DISALLOWED_OWNED_DECLARATION {n}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut ax : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "UNKNOWN_CONSTANT_IN_CLOSURE {n}"
      if ci.isUnsafe || ci.isPartial then throwError "UNSAFE_OR_PARTIAL_CLOSURE {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "NONSTANDARD_AXIOM {n}"
        ax := ax.push n
      pending := pending ++ ci.type.getUsedConstants
      if let some value := ci.value? (allowOpaque := true) then pending := pending ++ value.getUsedConstants
      match ci with
      | .inductInfo v => pending := pending ++ v.ctors.toArray
      | .recInfo v =>
        for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
      | _ => pure ()
  unless ax.size == 3 do throwError "EXPECTED_STD3 {ax}"
  let ns := `Poincare4D.Thm51Rows34.R2
  let targets : Array Name := #[`secondMeridianNullTarget,`lowSpinePi1Target,`torusOffTarget,
    `row3OutputTarget,`torusTransverseOnceTarget,`torusCompressionBridgeTarget,`row3AlgebraicDualTarget,
    `visibleInfiniteBridgeTarget,`terminalReductionTarget,`basedContainmentNoLinkingTarget,`theorem41Target,`theorem42Target,
    `theorem43Target,`theorem44Target,`embeddedShadowTarget,`cleanCollarTarget,
    `rootNormalizationTarget,`connectedExteriorNormalizationTarget]
  for short in targets do
    let n := ns ++ short
    let some (.defnInfo v) := env.find? n | throwError "TARGET_NOT_DEFINITION {n}"
    let mut t := v.type
    while t.isForall do t := t.bindingBody!
    unless t.isProp do throwError "TARGET_NOT_PROP_VALUED {n}"
    for o in frozen do
      let some ci := env.find? o | throwError "UNKNOWN_FROZEN_CONSTANT {o}"
      if ci.isTheorem && ci.type.getUsedConstants.contains n then
        throwError "FROZEN_TARGET_PRODUCER {o} {n}"
  for o in frozen do
    if o.toString.endsWith "Target" && o.getPrefix == ns then
      unless targets.contains (o.replacePrefix ns .anonymous) do throwError "UNLISTED_TARGET {o}"
  for short in #[`theorem41Target,`theorem42Target,`theorem43Target,`theorem44Target,
      `cleanCollarTarget,`embeddedShadowTarget,`basedContainmentNoLinkingTarget] do
    let some ci := env.find? (ns ++ short) | throwError "MISSING_CONSUMER {short}"
    let some v := ci.value? | throwError "MISSING_CONSUMER_BODY {short}"
    for dep in #[ns ++ `BlockPin,`Poincare4D.PlacementContractR3.GeometricTower] do
      unless v.getUsedConstants.contains dep do throwError "MISSING_CONSUMER_INPUT {short} {dep}"
  for (short,deps) in #[
      (`intersectionDerivative, #[`fderiv,`ContinuousLinearMap.coprod]),
      (`intersectionSign, #[`LinearMap.det]),
      (`groupRingPairing, #[ns ++ `intersectionLabel,ns ++ `intersectionSign,`MonoidAlgebra.single]),
      (`intersectionLabel, #[`FundamentalGroup.fromPath,ns ++ `BasedSurface.toPoint]),
      (`theorem42Target, #[ns ++ `BasedImageContainment]),
      (`cleanCollarTarget, #[ns ++ `ImmersedCleanCollar])] do
    let some ci := env.find? (ns ++ short) | throwError "MISSING_DEFINITION {short}"
    let some v := ci.value? | throwError "MISSING_BODY {short}"
    for dep in deps do
      unless v.getUsedConstants.contains dep do throwError "MISSING_SEMANTIC_DEPENDENCY {short} {dep}"
  for (short,deps) in #[
      (`Row3AlgebraicDualOutput.mk, #[ns ++ `groupRingPairing,`Poincare4D.Thm51Rows34.TorusCompression.sphere]),
      (`ImmersedCleanCollar.mk, #[ns ++ `AnnulusUnionNegligible,ns ++ `TransverseSingleOn,ns ++ `CorrectedAnnulus,ns ++ `RootChartsCompatible])] do
    let some ci := env.find? (ns ++ short) | throwError "MISSING_RECORD_CONSTRUCTOR {short}"
    for dep in deps do
      unless ci.type.getUsedConstants.contains dep do throwError "MISSING_RECORD_FIELD_DEPENDENCY {short} {dep}"
  liftIO <| IO.println s!"R34_R2_AUDIT_PASS owned={owned.size} closure={seen.size} targets={targets.size} axioms={ax}"
  liftIO <| IO.println "STATEMENTS_ONLY; DEEP_TARGETS_OPEN; ORIGINAL_POINCARE_INCOMPLETE"
