import GPLGlobalResult
import Lean

open Lean Elab Command in
run_cmd do
  let ns := `Poincare4D.GPL.Global
  let gpl := `Poincare4D.GPL
  let env := (← getEnv).setExporting false
  let modules := #[`GPLJointPlanStatements, `GPLScheduledFrames, `GPLScheduledSmooth,
    `GPLJointCoveredPlan, `GPLCompositeChartSmall, `GPLFiniteNativeHits, `GPLGlobalResult]
  let mut owned : Array Name := #[]
  for m in modules do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"GPL_JOINT_MODULE {m} OWNED {names.size}"
  let bound (n m : Name) : CommandElabM Unit := do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do
      throwError "Wrong source module for {n}"
  for (n, m) in #[
      (ns ++ `Problem, `GPLGlobalStatements),
      (ns ++ `Result, `GPLGlobalStatements),
      (ns ++ `globalDiskTransversalityTarget, `GPLGlobalStatements),
      (ns ++ `originalIncidenceCover_holds, `GPLOriginalIncidenceCover),
      (ns ++ `originalIncidenceCores_holds, `GPLCompactIncidenceCores),
      (ns ++ `CoveredPlanFrame, `GPLCoveredPlanTrace),
      (ns ++ `CoveredPlanTrace.frames, `GPLCoveredPlanTrace),
      (ns ++ `CoveredPlanTrace.frames_ambient, `GPLFiniteCoveredPlan),
      (ns ++ `CoveredPlanTrace.frames_native, `GPLFiniteCoveredPlan),
      (ns ++ `FiniteCoveredPlanOutcome.literal_terminal, `GPLFiniteCoveredPlan),
      (ns ++ `finiteCoveredPlan_holds, `GPLFiniteCoveredPlan),
      (ns ++ `transition_smooth_at, `GPLPaste),
      (ns ++ `invariant_of_fixed_compl, `GPLGlobalLift),
      (ns ++ `native_eq_of_ambient_eq, `GPLCarrier),
      (ns ++ `MarkedWindowRefresh.point, `GPLFixedCapturePlan),
      (`Poincare4D.Thm51Rows34.R2.TransverseAt.determinant_ne, `R34IntersectionDefs),
      (`Poincare4D.Thm51Rows34.R2.ImmersedSurface.smooth, `R34IntersectionDefs),
      (gpl ++ `derivative_injective_of_det_ne, `GPLRegular),
      (gpl ++ `det_ne_of_injective, `GPLDiskRegular),
      (gpl ++ `finiteIncidence_native, `GPLIncidence)] do
    bound n m

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let root := ns ++ `globalDiskTransversality_holds
  let joint := ns ++ `jointCoveredPlan_holds
  let hits := ns ++ `finiteNativeHits_holds
  let exactTarget (n p module : Name) (inputs : Nat) : CommandElabM Unit := do
    bound n module
    let some ci := env.find? n | throwError "Missing proof {n}"
    let some ti := env.find? p | throwError "Missing target {p}"
    let levels := ci.levelParams.map Level.param
    unless levels.length == ti.levelParams.length do throwError "Universe mismatch for {n}"
    liftTermElabM do
      if inputs == 0 then
        unless ci.type == mkConst p levels do throwError "Wrong exact target for {n}"
      else
        Meta.forallBoundedTelescope ci.type (some inputs) fun args result => do
          let expected := mkAppN (mkConst p levels) args
          unless result == expected do throwError "Wrong exact target for {n}"
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"GPL_JOINT_EXACT {n} {p} AXIOMS {axioms}"
  exactTarget root (ns ++ `globalDiskTransversalityTarget) `GPLGlobalResult 0
  exactTarget joint (ns ++ `JointCoveredPlan) `GPLJointCoveredPlan 17
  exactTarget hits (ns ++ `finiteNativeHitsTarget) `GPLFiniteNativeHits 15

  let ownedNames : Std.HashSet Name := owned.foldl (fun acc n => acc.insert n) {}
  let checkUses (start : Name) (required : Array Name) : CommandElabM Unit := do
    let mut reached : Std.HashSet Name := {}
    let mut pending := #[start]
    while !pending.isEmpty do
      let n := pending.back!
      pending := pending.pop
      if reached.contains n then continue
      reached := reached.insert n
      if ownedNames.contains n then
        let some ci := env.find? n | throwError "Unknown dependency {n}"
        if let some v := ci.value? (allowOpaque := true) then
          let projections : Array Name := Id.run <| v.foldlM (m := Id) (fun acc e => do
            if let .proj struct index _ := e then
              if let some info := getStructureInfo? env struct then
                if let some field := info.fieldNames[index]? then
                  if let some proj := getProjFnForField? env struct field then
                    return acc.push proj
            return acc) #[]
          pending := pending ++ v.getUsedConstants ++ projections
    for n in required do
      unless reached.contains n do throwError "{start} does not use {n}"
    logInfo m!"GPL_JOINT_USES {start} {required}"
  checkUses root ((#[`originalIncidenceCover_holds, `originalIncidenceCores_holds,
    `finiteCoveredPlan_holds, `FiniteCoveredPlanOutcome.literal_terminal,
    `FiniteCoveredPlanOutcome.hits_in_original_windows, `FiniteCoveredPlanOutcome.transverse,
    `compactCompositeChartMargin, `jointCoveredPlan_holds, `finiteNativeHits_holds,
    `Problem.separated].map (ns ++ ·)) ++ #[gpl ++ `finiteIncidence_native])
  checkUses joint (#[`CoveredPlanTrace.frames, `CoveredPlanTrace.frames_length,
    `CoveredPlanTrace.frames_ambient, `CoveredPlanTrace.frames_native,
    `CoveredPlanFrame.marking, `CoveredPlanFrame.joint, `CoveredPlanFrame.joint_inverse,
    `CoveredPlanFrame.lift_joint, `CoveredPlanFrame.lift_joint_inverse,
    `CoveredPlanFrame.smooth, `CoveredPlanFrame.smooth_inverse,
    `CoveredPlanFrame.fixed, `CoveredPlanFrame.initial, `CoveredPlanFrame.terminal,
    `CoveredPlanFrame.small, `CoveredPlanBudget.prefix_lt, `scheduledFrames,
    `scheduledFrames_before, `scheduledFrames_after, `frameTime, `transition_smooth_at,
    `invariant_of_fixed_compl].map (ns ++ ·))
  checkUses hits #[ns ++ `isolateNativeHit, ns ++ `Problem.first, ns ++ `Problem.second,
    ns ++ `Window.compact, `Poincare4D.Thm51Rows34.R2.TransverseAt.determinant_ne,
    `Poincare4D.Thm51Rows34.R2.ImmersedSurface.smooth, `ContDiffAt.toOpenPartialHomeomorph,
    gpl ++ `derivative_injective_of_det_ne, gpl ++ `det_ne_of_injective,
    `OpenPartialHomeomorph.injOn, `finite_of_compact_of_discrete]

  for n in owned do
    let some ci := env.find? n | throwError "Unknown owned constant {n}"
    if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
        (Lean.Compiler.getImplementedBy? env n).isSome then
      throwError "Disallowed owned constant {n}"
  let mut pending := owned
  let mut seen : Std.HashSet Name := {}
  let mut axs : Array Name := #[]
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := env.find? n | throwError "Unknown constant in closure: {n}"
    if ci.isUnsafe || ci.isPartial then throwError "Unsafe or partial constant in closure: {n}"
    if ci.isAxiom then
      unless allowed.contains n do throwError "Nonstandard axiom in closure: {n}"
      axs := axs.push n
    pending := pending ++ ci.type.getUsedConstants
    if let some v := ci.value? (allowOpaque := true) then
      pending := pending ++ v.getUsedConstants
    match ci with
    | .inductInfo v => pending := pending ++ v.ctors.toArray
    | .recInfo v => for r in v.rules do pending := pending ++ r.rhs.getUsedConstants
    | _ => pure ()
  logInfo m!"GPL_JOINT_PLAN_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
