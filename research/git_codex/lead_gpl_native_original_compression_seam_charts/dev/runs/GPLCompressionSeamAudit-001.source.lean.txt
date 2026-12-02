import GPLCompressionSmoothTrace
import Lean

open Set Lean Elab Command Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped ContDiff
set_option autoImplicit false

example (p : CylinderSphere) : p ∈ (compressionChartAt p).source :=
  mem_compressionChartAt p

example (u : S1) (b : Bool) :
    ContDiffAt ℝ ∞ (fun s : ℝ => compressionChartAt (compressionMeridian u b 0)
      (compressionMeridian u b s)) 0 :=
  compressionMeridian_chart_smooth u b

example {Q : LevelTree}
    (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2)) (E : Row3Geometry Q)
    (a : PortIndex Q 1) (u : S1) {v : FourSpace}
    (hv : HasDerivAt (fun s : ℝ => row3CompressionRimRead R E a u
      (R.torus a.1 a.2 (u, compressionPhase (R.compression a.1 a.2).phase (s / 2)))) v 0)
    (hn : v ≠ 0) :
    ¬ ∀ b : Bool, let c := compressionChartAt (compressionMeridian u b 0)
      ContDiffAt ℝ ∞
        (row3CompressionRimRead R E a u ∘ (R.compression a.1 a.2).sphere ∘ c.symm)
        (c (compressionMeridian u b 0)) :=
  row3Compression_chart_conflict R E a u hv hn

run_cmd do
  let ns := `Poincare4D.Thm51Rows34
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLCompressionSource, `GPLCompressionMeridian, `GPLCompressionReads,
      `GPLCompressionSmoothTrace] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"SEAM_MODULE {m} OWNED {names.size}"
  for (n, m) in #[
      (ns ++ `TorusCompression.sphere, `R34Row3),
      (ns ++ `Row3Output.compression, `R34Row3),
      (ns ++ `cylinderSphereHomeomorph, `CylSHomeo),
      (ns ++ `R2.Row3Geometry.torus_immersion, `R34Row3R2),
      (`Poincare4D.Row4Design.coreAmbient, `R4DStatements),
      (`Poincare4D.Row4Design.compressionCoreWindows_holds, `GPLRow4CompressionWindows),
      (`Poincare4D.GPL.Global.globalDiskTransversality_holds, `GPLGlobalResult)] do
    let some i := env.getModuleIdxFor? n | throwError "Missing binding {n}"
    unless env.header.moduleNames[i.toNat]! == m do throwError "Wrong source module for {n}"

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
    logInfo m!"SEAM_USES {start} {required}"

  let smooth := ns ++ `compressionMeridian_chart_smooth
  let rank := ns ++ `row3Compression_torus_nativeRead
  let conflict := ns ++ `row3Compression_chart_conflict
  checkUses smooth #[ns ++ `cylinderSphereHomeomorph_apply, ns ++ `compressionMeridian_height,
    `contDiffOn_stereoToFun]
  checkUses rank #[ns ++ `row3Compression_torus_eq, ns ++ `R2.ImmersedSurface.smooth,
    ns ++ `R2.ImmersedSurface.rank_two]
  checkUses conflict #[ns ++ `literalCompression_chart_conflict,
    ns ++ `compressionMeridian_derivative_conflict, ns ++ `compressionMeridian_torus,
    ns ++ `compressionMeridian_cap_same, ns ++ `compressionPhase_one_add,
    ns ++ `TorusCompression.sphere, `ContinuousMap.liftClosedCover_coe, smooth]

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[smooth, rank, conflict] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"SEAM_STD3 {n} {axioms}"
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
  logInfo m!"GPL_COMPRESSION_SEAM_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
