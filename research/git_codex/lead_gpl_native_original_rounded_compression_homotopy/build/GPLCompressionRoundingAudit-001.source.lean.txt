import GPLCompressionRoundedHomotopy
import Lean

open Set Lean Elab Command Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped ContDiff
noncomputable section
set_option autoImplicit false

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (A : CompressionNormalTube (R.compression a.1 a.2) δ) :
    (R.compression a.1 a.2).sphere.HomotopyRel
      (roundedCompression A : C(CylinderSphere, Complement Q))
      (compressionExterior δ ∪ compressionRims) :=
  compressionRoundedHomotopy A

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (A : CompressionNormalTube (R.compression a.1 a.2) δ) :
    (R.compression a.1 a.2).sphere.Homotopic (roundedCompression A) :=
  row3Rounded_from_compression R a A

example (u : S1) (b : Bool) {s : ℝ} (hs : s ∈ Ioo (-1) 1) :
    compressionDepth b (compressionMeridian u b s) = s :=
  compressionDepth_meridian u b hs

run_cmd do
  let ns := `Poincare4D.Thm51Rows34
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLCompressionRoundingProfile, `GPLCompressionRoundingBands,
      `GPLCompressionNormalTube, `GPLCompressionRoundedHomotopy] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"ROUNDING_MODULE {m} OWNED {names.size}"
  for (n, m) in #[
      (ns ++ `TorusCompression.sphere, `R34Row3),
      (ns ++ `TorusCompression.cap_boundary, `R34Row3),
      (ns ++ `Row3Output.compression, `R34Row3),
      (ns ++ `compressionMeridian, `GPLCompressionMeridian),
      (ns ++ `compressionMeridian_height, `GPLCompressionMeridian),
      (ns ++ `compressionSphere_cap, `GPLCompressionReads),
      (ns ++ `compressionSphere_side, `GPLCompressionReads),
      (ns ++ `row3Compression_torus_eq, `GPLCompressionReads),
      (`Poincare4D.Row4Design.Row3WhitneyDual.from_compression, `R4DStatements),
      (`Poincare4D.Row4Design.compressionCoreWindows_holds, `GPLRow4CompressionWindows)] do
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
    logInfo m!"ROUNDING_USES {start} {required}"

  let track := ns ++ `compressionRoundedHomotopy
  let depth := ns ++ `compressionDepth_meridian
  let row := ns ++ `row3Rounded_from_compression
  checkUses track #[ns ++ `roundedCompression, ns ++ `roundingProfile_abs,
    ns ++ `roundedPositive_eq_posPart, ns ++ `compressionBands_disjoint,
    ns ++ `CompressionNormalTube.in_source, ns ++ `CompressionNormalTube.torus_read,
    ns ++ `CompressionNormalTube.cap_read, ns ++ `compressionSphere_side,
    ns ++ `compressionSphere_cap, ns ++ `compressionRoundingTrack_fixed_exterior,
    ns ++ `compressionRoundingTrack_fixed_rims, `ContinuousMap.liftClosedCover]
  checkUses depth #[ns ++ `compressionMeridian_height, ns ++ `compressionMeridian_side,
    ns ++ `compressionDepth_side]
  checkUses row #[track, ns ++ `Row3Output.compression, `ContinuousMap.HomotopyWith.toHomotopy]

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[track, depth, row] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"ROUNDING_STD3 {n} {axioms}"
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
  logInfo m!"GPL_COMPRESSION_ROUNDING_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
