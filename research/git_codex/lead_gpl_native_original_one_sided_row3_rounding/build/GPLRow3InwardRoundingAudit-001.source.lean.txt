import GPLRow3InwardRoundingRead
import GPLRow3InwardRounding
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology Lean Elab Command Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
open scoped ContDiff
variable {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
  (a : PortIndex Q 1) {δ : ℝ} (hδ : 0 < δ) (hw : δ ≤ 1 / 7)

example (t : unitInterval) (s : ℝ) : 0 ≤ inwardRoundingProfile δ t s :=
  inwardRoundingProfile_nonneg hδ t s

example (β : S1) (hs : δ < 1) (b : Bool) (q : unitInterval × compressionBand δ b) :
    inwardRoundingCoords β hs b q ∈ row3InwardStrip :=
  inwardRoundingCoords_mem β hδ hs b q

example (hs : δ < 1) (b : Bool) (p : compressionBand δ b) :
    row3InwardRoundingBand R a hδ hs b (0,p) = (row3CollaredCompression R a).sphere p :=
  row3InwardRoundingBand_initial R a hδ hs hw b p

example (hs : δ < 1) (b : Bool) (t : unitInterval) (p : compressionBand δ b)
    (hp : δ ≤ |compressionDepth b p|) :
    row3InwardRoundingBand R a hδ hs b (t,p) = (row3CollaredCompression R a).sphere p :=
  row3InwardRoundingBand_boundary R a hδ hs hw b t p hp

example : (row3CollaredCompression R a).sphere.HomotopyRel (row3InwardRounded R a hδ hw)
    (TorusCompression.piece true ∪ compressionExterior δ) :=
  row3InwardRoundedHomotopy R a hδ hw

example : (R.compression a.1 a.2).sphere.HomotopyRel (row3InwardRounded R a hδ hw)
    (TorusCompression.piece true) :=
  row3InwardRoundedFromOriginal R a hδ hw

example : (R.compression a.1 a.2).sphere.Homotopic (row3InwardRounded R a hδ hw) :=
  row3InwardRounded_from_compression R a hδ hw

example (β : S1) (b : Bool) : ContDiff ℝ ∞ (inwardRoundingRead β δ b) :=
  inwardRoundingRead_smooth β hδ b

example (β : S1) (b : Bool) (θ : ℝ) :
    Function.Injective (fderiv ℝ (inwardRoundingRead β δ b) (θ,0)) :=
  inwardRoundingRead_rim_rank β hδ b θ

run_cmd do
  let ns := `Poincare4D.Thm51Rows34
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLRow3InwardRoundingProfile, `GPLRow3InwardRoundingBand,
      `GPLRow3InwardRounding, `GPLRow3InwardRoundingRead] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"ROUND_MODULE {m} OWNED {names.size}"
  for (n,m) in #[
      (ns ++ `row3InwardStripMap, `GPLOriginalInwardTorusStrip),
      (ns ++ `row3InwardStrip_torus_read, `GPLOriginalInwardTorusStrip),
      (ns ++ `row3CollaredCompression, `GPLOriginalCollaredCompression),
      (ns ++ `row3CollaredCompression_rounding_read, `GPLOriginalCollaredCompression),
      (ns ++ `row3CollaredCompressionHomotopy, `GPLOriginalCollaredCompression),
      (ns ++ `compressionDepth_meridian, `GPLCompressionRoundingBands),
      (ns ++ `roundingAngle, `GPLCompressionRoundingProfile),
      (ns ++ `compressionPhase, `GPLCompressionReads),
      (`Poincare4D.Row4Design.Row3WhitneyDual.from_compression, `R4DStatements)] do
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
    logInfo m!"ROUND_USES {start} {required}"

  let nonneg := ns ++ `inwardRoundingProfile_nonneg
  let inside := ns ++ `inwardRoundingCoords_mem
  let initial := ns ++ `row3InwardRoundingBand_initial
  let homotopy := ns ++ `row3InwardRounded_from_compression
  let meridian := ns ++ `row3InwardRounded_meridian
  let smooth := ns ++ `inwardRoundingRead_smooth
  let rank := ns ++ `inwardRoundingRead_rim_rank
  checkUses nonneg #[ns ++ `inwardPositive_bounds]
  checkUses inside #[nonneg]
  checkUses initial #[ns ++ `row3InwardStripMap, ns ++ `row3CollaredCompression_rounding_read,
    ns ++ `row3InwardStrip_torus_read, ns ++ `compressionSphere_cap,
    ns ++ `compressionSphere_side, ns ++ `compressionPhase_one_add]
  checkUses homotopy #[ns ++ `row3CollaredCompressionHomotopy, ns ++ `row3InwardRounded,
    ns ++ `row3InwardRoundingBand_boundary, ns ++ `compressionBands_disjoint,
    `ContinuousMap.liftClosedCover, `ContinuousMap.HomotopyRel.trans]
  checkUses meridian #[ns ++ `row3InwardRounded_band, ns ++ `inwardRoundingRead_eq_sample,
    ns ++ `compressionDepth_meridian, ns ++ `row3InwardStripMap]
  checkUses smooth #[ns ++ `inwardPositive_smooth]
  checkUses rank #[`Complex.hasDerivAt_exp]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[nonneg, inside, initial, homotopy, meridian, smooth, rank] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"ROUND_STD3 {n} {axioms}"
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
    if n == ns ++ `CompressionNormalTube || n == ns ++ `roundingProfile ||
        n == ns ++ `roundedCompression || n == ns ++ `row3CollaredNormalTube_of_extension then
      throwError "Old two-sided rounding dependency {n}"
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
  logInfo m!"GPL_ROW3_INWARD_ROUNDING_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
