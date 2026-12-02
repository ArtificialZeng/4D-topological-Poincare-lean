import GPLCollaredTubeExtension
import Lean

noncomputable section
open Set Topology Lean Elab Command Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)
set_option autoImplicit false

example (Q : LevelTree) (a : PortIndex Q 1) :
    IsEmbedding (row3InwardStripMap Q a) :=
  row3InwardStrip_embedding Q a

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (z : UnitDisk) (hz : (7 : ℝ) / 8 ≤ ‖(z : ℂ)‖) :
    (row3CollaredCompression R a).cap z =
      row3InwardCapRead R a ⟨z.val, (by norm_num : (0 : ℝ) < 7 / 8).trans_le hz, by
        simpa only [Metric.mem_closedBall, dist_zero_right] using z.property⟩ :=
  row3CollaredCompression_read R a z hz

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) :
    (R.compression a.1 a.2).sphere.HomotopyRel
      (row3CollaredCompression R a).sphere (TorusCompression.piece true) :=
  row3CollaredCompressionHomotopy R a

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) {δ : ℝ} (T : CompressionNormalTube (row3CollaredCompression R a) δ) :
    (R.compression a.1 a.2).sphere.Homotopic
      (roundedCompression T : C(CylinderSphere, Complement Q)) :=
  row3CollaredRounded_from_compression R a T

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q))
    (hrim : ∀ u : S1, ((u : ℂ), ((R.compression a.1 a.2).phase : ℂ)) ∈ c.source)
    (hext : ∀ z : row3InwardStrip, z.val ∈ c.source → c z.val = row3InwardStripMap Q a z) :
    ∃ δ : ℝ, ∃ A : CompressionNormalTube (row3CollaredCompression R a) δ, A.chart = c :=
  row3CollaredNormalTube_of_extension R a c hrim hext

run_cmd do
  let ns := `Poincare4D.Thm51Rows34
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLOriginalInwardTorusStrip, `GPLOriginalCapInwardCollar,
      `GPLOriginalCollaredCompression, `GPLCollaredTubeExtension] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"COLLAR_MODULE {m} OWNED {names.size}"
  for (n,m) in #[
      (ns ++ `row3Compression, `Row3Caps),
      (ns ++ `row3OutputTarget_holds, `Row3Output),
      (ns ++ `R2.r2_row3OutputTarget_holds, `R3v2Transfer),
      (ns ++ `TorusCompression.cap_boundary, `R34Row3),
      (ns ++ `distinguishedTorus, `R34Row3),
      (ns ++ `spine_pullback, `R34Transfer),
      (ns ++ `compressionRoundedHomotopy, `GPLCompressionRoundedHomotopy),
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
    logInfo m!"COLLAR_USES {start} {required}"

  let embed := ns ++ `row3InwardStrip_embedding
  let collar := ns ++ `row3CollaredCompressionHomotopy
  let rounded := ns ++ `row3CollaredRounded_from_compression
  let extendTube := ns ++ `row3CollaredNormalTube_of_extension
  checkUses embed #[ns ++ `row3InwardStripMap, ns ++ `spine_pullback,
    ns ++ `R2.r2_spines_eq, `Poincare4D.ThreeStageMeridian.local_not_core,
    `Poincare4D.KinkyPlumbing.closedPlumbingHomeomorph]
  checkUses collar #[ns ++ `row3CollaredCompression, ns ++ `row3CapCollarTrack,
    ns ++ `capInwardCollar_fixed_rim, ns ++ `row3InwardCapRead_boundary,
    ns ++ `row3InwardStrip_torus_read, ns ++ `TorusCompression.cap_boundary,
    ns ++ `compressionSphere_side, ns ++ `compressionSphere_cap, `ContinuousMap.liftClosedCover]
  checkUses rounded #[ns ++ `row3Collared_from_compression, collar,
    ns ++ `compressionRoundedHomotopy, `ContinuousMap.Homotopic.trans]
  checkUses extendTube #[ns ++ `row3Tube_offset_source, ns ++ `row3CollaredCompression_rounding_read,
    ns ++ `capInwardCollar_terminal_read, ns ++ `row3InwardStrip_torus_read]

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[embed, collar, rounded, extendTube] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"COLLAR_STD3 {n} {axioms}"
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
  logInfo m!"GPL_ORIGINAL_COMPRESSION_COLLAR_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
