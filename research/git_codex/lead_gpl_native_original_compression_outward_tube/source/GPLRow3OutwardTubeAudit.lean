import GPLRow3OutwardTube
import Lean

noncomputable section
set_option autoImplicit false
open Set Metric Topology Lean Elab Command Poincare4D.Thm51Rows34
open Poincare4D.Thm51Rows34.R2
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree PortIndex)

example (Q : LevelTree) (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, row3InwardStripMap Q a (row3StripTorusPoint u w) ∈
      interior (range (row3InwardStripMap Q a)) :=
  row3Rim_exists_resident Q a w

example (Q : LevelTree) (a : PortIndex Q 1) :
    {p : row3InwardStrip // row3InwardStripMap Q a p ∈ interior (range (row3InwardStripMap Q a))}
      ≃ₜ (interior (range (row3InwardStripMap Q a)) : Set (Complement Q)) :=
  row3ResidentChart Q a

example (Q : LevelTree) (a : PortIndex Q 1) (K : Set row3InwardStrip) (hK : IsCompact K)
    (h : K ⊆ row3InwardStripMap Q a ⁻¹' interior (range (row3InwardStripMap Q a))) :
    ∃ δ : ℝ, 0 < δ ∧ Metric.cthickening δ K ⊆
      row3InwardStripMap Q a ⁻¹' interior (range (row3InwardStripMap Q a)) :=
  row3Resident_uniform_width Q a K hK h

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (w : S1) :
    ∃ u : S1, ∀ c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q),
      R.torus a.1 a.2 (u,w) ∉ c.target :=
  row3Torus_exists_no_open_chart R a w

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) :
    ¬ ∃ c : OpenPartialHomeomorph (ℂ × ℂ) (Complement Q),
      (∀ u : S1, ((u : ℂ), ((R.compression a.1 a.2).phase : ℂ)) ∈ c.source) ∧
      (∀ z : row3InwardStrip, z.val ∈ c.source → c z.val = row3InwardStripMap Q a z) :=
  row3CollaredTube_extension_impossible R a

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (δ : ℝ) :
    IsEmpty (CompressionNormalTube (row3CollaredCompression R a) δ) :=
  row3CollaredNormalTube_isEmpty R a δ

example {Q : LevelTree} (R : Row3Output (Poincare4D.SpinesR3Assembly.finiteSpines Q 2))
    (a : PortIndex Q 1) (δ : ℝ) :
    IsEmpty (CompressionNormalTube (R.compression a.1 a.2) δ) :=
  row3NormalTube_isEmpty R a (R.compression a.1 a.2) δ

run_cmd do
  let ns := `Poincare4D.Thm51Rows34
  let env := (← getEnv).setExporting false
  let mut owned : Array Name := #[]
  for m in #[`GPLRow3FaceRim, `GPLRow3SeamIsolation, `GPLRow3FaceClip,
      `GPLRow3ResidentFace, `GPLRow3ResidentChart, `GPLRow3ResidentObstruction,
      `GPLRow3OutwardTube] do
    let some i := env.header.moduleNames.idxOf? m | throwError "Missing module {m}"
    let names := env.header.moduleData[i]!.constNames
    if names.isEmpty then throwError "Empty module {m}"
    owned := owned ++ names
    logInfo m!"TUBE_MODULE {m} OWNED {names.size}"
  for (n,m) in #[
      (ns ++ `row3InwardStripMap, `GPLOriginalInwardTorusStrip),
      (ns ++ `row3CollaredCompression, `GPLOriginalCollaredCompression),
      (ns ++ `row3CollaredCompressionHomotopy, `GPLOriginalCollaredCompression),
      (ns ++ `row3CollaredNormalTube_of_extension, `GPLCollaredTubeExtension),
      (`Poincare4D.PlacementContractR3.blockIn, `CorrectedStageR3),
      (`Poincare4D.BoundaryPeriodicLocal.localCoordinates, `Poincare4D.BoundaryPeriodicLocal),
      (`Poincare4D.CoreFramedTubeBridge.explicitAttachMap_periodic_coordinates,
        `Poincare4D.Freedman.Casson.FiniteCancellation.ExplicitCorrectedAttachment),
      (`Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff,
        `Poincare4D.Freedman.Casson.TreeRealization.InfiniteCorrectedBlockRelation),
      (`DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq,
        `DifferentialGeometry.Topology.InvarianceOfDomainManifold)] do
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
    logInfo m!"TUBE_USES {start} {required}"

  let attach := ns ++ `row3Rim_exists_misses_attach
  let resident := ns ++ `row3Rim_exists_resident
  let chart := ns ++ `row3ResidentChart
  let noChart := ns ++ `row3Torus_exists_no_open_chart
  let noExtension := ns ++ `row3CollaredTube_extension_impossible
  let noTube := ns ++ `row3CollaredNormalTube_isEmpty
  checkUses attach #[`Poincare4D.CoreFramedTubeBridge.explicitAttachMap_periodic_coordinates,
    `Poincare4D.BoundaryPeriodicFamily.periodicFamily_interval,
    `Poincare4D.FiniteKinkGeneratorTubes.actualMap_local]
  checkUses resident #[attach, ns ++ `row3Rim_not_blockOutside,
    ns ++ `row3Block_resident, ns ++ `row3FaceBand_in_strip,
    `Poincare4D.CassonDesignRealization.ArbitraryTree.InfiniteCorrected.adjacent_block_equal_iff]
  checkUses chart #[ns ++ `row3InwardStrip_embedding, `Topology.IsEmbedding.toHomeomorph]
  checkUses noChart #[resident, chart, ns ++ `row3InwardStrip_torus_read,
    `DifferentialGeometry.Topology.invariance_of_domain_isOpen_image_of_finrank_eq]
  checkUses noExtension #[resident, ns ++ `row3Rim_no_extension_of_resident]
  checkUses noTube #[noChart, ns ++ `CompressionNormalTube.in_source, ns ++ `CompressionNormalTube.torus_read]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  for n in #[attach, resident, chart, noChart, noExtension, noTube] do
    let axioms ← collectAxioms n
    unless axioms.all allowed.contains && allowed.all axioms.contains do
      throwError "Unexpected axioms for {n}: {axioms}"
    logInfo m!"TUBE_STD3 {n} {axioms}"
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
  logInfo m!"GPL_ROW3_OUTWARD_PASS OWNED {owned.size} CLOSURE {seen.size} AXIOMS {axs}"
