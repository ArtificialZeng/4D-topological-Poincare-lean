import ActualPortChildCollapseDescent
import Lean

open Lean Elab Command Set Topology
open Poincare4D
open ActualDesignDatum ActualFrontier
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀)
open ActualDesignOpenCharts (toPair)
open ActualBoundaryPsi (continuous_signedTubeParam₀)
open ActualDepthDesign (stdPath)
open ActualDesignComplement (standardEnds)
open ActualDesignComponents (endRel_iff_componentRel)
open FiniteBranchingPlumbingTower (LevelTree Vertex)

#check prototypeRake_norm
#check prototypeRake_eq_clamp
#check prototypeRake_eq_self
#check prototypeCollapseTime_annulus
#check signedPrototypePlacementContraction_strict
#check exists_prototypeCollapseMargin
#check PrototypeCollapseMargin.collapse_inner
#check PrototypeCollapseMargin.collapse_outer
#check PrototypeCollapseMargin.collapse_core
#check PrototypeCollapseMargin.collapse_eq_self_outer_wall
#check exists_supported_prototype_collapse
#check exists_supported_portChild_collapse
#check exists_supported_portChild_collapse_descends

run_cmd do
  unless Lean.versionString == "4.35.0" do
    throwError "Unexpected Lean version {Lean.versionString}"
  let env := (← getEnv).setExporting false
  let check (n m : Name) (stx : TSyntax `term) : CommandElabM Unit := do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
      throwError "Unexpected declaration origin {n}"
    let some ci := env.find? n | throwError "Missing declaration {n}"
    unless (← liftTermElabM do
      let expected ← Term.elabType stx
      Term.synthesizeSyntheticMVarsNoPostponing
      let expected ← instantiateMVars expected
      if expected.hasMVar then throwError "Unresolved expected type for {n}"
      Meta.isDefEq ci.type expected) do
      throwError "Exact type mismatch for {n}: {ci.type}"
    logInfo m!"EXACT_TYPE_PASS {n}"
  check ``signedPrototypePlacementContraction `ActualBranchNeighborhoodContraction (← `(
    ∀ b : Bool,
      (⟨signedTubeParam₀ b,continuous_signedTubeParam₀ b⟩ : C(Parameters,Parameters)).Homotopy
        (ContinuousMap.const Parameters (zeroTubeParam 0))))
  check ``exists_supported_prototype_collapse `ActualPrototypeSupportedCollapse (← `(
    ∀ (b : Bool) {U : Set Parameters}, IsOpen U → range (signedTubeParam₀ b) ⊆ U →
      ∃ (R : C(Parameters,Parameters)) (K : Set Parameters),
        IsCompact K ∧ K ⊆ (U ∩ {x | ‖(x.2 : ℂ)‖ < 2}) ∧
        range (signedTubeParam₀ b) ⊆ K ∧
        EqOn R (fun _ => zeroTubeParam 0) (range (signedTubeParam₀ b)) ∧
        EqOn R id Kᶜ ∧ EqOn R id Uᶜ ∧
        ∀ x, R x ≠ x → ‖((R x).2 : ℂ)‖ < 2))
  check ``exists_supported_portChild_collapse `ActualPortChildCollapse (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n)
      (k : Fin (T.kinkCount n v)) {U : Set Parameters},
      IsOpen U → portChildTube T n v k ⊆ U →
      ∃ (R : C(Parameters,Parameters)) (K : Set Parameters),
        IsCompact K ∧ K ⊆ U ∩ interior (range (selectedHostPlacement T n v k)) ∧
        portChildTube T n v k ⊆ K ∧
        EqOn R (fun _ => selectedHostPlacement T n v k (zeroTubeParam 0)) (portChildTube T n v k) ∧
        EqOn R id Kᶜ ∧
        ∀ x, R x ≠ x → R x ∈ interior (range (stdPath T n v))))
  check ``exists_supported_portChild_collapse_descends `ActualPortChildCollapseDescent (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n)
      (k : Fin (T.kinkCount n v)) {U : Set Parameters},
      IsOpen U → portChildTube T n v k ⊆ U →
      ∃ (R : C(Parameters,Parameters)) (F : C(StandardFrontier T,StandardFrontier T))
        (K : Set Parameters),
        IsCompact K ∧ K ⊆ U ∧ portChildTube T n v k ⊆ K ∧
        EqOn R id Kᶜ ∧ EqOn R id (otherPortStageTubes T n v k) ∧
        EqOn R (fun _ => selectedHostPlacement T n v k (zeroTubeParam 0)) (portChildTube T n v k) ∧
        (∀ x, R x ≠ x → R x ∈ interior (range (stdPath T n v))) ∧
        (∀ x, F (portCollapseQuot T x) = portCollapseQuot T (R x)) ∧
        EqOn F (fun _ => portCollapseQuot T (selectedHostPlacement T n v k (zeroTubeParam 0)))
          (portCollapseQuot T '' portChildTube T n v k) ∧
        EqOn F id (portCollapseQuot T '' K)ᶜ ∧
        EqOn F id (portCollapseQuot T '' (standardEnds T \ portChildTube T n v k))))
  let chains := #[
    (``exists_prototypeCollapseMargin, #[``ActualFrontier.exists_larger_rawRadialClosedDisk_subset,
      ``prototypeOpenChart_read, ``prototypeOpenChart_source]),
    (``exists_supported_prototype_collapse, #[``exists_prototypeCollapseMargin,
      ``PrototypeCollapseMargin.collapse_signedTube, ``PrototypeCollapseMargin.collapse_strict]),
    (``exists_supported_portChild_collapse, #[``exists_supported_prototype_collapse,
      ``selectedHostCoordinates, ``portChildTube_eq_placement_image]),
    (``exists_supported_portChild_collapse_descends, #[``exists_supported_portChild_collapse,
      ``endRel_iff_componentRel, ``continuous_quot_lift, ``Quot.sound])]
  for (n,deps) in chains do
    let some ci := env.find? n | throwError "Missing declaration {n}"
    let some v := ci.value? (allowOpaque := true) | throwError "Missing proof {n}"
    for d in deps do
      unless v.getUsedConstants.contains d do throwError "Missing proof dependency {d} in {n}"
    logInfo m!"PROOF_DEPENDENCIES_PASS {n} count={deps.size}"
  let owned := #[`ActualPrototypeRadialClamp, `ActualPrototypeCollapseMargin,
    `ActualPrototypeSupportedCollapse, `ActualPortChildCollapse, `ActualPortChildCollapseDescent]
  let mut roots : Array Name := #[]
  for m in owned do
    let some idx := env.getModuleIdx? m | throwError "Missing module {m}"
    let some data := env.header.moduleData[idx.toNat]? | throwError "Missing module data {m}"
    if data.constNames.isEmpty then throwError "Missing owned declarations in {m}"
    for n in data.constNames do
      unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat do
        throwError "Unexpected declaration origin {n}"
      let some ci := env.find? n | throwError "Unresolved owned declaration {n}"
      if ci.isAxiom || ci.isUnsafe || ci.isPartial ||
          (Lean.Compiler.getImplementedBy? env n).isSome then
        throwError "Rejected owned declaration {n}"
    roots := roots ++ data.constNames
    logInfo m!"OWNED_MODULE {m} declarations={data.constNames.size}"

  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut pending := roots
  let mut seen : Std.HashSet Name := {}
  let mut axioms : Std.HashSet Name := {}
  while !pending.isEmpty do
    let n := pending.back!
    pending := pending.pop
    unless seen.contains n do
      seen := seen.insert n
      let some ci := env.find? n | throwError "Unresolved closure declaration {n}"
      if ci.isUnsafe || ci.isPartial then throwError "Rejected closure declaration {n}"
      if ci.isAxiom then
        unless allowed.contains n do throwError "Unexpected axiom {n}"
        axioms := axioms.insert n
      let values := match ci with
        | .thmInfo v => #[v.value]
        | .defnInfo v => #[v.value]
        | .opaqueInfo v => #[v.value]
        | .recInfo v => v.rules.toArray.map RecursorRule.rhs
        | _ => #[]
      let structural := match ci with
        | .inductInfo v => v.all ++ v.ctors
        | .ctorInfo v => [v.induct]
        | .recInfo v => v.all ++ v.rules.map RecursorRule.ctor
        | _ => []
      for d in structural do
        unless seen.contains d do pending := pending.push d
      for e in values.push ci.type do
        for d in e.getUsedConstants do
          unless seen.contains d do pending := pending.push d
  unless allowed.all axioms.contains do throwError "Unexpected axiom set {axioms.toList}"


  for (m,n) in #[
      (`ActualBranchNeighborhoodContraction, ``signedPrototypePlacementContraction),
      (`ActualWhiteheadPrototypeExterior, ``prototypeOpenChart),
      (`ActualWhiteheadPrototypeExterior, ``prototypeOpenChart_read),
      (`ActualWhiteheadExteriorCoverDomain, ``continuous_toPair_parameter),
      (`ActualUnaryShellRadialGuard, ``ActualFrontier.exists_larger_rawRadialClosedDisk_subset),
      (`ActualUnaryShellRadialGuard, ``ActualFrontier.signedTubeParam₀_strict_ambient),
      (`ActualMultiChildShellHost, ``selectedHostCoordinates),
      (`ActualMultiChildShellSets, ``portChildTube_eq_placement_image),
      (`ActualEndStandardTubeBasis, ``StandardFrontier)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ACTUAL_PROTOTYPE_SUPPORTED_COLLAPSE_PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms exists_supported_prototype_collapse
#print axioms exists_supported_portChild_collapse_descends
