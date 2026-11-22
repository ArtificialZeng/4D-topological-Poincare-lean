import ActualSeamChartOverlap
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualExplicitSeam
open Lean Elab Command Set
open scoped Manifold ContDiff
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open GlobalSelfPlumbing (Ambient)
open PlacementContractR3 (Stage SmoothStage stageMap blockIn rootMark RootTorus)
open SmoothStageLead ParentCollarLead
open SSLeafCrossing SSRimCharts

example : smoothStageTarget := fun T n => ⟨smoothStage T n⟩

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
  check ``parentCollar `ActualExplicitSeamAtlas (← `(
    ∀ (T : LevelTree) (d : ℕ) (w : Vertex T (d+1)) (b : ℝ), 0 < b →
      ParentCollarR2 (T.sign d (T.children d w).1) (T.children d w).2 (T.kinkCount (d+1) w)))
  check ``collar `ActualExplicitSeamAtlas (← `(
    ∀ {T : LevelTree} {n : ℕ} (s : SeamIndex T n), SeamCollar (base T n) s))
  check ``smoothStage `ActualExplicitSeamAtlas (← `(
    ∀ (T : LevelTree) (n : ℕ), PlacementContractR3.SmoothStage T n))
  check ``atlas_eq `ActualExplicitSeamAtlas (← `(
    ∀ (T : LevelTree) (n : ℕ),
      (smoothStage T n).charts.atlas = range (atlasChart (base T n) rounded)))
  check ``canon_mem_atlas `ActualExplicitSeamAtlas (← `(
    ∀ (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
      (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
      canonChart T n d hd v i ∈ (smoothStage T n).charts.atlas))
  check ``block_charts `ActualExplicitSeamAtlas (← `(
    ∀ (T : LevelTree) (n d : ℕ) (hd : d ≤ n) (v : Vertex T d)
      (i : Option (FiniteKinkPorts.Label (T.kinkCount d v))),
      letI := (smoothStage T n).charts
      ∃ φ : PartialDiffeomorph 𝓘(ℝ,Ambient) (𝓡∂ 4) Ambient (Stage T n) ∞,
        φ.source = ThreeStageSmoothAtlas.blockSrc i ∧
          ∀ p hp, φ p = blockIn T n d hd v (ThreeStageSmoothAtlas.blockMap (T.sign d v) i ⟨p,hp⟩).val))
  check ``crossing_mem_atlas `ActualExplicitSeamAtlas (← `(
    ∀ {T : LevelTree} {n : ℕ} (s : SeamIndex T n) (τ : ℝ),
      (SSLeafCrossing.crossingPatch (collar s) τ).half ∈ (smoothStage T n).charts.atlas))
  check ``rim_mem_atlas `ActualExplicitSeamAtlas (← `(
    ∀ {T : LevelTree} {n : ℕ} (s : SeamIndex T n) (τ θ : ℝ),
      SSRimCharts.rimChart (collar s) τ θ ∈ (smoothStage T n).charts.atlas))
  check ``stageMap_rootMark `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (a : RootTorus T),
      stageMap T h (rootMark T n a) = rootMark T m a))
  check ``stageMap_closedSeam `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n),
      stageMap T h '' closedSeam T n s = closedSeam T m (liftIndex h s)))
  check ``collar_model_lift `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n),
      seamModel (liftIndex h s).delta (collar (liftIndex h s)).ε = seamModel s.delta (collar s).ε))
  check ``stageMap_Γ `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n) (q : Ambient),
      stageMap T h ((collar s).Γ q) = (collar (liftIndex h s)).Γ q))
  check ``crossing_inverse_lift `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n) (τ : ℝ) {y : H4},
      y ∈ (crossingPatch (collar s) τ).half.target →
      stageMap T h ((crossingPatch (collar s) τ).half.symm y) =
        (crossingPatch (collar (liftIndex h s)) τ).half.symm y))
  check ``rim_inverse_lift `ActualSeamSuccessor (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n) (τ θ : ℝ) {y : H4},
      y ∈ (rimChart (collar s) τ θ).target →
      stageMap T h ((rimChart (collar s) τ θ).symm y) =
        (rimChart (collar (liftIndex h s)) τ θ).symm y))
  check ``rounded_source_lift `ActualSeamChartOverlap (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n) (i : RoundedIndex),
      stageMap T h '' (roundedChart s i).source = (roundedChart (liftIndex h s) i).source))
  check ``stageMap_closedSeam_subset_interior_stageImage `ActualSeamChartOverlap (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s : SeamIndex T n),
      stageMap T h '' closedSeam T n s ⊆ interior (range (stageMap T h))))
  check ``rounded_overlap_source_lift `ActualSeamChartOverlap (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s t : SeamIndex T n) (i j : RoundedIndex),
      ((roundedChart (liftIndex h s) i).symm.trans (roundedChart (liftIndex h t) j)).source =
        ((roundedChart s i).symm.trans (roundedChart t j)).source))
  check ``rounded_overlap_eqOn `ActualSeamChartOverlap (← `(
    ∀ {T : LevelTree} {n m : ℕ} (h : n ≤ m) (s t : SeamIndex T n) (i j : RoundedIndex),
      EqOn ((roundedChart (liftIndex h s) i).symm.trans (roundedChart (liftIndex h t) j))
        ((roundedChart s i).symm.trans (roundedChart t j))
        ((roundedChart s i).symm.trans (roundedChart t j)).source))

  let owned := #[`ActualExplicitSeamAtlas, `ActualSeamSuccessor, `ActualSeamChartOverlap]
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
      (`PlacementGeometryR3, ``PlacementContractR3.SmoothStage),
      (`CorrectedStageR3, ``PlacementContractR3.stageSet),
      (`CorrectedStageR3, ``PlacementContractR3.stageMap),
      (`CorrectedStageR3, ``PlacementContractR3.blockIn),
      (`CorrectedStageR3, ``PlacementContractR3.rootMark),
      (`Nov18SmoothStageClosed, ``pcollA2CertifiedTargetR2_holds_nov18),
      (`SBaseBlockChartsFamily, ``SBase.a1_holds),
      (`SBA5BaseR3, ``SBA5.baseOfA1Certified),
      (`SBA5R3Halves, ``SBA5.R3.concreteHalves),
      (`SBA5R4Close3, ``SBA5.R4.parentCompatibilityTargetR4_holds),
      (`SBA5ResidualR2OpenCover, ``SBA5.R2.collarOpenness_holds),
      (`SBA5R3ChildTransport, ``SBA5.R3.child_compat_certified_base),
      (`SBA5AssemblyR2, ``SBA5.assembleCollarR2),
      (`SBA5TransportR2, ``SBA5.R2.glued),
      (`SSRimRounding, ``SSRimRounding.roundedSeam),
      (`SSLeafCrossing, ``crossingPatch),
      (`SSRimCharts, ``rimChart_symm_apply),
      (`SmoothStageReduction, ``smoothStageOf)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  for n in #[``smoothStageTarget_holds_nov18, ``smoothStage_of_targets, ``smoothStage_of_seams] do
    if seen.contains n then throwError "Unexpected existential stage selection {n}"
  logInfo m!"ActualExplicitSeamAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms smoothStage
#print axioms stageMap_Γ
#print axioms rounded_overlap_source_lift
#print axioms rounded_overlap_eqOn

end Poincare4D.ActualExplicitSeam
