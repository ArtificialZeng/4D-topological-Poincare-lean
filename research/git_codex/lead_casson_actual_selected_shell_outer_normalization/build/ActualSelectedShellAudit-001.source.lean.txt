import ActualSelectedShellSharedPort
import Lean

set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualFrontier
open Lean Elab Command Set Metric Topology Function
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ActualSignedRamifiedDesignBridge (Parameters signedTubeParam₀ parameterGauge)
open ActualDepthDesign (stdPath)
open ActualDesignDatum (InnerBoundaryParameters innerPeripheralBase innerPeripheralPhaseBase
  wholeInnerBoundaryParameter actualInnerBoundary actualOuterBoundary actualOuterMeridian actualOuterBase
  actualOuterBoundary_pi1_injective_iff prototypeExterior signedTube_parent_radius_bound childChart)
open ActualDesignOpenCharts (childHomeo childHomeo_toPair)
open CoreFramedTubeBridge.GeneratorRadiusChange (normalHomeomorph_inner normalHomeomorph_outer)
open DifferentialGeometry.Analysis (exists_compact_isotopy_translate_on_closedBall)
open IdealAdapter (exists_real_phase host_collar)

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
  check ``exists_selectedShellAmbientNormalization `ActualSelectedShellAmbient (← `(
    ∀ {m : ℕ} (sign : Fin m → Bool) (k : Fin m),
      ∃ H : (Real.Angle × ℂ) ≃ₜ (Real.Angle × ℂ),
        (∀ p, 2 ≤ ‖p.2‖ → H p = p) ∧
        (∀ p, ‖p.2‖ ≤ 1 → H p = childHomeo sign k p)))
  check ``exists_selectedParentNormalization `ActualSelectedShellCoordinates (← `(
    ∀ {m : ℕ} (sign : Fin m → Bool) (k : Fin m),
      ∃ H : Parameters ≃ₜ Parameters,
        (∀ p, ‖(p.2 : ℂ)‖ = 2 → H p = p) ∧
        (∀ p, ‖(p.2 : ℂ)‖ ≤ 1 → H p = childChart sign k p)))
  check ``selectedParentCoordinates_prototype `ActualSelectedShellCoordinates (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (p : Parameters),
      (selectedParentCoordinates T n v k (signedTubeParam₀ (xor (T.sign n v k) true) p)).val =
        selectedHostPlacement T n v k (signedTubeParam₀ (xor (T.sign n v k) true) p)))
  check ``selectedFilledShellHomeomorph `ActualSelectedShellCoordinates (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      prototypeExterior (xor (T.sign n v k) true) ≃ₜ
        ↥(range (stdPath T n v) \ interior (range (stdPath T (n+1) ((T.children n).symm ⟨v,k⟩))))))
  check ``selectedFilledShellInnerMark_exact `ActualSelectedShellMarks (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      (multiChildShellIntoFilled T n v k).comp (multiChildInnerMark T n v k) =
        (⟨selectedFilledShellHomeomorph T n v k,
          (selectedFilledShellHomeomorph T n v k).continuous⟩ : C(_, _)).comp
          (actualInnerBoundary (xor (T.sign n v k) true))))
  check ``multiChildOuterPhaseMark_factor `ActualSelectedShellMarks (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      (selectedOuterPrototypeRead T n v k).comp (multiChildOuterPhaseMark T n v) =
        actualOuterBoundary (xor (T.sign n v k) true)))
  check ``multiChildOuterMeridian_transport `ActualSelectedShellMarks (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)),
      (⟨selectedOuterPrototypeRead T n v k
          (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase),
        FundamentalGroup.map (selectedOuterPrototypeRead T n v k)
          (multiChildOuterPhaseMark T n v innerPeripheralPhaseBase) (multiChildOuterMeridian T n v)⟩ :
        Σ p : prototypeExterior (xor (T.sign n v k) true), FundamentalGroup _ p) =
      ⟨actualOuterBase (xor (T.sign n v k) true),actualOuterMeridian (xor (T.sign n v k) true)⟩))
  check ``multiChildOuterMeridian_power_detect `ActualSelectedShellMarks (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (e : ℤ),
      multiChildOuterMeridian T n v ^ e = 1 →
        actualOuterMeridian (xor (T.sign n v k) true) ^ e = 1))
  check ``adjacentMultiChildOuterMark_matches_inner `ActualSelectedShellSharedPort (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (p : InnerBoundaryParameters),
      (multiChildOuterMark T (n+1) (portChild T n v k) (T.sign n v k) p).val =
        (multiChildInnerMark T n v k p).val))
  check ``multiChildOuterMark_pi1_injective_of_meridian `ActualSelectedShellSharedPort (← `(
    ∀ (T : LevelTree) (n : ℕ) (v : Vertex T n) (k : Fin (T.kinkCount n v)) (g : Bool),
      (∀ e : ℤ, actualOuterMeridian (xor (T.sign n v k) true) ^ e = 1 → e = 0) →
        Injective (FundamentalGroup.map (multiChildOuterMark T n v g) innerPeripheralBase)))

  let owned := #[`ActualSelectedShellAmbient, `ActualSelectedShellCoordinates,
    `ActualSelectedShellMarks, `ActualSelectedShellSharedPort]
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
      (`Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange, ``normalHomeomorph_inner),
      (`Poincare4D.Freedman.Casson.FiniteCancellation.GeneratorRadiusChange, ``normalHomeomorph_outer),
      (`DifferentialGeometry.Topology.Manifold.AffineBallIsotopy, ``exists_compact_isotopy_translate_on_closedBall),
      (`IdealOneStepAdapter, ``exists_real_phase),
      (`IdealOneStepAdapter, ``host_collar),
      (`DesignOpenCharts, ``childHomeo_toPair),
      (`ActualMultiChildShellSets, ``portChildTube_eq_placement_image),
      (`ActualMultiChildShellPeripheral, ``multiChildInnerMark_read),
      (`ActualWhiteheadOuterGroup, ``signedTube_parent_radius_bound),
      (`ActualWhiteheadOuterGroup, ``actualOuterBoundary_pi1_injective_iff),
      (`ActualUnaryOuterGroup, ``actualOuterBoundary_phaseChart_read)] do
    let some idx := env.getModuleIdx? m | throwError "Missing supplier module {m}"
    unless (env.getModuleIdxFor? n).map ModuleIdx.toNat == some idx.toNat && seen.contains n do
      throwError "Unexpected supplier origin or closure use {n}"
    logInfo m!"SUPPLIER_PASS {m} {n}"
  logInfo m!"ActualSelectedShellAudit PASS owned={roots.size} closure={seen.size} axioms={axioms.toList}"

#print axioms exists_selectedShellAmbientNormalization
#print axioms selectedFilledShellHomeomorph
#print axioms multiChildOuterMeridian_transport
#print axioms multiChildOuterMark_pi1_injective_of_meridian

end Poincare4D.ActualFrontier
