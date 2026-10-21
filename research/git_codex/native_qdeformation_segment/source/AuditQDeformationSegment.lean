import NativeQDeformationSegment
import Lean
set_option pp.deepTerms true
set_option pp.maxSteps 100000
set_option pp.proofs false

noncomputable section
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQDeformationSegment
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

local instance exactFiveIsManifold
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P} :
    IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Exact original-input example: both the actual deformation and its whole
actual reversed projection segment, with no hstay input. -/
theorem exact_raw_example
    {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
    {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P)))) {ε : ℝ}
    (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) {y : Fin 5→ℝ} (hy : morseNorm 5 y^2<3*ε) :
    let ε₁ := ((D.chart p hp).r₀^2/2+ε)/2
    let ν := ((D.chart q hq).r₀^2/2+ε)/2
    let c₁ := g p+ε₁
    let c₂ := g q-ν
    let η := min (ε₁-(D.chart p hp).r₀^2/2) (ν-(D.chart q hq).r₀^2/2)/2
    let x := (D.chart q hq).χ y
    x∈nativeTransverseTube F hq (c₁-η) (c₂+η) c₂ →
    ∀ᶠ r in 𝓝 (0:ℝ),
      nativeLevelDeformation F hq c₂ ν r x∈nativeTransverseTube F hq (c₁-η) (c₂+η) c₂ ∧
      ∀ s∈uIcc 0 (c₂-g (nativeLevelDeformation F hq c₂ ν r x)),
        F.flow s (F.π c₂ (nativeLevelDeformation F hq c₂ ν r x))∈
          (D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq} := by
  dsimp only
  intro hx
  have H := native_qdeformation_segment_from_original D F hg hp hq hε hchart hlt hy hx
  filter_upwards [H] with r hr
  exact ⟨hr.2.1,hr.2.2.2⟩
end Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample

open Lean Elab Command in
run_cmd do
  let env := (← getEnv).setExporting false
  let owned : Name := `NativeQDeformationSegment
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut count := 0
  for (n,ci) in env.constants.toList do
    if let some idx := env.getModuleIdxFor? n then
      if env.header.moduleNames[idx.toNat]! == owned then
        let axs ← collectAxioms n
        unless axs.all allowed.contains do throwError "Nonstandard dependency {n}: {axs}"
        if ci.isAxiom || ci.isUnsafe || ci.isPartial || (Lean.Compiler.getImplementedBy? env n).isSome then
          throwError "Forbidden owned declaration: {n}"
        count := count + 1
        liftIO <| IO.println s!"AUDIT\t{owned}\t{n}\t{axs}"
  if count == 0 then throwError "Empty coverage"
  let exampleName := `Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exact_raw_example
  let exampleAxioms ← collectAxioms exampleName
  unless exampleAxioms.all allowed.contains do throwError "Nonstandard example {exampleAxioms}"
  let some exampleInfo := env.find? exampleName | throwError "Missing exact example"
  if exampleInfo.isAxiom || exampleInfo.isUnsafe || exampleInfo.isPartial ||
      (Lean.Compiler.getImplementedBy? env exampleName).isSome then
    throwError "Forbidden exact example declaration"
  let instanceName := `Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exactFiveIsManifold
  let instanceAxioms ← collectAxioms instanceName
  unless instanceAxioms.all allowed.contains do throwError "Nonstandard example instance {instanceAxioms}"
  let some instanceInfo := env.find? instanceName | throwError "Missing exact example instance"
  if instanceInfo.isAxiom || instanceInfo.isUnsafe || instanceInfo.isPartial ||
      (Lean.Compiler.getImplementedBy? env instanceName).isSome then
    throwError "Forbidden exact example instance"
  liftIO <| IO.println s!"EXAMPLE_INSTANCE\t{instanceName}\t{instanceAxioms}"
  liftIO <| IO.println s!"EXACT_EXAMPLE\t{exampleName}\t{exampleAxioms}"
  liftIO <| IO.println s!"MODULE\t{owned}\t{count}"
  liftIO <| IO.println s!"COUNT\t{count}"
  liftIO <| IO.println s!"STD3\t{allowed}"

open Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment in
#check @eventually_segment_mem
open Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment in
#check @eventually_deformation_segment_mem
open Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment in
#check @native_qdeformation_segment_from_original
#check @Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exact_raw_example
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment.eventually_segment_mem
#print axioms Poincare4D.NativeRelativeCriticalSwap.NativeQDeformationSegment.native_qdeformation_segment_from_original
#print axioms Poincare4D.NativeRelativeCriticalSwap.QDeformationSegmentExactExample.exact_raw_example
