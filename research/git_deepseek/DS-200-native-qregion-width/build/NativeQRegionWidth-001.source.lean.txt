import NativeQRegionWidthTarget

/-! DS200 proof. The two literal q-region width outputs for the SAME raw C/K and
existing G: the `νMax` square expansion and the strict width bound. -/
noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQRegionWidthTargets
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open CanonicalCancelConsts CancelBufferCone NativeCancelOutsideTargets
open NativeFullCancelConstsTargets NativeLevelTransitionTargets NativeCancelHdBTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- The literal `νMax` radicand is nonnegative, being a sum of squares. -/
theorem nativeQRegionWidth_radicand_nonneg [T2Space P]
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) :
    0 ≤ (GoodCancelConsts.νm C K)^2+
      K.τ^2*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2+2*K.δ^2 := by
  have h1 : 0 ≤ (GoodCancelConsts.νm C K)^2 := sq_nonneg _
  have h2 : 0 ≤ K.τ^2 := sq_nonneg _
  have h3 : 0 ≤ (GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2 := sq_nonneg _
  have h4 : 0 ≤ K.δ^2 := sq_nonneg _
  nlinarith [mul_nonneg h2 h3]

/-- Exact square expansion of `νMax` at the final selected `δ`. -/
theorem nativeQRegionWidth_nuMax_sq [T2Space P]
    {p q : CappedCylinder (U:Set P)}
    (D : GradientLikeStrip fiveModel g a b {p,q}) (F : RelativeGradientFlow D)
    (hp : p∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hq : q∈({p,q}:Finset (CappedCylinder (U:Set P))))
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) {ε : ℝ} (hε : 0<ε)
    (hchart : ∀ r hr, (D.chart r hr).r₀^2<2*ε ∧ 8*ε<D.rm r hr^2)
    (hlt : g p+2*ε<g q) (C : CanonicalBufferCone D F hp hq ε)
    (K : NativeFullCancelConsts C.data C.σ ε) :
    (GoodCancelConsts.νMax C K hg hε hchart hlt)^2 =
      (GoodCancelConsts.νm C K)^2+
        K.τ^2*(GoodCancelConsts.parameters C K hg hε hchart hlt).uB^2+2*K.δ^2 := by
  unfold GoodCancelConsts.νMax
  exact Real.sq_sqrt (nativeQRegionWidth_radicand_nonneg D F hp hq hg hε hchart hlt C K)

/-- The two literal q-region numeric width outputs on the SAME raw `C`/`K` and
the existing `G`. -/
theorem nativeQRegionWidthTarget_proof [T2Space P] :
    nativeQRegionWidthTarget (U := U) (g := g) (a := a) (b := b) := by
  intro p q D F hp hq hg ε hε hchart hlt C K G
  have hsq := nativeQRegionWidth_nuMax_sq D F hp hq hg hε hchart hlt C K
  refine ⟨hsq, ?_⟩
  rw [hsq]
  nlinarith [G.hδq]

#check @nativeQRegionWidthTarget_proof
#print nativeQRegionWidthTarget_proof
end Poincare4D.NativeRelativeCriticalSwap.NativeQRegionWidthTargets
