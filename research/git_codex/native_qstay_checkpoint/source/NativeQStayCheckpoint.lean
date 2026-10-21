import NativeQChartZ

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQStayCheckpoint
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- DS187 CP1 instantiated at the ORIGINAL target's literal DS184 formulas.
No hstay or successful numeric estimate is input. This is only CP1. -/
theorem native_qstay_from_original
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
    (D.chart q hq).χ y∈nativeTransverseTube F hq (c₁-η) (c₂+η) c₂ →
    ∀ s∈uIcc 0 (g ((D.chart q hq).χ y)-c₂),
      F.flow s ((D.chart q hq).χ y)∈(D.chart q hq).χ '' {z | morseNorm 5 z<D.rm q hq} := by
  dsimp only
  intro hx
  have hp0 : 0<(D.chart p hp).r₀^2 := sq_pos_of_pos (D.chart p hp).hr₀
  have hq0 : 0<(D.chart q hq).r₀^2 := sq_pos_of_pos (D.chart q hq).hr₀
  have he₁ : ε/2<((D.chart p hp).r₀^2/2+ε)/2 := by nlinarith
  have hν : ε/2<((D.chart q hq).r₀^2/2+ε)/2 := by nlinarith
  have hη : min (((D.chart p hp).r₀^2/2+ε)/2-(D.chart p hp).r₀^2/2)
      (((D.chart q hq).r₀^2/2+ε)/2-(D.chart q hq).r₀^2/2)/2<ε/2 := by
    have hm := min_le_right
      (((D.chart p hp).r₀^2/2+ε)/2-(D.chart p hp).r₀^2/2)
      (((D.chart q hq).r₀^2/2+ε)/2-(D.chart q hq).r₀^2/2)
    nlinarith
  exact flow_segment_mem_qChartBall_of_raw (F:=F) (hq:=hq) hg hε
    (hchart q hq).2 he₁ hν hη rfl rfl hlt hy hx.1

end Poincare4D.NativeRelativeCriticalSwap.NativeQStayCheckpoint
