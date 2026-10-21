import NativeQAxisNonzeroTarget
import NativePBallNonzero
import NativeQChartZFormula

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.NativeQAxisGeometry
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets NativeQChartZTargets CancelAxisTube
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance
variable {crit : Finset (CappedCylinder (U:Set P))}
  {D : GradientLikeStrip fiveModel g a b crit} (F : RelativeGradientFlow D)
  {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit)

/-- A q-chart segment below the critical level cannot cross uq=0.
Continuity and the actual Morse level formula transport the orientation. -/
theorem orientation_projection_iff
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (hkq : (D.chart q hq).k=1)
    {c₂ σ : ℝ} (hσ : σ≠0) (hc₂ : c₂∈Icc a b)
    {x : CappedCylinder (U:Set P)} (hreg : x∈F.regularFlowDomain c₂)
    (hgx : g x<g q) (hcq : c₂<g q)
    (hstay : ∀ s∈uIcc 0 (g x-c₂), F.flow s x∈qChartBall D q hq) :
    (0<σ*CancelModel.uq (D.chart q hq).hk hkq ((D.chart q hq).χ.symm x)) ↔
      0<σ*CancelModel.uq (D.chart q hq).hk hkq (nativeTransverseCoordinates F hq c₂ x) := by
  let T := g x-c₂
  let γ := fun s : ℝ => (D.chart q hq).χ.symm (F.flow s x)
  let h := fun s : ℝ => σ*CancelModel.uq (D.chart q hq).hk hkq (γ s)
  have hγ : ContinuousOn γ (uIcc 0 T) :=
    HasDerivAt.continuousOn (F.hasDerivAt_symm_flow_Icc hq hstay)
  have hcont : ContinuousOn h (uIcc 0 T) :=
    continuousOn_const.mul ((CancelModel.continuous_uq (D.chart q hq).hk hkq).comp_continuousOn hγ)
  have hnever : ∀ s∈uIcc 0 T, h s≠0 := by
    intro s hs hs0
    have hu : CancelModel.uq (D.chart q hq).hk hkq (γ s)=0 :=
      (mul_eq_zero.mp hs0).resolve_left hσ
    obtain ⟨z,hz,hzx⟩ := hstay s hs
    have hγz : γ s=z := by
      dsimp only [γ]
      rw [← hzx,(D.chart q hq).χ.left_inv ((D.chart q hq).hsrc z
        (hz.le.trans (D.hrm q hq).2))]
    have huz : CancelModel.uq (D.chart q hq).hk hkq z=0 := by rwa [hγz] at hu
    have hnf := (D.chart q hq).hnorm z (hz.le.trans (D.hrm q hq).2)
    rw [morseNormalForm_split,CancelModel.norm_negPart_sq (D.chart q hq).hk hkq,huz,hzx] at hnf
    have hlev := F.f_flow_eq_sub_of_mem_regularFlowDomain hg hc₂ hreg s hs
    have hlt : g (F.flow s x)<g q := by
      rw [hlev]
      rcases mem_uIcc.mp hs with ⟨h1,h2⟩ | ⟨h1,h2⟩ <;> dsimp [T] at * <;> linarith
    nlinarith [sq_nonneg ‖posPart (D.chart q hq).hk z‖]
  have hpos : 0<h 0 ↔ 0<h T := by
    constructor
    · intro h0
      by_contra hn
      have hm : (0:ℝ)∈uIcc (h 0) (h T) := by
        rw [mem_uIcc];right;exact ⟨le_of_not_gt hn,h0.le⟩
      obtain ⟨s,hs,hs0⟩ := intermediate_value_uIcc hcont hm
      exact hnever s hs hs0
    · intro hT
      by_contra hn
      have hm : (0:ℝ)∈uIcc (h 0) (h T) := by
        rw [mem_uIcc];left;exact ⟨le_of_not_gt hn,hT.le⟩
      obtain ⟨s,hs,hs0⟩ := intermediate_value_uIcc hcont hm
      exact hnever s hs hs0
  simpa only [h,γ,T,F.flow_zero,nativeTransverseCoordinates,RelativeGradientFlow.π] using hpos

/-- A q-point on the actual selected orbit cannot lie below the p-axis's
upper endpoint: forward index-zero flow would place it in the disjoint p chart. -/
theorem q_level_ge_axis_end
    (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g) (B : AxisData D F hp hq)
    (hpq : p≠q) {y : Fin 5→ℝ} (hy : morseNorm 5 y<D.rm q hq)
    (hπ : F.π (g q-B.ν) ((D.chart q hq).χ y)=(D.chart q hq).χ B.u₀) :
    g p+B.ρB^2/2≤g ((D.chart q hq).χ y) := by
  have hρ : B.ρB∈Icc B.ρA B.ρB := ⟨B.base_bounds.1.trans B.base_bounds.2,le_rfl⟩
  let z := B.ρB • B.axis
  have hz : morseNorm 5 z<D.rm p hp := (B.axis_radius_norm hρ).trans_lt B.right
  have hgz : g ((D.chart p hp).χ z)=g p+B.ρB^2/2 := B.axis_height hρ
  have hπz : F.π (g q-B.ν) ((D.chart p hp).χ z)=(D.chart q hq).χ B.u₀ := B.pi_axis hg hρ
  have hflow : F.flow (g ((D.chart p hp).χ z)-g ((D.chart q hq).χ y))
      ((D.chart p hp).χ z)=(D.chart q hq).χ y := by
    apply F.flow_injective (g ((D.chart q hq).χ y)-(g q-B.ν))
    rw [F.add,show g ((D.chart p hp).χ z)-g ((D.chart q hq).χ y)+
      (g ((D.chart q hq).χ y)-(g q-B.ν))=g ((D.chart p hp).χ z)-(g q-B.ν) by ring]
    change F.π (g q-B.ν) ((D.chart p hp).χ z)=F.π (g q-B.ν) ((D.chart q hq).χ y)
    rw [hπz,hπ]
  by_contra hn
  have ht : 0≤g ((D.chart p hp).χ z)-g ((D.chart q hq).χ y) := by rw [hgz];linarith
  obtain ⟨l,hl,hl1,hfl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp B.hkp hz ht
  rw [hflow] at hfl
  have hlz : morseNorm 5 (l • z)<D.rm p hp := by
    rw [CancelHdB.morseNorm_smul_pos hl]
    exact (mul_le_of_le_one_left (ModelField.morseNorm_nonneg z) hl1).trans_lt hz
  have hpball : (D.chart q hq).χ y∈(D.chart p hp).χ '' Metric.ball 0 (D.chart p hp).R' := by
    rw [hfl]
    exact CancelHdB.chart_p_mem_image_ball hp hlz
  exact Set.disjoint_left.mp (D.disjoint p hp q hq hpq) hpball (CancelHdB.chart_p_mem_image_ball hq hy)

end Poincare4D.NativeRelativeCriticalSwap.NativeQAxisGeometry
