import NativeTransverseField
import Mathlib.Topology.MetricSpace.Thickening

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical RealInnerProductSpace
namespace Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.GradientLikeStrip
open ProperCobordism NativeComparisonTransport ProperMorseHandleCharts
open NativeTransverseFieldTargets
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
variable {U : Opens P} {g : CappedCylinder (U:Set P)→ℝ} {a b : ℝ}
  {crit : Finset (CappedCylinder (U:Set P))}
private local instance fiveIsManifold : IsManifold fiveModel ∞ (CappedCylinder (U:Set P)) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

/-- Only raw chart, numeric, actual-flow and whole-band data. No axis projection
or successful cone conclusion is an input. -/
structure AxisData (D : GradientLikeStrip fiveModel g a b crit) (F : RelativeGradientFlow D)
    {p q : CappedCylinder (U:Set P)} (hp : p∈crit) (hq : q∈crit) where
  hkp : (D.chart p hp).k=0
  hkq : (D.chart q hq).k=1
  ν : ℝ
  γ : ℝ
  ρA : ℝ
  ρB : ℝ
  lo : ℝ
  hi : ℝ
  u₀ : Fin 5→ℝ
  y₀ : Fin 5→ℝ
  hν : 0<ν
  hγ : 0<γ
  levels : g p+γ<g q-ν
  u_mem : morseNorm 5 u₀<D.rm q hq
  u_pure : posPart (D.chart q hq).hk u₀=0
  u_sq : morseNorm 5 u₀^2=2*ν
  y_mem : morseNorm 5 y₀<D.rm p hp
  y_sq : morseNorm 5 y₀^2=2*γ
  entry : F.flow ((g q-ν)-(g p+γ)) ((D.chart q hq).χ u₀)=(D.chart p hp).χ y₀
  left : (D.chart p hp).r₀<ρA
  base_bounds : ρA≤Real.sqrt (2*γ) ∧ Real.sqrt (2*γ)≤ρB
  right : ρB<D.rm p hp
  heights : Icc (g p+ρA^2/2) (g p+ρB^2/2)⊆Ioo a b
  avoids : ∀ x, g x∈Icc (g p+ρA^2/2) (g p+ρB^2/2) →
    ∀ r hr, x∉D.closedSmallBall r hr
  regular : g ⁻¹' Icc (g p+ρA^2/2) (g p+ρB^2/2)⊆F.regularFlowDomain (g q-ν)
  lo_bound : lo<g p+ρA^2/2
  hi_bound : g p+ρB^2/2<hi

variable {D : GradientLikeStrip fiveModel g a b crit} {F : RelativeGradientFlow D}
  {p q : CappedCylinder (U:Set P)} {hp : p∈crit} {hq : q∈crit}

private theorem index_zero_chart_value (hk : (D.chart p hp).k=0)
    (y : Fin 5→ℝ) (hy : morseNorm 5 y≤(D.chart p hp).R) :
    g ((D.chart p hp).χ y)=g p+morseNorm 5 y^2/2 := by
  have hn := CancellationTransit.negPart_eq_zero_of_index_zero' hk y
  have hs := morseNorm_sq_eq_negPart_add_posPart (D.chart p hp).hk y
  rw [hn,norm_zero,zero_pow (by decide : 2≠0),zero_add] at hs
  rw [(D.chart p hp).hnorm y hy,morseNormalForm_split,hn,norm_zero]
  rw [←hs]
  ring

namespace AxisData
variable (B : AxisData D F hp hq)

def axis : Fin 5→ℝ := (morseNorm 5 B.y₀)⁻¹ • B.y₀

theorem y_norm_pos : 0<morseNorm 5 B.y₀ := by
  have hn := ModelField.morseNorm_nonneg B.y₀
  nlinarith [B.y_sq,B.hγ]

theorem y_norm_eq : morseNorm 5 B.y₀=Real.sqrt (2*B.γ) := by
  rw [←B.y_sq,Real.sqrt_sq (ModelField.morseNorm_nonneg B.y₀)]

theorem axis_norm : morseNorm 5 B.axis=1 := by
  rw [axis,IndexZeroFlowRay.morseNorm_smul',abs_of_pos (inv_pos.mpr B.y_norm_pos),
    inv_mul_cancel₀ B.y_norm_pos.ne']

theorem base_axis : morseNorm 5 B.y₀ • B.axis=B.y₀ := by
  rw [axis,smul_smul,mul_inv_cancel₀ B.y_norm_pos.ne',one_smul]

theorem rhoA_pos : 0<B.ρA := (D.chart p hp).hr₀.trans B.left

theorem axis_radius_norm {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) : morseNorm 5 (ρ • B.axis)=ρ := by
  rw [IndexZeroFlowRay.morseNorm_smul',B.axis_norm,mul_one,abs_of_pos (B.rhoA_pos.trans_le hρ.1)]

theorem axis_height {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    g ((D.chart p hp).χ (ρ • B.axis))=g p+ρ^2/2 := by
  have hyR : morseNorm 5 (ρ • B.axis)≤(D.chart p hp).R :=
    (B.axis_radius_norm hρ).le.trans ((hρ.2.trans B.right.le).trans (D.hrm p hp).2)
  rw [index_zero_chart_value B.hkp _ hyR,B.axis_radius_norm hρ]

theorem radius_height_mem {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    g p+ρ^2/2∈Icc (g p+B.ρA^2/2) (g p+B.ρB^2/2) := by
  have hr := B.rhoA_pos
  constructor <;> nlinarith [hρ.1,hρ.2,sq_nonneg (ρ-B.ρA),sq_nonneg (B.ρB-ρ)]

/-- Actual index-zero flow carries every larger positive radius to every
smaller one in the band at their literal difference of heights. -/
theorem flow_axis_to_radius (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ σ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) (hσ : σ∈Icc B.ρA B.ρB) (hσρ : σ≤ρ) :
    F.flow ((ρ^2-σ^2)/2) ((D.chart p hp).χ (ρ • B.axis))=
      (D.chart p hp).χ (σ • B.axis) := by
  have hρ0 := B.rhoA_pos.trans_le hρ.1
  have hσ0 := B.rhoA_pos.trans_le hσ.1
  have hρrm : morseNorm 5 (ρ • B.axis)<D.rm p hp := by
    rw [B.axis_radius_norm hρ];exact hρ.2.trans_lt B.right
  have ht : 0≤(ρ^2-σ^2)/2 := by nlinarith
  obtain ⟨l,hl0,hl1,hl⟩ := IndexZeroFlowRay.native_flow_ray_of_index_zero F hp B.hkp hρrm ht
  have hρlev := B.radius_height_mem hρ
  have hσlev := B.radius_height_mem hσ
  have he := F.f_flow_eq_sub_of_levels hg
    (x := (D.chart p hp).χ (ρ • B.axis)) (T := (ρ^2-σ^2)/2)
    (by rw [B.axis_height hρ];exact ⟨(B.heights hρlev).1.le,(B.heights hρlev).2.le⟩)
    (by rw [B.axis_height hρ];convert (show g p+σ^2/2∈Icc a b from
      ⟨(B.heights hσlev).1.le,(B.heights hσlev).2.le⟩) using 1 <;> ring)
    (by
      intro x hx r hr hm
      apply B.avoids x ?_ r hr (D.smallBall_subset_closedSmallBall r hr hm)
      rw [B.axis_height hρ] at hx
      have hend : g p+ρ^2/2-(ρ^2-σ^2)/2=g p+σ^2/2 := by ring
      rw [hend] at hx
      exact Set.ordConnected_Icc.uIcc_subset hρlev hσlev hx)
    _ right_mem_uIcc
  have hlrm : morseNorm 5 (l • (ρ • B.axis))<D.rm p hp := by
    rw [IndexZeroFlowRay.morseNorm_smul',abs_of_pos hl0,B.axis_radius_norm hρ]
    exact (show l*ρ≤ρ by nlinarith).trans_lt (hρ.2.trans_lt B.right)
  rw [hl,index_zero_chart_value B.hkp _ (hlrm.le.trans (D.hrm p hp).2),
    IndexZeroFlowRay.morseNorm_smul',abs_of_pos hl0,B.axis_radius_norm hρ,B.axis_height hρ] at he
  have hs : (l*ρ)^2=σ^2 := by linarith
  have hlρ : l*ρ=σ := (sq_eq_sq₀ (mul_pos hl0 hρ0).le hσ0.le).mp hs
  rw [hl,smul_smul,hlρ]

/-- Every point of the entire actual axis segment lies on the supplied actual
entry orbit, with its original level parameter. -/
theorem axis_eq_flow_entry (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    (D.chart p hp).χ (ρ • B.axis)=
      F.flow (B.γ-ρ^2/2) ((D.chart p hp).χ B.y₀) := by
  have hb : morseNorm 5 B.y₀∈Icc B.ρA B.ρB := by rw [B.y_norm_eq];exact B.base_bounds
  rcases le_total (morseNorm 5 B.y₀) ρ with hle|hle
  · have h := B.flow_axis_to_radius hg hρ hb hle
    rw [B.base_axis,B.y_sq] at h
    have he := congrArg (F.flow (B.γ-ρ^2/2)) h
    rw [F.add,show (ρ^2-2*B.γ)/2+(B.γ-ρ^2/2)=0 by ring,F.flow_zero] at he
    exact he
  · have h := B.flow_axis_to_radius hg hb hρ hle
    rw [B.base_axis,B.y_sq] at h
    convert h.symm using 1 <;> ring

/-- Stage1: the literal original projection is constant on the WHOLE actual
positive axis segment. No projection constancy assumption is used. -/
theorem pi_axis (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    F.π (g q-B.ν) ((D.chart p hp).χ (ρ • B.axis))=(D.chart q hq).χ B.u₀ := by
  unfold RelativeGradientFlow.π
  rw [B.axis_height hρ,B.axis_eq_flow_entry hg hρ,F.add]
  rw [←B.entry,F.add]
  convert F.flow_zero ((D.chart q hq).χ B.u₀) using 1 <;> congr 1 <;> ring

theorem axis_mem_tube (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    (D.chart p hp).χ (ρ • B.axis)∈nativeTransverseTube F hq B.lo B.hi (g q-B.ν) := by
  constructor
  · rw [mem_preimage,B.axis_height hρ]
    have hh := B.radius_height_mem hρ
    exact ⟨B.lo_bound.trans_le hh.1,hh.2.trans_lt B.hi_bound⟩
  · change F.π (g q-B.ν) _∈(D.chart q hq).χ '' {y | morseNorm 5 y<D.rm q hq}
    rw [B.pi_axis hg hρ]
    exact ⟨B.u₀,B.u_mem,rfl⟩

theorem zeta_axis (hg : ContMDiff fiveModel 𝓘(ℝ,ℝ) ∞ g)
    {ρ : ℝ} (hρ : ρ∈Icc B.ρA B.ρB) :
    nativeTransverseZeta F hq (g q-B.ν) ((D.chart p hp).χ (ρ • B.axis))=0 := by
  unfold nativeTransverseZeta nativeTransverseCoordinates
  rw [B.pi_axis hg hρ,(D.chart q hq).χ.left_inv
    ((D.chart q hq).hsrc B.u₀ (B.u_mem.le.trans (D.hrm q hq).2)),B.u_pure]

end AxisData
end Poincare4D.NativeRelativeCriticalSwap.CancelAxisTube
