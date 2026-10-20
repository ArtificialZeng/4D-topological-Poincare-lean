import NormalPlaneCutoff
import DifferentialGeometry.External.TauCeti.Geometry.Manifold.IntegralCurve.Flow

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Manifold Filter Topology
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualTubeParallelAmbientIsotopy
open ActualSmoothMorseNormalProducts

variable (V : E2 → E2)
  (hV : ContDiff ℝ ∞ V)
include hV

private theorem field_smooth_one :
    ContMDiff 𝓘(ℝ,E2) (𝓘(ℝ,E2)).tangent 1
      (fun x => (⟨x,V x⟩ : TangentBundle 𝓘(ℝ,E2) E2)) :=
  contMDiff_vectorSpace_iff_contDiff.mpr (hV.of_le (by norm_num))

/-- A zero of the actual field has a genuinely constant maximal trajectory. -/
theorem compactPlaneFlow_stationary (x : E2) (hx : V x = 0) (t : ℝ) :
    maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t = x := by
  have hc : IsMIntegralCurve (I:=𝓘(ℝ,E2)) (fun _ : ℝ => x) V := isMIntegralCurve_const hx
  have h0 : (0:ℝ) ∈ Ioo (-|t|-1) (|t|+1) := by
    constructor <;> linarith [abs_nonneg t]
  have ht : t ∈ Ioo (-|t|-1) (|t|+1) := by
    constructor <;> linarith [le_abs_self t,neg_abs_le t]
  exact IsMIntegralCurveOn.eqOn_maximalIntegralCurve (field_smooth_one V hV)
    (hc.isMIntegralCurveOn _) h0 rfl ht

/-- Uniqueness prevents a nonconstant trajectory from crossing into the
stationary exterior. Its only possible exterior point is its initial point. -/
theorem compactPlaneFlow_image_in_insert
    (K : Set E2) (hoff : ∀x,x∉K→V x=0) (x : E2)
    (t : ℝ) (ht : t∈maximalIntegralCurveInterval (I:=𝓘(ℝ,E2)) V x) :
    maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t ∈ insert x K := by
  by_cases hy : maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t∈K
  · exact mem_insert_of_mem x hy
  · have hzero := zero_mem_maximalIntegralCurveInterval (x:=x) (field_smooth_one V hV).contMDiffAt
    have hback := TauCeti.maximalIntegralCurve_add (field_smooth_one V hV) ht
      (show t + (-t) ∈ maximalIntegralCurveInterval (I:=𝓘(ℝ,E2)) V x by simpa using hzero)
    rw [add_neg_cancel,maximalIntegralCurve_zero hzero] at hback
    have hstationary := compactPlaneFlow_stationary V hV
      (maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t) (hoff _ hy) (-t)
    exact mem_insert_iff.mpr (Or.inl (hback.trans hstationary).symm)

/-- Actual compact support gives actual all-time existence, via compact
confinement and the proved finite-time escape theorem. -/
theorem compactPlaneFlow_domain_univ
    (K : Set E2) (hK : IsCompact K) (hoff : ∀x,x∉K→V x=0) (x : E2) :
    maximalIntegralCurveInterval (I:=𝓘(ℝ,E2)) V x = univ := by
  have hzero := zero_mem_maximalIntegralCurveInterval (x:=x) (field_smooth_one V hV).contMDiffAt
  exact maximalIntegralCurveInterval_eq_univ_of_isCompact_of_mapsTo
    (field_smooth_one V hV) hzero (hK.insert x)
    (fun t ht => compactPlaneFlow_image_in_insert V hV K hoff x t ht)

/-- The very same maximal trajectories have the true autonomous flow law. -/
theorem compactPlaneFlow_add
    (K : Set E2) (hK : IsCompact K) (hoff : ∀x,x∉K→V x=0)
    (x : E2) (s t : ℝ) :
    maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x (s+t)=
      maximalIntegralCurve (I:=𝓘(ℝ,E2)) V (maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x s) t :=
  TauCeti.maximalIntegralCurve_add (field_smooth_one V hV)
    (by rw [compactPlaneFlow_domain_univ V hV K hK hoff]; exact mem_univ _)
    (by rw [compactPlaneFlow_domain_univ V hV K hK hoff]; exact mem_univ _)

/-- Genuine joint C∞ of those actual complete trajectories. -/
theorem compactPlaneFlow_smooth
    (K : Set E2) (hK : IsCompact K) (hoff : ∀x,x∉K→V x=0) :
    ContMDiff ((𝓘(ℝ,E2)).prod 𝓘(ℝ,ℝ)) 𝓘(ℝ,E2) ∞
      (fun p : E2×ℝ => maximalIntegralCurve (I:=𝓘(ℝ,E2)) V p.1 p.2) := by
  have hfull : TauCeti.maximalIntegralCurveFlowDomain (I:=𝓘(ℝ,E2)) V = univ := by
    apply eq_univ_of_forall
    intro p
    change p.2∈maximalIntegralCurveInterval (I:=𝓘(ℝ,E2)) V p.1
    rw [compactPlaneFlow_domain_univ V hV K hK hoff]
    exact mem_univ _
  have hsm := TauCeti.contMDiffOn_maximalIntegralCurve (v:=V) (n:=(⊤ : ℕ∞))
    (by norm_num) (contMDiff_vectorSpace_iff_contDiff.mpr hV)
  rw [hfull] at hsm
  exact contMDiffOn_univ.mp hsm

/-- Each actual time map is a genuine diffeomorphism; inverse is negative time. -/
def compactPlaneFlowDiffeomorph
    (K : Set E2) (hK : IsCompact K) (hoff : ∀x,x∉K→V x=0) (t : ℝ) :
    E2 ≃ₘ⟮𝓘(ℝ,E2),𝓘(ℝ,E2)⟯ E2 where
  toFun x := maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t
  invFun x := maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x (-t)
  left_inv x := by
    change maximalIntegralCurve (I:=𝓘(ℝ,E2)) V (maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x t) (-t)=x
    rw [←compactPlaneFlow_add V hV K hK hoff,add_neg_cancel]
    exact maximalIntegralCurve_zero
      (zero_mem_maximalIntegralCurveInterval (x:=x) (field_smooth_one V hV).contMDiffAt)
  right_inv x := by
    change maximalIntegralCurve (I:=𝓘(ℝ,E2)) V (maximalIntegralCurve (I:=𝓘(ℝ,E2)) V x (-t)) t=x
    rw [←compactPlaneFlow_add V hV K hK hoff,neg_add_cancel]
    exact maximalIntegralCurve_zero
      (zero_mem_maximalIntegralCurveInterval (x:=x) (field_smooth_one V hV).contMDiffAt)
  contMDiff_toFun := (compactPlaneFlow_smooth V hV K hK hoff).comp
    (contMDiff_id.prodMk contMDiff_const)
  contMDiff_invFun := (compactPlaneFlow_smooth V hV K hK hoff).comp
    (contMDiff_id.prodMk contMDiff_const)

end Poincare4D.ActualTubeParallelAmbientIsotopy
