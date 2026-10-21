/- Proof reuse: verbatim generic norm-change body from frozen commit2a19854d5d12db23a7cb67ad43647ac027cbffa5, RadialNormChange.lean. Only unrelated ActualPhysicalBasePairSquare import removed and namespace relocated, avoiding the old proper-handle dependency closure. This is reused mathematics, not a newly discovered radial theorem. Original source SHA256 e97860e885d2ab12f05d8bcfbb03f24758ae69233f929c4a219417de1bee77af. -/
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Topology

namespace Poincare4D.ActualQuarterCylinderCube.RadialReuse

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Global change of radial norm through an actual continuous linear
isomorphism. At zero real division gives zero, without a singular extension. -/
def radial (L : E ≃L[ℝ] F) (x : E) : F := (‖x‖ / ‖L x‖) • L x

@[simp] theorem radial_zero (L : E ≃L[ℝ] F) : radial L 0 = 0 := by simp [radial]

theorem norm_radial (L : E ≃L[ℝ] F) (x : E) : ‖radial L x‖ = ‖x‖ := by
  by_cases hx : x=0
  · simp [hx]
  have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx)
  rw [radial,norm_smul,Real.norm_eq_abs,abs_of_nonneg (div_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact div_mul_cancel₀ _ hL

theorem radial_smul (L : E ≃L[ℝ] F) {c : ℝ} (hc : 0 ≤ c) (x : E) :
    radial L (c • x) = c • radial L x := by
  by_cases hc0 : c=0
  · simp [hc0]
  simp only [radial,map_smul,norm_smul,Real.norm_eq_abs,abs_of_nonneg hc]
  rw [mul_div_mul_left _ _ hc0,smul_smul,smul_smul]
  congr 1
  ring

theorem radial_inverse (L : E ≃L[ℝ] F) (x : E) : radial L.symm (radial L x) = x := by
  by_cases hx : x=0
  · simp [hx]
  have hxnorm : ‖x‖ ≠ 0 := norm_ne_zero_iff.mpr hx
  have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx)
  change radial L.symm ((‖x‖ / ‖L x‖) • L x) = x
  rw [radial_smul L.symm (div_nonneg (norm_nonneg _) (norm_nonneg _)),radial]
  simp only [L.symm_apply_apply,smul_smul]
  rw [div_mul_div_cancel₀ hL,div_self hxnorm,one_smul]

/-- The zero case uses the EXACT norm identity, so continuity is proved at
zero, rather than silently using division continuity there. -/
theorem continuous_radial (L : E ≃L[ℝ] F) : Continuous (radial L) := by
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases hx : x=0
  · subst x
    apply Metric.continuousAt_iff.mpr
    intro ε hε
    refine ⟨ε,hε,?_⟩
    intro y hy
    simpa [dist_eq_norm,norm_radial] using hy
  · have hL : ‖L x‖ ≠ 0 := norm_ne_zero_iff.mpr (L.map_ne_zero_iff.mpr hx)
    exact (continuous_norm.continuousAt.div (L.continuous.continuousAt.norm) hL).smul
      L.continuous.continuousAt

/-- Explicit global norm-change homeomorphism, with the reverse radial map
as true inverse and both continuities, including zero. -/
def radialHomeomorph (L : E ≃L[ℝ] F) : E ≃ₜ F where
  toFun := radial L
  invFun := radial L.symm
  left_inv := radial_inverse L
  right_inv := radial_inverse L.symm
  continuous_toFun := continuous_radial L
  continuous_invFun := continuous_radial L.symm

end Poincare4D.ActualQuarterCylinderCube.RadialReuse
