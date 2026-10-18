import HalfDiskParameterMap
import HalfDiskCollarDomain

/-! The actual parameter map has an explicit inverse on the entire half-disk.
The closed, open and boundary image equalities use the same map and keep both
complete boundary arcs, including the two corner parameters. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
open Set Metric Topology

/-- The literal closed upper half of the unit disk. -/
def closedHalfDisk : Set ℂ := {z | ‖z‖ ≤ 1 ∧ 0 ≤ z.im}

/-- Its actual two-dimensional interior. -/
def openHalfDisk : Set ℂ := {z | ‖z‖ < 1 ∧ 0 < z.im}

/-- Explicit inverse, defined continuously on the entire plane. -/
def psi (z : ℂ) : ℂ := ⟨z.re, 2*z.im - Real.sqrt (height z)⟩

private theorem norm_le_one_iff (z : ℂ) :
    ‖z‖ ≤ 1 ↔ z.re^2 + z.im^2 ≤ 1 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

private theorem norm_lt_one_iff (z : ℂ) :
    ‖z‖ < 1 ↔ z.re^2 + z.im^2 < 1 := by
  have hs := Complex.sq_norm z
  rw [Complex.normSq_apply] at hs
  constructor <;> intro h <;> nlinarith [norm_nonneg z]

private theorem height_nonneg {z : ℂ} (hz : ‖z‖ ≤ 1) : 0 ≤ height z := by
  have h := (norm_le_one_iff z).mp hz
  dsimp [height]
  nlinarith [sq_nonneg z.im]

private theorem root_bounds {z : ℂ} (hz : ‖z‖ ≤ 1) :
    -Real.sqrt (height z) ≤ z.im ∧ z.im ≤ Real.sqrt (height z) := by
  have h := (norm_le_one_iff z).mp hz
  have hs := Real.sq_sqrt (height_nonneg hz)
  have hn := Real.sqrt_nonneg (height z)
  apply abs_le_of_sq_le_sq'
  · have he : height z = 1-z.re^2 := rfl
    nlinarith
  · exact hn

private theorem root_strict_bounds {z : ℂ} (hz : ‖z‖ < 1) :
    -Real.sqrt (height z) < z.im ∧ z.im < Real.sqrt (height z) := by
  have h := (norm_lt_one_iff z).mp hz
  have hs := Real.sq_sqrt (height_nonneg hz.le)
  have hsq : z.im^2 < (Real.sqrt (height z))^2 := by
    have he : height z = 1-z.re^2 := rfl
    nlinarith
  have ha := sq_lt_sq.mp hsq
  rw [abs_of_nonneg (Real.sqrt_nonneg _)] at ha
  exact abs_lt.mp ha

/-- The inverse formula has no restriction on its domain for continuity. -/
theorem continuous_psi : Continuous psi := by
  have h : Continuous (fun z : ℂ => (z.re, 2*z.im - Real.sqrt (height z))) := by
    unfold height
    fun_prop
  exact Complex.equivRealProdCLM.symm.continuous.comp h

theorem phi_mem_closedHalfDisk {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    phi z ∈ closedHalfDisk := by
  rw [phi_eq_vertical_of_mem_closedBall hz]
  have hz' := mem_closedBall_zero_iff.mp hz
  obtain ⟨hl, hu⟩ := root_bounds hz'
  have hs := Real.sq_sqrt (height_nonneg hz')
  have hn := Real.sqrt_nonneg (height z)
  have hy : 0 ≤ (z.im + Real.sqrt (height z))/2 := by linarith
  have hys : (z.im + Real.sqrt (height z))/2 ≤ Real.sqrt (height z) := by linarith
  have hsq := (sq_le_sq₀ hy hn).mpr hys
  refine ⟨(norm_le_one_iff _).mpr ?_, hy⟩
  dsimp [vertical]
  have he : height z = 1-z.re^2 := rfl
  nlinarith

theorem psi_mem_closedBall {z : ℂ} (hz : z ∈ closedHalfDisk) :
    psi z ∈ closedBall (0 : ℂ) 1 := by
  have hs := Real.sq_sqrt (height_nonneg hz.1)
  have hn := Real.sqrt_nonneg (height z)
  have h := (norm_le_one_iff z).mp hz.1
  have hib : z.im ≤ Real.sqrt (height z) := (root_bounds hz.1).2
  have hb : -(Real.sqrt (height z)) ≤ 2*z.im - Real.sqrt (height z) ∧
      2*z.im - Real.sqrt (height z) ≤ Real.sqrt (height z) := by
    constructor <;> linarith [hz.2]
  have hsq := sq_le_sq' hb.1 hb.2
  apply mem_closedBall_zero_iff.mpr
  apply (norm_le_one_iff _).mpr
  dsimp [psi]
  have he : height z = 1-z.re^2 := rfl
  nlinarith

theorem psi_phi_of_mem_closedBall {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    psi (phi z) = z := by
  rw [phi_eq_vertical_of_mem_closedBall hz]
  apply Complex.ext
  · rfl
  · dsimp [psi, vertical, height]
    ring

theorem phi_psi_of_mem_closedHalfDisk {z : ℂ} (hz : z ∈ closedHalfDisk) : phi (psi z) = z := by
  rw [phi_eq_vertical_of_mem_closedBall (psi_mem_closedBall hz)]
  apply Complex.ext
  · rfl
  · dsimp [psi, vertical, height]
    ring

/-- The entire closed disk, with its original parameters, is a half-disk. -/
def homeomorph : closedBall (0 : ℂ) 1 ≃ₜ closedHalfDisk where
  toFun z := ⟨phi z, phi_mem_closedHalfDisk z.property⟩
  invFun z := ⟨psi z, psi_mem_closedBall z.property⟩
  left_inv z := Subtype.ext (psi_phi_of_mem_closedBall z.property)
  right_inv z := Subtype.ext (phi_psi_of_mem_closedHalfDisk z.property)
  continuous_toFun := (continuous_phi.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_psi.comp continuous_subtype_val).subtype_mk _

theorem phi_mem_openHalfDisk {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    phi z ∈ openHalfDisk := by
  have hz' := mem_ball_zero_iff.mp hz
  rw [phi_eq_vertical_of_mem_closedBall (mem_closedBall_zero_iff.mpr hz'.le)]
  obtain ⟨hl, hu⟩ := root_strict_bounds hz'
  have hs := Real.sq_sqrt (height_nonneg hz'.le)
  have hn := Real.sqrt_nonneg (height z)
  have hy : 0 < (z.im + Real.sqrt (height z))/2 := by linarith
  have hys : (z.im + Real.sqrt (height z))/2 < Real.sqrt (height z) := by linarith
  have hsq := (sq_lt_sq₀ hy.le hn).mpr hys
  refine ⟨(norm_lt_one_iff _).mpr ?_, hy⟩
  dsimp [vertical]
  have he : height z = 1-z.re^2 := rfl
  nlinarith

theorem psi_mem_ball {z : ℂ} (hz : z ∈ openHalfDisk) :
    psi z ∈ ball (0 : ℂ) 1 := by
  have hs := Real.sq_sqrt (height_nonneg hz.1.le)
  have hib := (root_strict_bounds hz.1).2
  have hl : -(Real.sqrt (height z)) < 2*z.im - Real.sqrt (height z) := by linarith [hz.2]
  have hu : 2*z.im - Real.sqrt (height z) < Real.sqrt (height z) := by linarith
  have hsq := sq_lt_sq' hl hu
  apply mem_ball_zero_iff.mpr
  apply (norm_lt_one_iff _).mpr
  dsimp [psi]
  have he : height z = 1-z.re^2 := rfl
  nlinarith

theorem image_phi_closedBall : phi '' closedBall (0 : ℂ) 1 = closedHalfDisk := by
  apply Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact phi_mem_closedHalfDisk hw
  · intro z hz
    exact ⟨psi z, psi_mem_closedBall hz, phi_psi_of_mem_closedHalfDisk hz⟩

theorem image_phi_ball : phi '' ball (0 : ℂ) 1 = openHalfDisk := by
  apply Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    exact phi_mem_openHalfDisk hw
  · intro z hz
    exact ⟨psi z, psi_mem_ball hz, phi_psi_of_mem_closedHalfDisk ⟨hz.1.le, hz.2.le⟩⟩

private theorem boundary_iff (z : ℂ) :
    z ∈ halfBoundary ↔ z ∈ closedHalfDisk ∧ z ∉ openHalfDisk := by
  have hs := Complex.sq_norm z
  constructor
  · rintro ⟨hn, hi, he⟩
    refine ⟨⟨hn, hi⟩, ?_⟩
    rintro ⟨hn', hi'⟩
    rcases he with he | he
    · nlinarith [norm_nonneg z]
    · linarith
  · rintro ⟨⟨hn, hi⟩, hnot⟩
    refine ⟨hn, hi, ?_⟩
    by_cases hnorm : ‖z‖ < 1
    · exact Or.inr (le_antisymm (le_of_not_gt (fun him => hnot ⟨hnorm, him⟩)) hi)
    · left
      have he : ‖z‖ = 1 := le_antisymm hn (le_of_not_gt hnorm)
      nlinarith

/-- Both complete marked arcs, including the corners, form the sphere image. -/
theorem image_phi_sphere : phi '' sphere (0 : ℂ) 1 = halfBoundary := by
  apply Subset.antisymm
  · rintro z ⟨w, hw, rfl⟩
    have hwn : ‖w‖ = 1 := mem_sphere_zero_iff_norm.mp hw
    have hwc := mem_closedBall_zero_iff.mpr hwn.le
    apply (boundary_iff _).mpr
    refine ⟨phi_mem_closedHalfDisk hwc, ?_⟩
    intro hstrict
    have hb := mem_ball_zero_iff.mp (psi_mem_ball hstrict)
    rw [psi_phi_of_mem_closedBall hwc] at hb
    exact (not_lt_of_ge hwn.ge) hb
  · intro z hz
    obtain ⟨hhalf, hnot⟩ := (boundary_iff z).mp hz
    have hwc := psi_mem_closedBall hhalf
    refine ⟨psi z, ?_, phi_psi_of_mem_closedHalfDisk hhalf⟩
    apply mem_sphere_zero_iff_norm.mpr
    apply le_antisymm (mem_closedBall_zero_iff.mp hwc)
    apply le_of_not_gt
    intro hlt
    have hp := phi_mem_openHalfDisk (mem_ball_zero_iff.mpr hlt)
    rw [phi_psi_of_mem_closedHalfDisk hhalf] at hp
    exact hnot hp

/-- The complete lower semicircle is the straight diameter, with its x parameter. -/
theorem phi_lower_semicircle (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    phi (⟨x, -Real.sqrt (1-x^2)⟩ : ℂ) = (x : ℂ) := by
  have ha : 0 ≤ 1-x^2 := by nlinarith [sq_le_sq' hx.1 hx.2]
  have hs := Real.sq_sqrt ha
  have hz : (⟨x, -Real.sqrt (1-x^2)⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    apply mem_closedBall_zero_iff.mpr
    apply (norm_le_one_iff _).mpr
    dsimp
    nlinarith
  rw [phi_eq_vertical_of_mem_closedBall hz]
  apply Complex.ext
  · rfl
  · dsimp [vertical, height]
    ring

theorem phi_upper_semicircle (x : ℝ) (hx : x ∈ Icc (-1 : ℝ) 1) :
    phi (⟨x, Real.sqrt (1-x^2)⟩ : ℂ) = (⟨x, Real.sqrt (1-x^2)⟩ : ℂ) := by
  have ha : 0 ≤ 1-x^2 := by nlinarith [sq_le_sq' hx.1 hx.2]
  have hs := Real.sq_sqrt ha
  have hz : (⟨x, Real.sqrt (1-x^2)⟩ : ℂ) ∈ closedBall (0 : ℂ) 1 := by
    apply mem_closedBall_zero_iff.mpr
    apply (norm_le_one_iff _).mpr
    dsimp
    nlinarith
  rw [phi_eq_vertical_of_mem_closedBall hz]
  apply Complex.ext
  · rfl
  · dsimp [vertical, height]
    ring

end Poincare4D.WhitneyBoundaryConsumer.HalfDiskParameter
