import B7SectorNormal

noncomputable section
set_option autoImplicit false
open Set Filter Topology
open scoped ContDiff
namespace Poincare4D.B7SectorSplice

open SSRimCharts (polar polar_argNear norm_polar polar_reconstruct)
open SmoothStageLead (argNear)

local notation "V" => ℝ × ℝ
local notation "D" => V →L[ℝ] V
local notation "dx" => ContinuousLinearMap.fst ℝ ℝ ℝ
local notation "dy" => ContinuousLinearMap.snd ℝ ℝ ℝ

/-- Determinant in the ordered real and imaginary coordinates. -/
def jac (L : D) : ℝ :=
  (L (1,0)).1 * (L (0,1)).2 - (L (0,1)).1 * (L (1,0)).2

private theorem columns (L : D) (v : V) :
    L v = v.1 • L (1,0) + v.2 • L (0,1) := by
  rw [← map_smul, ← map_smul, ← map_add]
  congr 1
  ext <;> simp

theorem jac_comp (A B : D) : jac (A ∘SL B) = jac A * jac B := by
  simp only [jac, ContinuousLinearMap.comp_apply]
  rw [columns A (B (1,0)), columns A (B (0,1))]
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]
  ring

theorem jac_injective {L : D} (h : jac L ≠ 0) : Function.Injective L := by
  apply (injective_iff_map_eq_zero L).2
  intro x hx
  rw [columns] at hx
  have h1 := congrArg Prod.fst hx
  have h2 := congrArg Prod.snd hx
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul,
    Prod.fst_zero, Prod.snd_zero] at h1 h2
  have hx1 : x.1 * jac L = 0 := by
    rw [jac]
    linear_combination (L (0,1)).2 * h1 - (L (0,1)).1 * h2
  have hx2 : x.2 * jac L = 0 := by
    rw [jac]
    linear_combination (L (1,0)).1 * h2 - (L (1,0)).2 * h1
  exact Prod.ext ((mul_eq_zero.mp hx1).resolve_right h) ((mul_eq_zero.mp hx2).resolve_right h)

/-- Polar coordinates with any constant rotation and either overall sign. -/
def polarXY (sign shift : ℝ) (x : V) : V :=
  (sign * (x.1 * Real.cos (x.2 + shift)), sign * (x.1 * Real.sin (x.2 + shift)))

def polarD (sign shift : ℝ) (x : V) : D :=
  (sign • (x.1 • (-Real.sin (x.2 + shift) • dy) +
    Real.cos (x.2 + shift) • dx)).prod
  (sign • (x.1 • (Real.cos (x.2 + shift) • dy) +
    Real.sin (x.2 + shift) • dx))

theorem hasFDerivAt_polarXY (h k : ℝ) (x : V) :
    HasFDerivAt (polarXY h k) (polarD h k x) x := by
  have hf := (dx).hasFDerivAt (x := x)
  have hg : HasFDerivAt (fun y : V => y.2 + k) dy x :=
    ((dy).hasFDerivAt (x := x)).add_const k
  exact ((hf.mul hg.cos).const_smul h).prodMk ((hf.mul hg.sin).const_smul h)

theorem jac_polar (h k : ℝ) (x : V) : jac (polarD h k x) = h^2 * x.1 := by
  simp [jac, polarD, smul_eq_mul]
  linear_combination h^2 * x.1 * (Real.cos_sq_add_sin_sq (x.2+k))

def twist (P : Scale) (x : V) : V := (R P x.1, K P x.1 * x.2)

def twistD (P : Scale) (x : V) : D :=
  (deriv (R P) x.1 • dx).prod
    (K P x.1 • dy + x.2 • (deriv (K P) x.1 • dx))

theorem hasFDerivAt_twist (P : Scale) (x : V) (hs : 0 < x.1) :
    HasFDerivAt (twist P) (twistD P x) x := by
  have hR := (((R_smooth P hs).differentiableAt (by simp)).hasDerivAt).comp_hasFDerivAt
    x ((dx).hasFDerivAt (x := x))
  have hK := (((K_smooth P).differentiable (by simp) x.1).hasDerivAt).comp_hasFDerivAt
    x ((dx).hasFDerivAt (x := x))
  exact hR.prodMk (hK.mul ((dy).hasFDerivAt (x := x)))

theorem jac_twist (P : Scale) (x : V) :
    jac (twistD P x) = deriv (R P) x.1 * K P x.1 := by
  simp [jac, twistD, smul_eq_mul]

abbrev realCoords := Complex.equivRealProdCLM

def normalXY (P : Scale) (x : V) : V := realCoords (normal P (realCoords.symm x))

private theorem polar_input (x : V) :
    realCoords.symm (polarXY 1 (-(Real.pi / 4)) x) = polar x.1 (x.2 - Real.pi/4) := by
  apply Complex.ext <;> simp [polarXY, polar_re, polar_im, sub_eq_add_neg, realCoords]

private theorem polar_comp_eq (P : Scale) {x : V} (hs : 0 < x.1)
    (ha : |x.2 - Real.pi/4| < Real.pi) :
    normalXY P (polarXY 1 (-(Real.pi / 4)) x) = polarXY (-1) 0 (twist P x) := by
  have harg : (polar x.1 (x.2 - Real.pi/4)).arg = x.2 - Real.pi/4 := by
    simpa [argNear] using (polar_argNear hs (θ := 0) (by simpa using ha))
  rw [normalXY,polar_input,normal,norm_polar hs.le,angle,harg,sub_add_cancel]
  ext <;> simp [polarXY, twist, polar_re, polar_im, realCoords]

/-- Exact positive Cartesian determinant on the punctured existing sector.
The fixed input rotation has unit determinant, so this is also the
determinant in the original signed real normal plane. -/
theorem normal_cartesian_det (P : Scale) {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0) :
    jac (fderiv ℝ (normalXY P) (realCoords u)) =
      R P ‖u‖ * deriv (R P) ‖u‖ * K P ‖u‖ / ‖u‖ := by
  let x : V := (‖u‖, angle u)
  have hs : 0 < x.1 := norm_pos_iff.mpr hn
  have ha : |x.2 - Real.pi/4| < Real.pi := by
    change |u.arg + Real.pi/4 - Real.pi/4| < Real.pi
    rw [add_sub_cancel_right]
    linarith [SSLeafPow.sector_arg hu, Real.pi_pos]
  have hq : polarXY 1 (-(Real.pi / 4)) x = realCoords u := by
    apply realCoords.symm.injective
    rw [polar_input, realCoords.symm_apply_apply]
    change polar ‖u‖ (u.arg + Real.pi/4 - Real.pi/4) = u
    simpa [argNear] using polar_reconstruct 0 u
  have he : (normalXY P ∘ polarXY 1 (-(Real.pi/4))) =ᶠ[𝓝 x]
      (polarXY (-1) 0 ∘ twist P) := by
    have hopen : IsOpen {y : V | 0 < y.1 ∧ |y.2 - Real.pi/4| < Real.pi} :=
      (isOpen_lt continuous_const continuous_fst).inter
        (isOpen_lt ((continuous_snd.sub continuous_const).abs) continuous_const)
    filter_upwards [hopen.mem_nhds (show x ∈ _ from ⟨hs,ha⟩)] with y hy
    exact polar_comp_eq P hy.1 hy.2
  have hf : DifferentiableAt ℝ (normalXY P) (realCoords u) := by
    have hi := realCoords.symm.differentiableAt (x := realCoords u)
    have hg := (normal_contDiffAt P hu hn).differentiableAt (by simp)
    have hg' : DifferentiableAt ℝ (normal P) (realCoords.symm (realCoords u)) := by
      rw [realCoords.symm_apply_apply]
      exact hg
    exact realCoords.differentiableAt.comp _ (hg'.comp _ hi)
  have hA : HasFDerivAt (normalXY P) (fderiv ℝ (normalXY P) (realCoords u))
      (polarXY 1 (-(Real.pi/4)) x) := hq ▸ hf.hasFDerivAt
  have hB := (hasFDerivAt_polarXY (-1) 0 (twist P x)).comp x (hasFDerivAt_twist P x hs)
  have he' := (hA.comp x (hasFDerivAt_polarXY 1 (-(Real.pi/4)) x)).congr_of_eventuallyEq he.symm
  have hd := congrArg jac (he'.fderiv.symm.trans hB.fderiv)
  rw [jac_comp,jac_comp,jac_polar,jac_polar,jac_twist] at hd
  apply (eq_div_iff hs.ne').2
  simpa [x,twist, mul_assoc] using hd

theorem normal_full_rank (P : Scale) {u : ℂ} (hu : u ∈ SSLeafPow.sector) (hn : u ≠ 0) :
    Function.Injective (fderiv ℝ (normalXY P) (realCoords u)) := by
  have hs := norm_pos_iff.mpr hn
  have hk : 0 < K P ‖u‖ := by linarith [(K_bounds P ‖u‖).1]
  apply jac_injective
  rw [normal_cartesian_det P hu hn]
  exact (div_pos (mul_pos (mul_pos (R_pos P hs) (R_deriv_pos P hs)) hk) hs).ne'

end Poincare4D.B7SectorSplice
