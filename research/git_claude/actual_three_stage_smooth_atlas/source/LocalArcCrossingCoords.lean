import LocalArcCrossingTarget

/-!
# CL-ACTUAL-LOCAL-ARC-CROSSING-CHART: the local-arc branch of the child inverse

Over the local arc `τ ∈ (0, 1/2)`, the child base `(R − s)·e(τ)` lies in the open upper half plane. There
`arg = 2πτ`, so the inverse of the EXACT twisted `childCoord` is `childInvL` (`τ = arg/(2π)`); the outside-arc
branch `1 + arg/(2π)` would be off by one.
- `contDiffOn_childInvL`: `C^∞` on the slit plane, via `log`.
- `childInvL_childCoord`: a left inverse for `τ ∈ (0, 1/2)` and `s < R`.
- `childCoord_childInvL`: a right inverse everywhere.
- `childCoord_image_eqL`, `isOpen_childCoord_imageL`: the child image of an open local-arc set is open.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)

/-! ### The local-arc branch of the child inverse -/

theorem arg_eArg_local {τ : ℝ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) : Complex.arg (eArg τ) = 2 * Real.pi * τ := by
  rw [eArg_eq, Complex.arg_exp_mul_I, toIocMod_eq_self]
  have hπ := Real.pi_pos
  constructor <;> nlinarith [hτ.1, hτ.2]

theorem contDiffOn_childInvL (nC : ℕ) (m : ℤ) (δ : ℝ) : ContDiffOn ℝ ∞ (childInvL nC m δ) childDom := by
  intro y hy
  apply ContDiffAt.contDiffWithinAt
  have hb0 : y.1 ≠ 0 := Complex.slitPlane_ne_zero hy
  have harg : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => Complex.arg y.1) y := by
    have hlog : ContDiffAt ℝ ∞ Complex.log y.1 := (Complex.contDiffAt_log hy).restrict_scalars ℝ
    have : (fun y : ℂ × ℂ => Complex.arg y.1) = fun y => (Complex.log y.1).im := by
      funext y; rw [Complex.log_im]
    rw [this]
    exact Complex.imCLM.contDiff.contDiffAt.comp y (hlog.comp y contDiffAt_fst)
  have hθ : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => Complex.arg y.1 / (2 * Real.pi)) y := harg.div_const _
  have hnorm : ContDiffAt ℝ ∞ (fun y : ℂ × ℂ => ‖y.1‖) y := (contDiffAt_norm ℝ hb0).comp y contDiffAt_fst
  unfold childInvL
  refine (cda_complexMk hθ (contDiffAt_const.sub hnorm)).prodMk ?_
  exact (((contDiff_eArg_zpow (-m)).contDiffAt.comp y hθ).mul contDiffAt_snd).const_smul (δ / normalRadius)

theorem childCoord_fst_eq (nC : ℕ) (m : ℤ) (δ : ℝ) (q : ℂ × ℂ) :
    (childCoord nC m δ q).1 = ((FiniteKinkPorts.outerRadius nC - q.1.im : ℝ) : ℂ) * eArg q.1.re := by
  simp [childCoord, Complex.real_smul]

theorem childInvL_childCoord (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {q : ℂ × ℂ} (hre : q.1.re ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : q.1.im < FiniteKinkPorts.outerRadius nC) : childInvL nC m δ (childCoord nC m δ q) = q := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have hpos : 0 < FiniteKinkPorts.outerRadius nC - q.1.im := by linarith
  have hb := childCoord_fst_eq nC m δ q
  have harg : Complex.arg (childCoord nC m δ q).1 = 2 * Real.pi * q.1.re := by
    rw [hb, Complex.arg_real_mul _ hpos, arg_eArg_local hre]
  have hnorm : ‖(childCoord nC m δ q).1‖ = FiniteKinkPorts.outerRadius nC - q.1.im := by
    rw [hb, norm_mul, norm_eArg, Complex.norm_real, Real.norm_of_nonneg hpos.le, mul_one]
  have hτ : Complex.arg (childCoord nC m δ q).1 / (2 * Real.pi) = q.1.re := by
    rw [harg]; field_simp
  unfold childInvL
  rw [hτ, hnorm]
  refine Prod.ext ?_ ?_
  · apply Complex.ext <;> simp
  · simp only [childCoord]
    rw [← mul_assoc, ← zpow_add₀ (eArg_ne_zero _), neg_add_cancel, zpow_zero, one_mul, smul_smul,
      div_mul_div_cancel₀ hnR.ne', div_self hδ.ne', one_smul]

theorem childCoord_childInvL (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) (y : ℂ × ℂ) :
    childCoord nC m δ (childInvL nC m δ y) = y := by
  have hnR : (0 : ℝ) < normalRadius := by norm_num [normalRadius]
  have he : eArg (Complex.arg y.1 / (2 * Real.pi)) = Complex.exp ((Complex.arg y.1 : ℂ) * Complex.I) := by
    rw [eArg_eq]
    have hπ := Real.pi_pos
    have : (2 * Real.pi * (Complex.arg y.1 / (2 * Real.pi)) : ℝ) = Complex.arg y.1 := by field_simp
    rw [this]
  unfold childCoord childInvL
  refine Prod.ext ?_ ?_
  · simp only
    rw [he, Complex.real_smul]
    have : (FiniteKinkPorts.outerRadius nC - (FiniteKinkPorts.outerRadius nC - ‖y.1‖) : ℝ) = ‖y.1‖ := by ring
    rw [this]
    exact Complex.norm_mul_exp_arg_mul_I y.1
  · simp only
    rw [smul_smul, div_mul_div_cancel₀ hδ.ne', div_self hnR.ne', one_smul, ← mul_assoc, ← zpow_add₀ (eArg_ne_zero _),
      add_neg_cancel, zpow_zero, one_mul]

/-- Over the local arc the child base lies in the upper half plane, hence in the slit plane. -/
theorem childCoord_mem_childDom (nC : ℕ) (m : ℤ) (δ : ℝ) {q : ℂ × ℂ} (hre : q.1.re ∈ Ioo (0 : ℝ) (1 / 2))
    (hR : q.1.im < FiniteKinkPorts.outerRadius nC) : childCoord nC m δ q ∈ childDom := by
  change (childCoord nC m δ q).1 ∈ Complex.slitPlane
  rw [Complex.mem_slitPlane_iff]
  right
  have hpos : 0 < FiniteKinkPorts.outerRadius nC - q.1.im := by linarith
  rw [childCoord_fst_eq, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, eArg_eq,
    Complex.exp_ofReal_mul_I_im]
  have hs : 0 < Real.sin (2 * Real.pi * q.1.re) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · have := Real.pi_pos; nlinarith [hre.1]
    · have := Real.pi_pos; nlinarith [hre.2]
  exact (mul_pos hpos hs).ne'

theorem childCoord_image_eqL (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {W : Set (ℂ × ℂ)}
    (hW : ∀ q ∈ W, q.1.re ∈ Ioo (0 : ℝ) (1 / 2) ∧ q.1.im < FiniteKinkPorts.outerRadius nC) :
    childCoord nC m δ '' W = childDom ∩ childInvL nC m δ ⁻¹' W := by
  ext y
  constructor
  · rintro ⟨q, hq, rfl⟩
    exact ⟨childCoord_mem_childDom nC m δ (hW q hq).1 (hW q hq).2,
      by rw [mem_preimage, childInvL_childCoord nC m hδ (hW q hq).1 (hW q hq).2]; exact hq⟩
  · rintro ⟨hy, hyW⟩
    exact ⟨_, hyW, childCoord_childInvL nC m hδ y⟩

theorem isOpen_childCoord_imageL (nC : ℕ) (m : ℤ) {δ : ℝ} (hδ : 0 < δ) {W : Set (ℂ × ℂ)} (hWo : IsOpen W)
    (hW : ∀ q ∈ W, q.1.re ∈ Ioo (0 : ℝ) (1 / 2) ∧ q.1.im < FiniteKinkPorts.outerRadius nC) :
    IsOpen (childCoord nC m δ '' W) := by
  rw [childCoord_image_eqL nC m hδ hW]
  exact (contDiffOn_childInvL _ _ _).continuousOn.isOpen_inter_preimage isOpen_childDom hWo

end Poincare4D.ThreeStageSmoothAtlas
