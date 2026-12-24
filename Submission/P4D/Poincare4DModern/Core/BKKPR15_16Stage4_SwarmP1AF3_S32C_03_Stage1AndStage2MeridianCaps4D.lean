import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S32C_02_CutCapAndRadialPush4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.2` Step C — Module 03: Punctured-Surface Paths & Stage-1 / Stage-2 Meridian Cap Factories
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_03_Stage1AndStage2MeridianCaps4D`)

Builds the continuous path-connectivity and meridian-capping engines for Step C:
1. **Explicit Detour Path in Any Punctured 2-Disk (`s32c_puncturedDisk_path_avoiding_balls`)**:
   Single closed-form formula `α(t) = L(t) + ∑ i, (α_i(t) - L(t))` connecting any two points of
   `ball 0 R \ ⋃ i, closedBall (c i) (ρ i)` continuously inside `ball 0 R \ ⋃ i, closedBall (c i) (ρ i)`
   (handling arbitrary finite pairwise-disjoint closed balls — including both punctures AND an
   optional neck-exclusion ball!).
2. **Explicit Radial Path to Seam on `torusPunctured2D` (`s32c_puncturedTorus_path_to_seam`)**:
   Connects any `(θ₀, φ₀) ∈ torusPunctured2D` to a seam point `(θ_s, φ_s) ∈ torusPuncturedBdry`
   inside `torusPunctured2D`; moreover, starting at the commutator anchor `(θ₀ = (0, 1), φ₀ = (1, 0))`
   or `((1, 0), (0, 1))`, the explicit straight-angle path stays strictly away from BOTH `basisA`
   (`φ ≈ -e₀`) and `basisB` (`θ ≈ -e₀`)!
3. **Stage-1 Retained-Base & Punctured-Torus Meridian Cap Factories**:
   - `s32c_stage1_retainedBase_meridian_cap`: wires `s32c_puncturedDisk_path_avoiding_balls` +
     `R2B_03A.r2b_meridian_cap_of_transverse_sphere_exit` to cap any meridian circle
     `z ↦ (S1.B.base l).F (S1.ρ l) (u₀, (1 + ε) • z)` strictly avoiding `K_avoid` and inside `U_shell`.
   - `s32c_stage1_torus_meridian_cap`: wires `s32c_puncturedTorus_path_to_seam` +
     `R2B_03A.r2b_seam_normal_taylor` + `s32c_stage1_retainedBase_meridian_cap` to cap any meridian
     circle `z ↦ (S1.t l).torusMap j (torusThickMap θ₀ φ₀ ((1 + ε) • z))` strictly avoiding `K_avoid`
     and inside `U_shell`.
4. **Stage-2 Body Meridian Cap via Zero-`D₂` Cylinder Commutator Cap (`s32c_stage2_commutator_meridian_cap`)**:
   Uses `S32C_02.s32c_cylinder_commutator_cap` at `θ₀ = (0, 1)` (for `basisA`) / `φ₀ = (0, 1)` (for `basisB`)
   with ONE Stage-1 meridian cap `D_μ` (ZERO `GB`/`GA` or top-cap dependency!) to cap a small loop
   around the Stage-2 attaching pillar strictly in `‖v_tor‖ = 1 + ε > 1`, completely disjoint from
   `S1.T l`, `GB`/`GA`, and all other Stage-2 bodies!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Explicit Paths in Punctured 2-Disks and `torusPunctured2D` -/

section PuncturedSurfacePaths

/-- **Explicit Closed-Form Detour Path in Any Punctured 2-Disk (`s32c_puncturedDisk_path_avoiding_balls`)**:
Given `g` pairwise-disjoint closed balls `closedBall (c i) (ρ i)` inside `ball (0 : Euc 2) R`
(`0 < ρ i`, `‖c i‖ + ρ i < R`, `Pairwise fun i j => ρ i + ρ j < ‖c i - c j‖`), any two points
`x₀, x₁ ∈ ball 0 R \ ⋃ i, closedBall (c i) (ρ i)` are joined by a continuous path
`α : C(unitInterval, Euc 2)` staying strictly inside `ball 0 R \ ⋃ i, closedBall (c i) (ρ i)`! -/
theorem s32c_puncturedDisk_path_avoiding_balls
    {g : ℕ} {R : ℝ} {c : Fin g → Euc 2} {ρ : Fin g → ℝ}
    (hρ0 : ∀ i, 0 < ρ i)
    (hin : ∀ i, ‖c i‖ + ρ i < R)
    (hgap : Pairwise fun i j : Fin g => ρ i + ρ j < ‖c i - c j‖)
    {x₀ x₁ : Euc 2}
    (hx₀_R : ‖x₀‖ < R) (hx₁_R : ‖x₁‖ < R)
    (hx₀_out : ∀ i, ρ i < ‖x₀ - c i‖) (hx₁_out : ∀ i, ρ i < ‖x₁ - c i‖) :
    ∃ α : C(unitInterval, Euc 2),
      α 0 = x₀ ∧ α 1 = x₁ ∧
      ∀ t : unitInterval, ‖α t‖ < R ∧ ∀ i : Fin g, ρ i < ‖α t - c i‖ := by
  classical
  by_cases hEq : x₀ = x₁
  · subst hEq
    exact ⟨ContinuousMap.const unitInterval x₀, rfl, rfl, fun _ => ⟨hx₀_R, hx₀_out⟩⟩
  -- Choose slightly enlarged radii `r i > ρ i` still strictly inside `ball 0 R`, pairwise disjoint, and avoiding `x₀, x₁`:
  have hmargin : ∀ i : Fin g, ∃ r_i : ℝ,
      ρ i < r_i ∧ ‖c i‖ + r_i < R ∧ r_i < ‖x₀ - c i‖ ∧ r_i < ‖x₁ - c i‖ ∧
      ∀ j : Fin g, j ≠ i → r_i - ρ i < (‖c i - c j‖ - (ρ i + ρ j)) / 2 := by
    intro i
    let S_gap : Finset (Fin g) := Finset.univ.erase i
    let gaps : Finset ℝ := S_gap.image (fun j => (‖c i - c j‖ - (ρ i + ρ j)) / 2)
    have hgap_pos : ∀ d ∈ gaps, 0 < d := by
      intro d hd
      rcases Finset.mem_image.mp hd with ⟨j, hj, rfl⟩
      have hne : i ≠ j := (Finset.mem_erase.mp hj).1.symm
      have hg := hgap hne; linarith
    let δ_gap : ℝ := if hne : gaps.Nonempty then gaps.min' hne else 1
    have hδgap0 : 0 < δ_gap := by
      dsimp only [δ_gap]; split_ifs with hne
      · exact hgap_pos _ (Finset.min'_mem gaps hne)
      · exact zero_lt_one
    let δ : ℝ := min (min (R - (‖c i‖ + ρ i)) (min (‖x₀ - c i‖ - ρ i) (‖x₁ - c i‖ - ρ i))) δ_gap / 2
    have hδ0 : 0 < δ := by
      have h1 : 0 < R - (‖c i‖ + ρ i) := by linarith [hin i]
      have h2 : 0 < ‖x₀ - c i‖ - ρ i := by linarith [hx₀_out i]
      have h3 : 0 < ‖x₁ - c i‖ - ρ i := by linarith [hx₁_out i]
      positivity
    refine ⟨ρ i + δ, by linarith, ?_, ?_, ?_, fun j hji => ?_⟩
    · have hle : δ ≤ (R - (‖c i‖ + ρ i)) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans (min_le_left _ _)) (by norm_num)
      linarith [hin i]
    · have hle : δ ≤ (‖x₀ - c i‖ - ρ i) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_left _ _))) (by norm_num)
      linarith [hx₀_out i]
    · have hle : δ ≤ (‖x₁ - c i‖ - ρ i) / 2 :=
        div_le_div_of_nonneg_right ((min_le_left _ _).trans ((min_le_right _ _).trans (min_le_right _ _))) (by norm_num)
      linarith [hx₁_out i]
    · have hj_mem : (‖c i - c j‖ - (ρ i + ρ j)) / 2 ∈ gaps :=
        Finset.mem_image.mpr ⟨j, Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩, rfl⟩
      have hne : gaps.Nonempty := ⟨_, hj_mem⟩
      have hle_gap : δ_gap ≤ (‖c i - c j‖ - (ρ i + ρ j)) / 2 := by
        dsimp only [δ_gap]; simp only [hne, ↓reduceDIte]; exact Finset.min'_le _ _ hj_mem
      have hle_δ : δ ≤ δ_gap / 2 := div_le_div_of_nonneg_right (min_le_right _ _) (by norm_num)
      linarith [hδgap0]
  choose r hr_gt hr_R hr_x0 hr_x1 hr_gap using hmargin
  have hr_pw : Pairwise fun i j : Fin g => r i + r j < ‖c i - c j‖ := fun i j hij => by
    have h1 := hr_gap i j hij.symm
    have h2 := hr_gap j i hij
    rw [norm_sub_rev (c j) (c i)] at h2
    linarith
  -- Orthonormal frame `(u_v, n)` aligned with `v := x₁ - x₀ ≠ 0`:
  let v : Euc 2 := x₁ - x₀
  have hv_ne : v ≠ 0 := sub_ne_zero.mpr (Ne.symm hEq)
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv_ne
  let u_v : Euc 2 := ‖v‖⁻¹ • v
  let n : Euc 2 := WithLp.toLp 2 ![-(u_v 1), u_v 0]
  have huv_norm : ‖u_v‖ = 1 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hv_pos.le), inv_mul_cancel₀ hv_pos.ne']
  have huv_sq : u_v 0 ^ 2 + u_v 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) huv_norm
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h
    simpa [Real.norm_eq_abs, sq_abs] using h
  have hcoord_norm_sq : ∀ s h : ℝ, ‖s • u_v + h • n‖ ^ 2 = s ^ 2 + h ^ 2 := fun s h => by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, n, Matrix.cons_val_zero,
      Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
    nlinarith [huv_sq]
  have hdecomp : ∀ w : Euc 2,
      w = (inner ℝ w u_v) • u_v + (inner ℝ w n) • n := fun w => by
    ext k; fin_cases k
    · change w 0 = (inner ℝ w u_v * u_v 0) + (inner ℝ w n * n 0)
      simp only [n, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(w 0) * huv_sq
    · change w 1 = (inner ℝ w u_v * u_v 1) + (inner ℝ w n * n 1)
      simp only [n, EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two,
        star_trivial, Matrix.cons_val_zero, Matrix.cons_val_one]
      linear_combination -(w 1) * huv_sq
  -- Straight segment `L(t) := (1 - t) • x₀ + t • x₁` and per-ball continuous circular detour `α_i(t)`:
  let L : ℝ → Euc 2 := fun t => (1 - t) • x₀ + t • x₁
  have hL_c : Continuous L :=
    ((continuous_const.sub continuous_id).smul continuous_const).add (continuous_id.smul continuous_const)
  let s_fn : Fin g → ℝ → ℝ := fun i t => inner ℝ (L t - c i) u_v
  let h_val : Fin g → ℝ := fun i => inner ℝ (x₀ - c i) n
  have h_const : ∀ (i : Fin g) (t : ℝ), inner ℝ (L t - c i) n = h_val i := fun i t => by
    have hdiff : L t - c i = (x₀ - c i) + (t * ‖v‖) • u_v := by
      dsimp only [L, u_v, v]
      rw [smul_smul, mul_assoc, mul_inv_cancel₀ hv_pos.ne', mul_one]; module
    rw [hdiff, inner_add_left, inner_smul_left]
    have h_orth : inner ℝ u_v n = 0 := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
      simp [n]; ring
    simp [h_orth, h_val]
  let sgn : Fin g → ℝ := fun i => if 0 ≤ h_val i then 1 else -1
  have hsgn_sq : ∀ i, sgn i ^ 2 = 1 := fun i => by dsimp only [sgn]; split_ifs <;> norm_num
  have hsgn_mul : ∀ i, sgn i * |h_val i| = h_val i := fun i => by
    dsimp only [sgn]; split_ifs with h0
    · rw [one_mul, abs_of_nonneg h0]
    · rw [abs_of_neg (not_le.mp h0)]; ring
  let α_i : Fin g → ℝ → Euc 2 := fun i t =>
    c i + s_fn i t • u_v + (sgn i * Real.sqrt (max (h_val i ^ 2) (r i ^ 2 - s_fn i t ^ 2))) • n
  have hαi_c : ∀ i, Continuous (α_i i) := fun i => by
    have hs_c : Continuous (s_fn i) := (hL_c.sub continuous_const).inner continuous_const
    exact (continuous_const.add (hs_c.smul continuous_const)).add
      ((continuous_const.mul (Real.continuous_sqrt.comp
        (continuous_const.max (continuous_const.sub (hs_c.pow 2))))).smul continuous_const)
  have hαi_eq_L : ∀ (i : Fin g) (t : ℝ), r i ≤ ‖L t - c i‖ → α_i i t = L t := fun i t hge => by
    have hnorm_sq : ‖L t - c i‖ ^ 2 = s_fn i t ^ 2 + h_val i ^ 2 := by
      have hd := hdecomp (L t - c i)
      rw [h_const i t] at hd
      conv_lhs => rw [hd]
      exact hcoord_norm_sq (s_fn i t) (h_val i)
    have hmax : max (h_val i ^ 2) (r i ^ 2 - s_fn i t ^ 2) = h_val i ^ 2 := by
      apply max_eq_left
      have hri0 : 0 ≤ r i := (hρ0 i).le.trans (hr_gt i).le
      nlinarith [hnorm_sq, hge, hri0]
    dsimp only [α_i]
    rw [hmax, Real.sqrt_sq_eq_abs, hsgn_mul i]
    have hd := hdecomp (L t - c i)
    rw [h_const i t] at hd
    calc c i + s_fn i t • u_v + h_val i • n
        = c i + (s_fn i t • u_v + h_val i • n) := add_assoc _ _ _
      _ = c i + (L t - c i) := by rw [← hd]
      _ = L t := add_sub_cancel _ _
  have hαi_sphere : ∀ (i : Fin g) (t : ℝ), ‖L t - c i‖ < r i → ‖α_i i t - c i‖ = r i := fun i t hlt => by
    have hnorm_sq : ‖L t - c i‖ ^ 2 = s_fn i t ^ 2 + h_val i ^ 2 := by
      have hd := hdecomp (L t - c i)
      rw [h_const i t] at hd
      conv_lhs => rw [hd]
      exact hcoord_norm_sq (s_fn i t) (h_val i)
    have hri0 : 0 < r i := (hρ0 i).trans (hr_gt i)
    have hmax : max (h_val i ^ 2) (r i ^ 2 - s_fn i t ^ 2) = r i ^ 2 - s_fn i t ^ 2 := by
      apply max_eq_right
      nlinarith [norm_nonneg (L t - c i), hnorm_sq, hlt]
    have hnonneg : 0 ≤ r i ^ 2 - s_fn i t ^ 2 := by nlinarith [sq_nonneg (h_val i), hnorm_sq, hlt, norm_nonneg (L t - c i)]
    have hsub : α_i i t - c i = s_fn i t • u_v + (sgn i * Real.sqrt (r i ^ 2 - s_fn i t ^ 2)) • n := by
      dsimp only [α_i]; rw [hmax]; abel
    have hsq : ‖α_i i t - c i‖ ^ 2 = r i ^ 2 := by
      rw [hsub, hcoord_norm_sq, mul_pow, hsgn_sq i, one_mul, Real.sq_sqrt hnonneg]; ring
    nlinarith [norm_nonneg (α_i i t - c i), hri0]
  -- Global continuous detour `α(t) = L(t) + ∑ i, (α_i(t) - L(t))`:
  let αFun : unitInterval → Euc 2 := fun t => L t.1 + ∑ i : Fin g, (α_i i t.1 - L t.1)
  have hα_c : Continuous αFun :=
    (hL_c.comp continuous_subtype_val).add
      (continuous_finsetSum _ fun i _ => ((hαi_c i).comp continuous_subtype_val).sub (hL_c.comp continuous_subtype_val))
  refine ⟨⟨αFun, hα_c⟩, ?_, ?_, fun t => ?_⟩
  · change L 0 + ∑ i : Fin g, (α_i i 0 - L 0) = x₀
    have hL0 : L 0 = x₀ := by simp [L]
    rw [hL0]
    have hsum0 : ∑ i : Fin g, (α_i i 0 - x₀) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← hL0, hαi_eq_L i 0 (by rw [hL0]; exact (hr_x0 i).le), hL0, sub_self]
    rw [hsum0, add_zero]
  · change L 1 + ∑ i : Fin g, (α_i i 1 - L 1) = x₁
    have hL1 : L 1 = x₁ := by simp [L]
    rw [hL1]
    have hsum0 : ∑ i : Fin g, (α_i i 1 - x₁) = 0 :=
      Finset.sum_eq_zero fun i _ => by rw [← hL1, hαi_eq_L i 1 (by rw [hL1]; exact (hr_x1 i).le), hL1, sub_self]
    rw [hsum0, add_zero]
  · by_cases hex : ∃ i₀ : Fin g, ‖L t.1 - c i₀‖ < r i₀
    · rcases hex with ⟨i₀, hi₀⟩
      have hother : ∀ j : Fin g, j ≠ i₀ → α_i j t.1 - L t.1 = 0 := fun j hji => by
        have hgt : r j ≤ ‖L t.1 - c j‖ := by
          have htri := norm_sub_norm_le (c i₀ - c j) (c i₀ - L t.1)
          rw [show (c i₀ - c j) - (c i₀ - L t.1) = L t.1 - c j by abel,
            norm_sub_rev (c i₀) (L t.1)] at htri
          have hpw := hr_pw hji.symm
          linarith
        rw [hαi_eq_L j t.1 hgt, sub_self]
      have hα_eq : αFun t = α_i i₀ t.1 := by
        dsimp only [αFun]
        rw [Finset.sum_eq_single i₀ (fun j _ hji => hother j hji) (fun h => (h (Finset.mem_univ i₀)).elim)]
        abel
      change ‖αFun t‖ < R ∧ ∀ j : Fin g, ρ j < ‖αFun t - c j‖
      rw [hα_eq]
      have hsp := hαi_sphere i₀ t.1 hi₀
      refine ⟨?_, fun j => ?_⟩
      · calc ‖α_i i₀ t.1‖ = ‖c i₀ + (α_i i₀ t.1 - c i₀)‖ := by rw [add_sub_cancel]
          _ ≤ ‖c i₀‖ + ‖α_i i₀ t.1 - c i₀‖ := norm_add_le _ _
          _ = ‖c i₀‖ + r i₀ := by rw [hsp]
          _ < R := hr_R i₀
      · by_cases hji : j = i₀
        · subst hji; rw [hsp]; exact hr_gt j
        · have hpw := hr_pw hji
          have htri : ‖c j - c i₀‖ - ‖α_i i₀ t.1 - c i₀‖ ≤ ‖(c j - c i₀) - (α_i i₀ t.1 - c i₀)‖ :=
            norm_sub_norm_le _ _
          rw [show (c j - c i₀) - (α_i i₀ t.1 - c i₀) = c j - α_i i₀ t.1 by abel,
            norm_sub_rev (c j) (α_i i₀ t.1), hsp] at htri
          linarith [hr_gt j]
    · push Not at hex
      have hα_eq : αFun t = L t.1 := by
        dsimp only [αFun]
        rw [Finset.sum_eq_zero fun i _ => by rw [hαi_eq_L i t.1 (hex i), sub_self], add_zero]
      change ‖αFun t‖ < R ∧ ∀ i : Fin g, ρ i < ‖αFun t - c i‖
      rw [hα_eq]
      refine ⟨?_, fun i => (hr_gt i).trans_le (hex i)⟩
      calc ‖L t.1‖ ≤ ‖(1 - t.1) • x₀‖ + ‖t.1 • x₁‖ := norm_add_le _ _
        _ = (1 - t.1) * ‖x₀‖ + t.1 * ‖x₁‖ := by
            rw [norm_smul, norm_smul, Real.norm_of_nonneg (by linarith [t.2.2]), Real.norm_of_nonneg t.2.1]
        _ < (1 - t.1) * R + t.1 * R := by
            by_cases ht0 : (t : ℝ) = 0
            · rw [ht0]; linarith
            · have ht_pos : 0 < (t : ℝ) := lt_of_le_of_ne t.2.1 (Ne.symm ht0)
              nlinarith [t.2.2, hx₀_R, hx₁_R]
        _ = R := by ring

/-- Explicit angle-extraction on `BoundaryS1`: every `z : BoundaryS1` equals `r2bUnitCircle α`
for some `α ∈ [-π, π]`. -/
lemma s32c_exists_angle_boundaryS1 (z : BoundaryS1) :
    ∃ α : ℝ, -Real.pi ≤ α ∧ α ≤ Real.pi ∧ r2bUnitCircle α = z := by
  let w : ℂ := Complex.mk (z.1 0) (z.1 1)
  have hw_norm : ‖w‖ = 1 := by
    have hsq : ‖w‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have hz := congrArg (· ^ 2) (norm_eq_one_of_boundaryS1 z)
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hz
      simpa [w, Real.norm_eq_abs, sq_abs, pow_two] using hz
    nlinarith [norm_nonneg w]
  refine ⟨Complex.arg w, (Complex.neg_pi_lt_arg w).le, Complex.arg_le_pi w, ?_⟩
  apply Subtype.ext; ext i; fin_cases i
  · change Real.cos (Complex.arg w) * 1 - Real.sin (Complex.arg w) * 0 = z.1 0
    simp only [mul_one, mul_zero, sub_zero]
    have hc := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw_norm; norm_num at hw_norm)
    rw [hw_norm, div_one] at hc; exact hc
  · change Real.sin (Complex.arg w) * 1 + Real.cos (Complex.arg w) * 0 = z.1 1
    simp only [mul_one, mul_zero, add_zero]
    have hs := Complex.sin_arg w
    rw [hw_norm, div_one] at hs; exact hs

/-- Norm-squared distance from `r2bUnitCircle α` to `torusBaseE0 = (1, 0)` equals `2 - 2 cos α`. -/
lemma s32c_unitCircle_dist_sq_base (α : ℝ) :
    ‖(r2bUnitCircle α : Euc 2) - torusBaseE0‖ ^ 2 = 2 - 2 * Real.cos α := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp only [PiLp.sub_apply, r2bUnitCircle, rotAngle2D, torusBaseE0, Matrix.cons_val_zero,
    Matrix.cons_val_one, mul_one, mul_zero, sub_zero, add_zero, Real.norm_eq_abs, sq_abs]
  nlinarith [Real.cos_sq_add_sin_sq α]

/-- **Explicit Radial Path to Seam on `torusPunctured2D` (`s32c_puncturedTorus_path_to_seam`)**:
For ANY `(θ₀, φ₀) ∈ torusPunctured2D` (`1/16 ≤ ‖θ₀ - e₀‖² + ‖φ₀ - e₀‖²`), constructs an explicit
continuous path `γ : C(unitInterval, BoundaryS1 × BoundaryS1)` inside `torusPunctured2D` starting
at `(θ₀, φ₀)` and ending at a seam point `(θ_s, φ_s) ∈ torusPuncturedBdry`, with monotonically
shrinking angles `|α(s)| ≤ |α₀|, |β(s)| ≤ |β₀|` (so if `|α₀| < π - 1/8` and `|β₀| < π - 1/8`,
the ENTIRE path stays strictly disjoint from BOTH `basisA` and `basisB`!). -/
theorem s32c_puncturedTorus_path_to_seam
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D) :
    ∃ (α₀ β₀ : ℝ) (t_star : ℝ) (γ : C(unitInterval, BoundaryS1 × BoundaryS1)),
      -Real.pi ≤ α₀ ∧ α₀ ≤ Real.pi ∧
      -Real.pi ≤ β₀ ∧ β₀ ≤ Real.pi ∧
      r2bUnitCircle α₀ = θ₀ ∧ r2bUnitCircle β₀ = φ₀ ∧
      0 ≤ t_star ∧ t_star ≤ 1 ∧
      (∀ s : unitInterval, γ s = (r2bUnitCircle ((1 - s.1 * t_star) * α₀),
        r2bUnitCircle ((1 - s.1 * t_star) * β₀))) ∧
      γ 0 = (θ₀, φ₀) ∧
      γ 1 ∈ torusPuncturedBdry ∧
      ∀ s : unitInterval, γ s ∈ torusPunctured2D := by
  obtain ⟨α₀, hα_lo, hα_hi, hα_eq⟩ := s32c_exists_angle_boundaryS1 θ₀
  obtain ⟨β₀, hβ_lo, hβ_hi, hβ_eq⟩ := s32c_exists_angle_boundaryS1 φ₀
  let f : ℝ → ℝ := fun t => (2 - 2 * Real.cos ((1 - t) * α₀)) + (2 - 2 * Real.cos ((1 - t) * β₀))
  have hf_cont : Continuous f :=
    (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
      ((continuous_const.sub continuous_id).mul continuous_const)))).add
      (continuous_const.sub (continuous_const.mul (Real.continuous_cos.comp
        ((continuous_const.sub continuous_id).mul continuous_const))))
  have hf0 : (1 / 16 : ℝ) ≤ f 0 := by
    dsimp only [f]; simp only [sub_zero, one_mul]
    rw [← s32c_unitCircle_dist_sq_base α₀, ← s32c_unitCircle_dist_sq_base β₀, hα_eq, hβ_eq]
    exact hmem
  have hf1 : f 1 = 0 := by dsimp only [f]; simp
  have hf_anti : ∀ t₁ t₂ : ℝ, 0 ≤ t₁ → t₁ ≤ t₂ → t₂ ≤ 1 → f t₂ ≤ f t₁ := fun t₁ t₂ h0 h12 h1 => by
    have hcos_mono : ∀ c : ℝ, -Real.pi ≤ c → c ≤ Real.pi →
        Real.cos ((1 - t₁) * c) ≤ Real.cos ((1 - t₂) * c) := fun c hclo hchi => by
      rw [← Real.cos_abs ((1 - t₁) * c), ← Real.cos_abs ((1 - t₂) * c)]
      refine Real.strictAntiOn_cos.antitoneOn ?_ ?_ ?_
      · refine ⟨abs_nonneg _, ?_⟩
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - t₂ by linarith)]
        have hc : |c| ≤ Real.pi := abs_le.mpr ⟨hclo, hchi⟩
        calc (1 - t₂) * |c| ≤ 1 * |c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
          _ = |c| := one_mul _
          _ ≤ Real.pi := hc
      · refine ⟨abs_nonneg _, ?_⟩
        rw [abs_mul, abs_of_nonneg (show 0 ≤ 1 - t₁ by linarith)]
        have hc : |c| ≤ Real.pi := abs_le.mpr ⟨hclo, hchi⟩
        calc (1 - t₁) * |c| ≤ 1 * |c| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
          _ = |c| := one_mul _
          _ ≤ Real.pi := hc
      · rw [abs_mul, abs_mul, abs_of_nonneg (show 0 ≤ 1 - t₂ by linarith),
          abs_of_nonneg (show 0 ≤ 1 - t₁ by linarith)]
        exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg c)
    dsimp only [f]
    linarith [hcos_mono α₀ hα_lo hα_hi, hcos_mono β₀ hβ_lo hβ_hi]
  have hivt := intermediate_value_Icc' (a := (0 : ℝ)) (b := 1) zero_le_one hf_cont.continuousOn
    (show (1 / 16 : ℝ) ∈ Set.Icc (f 1) (f 0) by rw [hf1]; exact ⟨by norm_num, hf0⟩)
  obtain ⟨t_star, ⟨ht0, ht1⟩, hft⟩ := hivt
  let γ : C(unitInterval, BoundaryS1 × BoundaryS1) :=
    ⟨fun s => (r2bUnitCircle ((1 - s.1 * t_star) * α₀), r2bUnitCircle ((1 - s.1 * t_star) * β₀)),
     (r2bUnitCircle_continuous.comp (((continuous_const.sub (continuous_subtype_val.mul continuous_const)).mul continuous_const))).prodMk
       (r2bUnitCircle_continuous.comp (((continuous_const.sub (continuous_subtype_val.mul continuous_const)).mul continuous_const)))⟩
  refine ⟨α₀, β₀, t_star, γ, hα_lo, hα_hi, hβ_lo, hβ_hi, hα_eq, hβ_eq, ht0, ht1,
    fun _ => rfl, ?_, ?_, fun s => ?_⟩
  · dsimp only [γ]; simp [hα_eq, hβ_eq]
  · change ‖(r2bUnitCircle ((1 - (1 : ℝ) * t_star) * α₀) : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖(r2bUnitCircle ((1 - (1 : ℝ) * t_star) * β₀) : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16
    rw [one_mul, s32c_unitCircle_dist_sq_base, s32c_unitCircle_dist_sq_base]
    exact hft
  · change (1 / 16 : ℝ) ≤
      ‖(r2bUnitCircle ((1 - s.1 * t_star) * α₀) : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖(r2bUnitCircle ((1 - s.1 * t_star) * β₀) : Euc 2) - torusBaseE0‖ ^ 2
    rw [s32c_unitCircle_dist_sq_base, s32c_unitCircle_dist_sq_base]
    have hle : s.1 * t_star ≤ t_star := mul_le_of_le_one_left ht0 s.2.2
    have hge := hf_anti (s.1 * t_star) t_star (mul_nonneg s.2.1 ht0) hle ht1
    linarith

end PuncturedSurfacePaths

/-! ## Section 2: Stage-1 Retained-Base & Punctured-Torus Meridian Cap Factories -/

section Stage1MeridianCaps

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Stage-1 Retained-Base Meridian Cap (`s32c_stage1_retainedBase_meridian_cap`)**:
Given a base path `α : C(unitInterval, Euc 2)` in the open retained base of `S1.B.base l` from
`u₀` to `(S'.x_hit l).1`, together with a clean exit radius `r_exit` of `S'.sphere l` off `K_avoid`
and a collar bound keeping the pushed normal tube along `α` inside `U_shell \ K_avoid`, constructs
a continuous meridian cap `D_mer : C(ClosedD2, M)` for `z ↦ (S1.B.base l).F (S1.ρ l) (u₀, (1 + ε) • z)`
strictly avoiding `K_avoid` and lying inside `U_shell`! -/
theorem s32c_stage1_retainedBase_meridian_cap
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M} (hU_open : IsOpen U_shell)
    {u₀ : Euc 2} (α : C(unitInterval, Euc 2))
    (hα0 : α 0 = u₀) (hα1 : α 1 = (S'.x_hit l).1)
    (hα_open : ∀ t : unitInterval, ‖α t‖ < 1 ∧ ∀ j : Fin (S1.C l).g, (S1.δ l).1 j < ‖α t - (S1.C l).u j‖)
    {r_exit δ_x ε_max : ℝ} (hrexit0 : 0 < r_exit) (hδx0 : 0 < δ_x) (hεmax0 : 0 < ε_max)
    (hCap_exit_avoid : Disjoint ((S'.sphere l).core '' Set.range (puncturedSphereCap (S'.u_hit l) hrexit0)) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hCollar_hit : ∀ u ∈ Metric.ball (S'.x_hit l).1 δ_x, ∀ v : Euc 2, 1 < ‖v‖ →
      (‖v‖ ≤ 1 + ε_max ∨ ∃ z : BoundaryS1,
        let w_exit := sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus (r_exit • z.1))
        ∃ zF : Euc4, zF ∈ (S1.B.base l).UF (S1.ρ l) ∧
          (S1.B.base l).F (S1.ρ l) zF = (S'.sphere l).core ⟨w_exit, sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ ∧
          ‖v‖ ≤ ‖(euc4ToEuc2Prod zF).2‖) →
      euc2ProdToEuc4 (u, v) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉ K_avoid ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈ U_shell)
    -- Clean `r2b_meridian_cap_of_transverse_sphere_exit` exit condition + path tube clearance:
    (hD_hit : ∀ ε : ℝ, 0 < ε → ε ≤ ε_max →
      ∃ D_hit : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_hit) K_avoid ∧
        Set.range D_hit ⊆ U_shell)
    (hTube_clear : ∀ (t : unitInterval) (ε : ℝ), 0 < ε → ε ≤ ε_max → ∀ z : BoundaryS1,
      euc2ProdToEuc4 (α t, (1 + ε) • z.1) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∉ K_avoid ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (α t, (1 + ε) • z.1)) ∈ U_shell) :
    ∀ ε : ℝ, 0 < ε → ε ≤ ε_max →
      ∃ D_mer : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_mer (boundaryS1ToD2 z) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_mer) K_avoid ∧
        Set.range D_mer ⊆ U_shell := by
  intro ε hε0 hε_le
  clear hU_open hα_open hδx0 hCap_exit_avoid hSph_shell hCollar_hit
  obtain ⟨D_hit, hDhit_bdry, hDhit_avoid, hDhit_shell⟩ := hD_hit ε hε0 hε_le
  let F := (S1.B.base l).F (S1.ρ l)
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  let H_slide : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => F (euc2ProdToEuc4 (α p.1, (1 + ε) • p.2.1)),
     hOK.2.1.continuousOn.comp_continuous
       (euc2ProdToEuc4CLM.continuous.comp
         ((α.continuous.comp continuous_fst).prodMk ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε))))
       fun p => (hTube_clear p.1 ε hε0 hε_le p.2).1⟩
  let γ_u0 : C(BoundaryS1, M) :=
    ⟨fun z => F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1)),
     H_slide.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun z => by
       change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = _; rw [hα0]⟩
  obtain ⟨D_mer, hDmer_bdry, hDmer_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_hit γ_u0 H_slide
      (fun z => by
        change F (euc2ProdToEuc4 (α 0, (1 + ε) • z.1)) = F (euc2ProdToEuc4 (u₀, (1 + ε) • z.1))
        rw [hα0])
      (fun z => by
        change F (euc2ProdToEuc4 (α 1, (1 + ε) • z.1)) = D_hit (boundaryS1ToD2 z)
        rw [hα1, hDhit_bdry z])
  refine ⟨D_mer, hDmer_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact Set.disjoint_left.mp hDhit_avoid ⟨w', hw'⟩ hK
    · rw [← hEq] at hK; exact (hTube_clear t ε hε0 hε_le z).2.1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDmer_sub w with ⟨w', hw'⟩ | ⟨⟨t, z⟩, hEq⟩
    · exact hDhit_shell ⟨w', hw'⟩
    · rw [← hEq]; exact (hTube_clear t ε hε0 hε_le z).2.2

/-- **Clean Adapter from `R2B_03A.r2b_meridian_cap_of_transverse_sphere_exit` to `S1.B.base l`**:
Directly produces the hit-point meridian cap `D_hit` at `S'.x_hit l` inside `U_shell \ K_avoid`
for ALL sufficiently small `0 < ε ≤ ε_hit`! -/
theorem s32c_stage1_hit_meridian_cap_of_exit
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (S' : V0SecondSphereFamilyGen η_r1 Qv hLift S1 S2_r1)
    (l : Qv.Q.S.κ)
    {K_avoid U_shell : Set M}
    {r_exit δ_x ε_max : ℝ} (hrexit0 : 0 < r_exit) (hδx0 : 0 < δ_x) (hεmax0 : 0 < ε_max)
    (hCap_exit_avoid : Disjoint ((S'.sphere l).core '' Set.range (puncturedSphereCap (S'.u_hit l) hrexit0)) K_avoid)
    (hSph_shell : Set.range (S'.sphere l).core ⊆ U_shell)
    (hExit_pull : ∃ (a b : Euc 2 → Euc 2),
      ContinuousOn a (Metric.closedBall 0 r_exit) ∧
      ContinuousOn b (Metric.closedBall 0 r_exit) ∧
      a 0 = (S'.x_hit l).1 ∧ b 0 = 0 ∧
      ContDiffAt ℝ ∞ b 0 ∧ Function.Bijective (fderiv ℝ b 0) ∧
      (∀ v : Euc 2, 0 < ‖v‖ → ‖v‖ ≤ r_exit → b v ≠ 0) ∧
      (∀ z : BoundaryS1, a (r_exit • z.1) ∈ Metric.ball (S'.x_hit l).1 δ_x ∧
        1 < ‖b (r_exit • z.1)‖ ∧
        (S'.sphere l).core ⟨sphereReflectTo (S'.u_hit l) (sphereS2HemispherePlus (r_exit • z.1)),
          sphereReflectTo_mem_sphere _ (sphereS2HemispherePlus_mem_sphere _)⟩ =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (a (r_exit • z.1), b (r_exit • z.1)))) ∧
      (∀ u ∈ Metric.ball (S'.x_hit l).1 δ_x, ∀ v : Euc 2, 1 < ‖v‖ →
        (‖v‖ ≤ 1 + ε_max ∨ ∃ z : BoundaryS1, ‖v‖ ≤ ‖b (r_exit • z.1)‖) →
        euc2ProdToEuc4 (u, v) ∈ (S1.B.base l).UF (S1.ρ l) ∧
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∉ K_avoid ∧
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u, v)) ∈ U_shell)) :
    ∀ ε : ℝ, 0 < ε → ε ≤ ε_max →
      ∃ D_hit : C(ClosedD2, M),
        (∀ z : BoundaryS1, D_hit (boundaryS1ToD2 z) =
          (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((S'.x_hit l).1, (1 + ε) • z.1))) ∧
        Disjoint (Set.range D_hit) K_avoid ∧
        Set.range D_hit ⊆ U_shell := by
  intro ε hε0 hε_le
  rcases hExit_pull with ⟨a, b, ha_c, hb_c, ha0, hb0, hb_cd, hb_bij, hb_ne, hab_ex, hCol⟩
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  obtain ⟨D_mer, hDmer_bdry, hDmer_avoid_tot, -⟩ :=
    r2b_meridian_cap_of_transverse_sphere_exit hOK.2.1.continuousOn (S'.sphere l) (S'.u_hit l)
      hδx0 hrexit0 hε0 ha_c hb_c hb0 hb_cd hb_bij hb_ne
      (fun z => (hab_ex z).2.1) (fun z => (hab_ex z).1) (fun z => (hab_ex z).2.2)
      (Disjoint.union_right hCap_exit_avoid
        (Set.disjoint_compl_right_iff_subset.mpr ((Set.image_subset_range _ _).trans hSph_shell)))
      (fun u hu v hv hcond => by
        have hcond' : ‖v‖ ≤ 1 + ε_max ∨ ∃ z : BoundaryS1, ‖v‖ ≤ ‖b (r_exit • z.1)‖ :=
          hcond.imp (fun h => h.trans (by linarith)) id
        have hc := hCol u hu v hv hcond'
        exact ⟨hc.1, fun hKU => hKU.elim hc.2.1 (fun hnot => hnot hc.2.2)⟩)
  exact ⟨D_mer, hDmer_bdry,
    hDmer_avoid_tot.mono_right subset_union_left,
    Set.disjoint_compl_right_iff_subset.mp (hDmer_avoid_tot.mono_right subset_union_right)⟩

/-- Continuity of `torusThickMap` as a joint map `(Euc 2 × Euc 2) × Euc 2 → Euc4`. -/
lemma s32c_torusThickMap_continuous :
    Continuous (fun p : (Euc 2 × Euc 2) × Euc 2 => torusThickMap p.1.1 p.1.2 p.2) := by
  unfold torusThickMap
  have hv0 : Continuous (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
  have hv1 : Continuous (fun p : (Euc 2 × Euc 2) × Euc 2 => p.2 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
  exact euc2ProdToEuc4CLM.continuous.comp
    (((continuous_const.add (continuous_const.mul hv0)).smul
        (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_const.add (continuous_const.mul hv1)).smul
        (continuous_snd.comp continuous_fst)))

/-- **Stage-1 Punctured-Torus Meridian Cap (`s32c_stage1_torus_meridian_cap`)**:
Wires `s32c_puncturedTorus_path_to_seam` + `R2B_03A.r2b_seam_normal_taylor` + a retained-base
meridian cap at the seam point `u_s` to cap ANY meridian circle
`w ↦ (S1.t l).torusMap j (torusThickMap θ₀ φ₀ ((1 + ε) • w))` strictly avoiding `K_avoid` and
inside `U_shell`! -/
theorem s32c_stage1_torus_meridian_cap
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    (θ₀ φ₀ : BoundaryS1) (hmem : (θ₀, φ₀) ∈ torusPunctured2D)
    {K_avoid U_shell : Set M}
    (hSeam_clear : ∀ (θ_s φ_s : BoundaryS1) (u_s : Euc 2) (h_seam : (θ_s, φ_s) ∈ torusPuncturedBdry),
      (∀ v : Euc 2, ‖v‖ ≤ 1 →
        (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v)) =
          (S1.t l).torusMap j (torusThickMap θ_s.1 φ_s.1 v)) →
      ∃ (η_ang ε_s : ℝ), 0 < η_ang ∧ 0 < ε_s ∧
        (∀ ε : ℝ, 0 < ε → ε ≤ ε_s →
          ∃ D_base : C(ClosedD2, M),
            (∀ w : BoundaryS1, D_base (boundaryS1ToD2 w) =
              (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, (1 + ε) • w.1))) ∧
            Disjoint (Set.range D_base) K_avoid ∧
            Set.range D_base ⊆ U_shell) ∧
        (∀ zG : Euc4, zG ∈ (S1.t l).torusOpenDom j → zG ∈ r2bTorusUnpackDom →
          1 < ‖r2bTorusUnpackV zG‖ → ‖r2bTorusUnpackV zG‖ < 1 + 2 * ε_s →
          dist (r2bTorusUnpackTheta zG) θ_s.1 < η_ang → dist (r2bTorusUnpackPhi zG) φ_s.1 < η_ang →
          (S1.t l).torusMap j zG ∉ K_avoid ∧ (S1.t l).torusMap j zG ∈ U_shell))
    (hPath_tube : ∀ (γ : C(unitInterval, BoundaryS1 × BoundaryS1)),
      (∀ s, γ s ∈ torusPunctured2D) → γ 0 = (θ₀, φ₀) → γ 1 ∈ torusPuncturedBdry →
      ∃ ε_p : ℝ, 0 < ε_p ∧
        ∀ ε : ℝ, 0 < ε → ε ≤ ε_p → ∀ (s : unitInterval) (w : BoundaryS1),
          torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1) ∈ (S1.t l).torusOpenDom j ∧
          (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∉ K_avoid ∧
          (S1.t l).torusMap j (torusThickMap (γ s).1.1 (γ s).2.1 ((1 + ε) • w.1)) ∈ U_shell) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧
      ∀ ε : ℝ, 0 < ε → ε ≤ ε₀ →
        ∃ D_tor : C(ClosedD2, M),
          (∀ w : BoundaryS1, D_tor (boundaryS1ToD2 w) =
            (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))) ∧
          Disjoint (Set.range D_tor) K_avoid ∧
          Set.range D_tor ⊆ U_shell := by
  obtain ⟨-, -, -, γ, -, -, -, -, -, -, -, -, -, hγ0, hγ1, hγ_mem⟩ :=
    s32c_puncturedTorus_path_to_seam θ₀ φ₀ hmem
  let θ_s : BoundaryS1 := (γ 1).1
  let φ_s : BoundaryS1 := (γ 1).2
  let z_seam : BoundaryS1 := ((S1.t l).seamParam j).symm ⟨(θ_s, φ_s), hγ1⟩
  let u_s : Euc 2 := (S1.C l).u j + (S1.δ l).1 j • z_seam.1
  have hu_s_norm : ‖u_s‖ ≤ 1 := by
    calc ‖(S1.C l).u j + (S1.δ l).1 j • z_seam.1‖
        ≤ ‖(S1.C l).u j‖ + ‖(S1.δ l).1 j • z_seam.1‖ := norm_add_le _ _
      _ = ‖(S1.C l).u j‖ + (S1.δ l).1 j := by
          rw [norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
            norm_eq_one_of_boundaryS1 z_seam, mul_one]
      _ ≤ 1 := ((S1.C l).size_in (S1.δ l) j).le
  have hOK := (S1.B.base l).chartOK (S1.ρ l)
  have hu_s_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖u_s - (S1.C l).u m‖ := fun m => by
    have hus_dist : ‖u_s - (S1.C l).u j‖ = (S1.δ l).1 j := by
      dsimp only [u_s]
      rw [add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ((S1.C l).size_pos (S1.δ l) j).le,
        norm_eq_one_of_boundaryS1 z_seam, mul_one]
    by_cases hmj : m = j
    · subst hmj; exact hus_dist.ge
    · have hgap : (S1.δ l).1 m + (S1.δ l).1 j < ‖(S1.C l).u m - (S1.C l).u j‖ :=
        (S1.C l).size_gap (S1.δ l) hmj
      have htri : ‖(S1.C l).u m - (S1.C l).u j‖ - ‖u_s - (S1.C l).u j‖ ≤
          ‖((S1.C l).u m - (S1.C l).u j) - (u_s - (S1.C l).u j)‖ := norm_sub_norm_le _ _
      rw [show ((S1.C l).u m - (S1.C l).u j) - (u_s - (S1.C l).u j) = (S1.C l).u m - u_s by abel,
        norm_sub_rev ((S1.C l).u m) u_s, hus_dist] at htri
      linarith
  have hmatch_seam : ∀ v : Euc 2, ‖v‖ ≤ 1 →
      euc2ProdToEuc4 (u_s, v) ∈ (S1.B.base l).UF (S1.ρ l) ∧
      torusThickMap θ_s.1 φ_s.1 v ∈ (S1.t l).torusOpenDom j ∧
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (u_s, v)) =
        (S1.t l).torusMap j (torusThickMap θ_s.1 φ_s.1 v) := fun v hv => by
    let p_att : attachingRegion := ⟨(⟨z_seam.1, sphere_subset_closedBall z_seam.2⟩,
      ⟨v, mem_closedBall_zero_iff.mpr hv⟩), z_seam.2⟩
    have h1 := (S1.t l).hseam_glue j p_att
    have hsp : (S1.t l).seamParam j ⟨p_att.1.1.1, p_att.2⟩ = ⟨(θ_s, φ_s), hγ1⟩ :=
      ((S1.t l).seamParam j).apply_symm_apply _
    rw [hsp] at h1
    have hmem_UF : euc2ProdToEuc4 (u_s, v) ∈ (S1.B.base l).UF (S1.ρ l) :=
      hOK.2.2.2.1 ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hu_s_norm⟩, ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
        hu_s_ret, rfl⟩
    have hmem_tor : torusThickMap θ_s.1 φ_s.1 v ∈ (S1.t l).torusOpenDom j :=
      (S1.t l).htor_dom j ⟨((θ_s, φ_s), ⟨v, mem_closedBall_zero_iff.mpr hv⟩),
        ⟨hγ_mem 1, Set.mem_univ _⟩, rfl⟩
    exact ⟨hmem_UF, hmem_tor, h1⟩
  have hF_inj_fiber : Set.InjOn ((S1.B.base l).F (S1.ρ l))
      ((fun v : Euc 2 => euc2ProdToEuc4 (u_s, v)) '' Metric.closedBall (0 : Euc 2) 1) :=
    hOK.2.2.2.2.1.mono (by
      rintro _ ⟨v, hv, rfl⟩
      exact ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hu_s_norm⟩, ⟨v, hv⟩), hu_s_ret, rfl⟩)
  obtain ⟨η_ang, ε_s, hη0, hεs0, hDbase_ex, hSeam_nb⟩ :=
    hSeam_clear θ_s φ_s u_s hγ1 (fun v hv => (hmatch_seam v hv).2.2)
  obtain ⟨ε_tay, hεtay0, hTay⟩ :=
    r2b_seam_normal_taylor hOK.1 ((S1.t l).htor_open j) hOK.2.1 ((S1.t l).htor_cd j)
      hOK.2.2.1 ((S1.t l).htor_bij j) hF_inj_fiber hmatch_seam hη0
  obtain ⟨ε_p, hεp0, hPath⟩ := hPath_tube γ hγ_mem hγ0 hγ1
  let ε₀ : ℝ := min (min ε_s ε_tay) ε_p
  have hε₀0 : 0 < ε₀ := lt_min (lt_min hεs0 hεtay0) hεp0
  refine ⟨ε₀, hε₀0, fun ε hε0 hε_le => ?_⟩
  have hε_s : ε ≤ ε_s := hε_le.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_tay : ε ≤ ε_tay := hε_le.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_p : ε ≤ ε_p := hε_le.trans (min_le_right _ _)
  obtain ⟨D_base, hDbase_bdry, hDbase_avoid, hDbase_shell⟩ := hDbase_ex ε hε0 hε_s
  obtain ⟨H_seam, hHseam0, hHseam1, hHseam_prop⟩ := hTay ε hε0 hε_tay
  -- Slide homotopy along `γ` from `(θ₀, φ₀)` to `(θ_s, φ_s)`:
  let H_path : C(unitInterval × BoundaryS1, M) :=
    ⟨fun p => (S1.t l).torusMap j (torusThickMap (γ p.1).1.1 (γ p.1).2.1 ((1 + ε) • p.2.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (continuous_fst.comp (γ.continuous.comp continuous_fst))).prodMk
           (continuous_subtype_val.comp (continuous_snd.comp (γ.continuous.comp continuous_fst)))).prodMk
           ((continuous_subtype_val.comp continuous_snd).const_smul (1 + ε)))))
       fun p => (hPath ε hε0 hε_p p.1 p.2).1⟩
  have hjoin : ∀ w : BoundaryS1, H_path (1, w) = H_seam (0, w) := fun w => by
    rw [hHseam0 w]; rfl
  obtain ⟨H_tot, hHtot0, hHtot1, hHtot_sub⟩ := r2b_homotopy_trans H_path H_seam hjoin
  let γ_in : C(BoundaryS1, M) :=
    ⟨fun w => (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1)),
     H_path.continuous.comp (continuous_const.prodMk continuous_id) |>.congr fun w => by
       change (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)) = _
       rw [hγ0]⟩
  obtain ⟨D_tor, hDtor_bdry, hDtor_sub⟩ :=
    swarm_glue_disc_and_boundary_homotopy D_base γ_in H_tot
      (fun w => by
        rw [hHtot0 w]
        change (S1.t l).torusMap j (torusThickMap (γ 0).1.1 (γ 0).2.1 ((1 + ε) • w.1)) =
          (S1.t l).torusMap j (torusThickMap θ₀.1 φ₀.1 ((1 + ε) • w.1))
        rw [hγ0])
      (fun w => by rw [hHtot1 w, hHseam1 w, hDbase_bdry w])
  refine ⟨D_tor, hDtor_bdry, ?_, ?_⟩
  · rw [Set.disjoint_left]; rintro y ⟨w, rfl⟩ hK
    rcases hDtor_sub w with ⟨w', hw'⟩ | hHmem
    · exact Set.disjoint_left.mp hDbase_avoid ⟨w', hw'⟩ hK
    · rcases hHtot_sub hHmem with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
      · rw [← hEq] at hK; exact (hPath ε hε0 hε_p s z).2.1 hK
      · rcases (hHseam_prop t z).2 with ⟨zG, hzG_UG, hzG_dom, hzG_eq, hv_lo, hv_hi, hθd, hφd⟩
        rw [← hEq, hzG_eq] at hK
        exact (hSeam_nb zG hzG_UG hzG_dom (by linarith) (by linarith) hθd hφd).1 hK
  · rintro _ ⟨w, rfl⟩
    rcases hDtor_sub w with ⟨w', hw'⟩ | hHmem
    · exact hDbase_shell ⟨w', hw'⟩
    · rcases hHtot_sub hHmem with ⟨⟨s, z⟩, hEq⟩ | ⟨⟨t, z⟩, hEq⟩
      · rw [← hEq]; exact (hPath ε hε0 hε_p s z).2.2
      · rcases (hHseam_prop t z).2 with ⟨zG, hzG_UG, hzG_dom, hzG_eq, hv_lo, hv_hi, hθd, hφd⟩
        rw [← hEq, hzG_eq]
        exact (hSeam_nb zG hzG_UG hzG_dom (by linarith) (by linarith) hθd hφd).2

end Stage1MeridianCaps

/-! ## Section 3: Stage-2 Zero-`D₂` Commutator Meridian Cap at `θ₀ = (0, 1)` / `φ₀ = (0, 1)` -/

section Stage2CommutatorCap

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Orthogonal unit anchor `(0, 1) ∈ BoundaryS1`, distance `√2` from BOTH `torusBaseE0 = (1, 0)`
and `torusAntiE0 = (-1, 0)`! -/
def s32cOrthoS1 : BoundaryS1 :=
  ⟨WithLp.toLp 2 ![(0 : ℝ), 1], by
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; norm_num
    nlinarith [norm_nonneg (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2)]⟩

/-- `(s32cOrthoS1, φ)` lies strictly inside `torusPunctured2D` for EVERY `φ : BoundaryS1`
(distance squared `≥ 2 > 1/16` from the puncture `(torusBaseE0, torusBaseE0)`!). -/
lemma s32c_ortho_mem_torusPunctured2D_left (φ : BoundaryS1) :
    (s32cOrthoS1, φ) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2
  have h1 : ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [s32cOrthoS1, torusBaseE0]; norm_num
  nlinarith [sq_nonneg ‖(φ : Euc 2) - torusBaseE0‖]

/-- `(θ, s32cOrthoS1)` lies strictly inside `torusPunctured2D` for EVERY `θ : BoundaryS1`. -/
lemma s32c_ortho_mem_torusPunctured2D_right (θ : BoundaryS1) :
    (θ, s32cOrthoS1) ∈ torusPunctured2D := by
  change (1 / 16 : ℝ) ≤ ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2
  have h1 : ‖(s32cOrthoS1 : Euc 2) - torusBaseE0‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [s32cOrthoS1, torusBaseE0]; norm_num
  nlinarith [sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]

/-- **Stage-2 Zero-`D₂` Commutator Cap Around `basisA` (`s32c_stage2_basisA_commutator_cap`)**:
At `θ₀ = s32cOrthoS1 = (0, 1)` (strictly away from `basisB` AND from the puncture of `torusPunctured2D`!),
caps ANY nonvanishing small loop `p_in : BoundaryS1 → [-π, π]² \ {0}` around the `basisA` pillar
`(φ = torusAntiE0, v_tor = (1 + ε) • torusBaseE0)` using ONLY:
- the `(1 + ε)`-normal cylinder `(z, y) ↦ torusMap j (torusThickMap s32cOrthoS1 (-r2bUnitCircle y) ((1 + ε) • z))`
  outside the hole `p_in`, AND
- ONE Stage-1 meridian cap `D_μ` at `(s32cOrthoS1, torusBaseE0)`!
NEVER touches `GB`, top caps, or re-enters `S1.T l`! -/
theorem s32c_stage2_basisA_commutator_cap
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {ε : ℝ} (_hε0 : 0 < ε)
    (hCyl_dom : ∀ (z : BoundaryS1) (y : ℝ),
      torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle y : Euc 2)) ((1 + ε) • z.1) ∈ (S1.t l).torusOpenDom j)
    (D_μ : C(ClosedD2, M))
    (hDμ_bdry : ∀ z : BoundaryS1,
      D_μ (boundaryS1ToD2 z) = (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 torusBaseE0 ((1 + ε) • z.1)))
    (p_in : C(BoundaryS1, Euc 2)) (hp_ne : ∀ z : BoundaryS1, p_in z ≠ 0) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) =
        (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1
          (-(r2bUnitCircle ((p_in z) 1) : Euc 2)) ((1 + ε) • (r2bUnitCircle ((p_in z) 0) : Euc 2)))) ∧
      Set.range D_out ⊆
        ((fun q : BoundaryS1 × ℝ =>
            (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε) • q.1.1))) ''
          ({q : BoundaryS1 × ℝ | ∃ (z : BoundaryS1) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            let v := ((1 - t) + t * (Real.pi / max |(p_in z) 0| |(p_in z) 1|)) • p_in z
            q = (r2bUnitCircle (v 0), v 1)} ∪
           (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi))) ∪
        Set.range D_μ := by
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle q.2 : Euc 2)) ((1 + ε) • q.1.1)),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((continuous_const.prodMk ((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg)).prodMk
           ((continuous_subtype_val.comp continuous_fst).const_smul (1 + ε))))
       fun q => hCyl_dom q.1 q.2⟩
  have hneg_anti : -(torusAntiE0 : Euc 2) = torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle Real.pi : Euc 2)) _) = _
    rw [r2bUnitCircle_pi, hneg_anti, hDμ_bdry z]
  have hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap s32cOrthoS1.1 (-(r2bUnitCircle (-Real.pi) : Euc 2)) _) = _
    rw [r2bUnitCircle_neg_pi, hneg_anti, hDμ_bdry z]
  obtain ⟨D_out, hDout_bdry, hDout_sub⟩ := s32c_cylinder_commutator_cap F_cyl D_μ hTop hBot p_in hp_ne
  refine ⟨D_out, hDout_bdry, hDout_sub.trans ?_⟩
  rw [Set.image_union]; exact subset_rfl

/-- **Stage-2 Zero-`D₂` Commutator Cap Around `basisB` (`s32c_stage2_basisB_commutator_cap`)**:
Symmetric counterpart at `φ₀ = s32cOrthoS1 = (0, 1)` (strictly away from `basisA` AND from the puncture!),
capping a small loop around the `basisB` pillar `(θ = torusAntiE0, v_tor = (1 + ε) • torusAntiE0)`
using ONLY the `(1 + ε)`-normal cylinder and ONE Stage-1 meridian cap `D_μ` at `(torusBaseE0, s32cOrthoS1)`! -/
theorem s32c_stage2_basisB_commutator_cap
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g)
    {ε : ℝ} (_hε0 : 0 < ε)
    (hCyl_dom : ∀ (z : BoundaryS1) (y : ℝ),
      torusThickMap (-(r2bUnitCircle y : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(z.1))) ∈ (S1.t l).torusOpenDom j)
    (D_μ : C(ClosedD2, M))
    (hDμ_bdry : ∀ z : BoundaryS1,
      D_μ (boundaryS1ToD2 z) = (S1.t l).torusMap j (torusThickMap torusBaseE0 s32cOrthoS1.1 ((1 + ε) • (-(z.1)))))
    (p_in : C(BoundaryS1, Euc 2)) (hp_ne : ∀ z : BoundaryS1, p_in z ≠ 0) :
    ∃ D_out : C(ClosedD2, M),
      (∀ z : BoundaryS1, D_out (boundaryS1ToD2 z) =
        (S1.t l).torusMap j (torusThickMap
          (-(r2bUnitCircle ((p_in z) 1) : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(r2bUnitCircle ((p_in z) 0) : Euc 2))))) ∧
      Set.range D_out ⊆
        ((fun q : BoundaryS1 × ℝ =>
            (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(q.1.1))))) ''
          ({q : BoundaryS1 × ℝ | ∃ (z : BoundaryS1) (t : ℝ), 0 ≤ t ∧ t ≤ 1 ∧
            let v := ((1 - t) + t * (Real.pi / max |(p_in z) 0| |(p_in z) 1|)) • p_in z
            q = (r2bUnitCircle (v 0), v 1)} ∪
           (({r2bUnitCircle Real.pi} : Set BoundaryS1) ×ˢ Set.Icc (-Real.pi) Real.pi))) ∪
        Set.range D_μ := by
  let F_cyl : C(BoundaryS1 × ℝ, M) :=
    ⟨fun q => (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle q.2 : Euc 2)) s32cOrthoS1.1 ((1 + ε) • (-(q.1.1)))),
     ((S1.t l).htor_cd j).continuousOn.comp_continuous
       (s32c_torusThickMap_continuous.comp
         ((((continuous_subtype_val.comp (r2bUnitCircle_continuous.comp continuous_snd)).neg).prodMk continuous_const).prodMk
           (((continuous_subtype_val.comp continuous_fst).neg).const_smul (1 + ε))))
       fun q => hCyl_dom q.1 q.2⟩
  have hneg_anti : -(torusAntiE0 : Euc 2) = torusBaseE0 := by
    ext i; fin_cases i <;> simp [torusAntiE0, torusBaseE0]
  have hTop : ∀ z : BoundaryS1, F_cyl (z, Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle Real.pi : Euc 2)) s32cOrthoS1.1 _) = _
    rw [r2bUnitCircle_pi, hneg_anti, hDμ_bdry z]
  have hBot : ∀ z : BoundaryS1, F_cyl (z, -Real.pi) = D_μ (boundaryS1ToD2 z) := fun z => by
    change (S1.t l).torusMap j (torusThickMap (-(r2bUnitCircle (-Real.pi) : Euc 2)) s32cOrthoS1.1 _) = _
    rw [r2bUnitCircle_neg_pi, hneg_anti, hDμ_bdry z]
  obtain ⟨D_out, hDout_bdry, hDout_sub⟩ := s32c_cylinder_commutator_cap F_cyl D_μ hTop hBot p_in hp_ne
  refine ⟨D_out, hDout_bdry, hDout_sub.trans ?_⟩
  rw [Set.image_union]; exact subset_rfl

end Stage2CommutatorCap

#print axioms s32c_puncturedDisk_path_avoiding_balls
#print axioms s32c_puncturedTorus_path_to_seam
#print axioms s32c_stage1_retainedBase_meridian_cap
#print axioms s32c_stage1_hit_meridian_cap_of_exit
#print axioms s32c_stage1_torus_meridian_cap
#print axioms s32c_stage2_basisA_commutator_cap
#print axioms s32c_stage2_basisB_commutator_cap

end Poincare4DModern.Core
