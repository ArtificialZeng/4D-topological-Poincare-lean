/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license.

# BKKPR Ch. 15–16 Stage 3 — Immersed 4D Whitney Move (Move B)

Modular zero-blending immersed 4D Whitney move across a framed immersed Whitney disc
`W : FramedWhitneyDiscOnCollar4D`:
1. **Interior Horizontal Shear (`separate_whitney_dp_s_coords`)**: reparametrizes `W.Ψ_W` by a
   compactly supported interior horizontal shear `Φ_c` (fixing `parabLensBdry4D`, `parabSheetF`,
   `parabSheetG`) so all self-double points and external intersections in `parabLensInt2D` have
   pairwise distinct `s`-coordinates.
2. **Variable-Width Step Function (`exists_varWidth_step_fun`)**: builds smooth `ε_fun : ℝ → ℝ`
   taking `ε_inner` near every `a_r` branch and `ε_outer` near every `b_r` branch and external point.
3. **Universal Local Opposite-Sign Pair Theorem (`whitneyMove_local_pair_of_transverse_graph`)**:
   reduces EVERY transverse intersection of `Ψ_W ∘ whitneyMovedCoreVar` (both external surfaces and
   two-scale self-double points of `W`) to `exists_exact_pair_roots_1d` + `transverseSign_whitneyMovedCore_graph`.
4. **Zero-Blending Framed Patch Move (`whitneyMove_framed_sheared_patch`)**: lifts `S_move ∘ K_B`
   into `W.Ψ_W` with automatic bijective `fderiv` and exact collar agreement on `∂P_G`.
5. **Global Immersed Whitney Move on `CInfFramedSphere` and `CInfFramedDisc`**.
-/

import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage3LocalMoves4D

set_option maxSynthPendingDepth 3

noncomputable section


noncomputable section

open Metric Set Filter Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

namespace Poincare4DModern.Core

/-! ## Section 1 — Horizontal Interior Shear Separating `s`-Coordinates -/

section SeparateWhitneySCoords

/-- Smooth interior bump function `χ_int : Euc 2 → ℝ` equal to `1` at every point of a finite set
`S_pts ⊆ parabLensInt2D` and equal to `0` outside pairwise-disjoint balls inside `parabLensInt2D`. -/
def interiorFinsetBump2D (S : Finset (Euc 2)) (r_b : ℝ) (q : Euc 2) : ℝ :=
  ∑ p ∈ S, Real.smoothTransition (2 - ‖q - p‖ ^ 2 / r_b ^ 2)

lemma interiorFinsetBump2D_contDiff (S : Finset (Euc 2)) (r_b : ℝ) :
    ContDiff ℝ ∞ (interiorFinsetBump2D S r_b) := by
  unfold interiorFinsetBump2D
  refine ContDiff.sum fun p _ => ?_
  have hsq : ContDiff ℝ ∞ (fun q : Euc 2 => ‖q - p‖ ^ 2) := by
    have hEq : (fun q : Euc 2 => ‖q - p‖ ^ 2) = fun q => (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
      funext q; rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    rw [hEq]
    exact (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.sub contDiff_const).pow 2).add
      (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.sub contDiff_const).pow 2)
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (hsq.div_const _))

lemma interiorFinsetBump2D_eq_one {S : Finset (Euc 2)} {r_b : ℝ} (hrb : 0 < r_b)
    (hsep : ∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r_b ≤ ‖p - q‖) {p : Euc 2} (hp : p ∈ S) :
    interiorFinsetBump2D S r_b p = 1 := by
  classical
  unfold interiorFinsetBump2D
  rw [Finset.sum_eq_single p]
  · simp [Real.smoothTransition.one_of_one_le (by norm_num : (1 : ℝ) ≤ 2)]
  · intro q hq hne
    have hdist : 2 * r_b ≤ ‖p - q‖ := hsep p hp q hq hne.symm
    have hge : 4 ≤ ‖p - q‖ ^ 2 / r_b ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos hrb)]
      nlinarith [norm_nonneg (p - q), hrb, hdist]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro hnot; exact absurd hp hnot

lemma interiorFinsetBump2D_eq_zero_of_forall_ge {S : Finset (Euc 2)} {r_b : ℝ} (hrb : 0 < r_b)
    {q : Euc 2} (hfar : ∀ p ∈ S, 2 * r_b ≤ ‖q - p‖) :
    interiorFinsetBump2D S r_b q = 0 := by
  unfold interiorFinsetBump2D
  refine Finset.sum_eq_zero fun p hp => ?_
  have hge : 4 ≤ ‖q - p‖ ^ 2 / r_b ^ 2 := by
    rw [le_div_iff₀ (sq_pos_of_pos hrb)]
    nlinarith [norm_nonneg (q - p), hrb, hfar p hp]
  exact Real.smoothTransition.zero_of_nonpos (by linarith)

/-- Horizontal interior shear `Φ_c(x₀, s, y, x₃) = (x₀, s + c * χ(s, y) * y, y, x₃)`. -/
def horizontalShear4D (c : ℝ) (χ : Euc 2 → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1 + c * χ (WithLp.toLp 2 ![z 1, z 2]) * z 2, z 2, z 3]

def horizontalShear2D (c : ℝ) (χ : Euc 2 → ℝ) (p : Euc 2) : Euc 2 :=
  WithLp.toLp 2 ![p 0 + c * χ p * p 1, p 1]

lemma horizontalShear4D_contDiff (c : ℝ) {χ : Euc 2 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (horizontalShear4D c χ) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h12 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 1, z 2]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact hz1
    · exact hz2
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz0
  · exact hz1.add ((contDiff_const.mul (hχ.comp h12)).mul hz2)
  · exact hz2
  · exact hz3

lemma horizontalShear2D_contDiff (c : ℝ) {χ : Euc 2 → ℝ} (hχ : ContDiff ℝ ∞ χ) :
    ContDiff ℝ ∞ (horizontalShear2D c χ) := by
  have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hp0.add ((contDiff_const.mul hχ).mul hp1)
  · exact hp1

/-- **Horizontal Interior Shear Separating `s`-Coordinates (`separate_whitney_dp_s_coords`)**:
Given a framed Whitney disc `W` and ANY finite subset `P_bad ⊆ parabLensInt2D`, constructs a
compactly supported interior horizontal shear diffeomorphism `Φ_sh : Euc4 ≃ₜ Euc4` (`ContDiff ∞` in
both directions) and reparametrized immersion `Ψ_W' := W.Ψ_W ∘ Φ_sh.symm` such that:
- `Ψ_W'` is `C^∞` with bijective `fderiv` on `Metric.thickening r_W' parabLens4D`,
- `Ψ_W' '' Metric.thickening r_W' parabLens4D ⊆ W.Ψ_W '' Metric.thickening W.r_W parabLens4D`,
- `Ψ_W' z = Φ_col (topTwistDiffeo W.m z)` on `Metric.thickening r_top' parabLensBdry4D`,
- `wCore'` has exact same image `W.wCore '' parabLens2D` and exact same self-double points (moved
  by `Φ_sh2`),
- ALL points of `Φ_sh2 '' P_bad` lie in `parabLensInt2D` and have **PAIRWISE DISTINCT `s`-coordinates**! -/
theorem separate_whitney_dp_s_coords
    {r_W r_top : ℝ} (hrW : 0 < r_W) (hrtop : 0 < r_top)
    {P_bad : Set (Euc 2)} (hP_fin : P_bad.Finite) (hP_int : P_bad ⊆ parabLensInt2D) :
    ∃ (Φ_sh : Euc4 ≃ₜ Euc4) (Φ_sh2 : Euc 2 ≃ₜ Euc 2) (r_W' r_top' : ℝ),
      0 < r_W' ∧ r_W' ≤ r_W ∧ 0 < r_top' ∧ r_top' ≤ r_W' ∧ r_top' ≤ r_top ∧
      ContDiff ℝ ∞ Φ_sh ∧ ContDiff ℝ ∞ Φ_sh.symm ∧
      ContDiff ℝ ∞ Φ_sh2 ∧ ContDiff ℝ ∞ Φ_sh2.symm ∧
      (∀ p : Euc 2, Φ_sh (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
        WithLp.toLp 2 ![(0 : ℝ), (Φ_sh2 p) 0, (Φ_sh2 p) 1, 0]) ∧
      (∀ p : Euc 2, Φ_sh.symm (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
        WithLp.toLp 2 ![(0 : ℝ), (Φ_sh2.symm p) 0, (Φ_sh2.symm p) 1, 0]) ∧
      (∀ p : Euc 2, Φ_sh2 p ∈ parabLens2D ↔ p ∈ parabLens2D) ∧
      (∀ p : Euc 2, Φ_sh2 p ∈ parabLensInt2D ↔ p ∈ parabLensInt2D) ∧
      (Φ_sh.symm '' Metric.thickening r_W' parabLens4D ⊆ Metric.thickening r_W parabLens4D) ∧
      (∀ z ∈ Metric.thickening r_top' parabLensBdry4D, Φ_sh z = z ∧ Φ_sh.symm z = z) ∧
      (∀ p ∈ P_bad, ∀ q ∈ P_bad, p ≠ q → (Φ_sh2 p) 0 ≠ (Φ_sh2 q) 0) := by
  classical
  let S : Finset (Euc 2) := hP_fin.toFinset
  have hS_sub : ∀ p ∈ S, p ∈ parabLensInt2D := fun p hp => hP_int (hP_fin.mem_toFinset.mp hp)
  -- Pick `r_b > 0` so `closedBall p (2 * r_b)` are pairwise disjoint and contained in `parabLensInt2D`!
  have hr_exist : ∃ r_b : ℝ, 0 < r_b ∧
      (∀ p ∈ S, Metric.closedBall p (2 * r_b) ⊆ parabLensInt2D) ∧
      (∀ p ∈ S, ∀ q ∈ S, p ≠ q → 2 * r_b ≤ ‖p - q‖) := by
    by_cases hSne : S.Nonempty
    · have hdist_open : ∀ p ∈ S, ∃ d : ℝ, 0 < d ∧ Metric.closedBall p d ⊆ parabLensInt2D := fun p hp => by
        obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp isOpen_parabLensInt2D p (hS_sub p hp)
        exact ⟨δ / 2, half_pos hδ_pos, (Metric.closedBall_subset_ball (half_lt_self hδ_pos)).trans hδ_sub⟩
      let d_bdy : ℝ := (S.image fun p => if hp : p ∈ S then (hdist_open p hp).choose else 1).min' (hSne.image _)
      have hdbdy_pos : 0 < d_bdy := by
        dsimp only [d_bdy]; rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨p, hp, rfl⟩
        rw [dif_pos hp]; exact (hdist_open p hp).choose_spec.1
      let pairs := (S ×ˢ S).filter fun pq => pq.1 ≠ pq.2
      let d_sep : ℝ := if hne : pairs.Nonempty then (pairs.image fun pq => ‖pq.1 - pq.2‖).min' (hne.image _) else 1
      have hdsep_pos : 0 < d_sep := by
        dsimp only [d_sep]; split_ifs with hne
        · rw [Finset.lt_min'_iff]; intro _ hx; rcases Finset.mem_image.mp hx with ⟨pq, hpq, rfl⟩
          exact norm_sub_pos_iff.mpr (Finset.mem_filter.mp hpq).2
        · exact zero_lt_one
      let r_b : ℝ := min (d_bdy / 4) (d_sep / 4)
      have hrb_pos : 0 < r_b := lt_min (by positivity) (by positivity)
      refine ⟨r_b, hrb_pos, fun p hp => ?_, fun p hp q hq hne => ?_⟩
      · have hle : 2 * r_b ≤ (hdist_open p hp).choose := by
          have h1 : d_bdy ≤ (hdist_open p hp).choose := by
            have hmem : (hdist_open p hp).choose ∈ S.image (fun x => if hx : x ∈ S then (hdist_open x hx).choose else 1) :=
              Finset.mem_image.mpr ⟨p, hp, by rw [dif_pos hp]⟩
            exact Finset.min'_le _ _ hmem
          have h2 : r_b ≤ d_bdy / 4 := min_le_left _ _
          linarith
        exact (Metric.closedBall_subset_closedBall hle).trans (hdist_open p hp).choose_spec.2
      · have hpair : (p, q) ∈ pairs := Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩
        have h1 : d_sep ≤ ‖p - q‖ := by
          dsimp only [d_sep]; rw [dif_pos ⟨(p, q), hpair⟩]
          exact Finset.min'_le _ _ (Finset.mem_image.mpr ⟨(p, q), hpair, rfl⟩)
        have h2 : r_b ≤ d_sep / 4 := min_le_right _ _
        linarith
    · exact ⟨1 / 4, by norm_num, fun p hp => absurd ⟨p, hp⟩ hSne, fun p hp => absurd ⟨p, hp⟩ hSne⟩
  obtain ⟨r_b, hrb_pos, hrb_int, hrb_sep⟩ := hr_exist
  let χ : Euc 2 → ℝ := interiorFinsetBump2D S r_b
  have hχ_cd : ContDiff ℝ ∞ χ := interiorFinsetBump2D_contDiff S r_b
  let K_supp : Set (Euc 2) := ⋃ p ∈ S, Metric.closedBall p (2 * r_b)
  have hKsupp_cpt : IsCompact K_supp := S.isCompact_biUnion fun p _ => isCompact_closedBall p (2 * r_b)
  have hKsupp_sub : K_supp ⊆ parabLensInt2D := Set.iUnion₂_subset hrb_int
  have hχ_zero_out : ∀ q : Euc 2, q ∉ K_supp → χ q = 0 := fun q hq => by
    refine interiorFinsetBump2D_eq_zero_of_forall_ge hrb_pos fun p hp => ?_
    by_contra hlt; push Not at hlt
    exact hq (Set.mem_biUnion hp (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hlt.le)))
  obtain ⟨d_bdy, hdbdy_pos, hdbdy_sub⟩ :=
    hKsupp_cpt.exists_thickening_subset_open isOpen_parabLensInt2D hKsupp_sub
  -- Bound `|χ q * q 1|` and `|∂_s(χ(s, y) * y)|` uniformly on compact `K_supp`!
  let F_val : Euc 2 → ℝ := fun q => χ q * q 1
  have hFval_cd : ContDiff ℝ ∞ F_val := hχ_cd.mul (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let F_ds : Euc 2 → ℝ := fun q => fderiv ℝ F_val q e0
  have hFds_cont : Continuous F_ds :=
    ((ContinuousLinearMap.apply ℝ ℝ e0).continuous).comp (hFval_cd.continuous_fderiv (by simp))
  obtain ⟨M0, hM0⟩ := hKsupp_cpt.exists_bound_of_continuousOn hFval_cd.continuous.continuousOn
  obtain ⟨M1, hM1⟩ := hKsupp_cpt.exists_bound_of_continuousOn hFds_cont.continuousOn
  let M_bd : ℝ := max 1 (max M0 M1)
  have hMbd_pos : 0 < M_bd := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have hFval_bd : ∀ q : Euc 2, |F_val q| ≤ M_bd := fun q => by
    by_cases hq : q ∈ K_supp
    · have := hM0 q hq; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_left M0 M1).trans (le_max_right 1 _))
    · simp only [F_val, hχ_zero_out q hq, zero_mul, abs_zero]; exact hMbd_pos.le
  have hFds_bd : ∀ q : Euc 2, |F_ds q| ≤ M_bd := fun q => by
    by_cases hq : q ∈ K_supp
    · have := hM1 q hq; rw [Real.norm_eq_abs] at this
      exact this.trans ((le_max_right M0 M1).trans (le_max_right 1 _))
    · have hev : F_val =ᶠ[𝓝 q] fun _ => (0 : ℝ) :=
        Filter.eventually_of_mem (hKsupp_cpt.isClosed.isOpen_compl.mem_nhds hq)
          fun w hw => by simp [F_val, hχ_zero_out w hw]
      have h0 : F_ds q = 0 := by dsimp only [F_ds]; rw [hev.fderiv_eq]; simp [fderiv_const_apply]
      rw [h0, abs_zero]; exact hMbd_pos.le
  -- Choose tiny `c` avoiding the finite set of bad slopes `-(p 0 - q 0) / (p 1 - q 1)`!
  let c_max : ℝ := min (1 / (4 * M_bd)) (min (d_bdy / (4 * M_bd)) (r_W / (4 * M_bd)))
  have hcmax_pos : 0 < c_max := lt_min (by positivity) (lt_min (by positivity) (by positivity))
  let badC : Set ℝ := {c : ℝ | ∃ p ∈ S, ∃ q ∈ S, p ≠ q ∧ p 0 + c * p 1 = q 0 + c * q 1}
  have hbad_fin : badC.Finite := by
    let pairs := (S ×ˢ S).filter fun pq => pq.1 ≠ pq.2
    have hsub : badC ⊆ (pairs.image fun pq => (pq.2 0 - pq.1 0) / (pq.1 1 - pq.2 1) : Finset ℝ) := by
      rintro c ⟨p, hp, q, hq, hne, hEq⟩
      have hpq_y : p 1 ≠ q 1 := by
        intro hy; apply hne; ext k; fin_cases k
        · change p 0 = q 0; rw [hy] at hEq; linarith only [hEq]
        · exact hy
      have hc_eq : c = (q 0 - p 0) / (p 1 - q 1) := by
        rw [eq_div_iff (sub_ne_zero.mpr hpq_y)]; linarith
      rw [Finset.mem_coe, Finset.mem_image]
      exact ⟨(p, q), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp, hq⟩, hne⟩, hc_eq.symm⟩
    exact (Finset.finite_toSet _).subset hsub
  obtain ⟨c, hcI, hc_not⟩ := ((Set.Ioo_infinite (by linarith [hcmax_pos] : -c_max < c_max)).diff hbad_fin).nonempty
  have hc_abs : |c| < c_max := abs_lt.mpr hcI
  have hc_deriv_bd : ∀ q : Euc 2, |c * F_ds q| ≤ 1 / 4 := fun q => by
    rw [abs_mul]
    have h1 : |c| ≤ 1 / (4 * M_bd) := hc_abs.le.trans (min_le_left _ _)
    calc |c| * |F_ds q| ≤ (1 / (4 * M_bd)) * M_bd := mul_le_mul h1 (hFds_bd q) (abs_nonneg _) (by positivity)
      _ = 1 / 4 := by field_simp [hMbd_pos.ne']
  have hc_shift_dbdy : ∀ q : Euc 2, |c * F_val q| < d_bdy / 4 := fun q => by
    rw [abs_mul]
    have h1 : |c| < d_bdy / (4 * M_bd) := lt_of_lt_of_le hc_abs ((min_le_right _ _).trans (min_le_left _ _))
    calc |c| * |F_val q| ≤ |c| * M_bd := mul_le_mul_of_nonneg_left (hFval_bd q) (abs_nonneg _)
      _ < (d_bdy / (4 * M_bd)) * M_bd := mul_lt_mul_of_pos_right h1 hMbd_pos
      _ = d_bdy / 4 := by field_simp [hMbd_pos.ne']
  have hc_shift_rW : ∀ q : Euc 2, |c * F_val q| < r_W / 4 := fun q => by
    rw [abs_mul]
    have h1 : |c| < r_W / (4 * M_bd) := lt_of_lt_of_le hc_abs ((min_le_right _ _).trans (min_le_right _ _))
    calc |c| * |F_val q| ≤ |c| * M_bd := mul_le_mul_of_nonneg_left (hFval_bd q) (abs_nonneg _)
      _ < (r_W / (4 * M_bd)) * M_bd := mul_lt_mul_of_pos_right h1 hMbd_pos
      _ = r_W / 4 := by field_simp [hMbd_pos.ne']
  -- Prove `s ↦ s + c * F_val (s, y)` is strictly monotone and surjective on `ℝ` for every `y : ℝ`!
  have h1d_deriv : ∀ (s y : ℝ), HasDerivAt (fun τ : ℝ => τ + c * F_val (WithLp.toLp 2 ![τ, y]))
      (1 + c * F_ds (WithLp.toLp 2 ![s, y])) s := fun s y => by
    have hline : HasDerivAt (fun τ : ℝ => WithLp.toLp 2 ![τ, y]) e0 s := by
      have hEq : (fun τ : ℝ => WithLp.toLp 2 ![τ, y]) = fun τ => WithLp.toLp 2 ![(0 : ℝ), y] + τ • e0 := by
        funext τ; ext k; fin_cases k <;> simp [e0, EuclideanSpace.single]
      rw [hEq]; simpa using (hasDerivAt_const s (WithLp.toLp 2 ![(0 : ℝ), y])).fun_add ((hasDerivAt_id s).smul_const e0)
    have hF_hd := ((hFval_cd.differentiable (by simp) (WithLp.toLp 2 ![s, y])).hasFDerivAt.comp_hasDerivAt s hline)
    exact (hasDerivAt_id s).fun_add (hF_hd.const_mul c)
  have h1d_strict : ∀ y : ℝ, StrictMono (fun τ : ℝ => τ + c * F_val (WithLp.toLp 2 ![τ, y])) := fun y =>
    strictMono_of_deriv_pos fun s => by
      rw [(h1d_deriv s y).deriv]; linarith only [(abs_le.mp (hc_deriv_bd (WithLp.toLp 2 ![s, y]))).1]
  have h1d_surj : ∀ y : ℝ, Function.Surjective (fun τ : ℝ => τ + c * F_val (WithLp.toLp 2 ![τ, y])) := fun y t => by
    let f : ℝ → ℝ := fun τ => τ + c * F_val (WithLp.toLp 2 ![τ, y])
    have hf_cont : Continuous f := continuous_id.add (continuous_const.mul (hFval_cd.continuous.comp (by
      have h1 : ContDiff ℝ ∞ (fun τ : ℝ => WithLp.toLp 2 ![τ, y]) := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
        fin_cases k; exact contDiff_id; exact contDiff_const
      exact h1.continuous)))
    let R : ℝ := |t| + |c| * M_bd + 1
    have hle_neg : f (-R) ≤ t := by
      have h1 : |c * F_val (WithLp.toLp 2 ![-R, y])| ≤ |c| * M_bd := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFval_bd _) (abs_nonneg _)
      dsimp only [f, R]; linarith [(abs_le.mp h1).2, neg_abs_le t]
    have hge_pos : t ≤ f R := by
      have h1 : |c * F_val (WithLp.toLp 2 ![R, y])| ≤ |c| * M_bd := by
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left (hFval_bd _) (abs_nonneg _)
      dsimp only [f, R]; linarith [(abs_le.mp h1).1, le_abs_self t]
    have hmem : t ∈ Set.Icc (f (-R)) (f R) := ⟨hle_neg, hge_pos⟩
    obtain ⟨s, _, hs⟩ := intermediate_value_Icc (by dsimp [R]; linarith [abs_nonneg t, mul_nonneg (abs_nonneg c) hMbd_pos.le])
      hf_cont.continuousOn hmem
    exact ⟨s, hs⟩
  -- Build global `C^∞` diffeomorphism `Φ_sh : Euc4 ≃ₜ Euc4` and `Φ_sh2 : Euc 2 ≃ₜ Euc 2`!
  let f4 : Euc4 → Euc4 := horizontalShear4D c χ
  let f2 : Euc 2 → Euc 2 := horizontalShear2D c χ
  have hf4_bij : Function.Bijective f4 := by
    constructor
    · intro a b hEq
      have h0 := congrArg (fun w : Euc4 => w 0) hEq
      have h1 := congrArg (fun w : Euc4 => w 1) hEq
      have h2 := congrArg (fun w : Euc4 => w 2) hEq
      have h3 := congrArg (fun w : Euc4 => w 3) hEq
      simp only [f4, horizontalShear4D, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h0 h1 h2 h3
      rw [← h2] at h1
      have h1' : a 1 = b 1 := (h1d_strict (a 2)).injective (by simpa [F_val, mul_assoc] using h1)
      ext k; fin_cases k
      · exact h0
      · exact h1'
      · exact h2
      · exact h3
    · intro w
      obtain ⟨s, hs⟩ := h1d_surj (w 2) (w 1)
      refine ⟨WithLp.toLp 2 ![w 0, s, w 2, w 3], ?_⟩
      ext k; fin_cases k <;> simp [f4, horizontalShear4D]
      simpa [F_val, mul_assoc] using hs
  have hf4_fd_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ f4 z) := fun z => by
    have hf4_diff := (horizontalShear4D_contDiff c hχ_cd).differentiable (by simp) z
    have hcol : ∀ (k : Fin 4) (v : Euc4), (fderiv ℝ f4 z v) k = fderiv ℝ (fun w => f4 w k) z v := fun k v => by
      have h1 := ((EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z hf4_diff.hasFDerivAt).fderiv
      exact (congrArg (fun L : Euc4 →L[ℝ] ℝ => L v) h1).symm
    have hinj : Function.Injective (fderiv ℝ f4 z) := by
      rw [injective_iff_map_eq_zero]; intro v hv
      have hk0 : v 0 = 0 := by
        have h := congrArg (fun w : Euc4 => w 0) hv; rw [hcol 0 v] at h
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)) z v = 0 at h
        rw [ContinuousLinearMap.fderiv] at h; exact h
      have hk2 : v 2 = 0 := by
        have h := congrArg (fun w : Euc4 => w 2) hv; rw [hcol 2 v] at h
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)) z v = 0 at h
        rw [ContinuousLinearMap.fderiv] at h; exact h
      have hk3 : v 3 = 0 := by
        have h := congrArg (fun w : Euc4 => w 3) hv; rw [hcol 3 v] at h
        change fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)) z v = 0 at h
        rw [ContinuousLinearMap.fderiv] at h; exact h
      have hk1 : v 1 = 0 := by
        have h := congrArg (fun w : Euc4 => w 1) hv
        have hl : HasDerivAt (fun τ : ℝ => z + τ • v) v 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) z).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v)
        have h0' : z + (0 : ℝ) • v = z := by simp
        have hfd := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp z hf4_diff.hasFDerivAt
        rw [← h0'] at hfd
        have hc := hfd.comp_hasDerivAt 0 hl; rw [h0'] at hc
        have hline_eq : (fderiv ℝ f4 z v) 1 = deriv (fun τ : ℝ => f4 (z + τ • v) 1) 0 := hc.deriv.symm
        rw [hline_eq] at h
        have hEq_f : (fun τ : ℝ => f4 (z + τ • v) 1) =
            fun τ => (z 1 + τ * v 1) + c * F_val (WithLp.toLp 2 ![z 1 + τ * v 1, z 2]) := by
          funext τ; simp [f4, horizontalShear4D, F_val, hk2, mul_assoc]
        rw [hEq_f] at h
        have hl1 : HasDerivAt (fun τ : ℝ => z 1 + τ * v 1) (v 1) 0 := by
          simpa using (hasDerivAt_const (0 : ℝ) (z 1)).fun_add ((hasDerivAt_id (0 : ℝ)).mul_const (v 1))
        have h1d' : HasDerivAt (fun τ : ℝ => τ + c * F_val (WithLp.toLp 2 ![τ, z 2]))
            (1 + c * F_ds (WithLp.toLp 2 ![z 1, z 2])) (z 1 + (0 : ℝ) * v 1) := by
          simpa using h1d_deriv (z 1) (z 2)
        have htot := h1d'.comp (0 : ℝ) hl1
        have htot_d : deriv (fun τ : ℝ => (z 1 + τ * v 1) + c * F_val (WithLp.toLp 2 ![z 1 + τ * v 1, z 2])) 0 =
            (1 + c * F_ds (WithLp.toLp 2 ![z 1, z 2])) * v 1 := htot.deriv
        rw [htot_d] at h
        have hpos : 0 < 1 + c * F_ds (WithLp.toLp 2 ![z 1, z 2]) := by
          linarith only [(abs_le.mp (hc_deriv_bd (WithLp.toLp 2 ![z 1, z 2]))).1]
        exact (mul_eq_zero.mp h).resolve_left hpos.ne'
      ext k; fin_cases k
      · exact hk0
      · exact hk1
      · exact hk2
      · exact hk3
    exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
  obtain ⟨f4_inv, _, hf4inv_sm, hf4inv_left, hf4inv_right, _⟩ :=
    exists_smooth_inverse_of_injOn_immersion isOpen_univ (horizontalShear4D_contDiff c hχ_cd).contMDiff.contMDiffOn
      (fun z _ => by simpa [chartAt_self_eq] using hf4_fd_bij z) (fun a _ b _ h => hf4_bij.1 h)
  have hf4_img_univ : f4 '' Set.univ = Set.univ := by rw [Set.image_univ, hf4_bij.2.range_eq]
  rw [hf4_img_univ] at hf4inv_sm hf4inv_right
  have hf4inv_cd : ContDiff ℝ ∞ f4_inv := contMDiff_iff_contDiff.mp (contMDiffOn_univ.mp hf4inv_sm)
  let Φ_sh : Euc4 ≃ₜ Euc4 :=
    { toFun := f4
      invFun := f4_inv
      left_inv := fun z => hf4inv_left z trivial
      right_inv := fun z => hf4inv_right z trivial
      continuous_toFun := (horizontalShear4D_contDiff c hχ_cd).continuous
      continuous_invFun := hf4inv_cd.continuous }
  let f2_inv : Euc 2 → Euc 2 := fun p =>
    WithLp.toLp 2 ![(f4_inv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 1,
      (f4_inv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 2]
  have hf2inv_cd : ContDiff ℝ ∞ f2_inv := by
    have h0 : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    have hcomp := hf4inv_cd.comp h0
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp hcomp
    · exact (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp hcomp
  have hf4_emb : ∀ p : Euc 2, f4 (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
      WithLp.toLp 2 ![(0 : ℝ), (f2 p) 0, (f2 p) 1, 0] := fun p => by
    have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
    ext k; fin_cases k <;> simp [f4, f2, horizontalShear4D, horizontalShear2D, hp_eq]
  have hf4inv_emb : ∀ p : Euc 2, f4_inv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
      WithLp.toLp 2 ![(0 : ℝ), (f2_inv p) 0, (f2_inv p) 1, 0] := fun p => by
    have hright := hf4inv_right (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) trivial
    have h0 : (f4_inv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 0 = 0 := by
      have := congrArg (fun w : Euc4 => w 0) hright; simpa [f4, horizontalShear4D] using this
    have h3 : (f4_inv (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) 3 = 0 := by
      have := congrArg (fun w : Euc4 => w 3) hright; simpa [f4, horizontalShear4D] using this
    ext k; fin_cases k <;> simp [f2_inv, h0, h3]
  have hf2_left : ∀ p : Euc 2, f2_inv (f2 p) = p := fun p => by
    have h1 := hf4inv_left (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) trivial
    change f4_inv (f4 (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) = _ at h1
    rw [hf4_emb p, hf4inv_emb (f2 p)] at h1
    ext k; fin_cases k
    · exact congrArg (fun w : Euc4 => w 1) h1
    · exact congrArg (fun w : Euc4 => w 2) h1
  have hf2_right : ∀ p : Euc 2, f2 (f2_inv p) = p := fun p => by
    have h1 := hf4inv_right (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) trivial
    rw [hf4inv_emb p] at h1
    change f4 _ = _ at h1
    rw [hf4_emb (f2_inv p)] at h1
    ext k; fin_cases k
    · exact congrArg (fun w : Euc4 => w 1) h1
    · exact congrArg (fun w : Euc4 => w 2) h1
  let Φ_sh2 : Euc 2 ≃ₜ Euc 2 :=
    { toFun := f2
      invFun := f2_inv
      left_inv := hf2_left
      right_inv := hf2_right
      continuous_toFun := (horizontalShear2D_contDiff c hχ_cd).continuous
      continuous_invFun := hf2inv_cd.continuous }
  -- Verify preservation of `parabLensInt2D`, `parabLens2D`, `thickening r_W' parabLens4D`, and `thickening r_top' parabLensBdry4D`!
  have hf2_pres_int : ∀ p : Euc 2, f2 p ∈ parabLensInt2D ↔ p ∈ parabLensInt2D := by
    have hfwd : ∀ p ∈ parabLensInt2D, f2 p ∈ parabLensInt2D := fun p hp => by
      by_cases hpK : p ∈ K_supp
      · refine hdbdy_sub (Metric.mem_thickening_iff.mpr ⟨p, hpK, ?_⟩)
        rw [dist_eq_norm]
        have hsq : ‖f2 p - p‖ ^ 2 = (c * F_val p) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp [f2, horizontalShear2D, F_val, Real.norm_eq_abs, mul_assoc, mul_pow, sq_abs]
        have hEq : ‖f2 p - p‖ = |c * F_val p| := by
          nlinarith [norm_nonneg (f2 p - p), abs_nonneg (c * F_val p), sq_abs (c * F_val p), hsq]
        rw [hEq]; linarith [hc_shift_dbdy p, hdbdy_pos]
      · have hEq : f2 p = p := by
          ext k; fin_cases k <;> simp [f2, horizontalShear2D, hχ_zero_out p hpK]
        rwa [hEq]
    have hfix_out : ∀ p : Euc 2, p ∉ parabLensInt2D → f2 p = p := fun p hp => by
      have hpK : p ∉ K_supp := fun h => hp (hKsupp_sub h)
      ext k; fin_cases k <;> simp [f2, horizontalShear2D, hχ_zero_out p hpK]
    intro p; constructor
    · intro hfp
      by_contra hnot
      rw [hfix_out p hnot] at hfp; exact hnot hfp
    · exact hfwd p
  have hf2_pres_lens : ∀ p : Euc 2, f2 p ∈ parabLens2D ↔ p ∈ parabLens2D := by
    have hfix_out : ∀ p : Euc 2, p ∉ parabLensInt2D → f2 p = p := fun p hp => by
      have hpK : p ∉ K_supp := fun h => hp (hKsupp_sub h)
      ext k; fin_cases k <;> simp [f2, horizontalShear2D, hχ_zero_out p hpK]
    intro p; by_cases hp : p ∈ parabLensInt2D
    · exact iff_of_true (parabLensInt2D_subset_parabLens2D ((hf2_pres_int p).mpr hp))
        (parabLensInt2D_subset_parabLens2D hp)
    · rw [hfix_out p hp]
  let r_W' : ℝ := r_W / 2
  let r_top' : ℝ := min (min r_W' r_top) (d_bdy / 4)
  have hrW'_pos : 0 < r_W' := half_pos hrW
  have hrtop'_pos : 0 < r_top' := lt_min (lt_min hrW'_pos hrtop) (by positivity)
  have hshift_dist4 : ∀ z : Euc4, dist (f4_inv z) z < r_W / 4 := fun z => by
    let w := f4_inv z
    have hzw : f4 w = z := hf4inv_right z trivial
    rw [dist_eq_norm]
    change ‖w - z‖ < r_W / 4
    rw [← hzw]
    have hsq : ‖w - f4 w‖ ^ 2 = (c * F_val (WithLp.toLp 2 ![w 1, w 2])) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [f4, horizontalShear4D, F_val, Real.norm_eq_abs, mul_assoc, mul_pow, sq_abs]
    have hEq : ‖w - f4 w‖ = |c * F_val (WithLp.toLp 2 ![w 1, w 2])| := by
      nlinarith [norm_nonneg (w - f4 w), abs_nonneg (c * F_val (WithLp.toLp 2 ![w 1, w 2])),
        sq_abs (c * F_val (WithLp.toLp 2 ![w 1, w 2])), hsq]
    rw [hEq]; exact hc_shift_rW _
  have hth_sub : Φ_sh.symm '' Metric.thickening r_W' parabLens4D ⊆ Metric.thickening r_W parabLens4D := by
    rintro _ ⟨z, hz, rfl⟩
    rcases Metric.mem_thickening_iff.mp hz with ⟨x, hx, hdzx⟩
    refine Metric.mem_thickening_iff.mpr ⟨x, hx, ?_⟩
    exact lt_of_le_of_lt (dist_triangle (f4_inv z) z x) (by dsimp only [r_W'] at hdzx; linarith only [hshift_dist4 z, hdzx, hrW])
  have hfix_bdry : ∀ z ∈ Metric.thickening r_top' parabLensBdry4D, Φ_sh z = z ∧ Φ_sh.symm z = z := fun z hz => by
    have hz_notK : WithLp.toLp 2 ![z 1, z 2] ∉ K_supp := by
      intro hmem
      rcases Metric.mem_thickening_iff.mp hz with ⟨x, hx, hdzx⟩
      have hx_notint : WithLp.toLp 2 ![x 1, x 2] ∉ parabLensInt2D := by
        intro hint
        rcases hx.2.2.2 with hbot | htop
        · exact (ne_of_lt hint.2.1) hbot.symm
        · exact (ne_of_lt hint.2.2) htop
      have hdist2 : dist (WithLp.toLp 2 ![x 1, x 2]) (WithLp.toLp 2 ![z 1, z 2]) < d_bdy := by
        have hle : dist (WithLp.toLp 2 ![x 1, x 2]) (WithLp.toLp 2 ![z 1, z 2]) ≤ dist z x := by
          rw [dist_eq_norm, dist_eq_norm]
          have hsq : ‖WithLp.toLp 2 ![x 1, x 2] - WithLp.toLp 2 ![z 1, z 2]‖ ^ 2 ≤ ‖z - x‖ ^ 2 := by
            rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_four]
            simp [Real.norm_eq_abs, sq_abs]
            nlinarith [sq_nonneg (z 0 - x 0), sq_nonneg (z 3 - x 3)]
          nlinarith [norm_nonneg (WithLp.toLp 2 ![x 1, x 2] - WithLp.toLp 2 ![z 1, z 2]), norm_nonneg (z - x)]
        have hr1 : r_top' ≤ d_bdy / 4 := min_le_right _ _
        linarith [hdzx, hdbdy_pos]
      exact hx_notint (hdbdy_sub (Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![z 1, z 2], hmem, hdist2⟩))
    have hfwd : f4 z = z := by
      ext k; fin_cases k <;> simp [f4, horizontalShear4D, hχ_zero_out _ hz_notK]
    exact ⟨hfwd, by calc f4_inv z = f4_inv (f4 z) := by rw [hfwd]
      _ = z := hf4inv_left z trivial⟩
  have hsep_s : ∀ p ∈ P_bad, ∀ q ∈ P_bad, p ≠ q → (Φ_sh2 p) 0 ≠ (Φ_sh2 q) 0 := fun p hp q hq hne hEq => by
    have hpS : p ∈ S := hP_fin.mem_toFinset.mpr hp
    have hqS : q ∈ S := hP_fin.mem_toFinset.mpr hq
    change (f2 p) 0 = (f2 q) 0 at hEq
    simp only [f2, horizontalShear2D, χ, WithLp.ofLp_toLp, Matrix.cons_val_zero,
      interiorFinsetBump2D_eq_one hrb_pos hrb_sep hpS,
      interiorFinsetBump2D_eq_one hrb_pos hrb_sep hqS, mul_one] at hEq
    exact hc_not ⟨p, hpS, q, hqS, hne, hEq⟩
  refine ⟨Φ_sh, Φ_sh2, r_W', r_top', hrW'_pos, by dsimp [r_W']; linarith [hrW],
    hrtop'_pos, (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
    horizontalShear4D_contDiff c hχ_cd, hf4inv_cd,
    horizontalShear2D_contDiff c hχ_cd, hf2inv_cd,
    hf4_emb, hf4inv_emb, hf2_pres_lens, hf2_pres_int, hth_sub, hfix_bdry, hsep_s⟩

end SeparateWhitneySCoords

/-! ## Section 2 — Smooth Variable-Width Step Function `ε_fun` -/

section VarWidthStepFun

/-- Smooth variable-width function `ε_fun : ℝ → ℝ` taking value `ε_inner` on `δ_s/2`-neighborhoods
of `A_s`, value `ε_outer` on `δ_s/2`-neighborhoods of `B_s`, and lying in `[ε_inner, ε_outer]`
everywhere! -/
def varWidthStepFun (A_s : Finset ℝ) (δ_s ε_inner ε_outer : ℝ) (s : ℝ) : ℝ :=
  ε_outer - (ε_outer - ε_inner) * ∑ a ∈ A_s, Real.smoothTransition (2 - (s - a) ^ 2 / (δ_s / 2) ^ 2)

lemma varWidthStepFun_contDiff (A_s : Finset ℝ) (δ_s ε_inner ε_outer : ℝ) :
    ContDiff ℝ ∞ (varWidthStepFun A_s δ_s ε_inner ε_outer) := by
  unfold varWidthStepFun
  refine contDiff_const.sub (contDiff_const.mul (ContDiff.sum fun a _ => ?_))
  exact Real.smoothTransition.contDiff.comp (contDiff_const.sub (((contDiff_id.sub contDiff_const).pow 2).div_const _))

lemma varWidthStepFun_bounds {A_s : Finset ℝ} {δ_s ε_inner ε_outer : ℝ}
    (hδs : 0 < δ_s) (hε_le : ε_inner ≤ ε_outer)
    (hA_sep : ∀ a₁ ∈ A_s, ∀ a₂ ∈ A_s, a₁ ≠ a₂ → 2 * δ_s ≤ |a₁ - a₂|) (s : ℝ) :
    ε_inner ≤ varWidthStepFun A_s δ_s ε_inner ε_outer s ∧
      varWidthStepFun A_s δ_s ε_inner ε_outer s ≤ ε_outer := by
  classical
  have hterm_zero : ∀ a ∈ A_s, δ_s ≤ |s - a| → Real.smoothTransition (2 - (s - a) ^ 2 / (δ_s / 2) ^ 2) = 0 := by
    intro a _ hge
    have h4 : 4 ≤ (s - a) ^ 2 / (δ_s / 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hδs))]
      rw [← sq_abs (s - a)]
      nlinarith [abs_nonneg (s - a), hδs, hge]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  have hsum_bds : 0 ≤ (∑ a ∈ A_s, Real.smoothTransition (2 - (s - a) ^ 2 / (δ_s / 2) ^ 2)) ∧
      (∑ a ∈ A_s, Real.smoothTransition (2 - (s - a) ^ 2 / (δ_s / 2) ^ 2)) ≤ 1 := by
    by_cases hnear : ∃ a ∈ A_s, |s - a| < δ_s
    · rcases hnear with ⟨a₀, ha₀, hlt⟩
      rw [Finset.sum_eq_single a₀]
      · exact ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩
      · intro a ha hne
        have hsep := hA_sep a₀ ha₀ a ha hne.symm
        have htri : |a₀ - a| ≤ |s - a₀| + |s - a| := by
          have : a₀ - a = (s - a) - (s - a₀) := by ring
          rw [this]; exact (abs_sub (s - a) (s - a₀)).trans (by linarith)
        exact hterm_zero a ha (by linarith)
      · intro hnot; exact absurd ha₀ hnot
    · push Not at hnear
      rw [Finset.sum_eq_zero fun a ha => hterm_zero a ha (hnear a ha)]
      exact ⟨le_rfl, zero_le_one⟩
  unfold varWidthStepFun
  constructor <;> nlinarith [hε_le, hsum_bds.1, hsum_bds.2]

lemma varWidthStepFun_eq_inner {A_s : Finset ℝ} {δ_s ε_inner ε_outer : ℝ}
    (hδs : 0 < δ_s) (hA_sep : ∀ a₁ ∈ A_s, ∀ a₂ ∈ A_s, a₁ ≠ a₂ → 2 * δ_s ≤ |a₁ - a₂|)
    {a : ℝ} (ha : a ∈ A_s) {s : ℝ} (hs : |s - a| ≤ δ_s / 2) :
    varWidthStepFun A_s δ_s ε_inner ε_outer s = ε_inner := by
  classical
  unfold varWidthStepFun
  rw [Finset.sum_eq_single a]
  · have hle1 : (s - a) ^ 2 / (δ_s / 2) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (half_pos hδs)), ← sq_abs]
      nlinarith [abs_nonneg (s - a), hδs, hs]
    rw [Real.smoothTransition.one_of_one_le (by linarith), mul_one]; ring
  · intro a' ha' hne
    have hsep := hA_sep a ha a' ha' hne.symm
    have htri : |a - a'| ≤ |s - a| + |s - a'| := by
      have : a - a' = (s - a') - (s - a) := by ring
      rw [this]; exact (abs_sub (s - a') (s - a)).trans (by linarith)
    have hge : δ_s ≤ |s - a'| := by linarith
    have h4 : 4 ≤ (s - a') ^ 2 / (δ_s / 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hδs)), ← sq_abs (s - a')]
      nlinarith [abs_nonneg (s - a'), hδs, hge]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  · intro hnot; exact absurd ha hnot

lemma varWidthStepFun_eq_outer {A_s : Finset ℝ} {δ_s ε_inner ε_outer : ℝ}
    (hδs : 0 < δ_s) {b s : ℝ} (hsep : ∀ a ∈ A_s, 2 * δ_s ≤ |a - b|) (hs : |s - b| ≤ δ_s / 2) :
    varWidthStepFun A_s δ_s ε_inner ε_outer s = ε_outer := by
  unfold varWidthStepFun
  have hsum : ∑ a ∈ A_s, Real.smoothTransition (2 - (s - a) ^ 2 / (δ_s / 2) ^ 2) = 0 := by
    refine Finset.sum_eq_zero fun a ha => ?_
    have htri : |a - b| ≤ |s - b| + |s - a| := by
      have : a - b = (s - b) - (s - a) := by ring
      rw [this]; exact (abs_sub (s - b) (s - a)).trans (by linarith)
    have hge : δ_s ≤ |s - a| := by linarith [hsep a ha]
    have h4 : 4 ≤ (s - a) ^ 2 / (δ_s / 2) ^ 2 := by
      rw [le_div_iff₀ (sq_pos_of_pos (half_pos hδs)), ← sq_abs (s - a)]
      nlinarith [abs_nonneg (s - a), hδs, hge]
    exact Real.smoothTransition.zero_of_nonpos (by linarith)
  rw [hsum, mul_zero, sub_zero]

end VarWidthStepFun

/-! ## Section 3 — Universal Local Opposite-Sign Pair Theorem for `whitneyMovedCoreVar` -/

section WhitneyMoveLocalPair

set_option maxHeartbeats 900000 in
/-- **Universal Local Opposite-Sign Pair Theorem (`whitneyMove_local_pair_of_transverse_graph`)**:
Given a `C^∞` immersion `Ψ_W` on `Metric.thickening r_W parabLens4D` and ANY `C^∞` 2D surface `Σ`
intersecting `wCore(p) := Ψ_W (0, p 0, p 1, 0)` transversely at an interior point
`p₀ ∈ parabLensInt2D`, `y₀ : Euc 2`, there exist local radii `r_loc, r_y, δ_s_loc, ε_max > 0`
such that for **EVERY** smooth `ε_fun : ℝ → ℝ` that is constant `= ε ∈ (0, ε_max]` on
`|s - p₀ 0| ≤ δ_s_loc`:
- `Ψ_W` is injective on `Metric.ball (0, p₀ 0, p₀ 1, 0) r_loc`,
- Inside `{p : Euc 2 | |p 0| ≤ ε ∧ |p 1 - p₀ 0| ≤ δ_s_loc ∧ whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (0, p₀ 0, p₀ 1, 0) r_loc} × Metric.closedBall y₀ r_y`,
  the equation `Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = Σ y` has **EXACTLY TWO** solutions
  `(p_pos, y_pos)` (`p_pos 0 ∈ (0, ε)`) and `(p_neg, y_neg)` (`p_neg 0 ∈ (-ε, 0)`),
- Both solutions are strictly interior (`|p_± 1 - p₀ 0| < δ_s_loc`, `y_± ∈ Metric.ball y₀ r_y`),
  transverse, and have **EXACT OPPOSITE** `manifoldTransverseSign4D orient`! -/
theorem whitneyMove_local_pair_of_transverse_graph
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (orient : SmoothOrientation4D M)
    {r_W : ℝ} (hrW : 0 < r_W) {Ψ_W : Euc4 → M}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z))
    {p₀ : Euc 2} (hp₀ : p₀ ∈ parabLensInt2D)
    {S_surf : Euc 2 → M} (hS_surf_sm : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ S_surf) {y₀ : Euc 2}
    (hEq : Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) = S_surf y₀)
    (htr : IsManifoldTransverseAt 4 (fun p : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) S_surf p₀ y₀)
    {r_loc0 r_y0 : ℝ} (hrloc0 : 0 < r_loc0) (hry0 : 0 < r_y0) :
    ∃ (r_loc r_y δ_s_loc : ℝ),
      0 < r_loc ∧ r_loc ≤ r_loc0 ∧ 0 < r_y ∧ r_y ≤ r_y0 ∧ 0 < δ_s_loc ∧ δ_s_loc ≤ r_loc ∧
      Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc ⊆ Metric.thickening r_W parabLens4D ∧
      Set.InjOn Ψ_W (Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc) ∧
      (∀ y ∈ Metric.closedBall y₀ r_y, S_surf y ∈ Ψ_W '' Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc) ∧
      ∀ δ_mv : ℝ, 0 < δ_mv → ∃ ε_max : ℝ, 0 < ε_max ∧
      ∀ (ε_fun : ℝ → ℝ) (ε : ℝ),
        ContDiff ℝ ∞ ε_fun → (∀ s, 0 < ε_fun s) → 0 < ε → ε ≤ ε_max →
        (∀ s, |s - p₀ 0| ≤ δ_s_loc → ε_fun s = ε) →
        ∃ (p_pos p_neg y_pos y_neg : Euc 2),
          0 < p_pos 0 ∧ p_pos 0 < ε ∧ -ε < p_neg 0 ∧ p_neg 0 < 0 ∧
          |p_pos 1 - p₀ 0| < δ_s_loc ∧ |p_neg 1 - p₀ 0| < δ_s_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc ∧
          whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc ∧
          y_pos ∈ Metric.ball y₀ r_y ∧ y_neg ∈ Metric.ball y₀ r_y ∧
          p_pos ≠ p_neg ∧ y_pos ≠ y_neg ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = S_surf y_pos ∧
          Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = S_surf y_neg ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_pos y_pos ≠ 0 ∧
          manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_pos y_pos =
            -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_neg y_neg ∧
          (∀ p : Euc 2, ∀ y ∈ Metric.closedBall y₀ r_y,
            |p 0| ≤ ε → |p 1 - p₀ 0| ≤ δ_s_loc →
            whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]) r_loc →
            Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = S_surf y →
            (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg)) := by
  classical
  let z₀ : Euc4 := WithLp.toLp 2 ![(0 : ℝ), p₀ 0, p₀ 1, 0]
  have hz₀_th : z₀ ∈ Metric.thickening r_W parabLens4D :=
    Metric.self_subset_thickening hrW parabLens4D ⟨rfl, rfl, hp₀.1.le, hp₀.2.1.le, hp₀.2.2.le⟩
  -- Step 1: Local injective ball `ball z₀ r_loc` of `Ψ_W` and maximal-atlas chart `e_loc`!
  obtain ⟨W_loc, hWloc_open, hz₀_Wloc, hWloc_sub, hWloc_inj⟩ :=
    exists_open_nhds_injOn_of_bij_fderiv_4d Metric.isOpen_thickening hΨ_sm hz₀_th (hΨ_bij z₀ hz₀_th)
  obtain ⟨r_loc1, hrloc1_pos, hrloc1_sub⟩ := Metric.isOpen_iff.mp hWloc_open z₀ hz₀_Wloc
  let r_loc : ℝ := min r_loc1 r_loc0
  have hrloc_pos : 0 < r_loc := lt_min hrloc1_pos hrloc0
  have hrloc_le : r_loc ≤ r_loc0 := min_le_right _ _
  have hrloc_sub : Metric.ball z₀ r_loc ⊆ W_loc := (Metric.ball_subset_ball (min_le_left _ _)).trans hrloc1_sub
  have hball_th : Metric.ball z₀ r_loc ⊆ Metric.thickening r_W parabLens4D := hrloc_sub.trans hWloc_sub
  have hball_inj : Set.InjOn Ψ_W (Metric.ball z₀ r_loc) := hWloc_inj.mono hrloc_sub
  obtain ⟨e_loc, heloc_max, heloc_src, heloc_tgt, heloc_symm, heloc_apply⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv Metric.isOpen_ball
      (hΨ_sm.mono hball_th) hball_inj (fun z hz => hΨ_bij z (hball_th hz))
  -- Step 2: Pull `S_surf` into `e_loc` near `y₀` and extract `(0, 3)` graph `(t, w) ↦ (t, h₁(t, w), h₂(t, w), w)`!
  have hS_surfy₀_src : S_surf y₀ ∈ e_loc.source := by
    rw [heloc_src, ← hEq]; exact ⟨z₀, Metric.mem_ball_self hrloc_pos, rfl⟩
  let S_loc : Euc 2 → Euc4 := e_loc ∘ S_surf
  let U_S : Set (Euc 2) := S_surf ⁻¹' e_loc.source
  have hUS_open : IsOpen U_S := e_loc.open_source.preimage hS_surf_sm.continuous
  have hy₀_US : y₀ ∈ U_S := hS_surfy₀_src
  have hSloc_cd_on : ContDiffOn ℝ ∞ S_loc U_S := contMDiffOn_iff_contDiffOn.mp <|
    (contMDiffOn_of_mem_maximalAtlas heloc_max).comp hS_surf_sm.contMDiffOn fun _ hu => hu
  have hSloc_cd : ContDiffAt ℝ ∞ S_loc y₀ := hSloc_cd_on.contDiffAt (hUS_open.mem_nhds hy₀_US)
  have hSloc_y₀ : S_loc y₀ = z₀ := by
    change e_loc (S_surf y₀) = z₀; rw [← hEq]; exact heloc_apply z₀ (Metric.mem_ball_self hrloc_pos)
  have hwCore_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) p₀ := by
    have h1 : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine ((EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)).contMDiff
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact (hΨ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hz₀_th)).comp p₀ h1.contMDiffAt
  have htr_loc := transverse_in_chart_of_IsManifoldTransverseAt hwCore_sm hS_surf_sm.contMDiffAt hEq htr
    heloc_max (hEq ▸ hS_surfy₀_src) (T := id) (x' := p₀) rfl contDiffAt_id (by rw [fderiv_id]; exact Function.bijective_id)
  have hw_ev : (e_loc ∘ (fun p : Euc 2 => Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) ∘ id) =ᶠ[𝓝 p₀]
      (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
    have hcd : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    have hcont : Continuous (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := hcd.continuous
    filter_upwards [hcont.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrloc_pos))] with p hp
    exact heloc_apply _ hp
  rw [hw_ev.fderiv_eq] at htr_loc
  let π₀₃ : Euc 2 → Euc 2 := fun y => WithLp.toLp 2 ![S_loc y 0, S_loc y 3]
  have hπ₀₃_cd_on : ContDiffOn ℝ ∞ π₀₃ U_S := by
    have h0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on
    have h3 := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff.comp_contDiffOn hSloc_cd_on
    exact (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp_contDiffOn
      (contDiffOn_pi.mpr fun k => by fin_cases k; exact h0; exact h3)
  have hπ₀₃_zero : π₀₃ y₀ = 0 := by ext i; fin_cases i <;> simp [π₀₃, hSloc_y₀, z₀]
  have hπ₀₃_bij : Function.Bijective (fderiv ℝ π₀₃ y₀) :=
    bijective_proj03_of_transverse_12 (hSloc_cd.differentiableAt (by simp)) htr_loc
  obtain ⟨r_y1, r_v, y_inv, hry1_pos, hry1_le, hrv_pos, hyinv_cd, hyinv_0, hyinv_maps, hyinv_right,
    hyinv_left, _, hdet_ne, hdet_const⟩ :=
    exists_local_inverse_2d_with_const_det_sign hry0 hUS_open hy₀_US hπ₀₃_cd_on hπ₀₃_zero hπ₀₃_bij
  -- Shrink `r_y` so `S_surf '' closedBall y₀ r_y ⊆ e_loc.source`!
  obtain ⟨r_y2, hry2_pos, hry2_sub⟩ := Metric.mem_nhds_iff.mp
    (hS_surf_sm.continuous.continuousAt.preimage_mem_nhds (e_loc.open_source.mem_nhds hS_surfy₀_src))
  let r_y : ℝ := min r_y1 (r_y2 / 2)
  have hry_pos : 0 < r_y := lt_min hry1_pos (half_pos hry2_pos)
  have hry_le1 : r_y ≤ r_y1 := min_le_left _ _
  have hry_le : r_y ≤ r_y0 := hry_le1.trans hry1_le
  have hS_surf_cl_src : ∀ y ∈ Metric.closedBall y₀ r_y, S_surf y ∈ e_loc.source := fun y hy =>
    hry2_sub (Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hy)
      (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hry2_pos))))
  -- Globalize `h₁, h₂` via `smoothClamp2DR r_g` so `transverseSign_whitneyMovedCore_graph` applies verbatim!
  let h₁_loc : Euc 2 → ℝ := fun q => S_loc (y_inv q) 1
  let h₂_loc : Euc 2 → ℝ := fun q => S_loc (y_inv q) 2
  have hh_ball : ∃ r_v1 > 0, r_v1 ≤ r_v ∧
      ContDiffOn ℝ ∞ h₁_loc (Metric.ball (0 : Euc 2) r_v1) ∧
      ContDiffOn ℝ ∞ h₂_loc (Metric.ball (0 : Euc 2) r_v1) ∧
      (∀ q ∈ Metric.ball (0 : Euc 2) r_v1, y_inv q ∈ Metric.ball y₀ r_y) := by
    have hy_pre : y_inv ⁻¹' Metric.ball y₀ r_y ∈ 𝓝 (0 : Euc 2) :=
      (hyinv_cd.continuousOn.continuousAt (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrv_pos))).preimage_mem_nhds
        (by rw [hyinv_0]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hry_pos))
    obtain ⟨r1, hr1_pos, hr1_sub⟩ := Metric.mem_nhds_iff.mp hy_pre
    let r_v1 : ℝ := min r_v r1
    have hrv1_pos : 0 < r_v1 := lt_min hrv_pos hr1_pos
    have hyinv_mem : ∀ q ∈ Metric.ball (0 : Euc 2) r_v1, y_inv q ∈ Metric.ball y₀ r_y := fun q hq =>
      hr1_sub (Metric.ball_subset_ball (min_le_right _ _) hq)
    have hyinv_maps_US : Set.MapsTo y_inv (Metric.ball (0 : Euc 2) r_v1) U_S := fun q hq =>
      hS_surf_cl_src (y_inv q) (Metric.ball_subset_closedBall (hyinv_mem q hq))
    have hSy_cd : ContDiffOn ℝ ∞ (S_loc ∘ y_inv) (Metric.ball (0 : Euc 2) r_v1) :=
      hSloc_cd_on.comp (hyinv_cd.mono (Metric.ball_subset_ball (min_le_left _ _))) hyinv_maps_US
    exact ⟨r_v1, hrv1_pos, min_le_left _ _,
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff.comp_contDiffOn hSy_cd,
      (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff.comp_contDiffOn hSy_cd,
      hyinv_mem⟩
  obtain ⟨r_v1, hrv1_pos, hrv1_le, hh1_cd, hh2_cd, hyinv_ball_ry⟩ := hh_ball
  let r_g : ℝ := r_v1 / 4
  have hrg_pos : 0 < r_g := by positivity
  let h₁ : Euc 2 → ℝ := fun q => h₁_loc (smoothClamp2DR r_g q)
  let h₂ : Euc 2 → ℝ := fun q => h₂_loc (smoothClamp2DR r_g q)
  have hclamp_in : ∀ q : Euc 2, smoothClamp2DR r_g q ∈ Metric.ball (0 : Euc 2) r_v1 := fun q => by
    rw [Metric.mem_ball, dist_zero_right]
    have := smoothClamp2DR_norm_lt hrg_pos q
    dsimp only [r_g] at this; linarith only [this, hrv1_pos]
  have hh1_glob : ContDiff ℝ ∞ h₁ := hh1_cd.comp_contDiff (smoothClamp2DR_contDiff r_g) hclamp_in
  have hh2_glob : ContDiff ℝ ∞ h₂ := hh2_cd.comp_contDiff (smoothClamp2DR_contDiff r_g) hclamp_in
  let h₁_1d : ℝ → ℝ := fun t => h₁ (WithLp.toLp 2 ![t, (0 : ℝ)])
  let h₂_1d : ℝ → ℝ := fun t => h₂ (WithLp.toLp 2 ![t, (0 : ℝ)])
  have hh1_1d_cd : ContDiff ℝ ∞ h₁_1d := hh1_glob.comp (by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k; exact contDiff_id; exact contDiff_const)
  have hh2_1d_cd : ContDiff ℝ ∞ h₂_1d := hh2_glob.comp (by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k; exact contDiff_id; exact contDiff_const)
  have hh1_0 : h₁_1d 0 = p₀ 0 := by
    dsimp only [h₁_1d, h₁, h₁_loc]
    rw [show WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : Euc 2) by ext i; fin_cases i <;> rfl,
      smoothClamp2DR_eq_self hrg_pos (by simp [hrg_pos.le]), hyinv_0, hSloc_y₀]; rfl
  have hh2_0 : h₂_1d 0 = p₀ 1 := by
    dsimp only [h₂_1d, h₂, h₂_loc]
    rw [show WithLp.toLp 2 ![(0 : ℝ), 0] = (0 : Euc 2) by ext i; fin_cases i <;> rfl,
      smoothClamp2DR_eq_self hrg_pos (by simp [hrg_pos.le]), hyinv_0, hSloc_y₀]; rfl
  -- Step 3: Apply `exists_exact_pair_roots_1d` on `[-ε₀, ε₀]`!
  let δ_s_loc : ℝ := min ((1 - |p₀ 0|) / 2) (r_loc / 4)
  have hδsloc_pos : 0 < δ_s_loc := lt_min (by linarith [hp₀.1]) (by positivity)
  -- Pick `ε₀ ≤ r_g / 2` so `|t| ≤ ε₀` keeps `|h₁_1d t - p₀ 0| < δ_s_loc` and `(t, h₁_1d t, h₂_1d t, 0) ∈ ball z₀ r_loc`!
  have h1d_near : ∃ ε₀ : ℝ, 0 < ε₀ ∧ ε₀ ≤ r_g / 2 ∧
      ∀ t ∈ Set.Icc (-ε₀) ε₀, |h₁_1d t - p₀ 0| < δ_s_loc ∧
        WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)] ∈ Metric.ball z₀ r_loc := by
    have hc1 : ContinuousAt h₁_1d 0 := hh1_1d_cd.continuous.continuousAt
    have hc2_cd : ContDiff ℝ ∞ (fun t : ℝ => WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_id
      · exact hh1_1d_cd
      · exact hh2_1d_cd
      · exact contDiff_const
    have hc2 : ContinuousAt (fun t : ℝ => WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)]) 0 :=
      hc2_cd.continuous.continuousAt
    have hnhds1 : (fun t => |h₁_1d t - p₀ 0|) ⁻¹' Set.Iio δ_s_loc ∈ 𝓝 (0 : ℝ) :=
      (hc1.sub continuousAt_const).abs.preimage_mem_nhds (isOpen_Iio.mem_nhds (by simp [hh1_0, hδsloc_pos]))
    have hnhds2 : (fun t : ℝ => WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)]) ⁻¹' Metric.ball z₀ r_loc ∈ 𝓝 (0 : ℝ) :=
      hc2.preimage_mem_nhds (by
        have h0eq : WithLp.toLp 2 ![(0 : ℝ), h₁_1d 0, h₂_1d 0, 0] = z₀ := by
          ext k; fin_cases k <;> simp [hh1_0, hh2_0, z₀]
        rw [h0eq]; exact Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hrloc_pos))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp (Filter.inter_mem hnhds1 hnhds2)
    refine ⟨min (r_g / 2) (ρ / 2), lt_min (half_pos hrg_pos) (half_pos hρ_pos), min_le_left _ _, fun t ht => ?_⟩
    have ht_ρ : t ∈ Metric.ball (0 : ℝ) ρ := by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero]
      have habs : |t| ≤ min (r_g / 2) (ρ / 2) := abs_le.mpr ht
      exact lt_of_le_of_lt (habs.trans (min_le_right _ _)) (half_lt_self hρ_pos)
    exact hρ_sub ht_ρ
  obtain ⟨ε₀, hε₀_pos, hε₀_le, hε₀_prop⟩ := h1d_near
  obtain ⟨M1, hM1⟩ := (isCompact_Icc (a := -ε₀) (b := ε₀)).exists_bound_of_continuousOn
    (hh1_1d_cd.continuous_deriv (by simp)).abs.continuousOn
  obtain ⟨M2, hM2⟩ := (isCompact_Icc (a := -ε₀) (b := ε₀)).exists_bound_of_continuousOn
    (hh2_1d_cd.continuous_deriv (by simp)).abs.continuousOn
  let M_d : ℝ := max 0 (max M1 M2)
  have hMd_nonneg : 0 ≤ M_d := le_max_left _ _
  have hs_int : h₁_1d 0 ^ 2 < 1 := by rw [hh1_0, ← sq_abs]; nlinarith [abs_nonneg (p₀ 0), hp₀.1]
  have hy_lo : h₁_1d 0 ^ 2 - 1 < h₂_1d 0 := by rw [hh1_0, hh2_0]; exact hp₀.2.1
  have hy_hi : h₂_1d 0 < 1 - h₁_1d 0 ^ 2 := by rw [hh1_0, hh2_0]; exact hp₀.2.2
  refine ⟨r_loc, r_y, δ_s_loc, hrloc_pos, hrloc_le, hry_pos, hry_le, hδsloc_pos,
    (min_le_right _ _).trans (by linarith [hrloc_pos]),
    hball_th, hball_inj, fun y hy => by rw [← heloc_src]; exact hS_surf_cl_src y hy, ?_⟩
  intro δ_mv hδmv
  obtain ⟨ε_max, hεmax_pos, hεmax_le, hpair_1d⟩ := exists_exact_pair_roots_1d hδmv hε₀_pos hMd_nonneg
    (fun t _ => hh1_1d_cd.differentiable (by simp) t)
    (fun t _ => hh2_1d_cd.differentiable (by simp) t)
    (fun t ht => by
      have := hM1 t ht; rw [Real.norm_eq_abs, abs_abs] at this
      exact this.trans ((le_max_left M1 M2).trans (le_max_right 0 _)))
    (fun t ht => by
      have := hM2 t ht; rw [Real.norm_eq_abs, abs_abs] at this
      exact this.trans ((le_max_right M1 M2).trans (le_max_right 0 _)))
    hs_int hy_lo hy_hi
  refine ⟨ε_max, hεmax_pos, ?_⟩
  intro ε_fun ε hεfun_cd hεfun_pos hε_pos hε_le hε_const
  obtain ⟨t_pos, t_neg, htpos_pos, htpos_lt, htneg_gt, htneg_neg, hroots_all, hd_pos, hd_neg⟩ :=
    hpair_1d ε hε_pos hε_le
  have hroot_pos : whitneyMovedHeight δ_mv ε t_pos (h₁_1d t_pos) = h₂_1d t_pos := by
    have hm : t_pos ∈ {t ∈ Set.Icc (-ε) ε | whitneyMovedHeight δ_mv ε t (h₁_1d t) = h₂_1d t} := by
      rw [hroots_all]; exact Or.inl rfl
    exact hm.2
  have hroot_neg : whitneyMovedHeight δ_mv ε t_neg (h₁_1d t_neg) = h₂_1d t_neg := by
    have hm : t_neg ∈ {t ∈ Set.Icc (-ε) ε | whitneyMovedHeight δ_mv ε t (h₁_1d t) = h₂_1d t} := by
      rw [hroots_all]; exact Or.inr rfl
    exact hm.2
  have htpos_Icc : t_pos ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith [htpos_pos, hε₀_pos], (htpos_lt.le.trans hε_le).trans hεmax_le⟩
  have htneg_Icc : t_neg ∈ Set.Icc (-ε₀) ε₀ := ⟨by linarith [htneg_gt, hε_le, hεmax_le], by linarith [htneg_neg, hε₀_pos]⟩
  let p_pos : Euc 2 := WithLp.toLp 2 ![t_pos, h₁_1d t_pos]
  let p_neg : Euc 2 := WithLp.toLp 2 ![t_neg, h₁_1d t_neg]
  let y_pos : Euc 2 := y_inv (WithLp.toLp 2 ![t_pos, (0 : ℝ)])
  let y_neg : Euc 2 := y_inv (WithLp.toLp 2 ![t_neg, (0 : ℝ)])
  have ht_in_rg : ∀ t ∈ Set.Icc (-ε₀) ε₀, ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ≤ r_g := fun t ht => by
    have hsq : ‖WithLp.toLp 2 ![t, (0 : ℝ)]‖ ^ 2 = t ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
    have habs : |t| ≤ ε₀ := abs_le.mpr ht
    nlinarith [norm_nonneg (WithLp.toLp 2 ![t, (0 : ℝ)]), abs_nonneg t, sq_abs t, hε₀_le, hrg_pos]
  have ht_in_rv1 : ∀ t ∈ Set.Icc (-ε₀) ε₀, WithLp.toLp 2 ![t, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v1 := fun t ht => by
    rw [Metric.mem_ball, dist_zero_right]
    have h1 := ht_in_rg t ht
    dsimp only [r_g] at h1; linarith only [h1, hrv1_pos]
  have hSloc_y : ∀ t ∈ Set.Icc (-ε₀) ε₀,
      S_loc (y_inv (WithLp.toLp 2 ![t, (0 : ℝ)])) = WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)] := fun t ht => by
    have hrv_t : WithLp.toLp 2 ![t, (0 : ℝ)] ∈ Metric.ball (0 : Euc 2) r_v :=
      Metric.ball_subset_ball hrv1_le (ht_in_rv1 t ht)
    have hright := hyinv_right _ hrv_t
    have h0_eq : S_loc (y_inv (WithLp.toLp 2 ![t, (0 : ℝ)])) 0 = t := congrArg (fun w : Euc 2 => w 0) hright
    have h3_eq : S_loc (y_inv (WithLp.toLp 2 ![t, (0 : ℝ)])) 3 = 0 := congrArg (fun w : Euc 2 => w 1) hright
    have hcl : smoothClamp2DR r_g (WithLp.toLp 2 ![t, (0 : ℝ)]) = WithLp.toLp 2 ![t, (0 : ℝ)] :=
      smoothClamp2DR_eq_self hrg_pos (ht_in_rg t ht)
    ext k; fin_cases k
    · exact h0_eq
    · simp [h₁_1d, h₁, h₁_loc, hcl]
    · simp [h₂_1d, h₂, h₂_loc, hcl]
    · exact h3_eq
  have hcore_eq_S : ∀ (t : ℝ), t ∈ Set.Icc (-ε₀) ε₀ →
      whitneyMovedHeight δ_mv ε t (h₁_1d t) = h₂_1d t →
      whitneyMovedCoreVar δ_mv ε_fun (WithLp.toLp 2 ![t, h₁_1d t]) =
        WithLp.toLp 2 ![t, h₁_1d t, h₂_1d t, (0 : ℝ)] := fun t ht hrt => by
    have hε_t : ε_fun (h₁_1d t) = ε := hε_const (h₁_1d t) (hε₀_prop t ht).1.le
    ext k; fin_cases k
    · rfl
    · rfl
    · simp only [whitneyMovedCoreVar, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      rw [whitneyMovedHeightVar_eq_const δ_mv ε_fun t (h₁_1d t) hε_t, hrt]
    · rfl
  have hcore_pos_eq := hcore_eq_S t_pos htpos_Icc hroot_pos
  have hcore_neg_eq := hcore_eq_S t_neg htneg_Icc hroot_neg
  have hcore_pos_ball : whitneyMovedCoreVar δ_mv ε_fun p_pos ∈ Metric.ball z₀ r_loc :=
    hcore_pos_eq ▸ (hε₀_prop t_pos htpos_Icc).2
  have hcore_neg_ball : whitneyMovedCoreVar δ_mv ε_fun p_neg ∈ Metric.ball z₀ r_loc :=
    hcore_neg_eq ▸ (hε₀_prop t_neg htneg_Icc).2
  have hypos_ball : y_pos ∈ Metric.ball y₀ r_y := hyinv_ball_ry _ (ht_in_rv1 t_pos htpos_Icc)
  have hyneg_ball : y_neg ∈ Metric.ball y₀ r_y := hyinv_ball_ry _ (ht_in_rv1 t_neg htneg_Icc)
  have hEq_pos : Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos) = S_surf y_pos := by
    rw [hcore_pos_eq, ← hSloc_y t_pos htpos_Icc]
    have hsrc : S_surf y_pos ∈ e_loc.source := hS_surf_cl_src y_pos (Metric.ball_subset_closedBall hypos_ball)
    have hsymm := heloc_symm (S_loc y_pos) (by rw [← heloc_tgt]; exact e_loc.map_source hsrc)
    rw [← hsymm]; exact e_loc.left_inv hsrc
  have hEq_neg : Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg) = S_surf y_neg := by
    rw [hcore_neg_eq, ← hSloc_y t_neg htneg_Icc]
    have hsrc : S_surf y_neg ∈ e_loc.source := hS_surf_cl_src y_neg (Metric.ball_subset_closedBall hyneg_ball)
    have hsymm := heloc_symm (S_loc y_neg) (by rw [← heloc_tgt]; exact e_loc.map_source hsrc)
    rw [← hsymm]; exact e_loc.left_inv hsrc
  -- Compute exact `manifoldTransverseSign4D` at `(p_pos, y_pos)` and `(p_neg, y_neg)` via `e_loc`!
  have hsign_at : ∀ (t : ℝ), t ∈ Set.Icc (-ε₀) ε₀ → whitneyMovedHeight δ_mv ε t (h₁_1d t) = h₂_1d t →
      let p_t : Euc 2 := WithLp.toLp 2 ![t, h₁_1d t]
      let y_t : Euc 2 := y_inv (WithLp.toLp 2 ![t, (0 : ℝ)])
      let d_t := deriv (fun τ : ℝ => whitneyMovedHeight δ_mv ε τ (h₁_1d τ) - h₂_1d τ) t
      manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_t y_t =
        orient.chartSign e_loc (Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_t)) *
        (if 0 < LinearMap.det (fderiv ℝ y_inv (WithLp.toLp 2 ![t, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) *
        (if 0 < d_t then -1 else if d_t < 0 then 1 else 0) := by
    intro t ht hrt p_t y_t d_t
    have hcore_t := hcore_eq_S t ht hrt
    have hball_t : whitneyMovedCoreVar δ_mv ε_fun p_t ∈ Metric.ball z₀ r_loc := hcore_t ▸ (hε₀_prop t ht).2
    have hyt_ball : y_t ∈ Metric.ball y₀ r_y := hyinv_ball_ry _ (ht_in_rv1 t ht)
    have hEq_t : Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_t) = S_surf y_t := by
      rw [hcore_t, ← hSloc_y t ht]
      have hsrc := hS_surf_cl_src y_t (Metric.ball_subset_closedBall hyt_ball)
      rw [← heloc_symm (S_loc y_t) (by rw [← heloc_tgt]; exact e_loc.map_source hsrc)]
      exact e_loc.left_inv hsrc
    have hsrc_t : Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_t) ∈ e_loc.source := by
      rw [heloc_src]; exact ⟨_, hball_t, rfl⟩
    have hWvar_cd : ContDiff ℝ ∞ (whitneyMovedCoreVar δ_mv ε_fun) := by
      have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact hp0
      · exact hp1
      · exact whitneyMovedHeightVar_contDiff δ_mv hεfun_cd hεfun_pos
      · exact contDiff_const
    have hleft_sm : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) p_t :=
      (hΨ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hball_th hball_t))).comp p_t hWvar_cd.contMDiff.contMDiffAt
    rw [manifoldTransverseSign4D_eq_of_chart orient hleft_sm hS_surf_sm.contMDiffAt hEq_t heloc_max hsrc_t]
    let q_t : Euc 2 := WithLp.toLp 2 ![t, (0 : ℝ)]
    have hqt_rv1 : q_t ∈ Metric.ball (0 : Euc 2) r_v1 := ht_in_rv1 t ht
    have hqt_rv : q_t ∈ Metric.ball (0 : Euc 2) r_v := Metric.ball_subset_ball hrv1_le hqt_rv1
    have hqt_rg : ‖q_t‖ < r_g := by
      have hsq : ‖q_t‖ ^ 2 = t ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [q_t, Real.norm_eq_abs, sq_abs]
      have habs : |t| ≤ ε₀ := abs_le.mpr ht
      nlinarith [norm_nonneg q_t, abs_nonneg t, sq_abs t, hε₀_le, hrg_pos]
    let Γ : Euc 2 → Euc4 := fun q => WithLp.toLp 2 ![q 0, h₁ q, h₂ q, q 1]
    have hL_ev : (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) =ᶠ[𝓝 p_t] whitneyMovedCore δ_mv ε := by
      have hopen_s : IsOpen {p : Euc 2 | |p 1 - p₀ 0| < δ_s_loc} :=
        isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs) continuous_const
      filter_upwards [hWvar_cd.continuous.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds hball_t),
        hopen_s.mem_nhds (hε₀_prop t ht).1] with p hp1 hp2
      change e_loc (Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p)) = whitneyMovedCore δ_mv ε p
      rw [heloc_apply _ hp1]
      ext k; fin_cases k
      · rfl
      · rfl
      · simp only [whitneyMovedCoreVar, whitneyMovedCore, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
        exact whitneyMovedHeightVar_eq_const δ_mv ε_fun (p 0) (p 1) (hε_const (p 1) hp2.le)
      · rfl
    have hR_ev : ((e_loc ∘ S_surf) ∘ y_inv) =ᶠ[𝓝 q_t] Γ := by
      filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball.mpr (by rw [dist_zero_right]; exact hqt_rg))] with q hq
      have hqn : ‖q‖ < r_g := by rwa [Metric.mem_ball, dist_zero_right] at hq
      have hq_rv : q ∈ Metric.ball (0 : Euc 2) r_v := by
        rw [Metric.mem_ball, dist_zero_right]
        dsimp only [r_g] at hqn; linarith only [hqn, hrv1_pos, hrv1_le]
      have hright := hyinv_right q hq_rv
      have hcl : smoothClamp2DR r_g q = q := smoothClamp2DR_eq_self hrg_pos hqn.le
      ext k; fin_cases k
      · exact congrArg (fun w : Euc 2 => w 0) hright
      · simp [Γ, h₁, h₁_loc, hcl, S_loc]
      · simp [Γ, h₂, h₂_loc, hcl, S_loc]
      · exact congrArg (fun w : Euc 2 => w 1) hright
    have hts_model : transverseSign (show 2 + 2 = 4 by norm_num)
        (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) ((e_loc ∘ S_surf) ∘ y_inv) p_t q_t =
        if 0 < d_t then -1 else if d_t < 0 then 1 else 0 := by
      have htd : transverseDiffMap (show 2 + 2 = 4 by norm_num)
          (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) ((e_loc ∘ S_surf) ∘ y_inv) p_t q_t =
          transverseDiffMap (show 2 + 2 = 4 by norm_num) (whitneyMovedCore δ_mv ε) Γ p_t q_t := by
        ext v; simp [transverseDiffMap, hL_ev.fderiv_eq, hR_ev.fderiv_eq]
      have hts_eq : transverseSign (show 2 + 2 = 4 by norm_num)
          (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) ((e_loc ∘ S_surf) ∘ y_inv) p_t q_t =
          transverseSign (show 2 + 2 = 4 by norm_num) (whitneyMovedCore δ_mv ε) Γ p_t q_t := by
        unfold transverseSign; rw [htd]
      rw [hts_eq]
      exact transverseSign_whitneyMovedCore_graph hh1_glob hh2_glob t
    have hR_diff : DifferentiableAt ℝ (e_loc ∘ S_surf) (y_inv q_t) :=
      (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas heloc_max).contMDiffAt
        (e_loc.open_source.mem_nhds (hEq_t ▸ hsrc_t))).comp y_t hS_surf_sm.contMDiffAt)).differentiableAt (by simp)
    have hyinv_diff : DifferentiableAt ℝ y_inv q_t :=
      (hyinv_cd.contDiffAt (Metric.isOpen_ball.mem_nhds hqt_rv)).differentiableAt (by simp)
    have hcomp := transverseSign_comp_right_eq (f₁ := e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun))
      (f₂ := e_loc ∘ S_surf) (T := y_inv) (x₁ := p_t) (x₂ := q_t) hR_diff hyinv_diff (hdet_ne q_t hqt_rv)
    rw [hcomp] at hts_model
    set eps : ℤ := if 0 < LinearMap.det (fderiv ℝ y_inv q_t).toLinearMap then 1 else -1
    have heps_sq : eps * eps = 1 := by dsimp [eps]; split_ifs <;> norm_num
    have hts_solve : transverseSign (show 2 + 2 = 4 by norm_num)
        (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) (e_loc ∘ S_surf) p_t y_t =
        eps * (if 0 < d_t then -1 else if d_t < 0 then 1 else 0) := by
      calc transverseSign (show 2 + 2 = 4 by norm_num) (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) (e_loc ∘ S_surf) p_t y_t
          = (eps * eps) * transverseSign (show 2 + 2 = 4 by norm_num) (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) (e_loc ∘ S_surf) p_t y_t := by rw [heps_sq, one_mul]
        _ = eps * (eps * transverseSign (show 2 + 2 = 4 by norm_num) (e_loc ∘ (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun)) (e_loc ∘ S_surf) p_t y_t) := by ring
        _ = eps * (if 0 < d_t then -1 else if d_t < 0 then 1 else 0) := by rw [hts_model]
    rw [hts_solve]; dsimp only [eps, p_t, q_t, y_t, Function.comp_apply]; ring
  have hsign_pos := hsign_at t_pos htpos_Icc hroot_pos
  have hsign_neg := hsign_at t_neg htneg_Icc hroot_neg
  have hcs_eq : orient.chartSign e_loc (Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos)) =
      orient.chartSign e_loc (Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_neg)) := by
    have hS_conn : IsPreconnected (Ψ_W '' Metric.ball z₀ r_loc) :=
      (convex_ball z₀ r_loc).isPreconnected.image Ψ_W (hΨ_sm.continuousOn.mono hball_th)
    exact orient_chartSign_const_of_isPreconnected orient heloc_max hS_conn (by rw [heloc_src])
      ⟨_, hcore_pos_ball, rfl⟩ ⟨_, hcore_neg_ball, rfl⟩
  have hdet_same : (0 < LinearMap.det (fderiv ℝ y_inv (WithLp.toLp 2 ![t_pos, (0 : ℝ)])).toLinearMap) ↔
      (0 < LinearMap.det (fderiv ℝ y_inv (WithLp.toLp 2 ![t_neg, (0 : ℝ)])).toLinearMap) :=
    hdet_const _ (Metric.ball_subset_ball hrv1_le (ht_in_rv1 t_pos htpos_Icc))
      _ (Metric.ball_subset_ball hrv1_le (ht_in_rv1 t_neg htneg_Icc))
  have hsign_pos_ne : manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_pos y_pos ≠ 0 := by
    rw [hsign_pos, if_pos hd_pos]
    have hcs_ne : orient.chartSign e_loc (Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p_pos)) ≠ 0 := by
      rcases orient.chartSign_eq_pm_one e_loc heloc_max _ (by rw [heloc_src]; exact ⟨_, hcore_pos_ball, rfl⟩) with h | h <;> simp [h]
    have he_ne : (if 0 < LinearMap.det (fderiv ℝ y_inv (WithLp.toLp 2 ![t_pos, (0 : ℝ)])).toLinearMap then (1 : ℤ) else -1) ≠ 0 := by
      split_ifs <;> norm_num
    exact mul_ne_zero (mul_ne_zero hcs_ne he_ne) (by norm_num)
  have hsign_opp : manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_pos y_pos =
      -manifoldTransverseSign4D orient (Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun) S_surf p_neg y_neg := by
    rw [hsign_pos, hsign_neg, if_pos hd_pos, if_neg (not_lt.mpr hd_neg.le), if_pos hd_neg, ← hcs_eq]
    simp only [← hdet_same]
    ring
  have hp_ne : p_pos ≠ p_neg := fun h => by
    have := congrArg (fun w : Euc 2 => w 0) h
    simp only [p_pos, p_neg, WithLp.ofLp_toLp, Matrix.cons_val_zero] at this
    linarith
  have hy_ne : y_pos ≠ y_neg := fun h => by
    have h1 := congrArg π₀₃ h
    rw [hyinv_right _ (Metric.ball_subset_ball hrv1_le (ht_in_rv1 t_pos htpos_Icc)),
      hyinv_right _ (Metric.ball_subset_ball hrv1_le (ht_in_rv1 t_neg htneg_Icc))] at h1
    have h0 := congrArg (fun w : Euc 2 => w 0) h1
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero] at h0; linarith
  -- Step 4: Uniqueness of `(p_pos, y_pos)` and `(p_neg, y_neg)`!
  have huniq : ∀ p : Euc 2, ∀ y ∈ Metric.closedBall y₀ r_y,
      |p 0| ≤ ε → |p 1 - p₀ 0| ≤ δ_s_loc →
      whitneyMovedCoreVar δ_mv ε_fun p ∈ Metric.ball z₀ r_loc →
      Ψ_W (whitneyMovedCoreVar δ_mv ε_fun p) = S_surf y →
      (p = p_pos ∧ y = y_pos) ∨ (p = p_neg ∧ y = y_neg) := by
    intro p y hy hp0 hp1 hp_ball hWeq
    have hS_eq : S_loc y = whitneyMovedCoreVar δ_mv ε_fun p := by
      change e_loc (S_surf y) = _; rw [← hWeq]; exact heloc_apply _ hp_ball
    have hp0_Icc : p 0 ∈ Set.Icc (-ε₀) ε₀ := abs_le.mp (hp0.trans (hε_le.trans hεmax_le))
    have hπy_eq : π₀₃ y = WithLp.toLp 2 ![p 0, (0 : ℝ)] := by
      ext i; fin_cases i <;> simp [π₀₃, hS_eq, whitneyMovedCoreVar]
    have hy_eq : y = y_inv (WithLp.toLp 2 ![p 0, (0 : ℝ)]) := by
      rw [← hπy_eq]
      exact (hyinv_left y (Metric.closedBall_subset_closedBall hry_le1 hy)
        (hπy_eq ▸ Metric.ball_subset_ball hrv1_le (ht_in_rv1 (p 0) hp0_Icc))).symm
    have hS_y := hSloc_y (p 0) hp0_Icc
    rw [← hy_eq, hS_eq] at hS_y
    have hp1_eq : p 1 = h₁_1d (p 0) := by
      have := congrArg (fun w : Euc4 => w 1) hS_y; simpa [whitneyMovedCoreVar] using this
    have hht_eq : whitneyMovedHeight δ_mv ε (p 0) (h₁_1d (p 0)) = h₂_1d (p 0) := by
      have := congrArg (fun w : Euc4 => w 2) hS_y
      simp only [whitneyMovedCoreVar, WithLp.ofLp_toLp, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at this
      rw [whitneyMovedHeightVar_eq_const δ_mv ε_fun (p 0) (p 1) (hε_const (p 1) hp1), hp1_eq] at this
      exact this
    have hp0_mem : p 0 ∈ ({t_pos, t_neg} : Set ℝ) := by
      rw [← hroots_all]; exact ⟨abs_le.mp hp0, hht_eq⟩
    rcases hp0_mem with htp | htn
    · left; refine ⟨?_, by rw [hy_eq, htp]⟩
      ext k; fin_cases k
      · exact htp
      · change p 1 = p_pos 1; rw [hp1_eq, htp]; rfl
    · right; refine ⟨?_, by rw [hy_eq, htn]⟩
      ext k; fin_cases k
      · exact htn
      · change p 1 = p_neg 1; rw [hp1_eq, htn]; rfl
  exact ⟨p_pos, p_neg, y_pos, y_neg, htpos_pos, htpos_lt, htneg_gt, htneg_neg,
    (hε₀_prop t_pos htpos_Icc).1, (hε₀_prop t_neg htneg_Icc).1,
    hcore_pos_ball, hcore_neg_ball, hypos_ball, hyneg_ball, hp_ne, hy_ne,
    hEq_pos, hEq_neg, hsign_pos_ne, hsign_opp, huniq⟩

end WhitneyMoveLocalPair

/-! ## Section 4 — Zero-Blending Framed Patch Move (`S_move ∘ K_B`) -/

section ZeroBlendingPatchMove

/-- Global shear diffeomorphism `S_move(z) = (z₀, z₁, z₂ + whitneyMovedHeightVar δ ε_fun z₀ z₁ - (1 - z₁²), z₃)`. -/
def whitneyShearMove4D (δ : ℝ) (ε_fun : ℝ → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, z 2 + (whitneyMovedHeightVar δ ε_fun (z 0) (z 1) - (1 - z 1 ^ 2)), z 3]

def whitneyShearMove4DInv (δ : ℝ) (ε_fun : ℝ → ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, z 1, z 2 - (whitneyMovedHeightVar δ ε_fun (z 0) (z 1) - (1 - z 1 ^ 2)), z 3]

lemma whitneyShearMove4D_contDiff (δ : ℝ) {ε_fun : ℝ → ℝ} (hε_cd : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) :
    ContDiff ℝ ∞ (whitneyShearMove4D δ ε_fun) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h01 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 0, z 1]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k; exact hz0; exact hz1
  have hht : ContDiff ℝ ∞ (fun z : Euc4 => whitneyMovedHeightVar δ ε_fun (z 0) (z 1)) :=
    (whitneyMovedHeightVar_contDiff δ hε_cd hε_pos).comp h01
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz0
  · exact hz1
  · exact hz2.add (hht.sub (contDiff_const.sub (hz1.pow 2)))
  · exact hz3

lemma whitneyShearMove4DInv_contDiff (δ : ℝ) {ε_fun : ℝ → ℝ} (hε_cd : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) :
    ContDiff ℝ ∞ (whitneyShearMove4DInv δ ε_fun) := by
  have hz0 : ContDiff ℝ ∞ (fun z : Euc4 => z 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).contDiff
  have hz1 : ContDiff ℝ ∞ (fun z : Euc4 => z 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).contDiff
  have hz2 : ContDiff ℝ ∞ (fun z : Euc4 => z 2) := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).contDiff
  have hz3 : ContDiff ℝ ∞ (fun z : Euc4 => z 3) := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).contDiff
  have h01 : ContDiff ℝ ∞ (fun z : Euc4 => WithLp.toLp 2 ![z 0, z 1]) := by
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k; exact hz0; exact hz1
  have hht : ContDiff ℝ ∞ (fun z : Euc4 => whitneyMovedHeightVar δ ε_fun (z 0) (z 1)) :=
    (whitneyMovedHeightVar_contDiff δ hε_cd hε_pos).comp h01
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
  fin_cases k
  · exact hz0
  · exact hz1
  · exact hz2.sub (hht.sub (contDiff_const.sub (hz1.pow 2)))
  · exact hz3

lemma whitneyShearMove4D_left_inv (δ : ℝ) (ε_fun : ℝ → ℝ) (z : Euc4) :
    whitneyShearMove4DInv δ ε_fun (whitneyShearMove4D δ ε_fun z) = z := by
  ext k; fin_cases k <;> simp [whitneyShearMove4DInv, whitneyShearMove4D]

lemma whitneyShearMove4D_bijective_fderiv (δ : ℝ) {ε_fun : ℝ → ℝ}
    (hε_cd : ContDiff ℝ ∞ ε_fun) (hε_pos : ∀ s, 0 < ε_fun s) (z : Euc4) :
    Function.Bijective (fderiv ℝ (whitneyShearMove4D δ ε_fun) z) := by
  have hcomp : whitneyShearMove4DInv δ ε_fun ∘ whitneyShearMove4D δ ε_fun = id :=
    funext (whitneyShearMove4D_left_inv δ ε_fun)
  have h1 := (((whitneyShearMove4DInv_contDiff δ hε_cd hε_pos).differentiable (by simp) _).hasFDerivAt.comp z
    ((whitneyShearMove4D_contDiff δ hε_cd hε_pos).differentiable (by simp) z).hasFDerivAt).fderiv
  rw [hcomp, fderiv_id] at h1
  have hinj : Function.Injective (fderiv ℝ (whitneyShearMove4D δ ε_fun) z) := fun a b hEq => by
    have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
    have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
    rw [ha, hb, hEq]
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

lemma whitneyShearMove4D_eq_self_of_out {δ : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ} (hε_pos : ∀ s, 0 < ε_fun s)
    {z : Euc4} (hout : ε_fun (z 1) ≤ |z 0| ∨ 1 + δ ≤ z 1 ^ 2) :
    whitneyShearMove4D δ ε_fun z = z := by
  have hht : whitneyMovedHeightVar δ ε_fun (z 0) (z 1) = 1 - z 1 ^ 2 := by
    unfold whitneyMovedHeightVar
    rcases hout with h1 | h2
    · have hge1 : 1 ≤ (z 0 / ε_fun (z 1)) ^ 2 := by
        rw [div_pow, one_le_div (sq_pos_of_pos (hε_pos (z 1))), ← sq_abs (z 0)]
        nlinarith [abs_nonneg (z 0), hε_pos (z 1), h1]
      rw [Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero, zero_mul, sub_zero]
    · have hnp : (1 + δ - z 1 ^ 2) / δ ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le
      rw [Real.smoothTransition.zero_of_nonpos hnp, mul_zero, sub_zero]
  ext k; fin_cases k <;> simp [whitneyShearMove4D, hht]

lemma whitneyShearMove4D_parabSheetG (δ : ℝ) (ε_fun : ℝ → ℝ) (p : Euc 2) :
    whitneyShearMove4D δ ε_fun (parabSheetG p) = whitneyMovedCoreVar δ ε_fun p := by
  ext k; fin_cases k <;> simp [whitneyShearMove4D, parabSheetG, whitneyMovedCoreVar]

lemma whitneyMovedCoreVar_mem_thickening {δ r_W t_0 s_0 : ℝ} {ε_fun : ℝ → ℝ}
    (hδ : 0 < δ) (ht0 : 0 < t_0) (hs0 : 1 < s_0)
    (hε_pos : ∀ s, 0 < ε_fun s)
    (hsize : t_0 + 4 * δ + (s_0 - 1) + (s_0 ^ 2 - 1) < r_W / 2)
    {p : Euc 2} (hp0 : |p 0| ≤ t_0) (hp1 : |p 1| ≤ s_0) :
    whitneyMovedCoreVar δ ε_fun p ∈ Metric.thickening (r_W / 2) parabLens4D := by
  let s := p 1
  let y := whitneyMovedHeightVar δ ε_fun (p 0) s
  let s_cl : ℝ := max (-1) (min 1 s)
  have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hscl_sq : s_cl ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s_cl, hscl_abs]
  let y_cl : ℝ := max (s_cl ^ 2 - 1) (min (1 - s_cl ^ 2) y)
  have hycl_mem : WithLp.toLp 2 ![(0 : ℝ), s_cl, y_cl, 0] ∈ parabLens4D :=
    ⟨rfl, rfl, hscl_abs, le_max_left _ _,
      max_le (by change s_cl ^ 2 - 1 ≤ 1 - s_cl ^ 2; linarith only [hscl_sq]) (min_le_left _ _)⟩
  have hy_hi : y ≤ 1 - s ^ 2 := by
    dsimp only [y, whitneyMovedHeightVar]
    have htr1 := Real.smoothTransition.nonneg (1 - (p 0 / ε_fun s) ^ 2)
    have htr2 := Real.smoothTransition.nonneg ((1 + δ - s ^ 2) / δ)
    by_cases hs2 : s ^ 2 ≤ 1 + δ
    · have hprod_nn := mul_nonneg htr1 htr2
      nlinarith
    · push Not at hs2
      have hz : Real.smoothTransition ((1 + δ - s ^ 2) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      rw [hz, mul_zero, sub_zero]
  have hy_lo_case : (s ^ 2 ≤ 1 + δ → s ^ 2 - 1 - 2 * δ ≤ y) ∧ (1 + δ < s ^ 2 → y = 1 - s ^ 2) := by
    dsimp only [y, whitneyMovedHeightVar]
    constructor
    · intro hs2
      have htr1 := Real.smoothTransition.nonneg (1 - (p 0 / ε_fun s) ^ 2)
      have htr1_le := Real.smoothTransition.le_one (1 - (p 0 / ε_fun s) ^ 2)
      have htr2 := Real.smoothTransition.nonneg ((1 + δ - s ^ 2) / δ)
      have htr2_le := Real.smoothTransition.le_one ((1 + δ - s ^ 2) / δ)
      have hprod_le : Real.smoothTransition (1 - (p 0 / ε_fun s) ^ 2) * Real.smoothTransition ((1 + δ - s ^ 2) / δ) ≤ 1 := by
        nlinarith
      nlinarith
    · intro hs2
      have hz : Real.smoothTransition ((1 + δ - s ^ 2) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      rw [hz, mul_zero, sub_zero]
  have hs_diff : |s - s_cl| ≤ s_0 - 1 := by
    rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
    by_cases h1 : s ≤ -1
    · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
      rw [this, abs_of_nonpos (by linarith)]; linarith
    · by_cases h2 : 1 ≤ s
      · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
        rw [this, abs_of_nonneg (by linarith)]; linarith
      · push Not at h1 h2
        have : s_cl = s := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
        rw [this, sub_self, abs_zero]; linarith
  have hy_diff : |y - y_cl| ≤ 2 * δ + (s_0 ^ 2 - 1) := by
    have hs2_le : s ^ 2 ≤ s_0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg s, hp1, hs0]
    have hy_lo_cl : (s_cl ^ 2 - 1) - (2 * δ + (s_0 ^ 2 - 1)) ≤ y := by
      by_cases hle1 : |s| ≤ 1
      · have hs_eq : s_cl = s := by
          rcases abs_le.mp hle1 with ⟨h1, h2⟩
          dsimp [s_cl]; rw [min_eq_right h2, max_eq_right h1]
        have hs2_le1 : s ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg s, hle1]
        have hlo := hy_lo_case.1 (by linarith)
        rw [hs_eq]; nlinarith [hlo, hs0]
      · push Not at hle1
        have hs_ne0 : s ≠ 0 := by intro h0; rw [h0, abs_zero] at hle1; linarith
        have hscl2 : s_cl ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hs_ne0 with hneg | hpos
          · have h1 : s ≤ -1 := by rw [abs_of_neg hneg] at hle1; linarith
            have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
            rw [this]; norm_num
          · have h2 : 1 ≤ s := by rw [abs_of_pos hpos] at hle1; linarith
            have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
            rw [this]; norm_num
        have hs2_ge : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [hle1]
        by_cases hs2 : s ^ 2 ≤ 1 + δ
        · have hlo := hy_lo_case.1 hs2
          nlinarith [hlo, hscl2, hs0, hs2_ge]
        · push Not at hs2
          have hy_eq := hy_lo_case.2 hs2
          nlinarith [hy_eq, hscl2, hs2_le, hδ]
    have hy_hi_cl : y ≤ (1 - s_cl ^ 2) + (s_0 ^ 2 - 1) := by
      by_cases hle1 : |s| ≤ 1
      · have hs_eq : s_cl = s := by
          rcases abs_le.mp hle1 with ⟨h1, h2⟩
          dsimp [s_cl]; rw [min_eq_right h2, max_eq_right h1]
        rw [hs_eq]; nlinarith [hy_hi, hs0]
      · push Not at hle1
        have hs2_ge : 1 ≤ s ^ 2 := by rw [← sq_abs]; nlinarith [hle1]
        nlinarith [hy_hi, hscl_sq, hs0]
    by_cases h1 : y < s_cl ^ 2 - 1
    · have : y_cl = s_cl ^ 2 - 1 := by
        dsimp [y_cl]; rw [min_eq_right (by linarith), max_eq_left h1.le]
      rw [this, abs_of_nonpos (by linarith)]; linarith
    · by_cases h2 : 1 - s_cl ^ 2 < y
      · have : y_cl = 1 - s_cl ^ 2 := by
          dsimp [y_cl]; rw [min_eq_left h2.le, max_eq_right (by linarith)]
        rw [this, abs_of_nonneg (by linarith)]; linarith
      · push Not at h1 h2
        have : y_cl = y := by
          dsimp [y_cl]; rw [min_eq_right h2, max_eq_right h1]
        rw [this, sub_self, abs_zero]; nlinarith [hδ, hs0]
  refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, y_cl, 0], hycl_mem, ?_⟩
  rw [dist_eq_norm]
  have hsq : ‖whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), s_cl, y_cl, 0]‖ ^ 2 =
      p 0 ^ 2 + (s - s_cl) ^ 2 + (y - y_cl) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [whitneyMovedCoreVar, s, y, Real.norm_eq_abs, sq_abs]
  have hle_sum : ‖whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), s_cl, y_cl, 0]‖ ≤
      |p 0| + |s - s_cl| + |y - y_cl| := by
    nlinarith [norm_nonneg (whitneyMovedCoreVar δ ε_fun p - WithLp.toLp 2 ![(0 : ℝ), s_cl, y_cl, 0]),
      abs_nonneg (p 0), abs_nonneg (s - s_cl), abs_nonneg (y - y_cl), sq_abs (p 0), sq_abs (s - s_cl),
      sq_abs (y - y_cl), hsq]
  linarith [hp0, hs_diff, hy_diff, hsize, hδ]

set_option maxHeartbeats 800000 in
/-- **Zero-Blending Framed Patch Move (`whitneyMove_framed_sheared_patch`)**:
Given a framed surface patch `f_B : Euc4 → M` matching `Φ_col ∘ parabSheetG` on
`P_G := [-t_0, t_0] × [-s_0, s_0]` (`1 < s_0`, `0 < t_0`), produces `η ∈ (0, 1]` and
`f_moved(t, s, v) := Ψ_W (whitneyShearMove4D δ_mv ε_fun (K_B (t, s, η • smoothClamp2DR (3/2) v)))`
that is `C^∞` with **AUTOMATICALLY bijective `fderiv`** on `P_G × ClosedD2`, equals
`f_B (t, s, η • smoothClamp2DR (3/2) v)` **IDENTICALLY** on an open collar of `∂P_G × Set.univ`,
has core `Ψ_W ∘ whitneyMovedCoreVar δ_mv ε_fun` on `P_G`, and maps `P_G × ClosedD2` into
`Ψ_W '' Metric.thickening r_W parabLens4D`! -/
theorem whitneyMove_framed_sheared_patch
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {ρ_c r_W r_top : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hrW : 0 < r_W) (hrtop : 0 < r_top) (hrtop_le : r_top ≤ r_W) (hrtop_lt : r_top < ρ_c / 4)
    {Φ_col Ψ_W : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΦ_bij : ∀ z ∈ Metric.thickening ρ_c parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col z) ∘ Φ_col) z))
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z))
    (hΨ_eq_top : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z))
    {t_0 s_0 δ_mv ε_max : ℝ} (ht0 : 0 < t_0) (hs0 : 1 < s_0) (hδmv : 0 < δ_mv)
    (hεmax_pos : 0 < ε_max) (hεmax_lt : ε_max < t_0 / 2)
    (hδmv_lt : 1 + δ_mv < s_0 ^ 2)
    (hsize_rtop : t_0 + (s_0 - 1) + (s_0 ^ 2 - 1) < r_top / 4)
    (hsize_rW : t_0 + 4 * δ_mv + (s_0 - 1) + (s_0 ^ 2 - 1) < r_W / 2)
    {ε_fun : ℝ → ℝ} (hε_cd : ContDiff ℝ ∞ ε_fun)
    (hε_pos : ∀ s, 0 < ε_fun s) (hε_le : ∀ s, ε_fun s ≤ ε_max)
    {U_B : Set Euc4} (hUB_open : IsOpen U_B)
    {f_B : Euc4 → M}
    (hfB_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_B U_B)
    (hfB_bij : ∀ z ∈ U_B, Function.Bijective (fderiv ℝ (chartAt Euc4 (f_B z) ∘ f_B) z))
    (hPG_sub_UB : {z : Euc4 | |z 0| ≤ t_0 ∧ |z 1| ≤ s_0 ∧ z 2 = 0 ∧ z 3 = 0} ⊆ U_B)
    (hfB_core : ∀ t s : ℝ, |t| ≤ t_0 → |s| ≤ s_0 →
      f_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Φ_col (parabSheetG (WithLp.toLp 2 ![t, s]))) :
    ∃ (η : ℝ) (U_P : Set (Euc 2)) (U_col : Set (Euc 2)) (f_moved : Euc4 → M),
      0 < η ∧ η ≤ 1 ∧
      IsOpen U_P ∧ ({p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0} ⊆ U_P) ∧
      IsOpen U_col ∧
      ({p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)} ⊆ U_col) ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z)) ∧
      (∀ t s : ℝ, |t| ≤ t_0 → |s| ≤ s_0 →
        f_moved (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun (WithLp.toLp 2 ![t, s]))) ∧
      (∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
        f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
      (∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
        ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
        f_moved z ∈ Ψ_W '' Metric.thickening r_W parabLens4D) ∧
      (∃ H_moved : ℝ → Euc4 → M,
        ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => H_moved p.1 p.2)
          (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) ∧
        (∀ τ : ℝ, 1 ≤ τ → ∀ z : Euc4, H_moved τ z = f_moved z) ∧
        (∀ τ : ℝ, τ ≤ 0 → ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2))) ∧
        (∀ τ : ℝ, ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
          H_moved τ z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)))) := by
  classical
  -- Step 1: Smooth inverse `Φ_inv` of `Φ_col` on `Metric.thickening ρ_c parabLensBdry4D`!
  obtain ⟨Φ_inv, hΦim_open, hΦinv_sm, hΦinv_left, hΦinv_right, hΦinv_mem⟩ :=
    exists_smooth_inverse_of_injOn_immersion Metric.isOpen_thickening hΦ_sm hΦ_bij hΦ_inj
  -- Verify `parabSheetG p ∈ Metric.thickening (r_top / 4) parabLensBdry4D` for `p ∈ P_G`!
  have hPG_in_th : ∀ p : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 →
      parabSheetG p ∈ Metric.thickening (r_top / 4) parabLensBdry4D := fun p hp0 hp1 => by
    let s_cl : ℝ := max (-1) (min 1 (p 1))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hbdry : WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0] ∈ parabLensBdry4D := ⟨rfl, rfl, hscl_abs, Or.inr rfl⟩
    have hs_diff : |p 1 - s_cl| ≤ s_0 - 1 := by
      rcases abs_le.mp hp1 with ⟨hlo, hhi⟩
      by_cases h1 : p 1 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ p 1
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = p 1 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith
    have hsq_diff : |(1 - p 1 ^ 2) - (1 - s_cl ^ 2)| ≤ s_0 ^ 2 - 1 := by
      have heq : (1 - p 1 ^ 2) - (1 - s_cl ^ 2) = s_cl ^ 2 - p 1 ^ 2 := by ring
      rw [heq]
      by_cases hle1 : |p 1| ≤ 1
      · rcases abs_le.mp hle1 with ⟨h1, h2⟩
        have : s_cl = p 1 := by dsimp [s_cl]; rw [min_eq_right h2, max_eq_right h1]
        rw [this, sub_self, abs_zero]; nlinarith [hs0]
      · push Not at hle1
        have hs2_ge : 1 ≤ p 1 ^ 2 := by rw [← sq_abs]; nlinarith [hle1]
        have hs2_le : p 1 ^ 2 ≤ s_0 ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 1), hp1, hs0]
        have hp1_ne0 : p 1 ≠ 0 := by intro h0; rw [h0, abs_zero] at hle1; linarith
        have hscl2 : s_cl ^ 2 = 1 := by
          rcases lt_or_gt_of_ne hp1_ne0 with hneg | hpos
          · have h1 : p 1 ≤ -1 := by rw [abs_of_neg hneg] at hle1; linarith
            have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
            rw [this]; norm_num
          · have h2 : 1 ≤ p 1 := by rw [abs_of_pos hpos] at hle1; linarith
            have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
            rw [this]; norm_num
        rw [hscl2, abs_of_nonpos (by linarith)]; linarith
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0], hbdry, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetG p - WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0]‖ ^ 2 =
        p 0 ^ 2 + (p 1 - s_cl) ^ 2 + ((1 - p 1 ^ 2) - (1 - s_cl ^ 2)) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [parabSheetG, Real.norm_eq_abs, sq_abs]
    have hle : ‖parabSheetG p - WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0]‖ ≤
        |p 0| + |p 1 - s_cl| + |(1 - p 1 ^ 2) - (1 - s_cl ^ 2)| := by
      nlinarith [norm_nonneg (parabSheetG p - WithLp.toLp 2 ![(0 : ℝ), s_cl, 1 - s_cl ^ 2, 0]),
        abs_nonneg (p 0), abs_nonneg (p 1 - s_cl), abs_nonneg ((1 - p 1 ^ 2) - (1 - s_cl ^ 2)),
        sq_abs (p 0), sq_abs (p 1 - s_cl), sq_abs ((1 - p 1 ^ 2) - (1 - s_cl ^ 2)), hsq]
    linarith [hp0, hs_diff, hsq_diff, hsize_rtop]
  -- Define `K_B z := topTwistDiffeo (-m) (Φ_inv (f_B z))` and open set `W_KB` where `K_B` is `C^∞`,
  -- maps into `thickening r_top parabLensBdry4D`, AND `S_move ∘ K_B` maps into `thickening r_W parabLens4D`!
  let K_B : Euc4 → Euc4 := fun z => topTwistDiffeo (-m) (Φ_inv (f_B z))
  let S_mv : Euc4 → Euc4 := whitneyShearMove4D δ_mv ε_fun
  have hKB_core : ∀ p : Euc 2, |p 0| ≤ t_0 → |p 1| ≤ s_0 →
      K_B (WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0]) = parabSheetG p := fun p hp0 hp1 => by
    dsimp only [K_B]
    rw [hfB_core (p 0) (p 1) hp0 hp1]
    have hmem : parabSheetG p ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith [hrtop_lt, hrtop]) _ (hPG_in_th p hp0 hp1)
    have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
    rw [hp_eq, hΦinv_left _ hmem, ← hp_eq, topTwistDiffeo_fixes_parabSheetG, hp_eq]
  have htop_inv_sm : ContDiffOn ℝ ∞ (topTwistDiffeo (-m)) (Metric.thickening ρ_c parabLensBdry4D) :=
    topTwistDiffeo_contDiffOn (-m) hρc1
  let W_dom : Set Euc4 := U_B ∩ f_B ⁻¹' (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)
  have hWdom_open : IsOpen W_dom := hfB_sm.continuousOn.isOpen_inter_preimage hUB_open hΦim_open
  have hKB_sm : ContDiffOn ℝ ∞ K_B W_dom := by
    have h1 : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_inv ∘ f_B) W_dom :=
      hΦinv_sm.comp (hfB_sm.mono Set.inter_subset_left) fun _ hz => hz.2
    have h2 : ContDiffOn ℝ ∞ (Φ_inv ∘ f_B) W_dom := contMDiffOn_iff_contDiffOn.mp h1
    exact htop_inv_sm.comp h2 fun z hz => hΦinv_mem _ hz.2
  have hKB_bij : ∀ z ∈ W_dom, Function.Bijective (fderiv ℝ K_B z) := fun z hz => by
    have htop_bij : Function.Bijective (fderiv ℝ (topTwistDiffeo (-m)) (Φ_inv (f_B z))) :=
      topTwistDiffeo_bijective_fderiv (-m) hρc1 (hΦinv_mem _ hz.2)
    have hΦinv_fB_bij : Function.Bijective (fderiv ℝ (Φ_inv ∘ f_B) z) := by
      let y := f_B z
      let e := chartAt Euc4 y
      have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) y
      have hsrc := mem_chart_source Euc4 y
      have hΦinv_e_bij : Function.Bijective (fderiv ℝ (Φ_inv ∘ e.symm) (e y)) := by
        have hcomp_ev : ((e ∘ Φ_col) ∘ (Φ_inv ∘ e.symm)) =ᶠ[𝓝 (e y)] id := by
          have hO : IsOpen (e.target ∩ e.symm ⁻¹' (Φ_col '' Metric.thickening ρ_c parabLensBdry4D)) :=
            e.continuousOn_symm.isOpen_inter_preimage e.open_target hΦim_open
          filter_upwards [hO.mem_nhds ⟨e.map_source hsrc, by
            change e.symm (e y) ∈ Φ_col '' Metric.thickening ρ_c parabLensBdry4D
            rw [e.left_inv hsrc]; exact hz.2⟩] with w hw
          change e (Φ_col (Φ_inv (e.symm w))) = w
          rw [hΦinv_right _ hw.2, e.right_inv hw.1]
        have hd1 : DifferentiableAt ℝ (e ∘ Φ_col) ((Φ_inv ∘ e.symm) (e y)) := by
          have hval : (Φ_inv ∘ e.symm) (e y) = Φ_inv y := congrArg Φ_inv (e.left_inv hsrc)
          rw [hval]
          have hΦ_y : Φ_col (Φ_inv y) = y := hΦinv_right y hz.2
          have hΦ_src : Φ_col (Φ_inv y) ∈ e.source := by rw [hΦ_y]; exact hsrc
          exact (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
            (e.open_source.mem_nhds hΦ_src)).comp _
            (hΦ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds (hΦinv_mem y hz.2))))).differentiableAt (by simp)
        have hd2 : DifferentiableAt ℝ (Φ_inv ∘ e.symm) (e y) :=
          (contMDiffAt_iff_contDiffAt.mp ((hΦinv_sm.contMDiffAt (hΦim_open.mem_nhds
            (by rw [e.left_inv hsrc]; exact hz.2))).comp _
            ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))))).differentiableAt (by simp)
        have h1 := ((hd1.hasFDerivAt.comp _ hd2.hasFDerivAt).congr_of_eventuallyEq hcomp_ev.symm).fderiv.symm.trans
          (hasFDerivAt_id _).fderiv
        have hinj : Function.Injective (fderiv ℝ (Φ_inv ∘ e.symm) (e y)) := fun a b hEq => by
          have ha := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) h1
          have hb := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) h1
          simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at ha hb
          rw [← ha, ← hb, hEq]
        exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
      have hev : (Φ_inv ∘ f_B) =ᶠ[𝓝 z] (Φ_inv ∘ e.symm) ∘ (e ∘ f_B) := by
        filter_upwards [(hfB_sm.continuousOn.continuousAt (hUB_open.mem_nhds hz.1)).preimage_mem_nhds
          (e.open_source.mem_nhds hsrc)] with w hw
        change Φ_inv (f_B w) = Φ_inv (e.symm (e (f_B w)))
        rw [e.left_inv hw]
      have hd_inv : DifferentiableAt ℝ (Φ_inv ∘ e.symm) (e y) :=
        (contMDiffAt_iff_contDiffAt.mp ((hΦinv_sm.contMDiffAt (hΦim_open.mem_nhds
          (by rw [e.left_inv hsrc]; exact hz.2))).comp _
          ((contMDiffOn_symm_of_mem_maximalAtlas he_max).contMDiffAt (e.open_target.mem_nhds (e.map_source hsrc))))).differentiableAt (by simp)
      have hd_fB : DifferentiableAt ℝ (e ∘ f_B) z :=
        (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
          (e.open_source.mem_nhds hsrc)).comp z (hfB_sm.contMDiffAt (hUB_open.mem_nhds hz.1)))).differentiableAt (by simp)
      rw [hev.fderiv_eq, (hd_inv.hasFDerivAt.comp z hd_fB.hasFDerivAt).fderiv]
      exact hΦinv_e_bij.comp (hfB_bij z hz.1)
    have hd1 : DifferentiableAt ℝ (topTwistDiffeo (-m)) (Φ_inv (f_B z)) :=
      (htop_inv_sm.differentiableOn (by simp) _ (hΦinv_mem _ hz.2)).differentiableAt
        (Metric.isOpen_thickening.mem_nhds (hΦinv_mem _ hz.2))
    have hd2 : DifferentiableAt ℝ (Φ_inv ∘ f_B) z :=
      (contMDiffOn_iff_contDiffOn.mp (hΦinv_sm.comp (hfB_sm.mono Set.inter_subset_left) fun _ hw => hw.2)).differentiableOn
        (by simp) z hz |>.differentiableAt (hWdom_open.mem_nhds hz)
    have hcomp : fderiv ℝ K_B z = (fderiv ℝ (topTwistDiffeo (-m)) (Φ_inv (f_B z))).comp (fderiv ℝ (Φ_inv ∘ f_B) z) := by
      change fderiv ℝ (topTwistDiffeo (-m) ∘ (Φ_inv ∘ f_B)) z = _
      exact (hd1.hasFDerivAt.comp z hd2.hasFDerivAt).fderiv
    rw [hcomp]
    exact htop_bij.comp hΦinv_fB_bij
  -- Step 2: Open neighborhood `W_good ⊆ W_dom` where `K_B z ∈ thickening r_top parabLensBdry4D`,
  -- `topTwistDiffeo m (K_B z) = Φ_inv (f_B z)`, AND `S_mv (K_B z) ∈ thickening r_W parabLens4D`!
  let U_topinv : Set Euc4 := Metric.thickening ρ_c parabLensBdry4D ∩
    {w : Euc4 | (0 < w 2 ∧ 0 < (topTwistDiffeo (-m) w) 2) ∨ (1 / 4 : ℝ) < |w 1|}
  have hUtopinv_open : IsOpen U_topinv := by
    have h1 : IsOpen (Metric.thickening ρ_c parabLensBdry4D ∩
        (fun w : Euc4 => (topTwistDiffeo (-m) w) 2) ⁻¹' Set.Ioi (0 : ℝ)) :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous.comp_continuousOn htop_inv_sm.continuousOn).isOpen_inter_preimage
        Metric.isOpen_thickening isOpen_Ioi
    have h2 : IsOpen (Metric.thickening ρ_c parabLensBdry4D ∩
        ({w : Euc4 | 0 < w 2} ∩ (fun w : Euc4 => (topTwistDiffeo (-m) w) 2) ⁻¹' Set.Ioi (0 : ℝ))) := by
      have hEq : Metric.thickening ρ_c parabLensBdry4D ∩
          ({w : Euc4 | 0 < w 2} ∩ (fun w : Euc4 => (topTwistDiffeo (-m) w) 2) ⁻¹' Set.Ioi (0 : ℝ)) =
          (Metric.thickening ρ_c parabLensBdry4D ∩ (fun w : Euc4 => (topTwistDiffeo (-m) w) 2) ⁻¹' Set.Ioi (0 : ℝ)) ∩
          {w : Euc4 | 0 < w 2} := by
        ext w; simp only [Set.mem_inter_iff, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]; tauto
      rw [hEq]; exact h1.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).continuous)
    have h3 : IsOpen (Metric.thickening ρ_c parabLensBdry4D ∩ {w : Euc4 | (1 / 4 : ℝ) < |w 1|}) :=
      Metric.isOpen_thickening.inter (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs)
    have hEq_all : U_topinv =
        (Metric.thickening ρ_c parabLensBdry4D ∩ ({w : Euc4 | 0 < w 2} ∩ (fun w : Euc4 => (topTwistDiffeo (-m) w) 2) ⁻¹' Set.Ioi (0 : ℝ))) ∪
        (Metric.thickening ρ_c parabLensBdry4D ∩ {w : Euc4 | (1 / 4 : ℝ) < |w 1|}) := by
      ext w; simp only [U_topinv, Set.mem_inter_iff, Set.mem_union, Set.mem_setOf_eq, Set.mem_preimage, Set.mem_Ioi]
      tauto
    rw [hEq_all]; exact h2.union h3
  have htop_cancel : ∀ w ∈ U_topinv, topTwistDiffeo m (topTwistDiffeo (-m) w) = w := by
    intro w hw
    rcases hw.2 with ⟨hw2, htw2⟩ | hw1
    · change (if 0 < (topTwistDiffeo (-m) w) 2 then
          topBoxToParab (rot23By (multiBdyTwistAngle m) (parabToTopBox (topTwistDiffeo (-m) w)))
        else topTwistDiffeo (-m) w) = w
      simp only [htw2, ↓reduceIte]
      unfold topTwistDiffeo
      simp only [hw2, ↓reduceIte, parabToTopBox_topBoxToParab]
      have hrot : rot23By (multiBdyTwistAngle m) (rot23By (multiBdyTwistAngle (-m)) (parabToTopBox w)) = parabToTopBox w := by
        ext k; fin_cases k
        · rfl
        · rfl
        · change (rot23By (multiBdyTwistAngle m) (rot23By (multiBdyTwistAngle (-m)) (parabToTopBox w))) 2 = (parabToTopBox w) 2
          simp only [rot23By, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, multiBdyTwistAngle_neg, Real.cos_neg, Real.sin_neg]
          have hcs := Real.cos_sq_add_sin_sq (multiBdyTwistAngle m ((parabToTopBox w) 0))
          linear_combination ((parabToTopBox w) 2) * hcs
        · change (rot23By (multiBdyTwistAngle m) (rot23By (multiBdyTwistAngle (-m)) (parabToTopBox w))) 3 = (parabToTopBox w) 3
          simp only [rot23By, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_two, Matrix.cons_val_three,
            Matrix.head_cons, Matrix.tail_cons, multiBdyTwistAngle_neg, Real.cos_neg, Real.sin_neg]
          have hcs := Real.cos_sq_add_sin_sq (multiBdyTwistAngle m ((parabToTopBox w) 0))
          linear_combination ((parabToTopBox w) 3) * hcs
      rw [hrot, topBoxToParab_parabToTopBox]
    · rw [topTwistDiffeo_eq_self_of_abs_ge (-m) hw1.le, topTwistDiffeo_eq_self_of_abs_ge m hw1.le]
  let W_good : Set Euc4 := W_dom ∩ K_B ⁻¹' Metric.thickening r_top parabLensBdry4D ∩
    (S_mv ∘ K_B) ⁻¹' Metric.thickening r_W parabLens4D ∩ (Φ_inv ∘ f_B) ⁻¹' U_topinv
  have hWgood_open : IsOpen W_good := by
    have h1 : IsOpen (W_dom ∩ K_B ⁻¹' Metric.thickening r_top parabLensBdry4D) :=
      hKB_sm.continuousOn.isOpen_inter_preimage hWdom_open Metric.isOpen_thickening
    have h2 : ContinuousOn (S_mv ∘ K_B) (W_dom ∩ K_B ⁻¹' Metric.thickening r_top parabLensBdry4D) :=
      (whitneyShearMove4D_contDiff δ_mv hε_cd hε_pos).continuous.comp_continuousOn (hKB_sm.continuousOn.mono Set.inter_subset_left)
    have h3 : IsOpen (W_dom ∩ K_B ⁻¹' Metric.thickening r_top parabLensBdry4D ∩
        (S_mv ∘ K_B) ⁻¹' Metric.thickening r_W parabLens4D) :=
      h2.isOpen_inter_preimage h1 Metric.isOpen_thickening
    have h4 : ContinuousOn (Φ_inv ∘ f_B) (W_dom ∩ K_B ⁻¹' Metric.thickening r_top parabLensBdry4D ∩
        (S_mv ∘ K_B) ⁻¹' Metric.thickening r_W parabLens4D) :=
      (hΦinv_sm.continuousOn.comp (hfB_sm.continuousOn.mono (by exact fun z hz => hz.1.1.1)) fun z hz => hz.1.1.2)
    exact h4.isOpen_inter_preimage h3 hUtopinv_open
  let P_G : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 ∧ |p 1| ≤ s_0}
  have hPG_cpt : IsCompact P_G := (isCompact_closedBall (0 : Euc 2) (t_0 + s_0)).of_isClosed_subset
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
    (fun p hp => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : p 0 ^ 2 ≤ t_0 ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (p 0), hp.1, ht0]
      have h1 : p 1 ^ 2 ≤ s_0 ^ 2 := by rw [← sq_abs]; nlinarith only [abs_nonneg (p 1), hp.2, hs0]
      nlinarith only [norm_nonneg p, ht0, hs0, hsq, h0, h1])
  let K_PG4 : Set Euc4 := (fun p : Euc 2 => euc2ProdToEuc4 (p, 0)) '' P_G
  have hKPG4_cpt : IsCompact K_PG4 := hPG_cpt.image (euc2ProdToEuc4_contDiff_local.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hKPG4_sub : K_PG4 ⊆ W_good := by
    rintro _ ⟨p, ⟨hp0, hp1⟩, rfl⟩
    have hz_eq : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext k; fin_cases k <;> simp [euc2ProdToEuc4]
    dsimp only; rw [hz_eq]
    have hmem_UB : WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] ∈ U_B := hPG_sub_UB ⟨by simpa using hp0, by simpa using hp1, rfl, rfl⟩
    have hmem_th_ρ : parabSheetG p ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith [hrtop_lt, hrtop]) _ (hPG_in_th p hp0 hp1)
    have hmem_dom : WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] ∈ W_dom :=
      ⟨hmem_UB, by rw [Set.mem_preimage, hfB_core (p 0) (p 1) hp0 hp1]; exact ⟨_, hmem_th_ρ, rfl⟩⟩
    have hKB_eq := hKB_core p hp0 hp1
    refine ⟨⟨⟨hmem_dom, ?_⟩, ?_⟩, ?_⟩
    · rw [Set.mem_preimage, hKB_eq]
      exact Metric.thickening_mono (by linarith [hrtop]) _ (hPG_in_th p hp0 hp1)
    · rw [Set.mem_preimage, Function.comp_apply, hKB_eq]
      dsimp only [S_mv]; rw [whitneyShearMove4D_parabSheetG]
      exact Metric.thickening_mono (by linarith [hrW]) _ (whitneyMovedCoreVar_mem_thickening hδmv ht0 hs0 hε_pos hsize_rW hp0 hp1)
    · have hp_eq : WithLp.toLp 2 ![p 0, p 1] = p := by ext i; fin_cases i <;> rfl
      rw [Set.mem_preimage, Function.comp_apply, hfB_core (p 0) (p 1) hp0 hp1, hp_eq, hΦinv_left _ hmem_th_ρ]
      refine ⟨hmem_th_ρ, ?_⟩
      by_cases hp1_gt : (1 / 4 : ℝ) < |p 1|
      · right; simpa [parabSheetG] using hp1_gt
      · push Not at hp1_gt
        left
        have hpos : 0 < 1 - p 1 ^ 2 := by rw [← sq_abs (p 1)]; nlinarith [abs_nonneg (p 1), hp1_gt]
        have hfix : topTwistDiffeo (-m) (parabSheetG p) = parabSheetG p := by
          rw [← hp_eq]; exact topTwistDiffeo_fixes_parabSheetG (-m) (p 0) (p 1)
        rw [hfix]; exact ⟨by simpa [parabSheetG] using hpos, by simpa [parabSheetG] using hpos⟩
  obtain ⟨r_good, hrgood_pos, hrgood_sub⟩ := hKPG4_cpt.exists_thickening_subset_open hWgood_open hKPG4_sub
  -- Step 3: Open collar `U_col` around `∂P_G` where `S_mv (K_B (p, v)) = K_B (p, v)` for small `v`!
  let bdyPG : Set (Euc 2) := {p : Euc 2 | (|p 0| = t_0 ∧ |p 1| ≤ s_0) ∨ (|p 0| ≤ t_0 ∧ |p 1| = s_0)}
  have hbdyPG_cpt : IsCompact bdyPG := hPG_cpt.of_isClosed_subset
    (((isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)).union
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_eq (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)))
    (fun p hp => hp.elim (fun h => ⟨h.1.le, h.2⟩) (fun h => ⟨h.1, h.2.le⟩))
  let W_fix : Set Euc4 := W_dom ∩ K_B ⁻¹' {w : Euc4 | ε_max < |w 0| ∨ 1 + δ_mv < w 1 ^ 2}
  have hWfix_open : IsOpen W_fix := hKB_sm.continuousOn.isOpen_inter_preimage hWdom_open <|
    (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs).union
      (isOpen_lt continuous_const ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.pow 2))
  let K_bdy4 : Set Euc4 := (fun p : Euc 2 => euc2ProdToEuc4 (p, 0)) '' bdyPG
  have hKbdy4_cpt : IsCompact K_bdy4 := hbdyPG_cpt.image (euc2ProdToEuc4_contDiff_local.comp (contDiff_id.prodMk contDiff_const)).continuous
  have hKbdy4_sub : K_bdy4 ⊆ W_fix := by
    rintro _ ⟨p, hp, rfl⟩
    have hpPG : |p 0| ≤ t_0 ∧ |p 1| ≤ s_0 := hp.elim (fun h => ⟨h.1.le, h.2⟩) (fun h => ⟨h.1, h.2.le⟩)
    have hz_eq : euc2ProdToEuc4 (p, (0 : Euc 2)) = WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] := by
      ext k; fin_cases k <;> simp [euc2ProdToEuc4]
    dsimp only; rw [hz_eq]
    have hdom : WithLp.toLp 2 ![p 0, p 1, (0 : ℝ), 0] ∈ W_dom :=
      (hKPG4_sub ⟨p, hpPG, hz_eq.symm⟩).1.1.1
    refine ⟨hdom, ?_⟩
    rw [Set.mem_preimage, hKB_core p hpPG.1 hpPG.2]
    rcases hp with ⟨h0, _⟩ | ⟨_, h1⟩
    · left; change ε_max < |p 0|; linarith
    · right; change 1 + δ_mv < p 1 ^ 2; rw [← sq_abs, h1]; exact hδmv_lt
  obtain ⟨r_fix, hrfix_pos, hrfix_sub⟩ := hKbdy4_cpt.exists_thickening_subset_open hWfix_open hKbdy4_sub
  -- Step 4: Choose `η ∈ (0, 1]`, `U_P`, `U_col`, and define `f_moved`!
  let r_sp : ℝ := min (r_good / 4) (r_fix / 4)
  have hrsp_pos : 0 < r_sp := lt_min (by positivity) (by positivity)
  let U_P : Set (Euc 2) := Metric.thickening r_sp P_G
  let U_col : Set (Euc 2) := Metric.thickening r_sp bdyPG
  let η : ℝ := min 1 (r_sp / 4)
  have hη0 : 0 < η := lt_min zero_lt_one (by positivity)
  have hη1 : η ≤ 1 := min_le_left _ _
  have hη_3 : 3 * η < r_sp := by have : η ≤ r_sp / 4 := min_le_right _ _; linarith
  let thinMap : Euc4 → Euc4 := fun z =>
    euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)
  have hthin_cd : ContDiff ℝ ∞ thinMap :=
    euc2ProdToEuc4_contDiff_local.comp ((contDiff_fst.comp euc4ToEuc2Prod_contDiff).prodMk
      (((smoothClamp2DR_contDiff (3 / 2)).comp
        (contDiff_snd.comp euc4ToEuc2Prod_contDiff)).const_smul η))
  have hthin_in_good : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P → thinMap z ∈ W_good := fun z hz => by
    rcases Metric.mem_thickening_iff.mp hz with ⟨p, hp, hdp⟩
    refine hrgood_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p, 0), ⟨p, hp, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖thinMap z - euc2ProdToEuc4 (p, 0)‖ ^ 2 =
        ‖(euc4ToEuc2Prod z).1 - p‖ ^ 2 + ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [thinMap, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have hlt3 : ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ < 3 * η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      have h1 := smoothClamp2DR_norm_lt (by norm_num : (0 : ℝ) < 3 / 2) (euc4ToEuc2Prod z).2
      nlinarith [hη0]
    have hle : ‖thinMap z - euc2ProdToEuc4 (p, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - p‖ + ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ := by
      nlinarith [norm_nonneg (thinMap z - euc2ProdToEuc4 (p, 0)), norm_nonneg ((euc4ToEuc2Prod z).1 - p),
        norm_nonneg (η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2), hsq]
    rw [dist_eq_norm] at hdp
    have hr1 : r_sp ≤ r_good / 4 := min_le_left _ _
    linarith [hle, hdp, hlt3, hη_3, hrgood_pos]
  have hthin_in_fix : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_col → thinMap z ∈ W_fix := fun z hz => by
    rcases Metric.mem_thickening_iff.mp hz with ⟨p, hp, hdp⟩
    refine hrfix_sub (Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p, 0), ⟨p, hp, rfl⟩, ?_⟩)
    rw [dist_eq_norm]
    have hsq : ‖thinMap z - euc2ProdToEuc4 (p, 0)‖ ^ 2 =
        ‖(euc4ToEuc2Prod z).1 - p‖ ^ 2 + ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_four, Fin.sum_univ_two, Fin.sum_univ_two]
      simp [thinMap, euc2ProdToEuc4, Real.norm_eq_abs, sq_abs]; ring
    have hlt3 : ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ < 3 * η := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hη0]
      have h1 := smoothClamp2DR_norm_lt (by norm_num : (0 : ℝ) < 3 / 2) (euc4ToEuc2Prod z).2
      nlinarith [hη0]
    have hle : ‖thinMap z - euc2ProdToEuc4 (p, 0)‖ ≤ ‖(euc4ToEuc2Prod z).1 - p‖ + ‖η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2‖ := by
      nlinarith [norm_nonneg (thinMap z - euc2ProdToEuc4 (p, 0)), norm_nonneg ((euc4ToEuc2Prod z).1 - p),
        norm_nonneg (η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2), hsq]
    rw [dist_eq_norm] at hdp
    have hr2 : r_sp ≤ r_fix / 4 := min_le_right _ _
    linarith [hle, hdp, hlt3, hη_3, hrfix_pos]
  let f_moved : Euc4 → M := fun z => Ψ_W (S_mv (K_B (thinMap z)))
  have hfmv_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ f_moved {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} := by
    have h1 : ContDiffOn ℝ ∞ (fun z => S_mv (K_B (thinMap z))) {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P} :=
      (whitneyShearMove4D_contDiff δ_mv hε_cd hε_pos).comp_contDiffOn
        (hKB_sm.comp hthin_cd.contDiffOn fun z hz => (hthin_in_good z hz).1.1.1)
    exact hΨ_sm.comp h1.contMDiffOn fun z hz => (hthin_in_good z hz).1.2
  have hfmv_bij : ∀ z : Euc4, |(euc4ToEuc2Prod z).1 0| ≤ t_0 → |(euc4ToEuc2Prod z).1 1| ≤ s_0 →
      ‖(euc4ToEuc2Prod z).2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z) := by
    intro z hz0 hz1 hv1
    have hz_UP : (euc4ToEuc2Prod z).1 ∈ U_P := Metric.self_subset_thickening hrsp_pos P_G ⟨hz0, hz1⟩
    have hgood := hthin_in_good z hz_UP
    let sc : Euc4 →L[ℝ] Euc4 :=
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).smulRight (EuclideanSpace.single (0 : Fin 4) (1 : ℝ)) +
      (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).smulRight (EuclideanSpace.single (1 : Fin 4) (1 : ℝ)) +
      (η • (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4))).smulRight (EuclideanSpace.single (2 : Fin 4) (1 : ℝ)) +
      (η • (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4))).smulRight (EuclideanSpace.single (3 : Fin 4) (1 : ℝ))
    have hsc_bij : Function.Bijective sc := by
      have hinj : Function.Injective sc := fun a b hEq => by
        have h0 : a 0 = b 0 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 0) hEq
        have h1 : a 1 = b 1 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 1) hEq
        have h2 : η * a 2 = η * b 2 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 2) hEq
        have h3 : η * a 3 = η * b 3 := by simpa [sc, EuclideanSpace.single] using congrArg (fun w : Euc4 => w 3) hEq
        ext k; fin_cases k
        · exact h0
        · exact h1
        · exact mul_left_cancel₀ hη0.ne' h2
        · exact mul_left_cancel₀ hη0.ne' h3
      exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩
    have hthin_ev : thinMap =ᶠ[𝓝 z] sc := by
      have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).2‖ < 3 / 2} :=
        isOpen_lt (contDiff_snd.comp euc4ToEuc2Prod_contDiff).continuous.norm continuous_const
      filter_upwards [hopen.mem_nhds (lt_of_le_of_lt hv1 (by norm_num))] with w hw
      have hcl : smoothClamp2DR (3 / 2) (euc4ToEuc2Prod w).2 = (euc4ToEuc2Prod w).2 :=
        smoothClamp2DR_eq_self (by norm_num : (0 : ℝ) < 3 / 2) hw.le
      dsimp only [thinMap]; rw [hcl]
      ext k; fin_cases k <;>
        simp [sc, euc2ProdToEuc4, euc4ToEuc2Prod, EuclideanSpace.single]
    have hfd_thin : fderiv ℝ thinMap z = sc := by rw [hthin_ev.fderiv_eq, ContinuousLinearMap.fderiv]
    have hd_Ψ : DifferentiableAt ℝ (chartAt Euc4 (f_moved z) ∘ Ψ_W) (S_mv (K_B (thinMap z))) := by
      have hc : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (chartAt Euc4 (f_moved z)) (f_moved z) :=
        contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (f_moved z))
          (mem_chart_source Euc4 (f_moved z))
      exact (contMDiffAt_iff_contDiffAt.mp (hc.comp (S_mv (K_B (thinMap z)))
        (hΨ_sm.contMDiffAt (Metric.isOpen_thickening.mem_nhds hgood.1.2)))).differentiableAt (by simp)
    have hd_S : DifferentiableAt ℝ S_mv (K_B (thinMap z)) :=
      (whitneyShearMove4D_contDiff δ_mv hε_cd hε_pos).differentiable (by simp) _
    have hd_K : DifferentiableAt ℝ K_B (thinMap z) :=
      (hKB_sm.differentiableOn (by simp) _ hgood.1.1.1).differentiableAt (hWdom_open.mem_nhds hgood.1.1.1)
    have hd_t : DifferentiableAt ℝ thinMap z := hthin_cd.differentiable (by simp) z
    have hSK := hd_S.hasFDerivAt.comp (thinMap z) hd_K.hasFDerivAt
    have hΨSK := hd_Ψ.hasFDerivAt.comp (thinMap z) hSK
    have hcomp : fderiv ℝ (chartAt Euc4 (f_moved z) ∘ f_moved) z =
        ((fderiv ℝ (chartAt Euc4 (f_moved z) ∘ Ψ_W) (S_mv (K_B (thinMap z)))).comp
          ((fderiv ℝ S_mv (K_B (thinMap z))).comp (fderiv ℝ K_B (thinMap z)))).comp (fderiv ℝ thinMap z) :=
      (hΨSK.comp z hd_t.hasFDerivAt).fderiv
    rw [hcomp, hfd_thin]
    exact ((hΨ_bij _ hgood.1.2).comp ((whitneyShearMove4D_bijective_fderiv δ_mv hε_cd hε_pos _).comp
      (hKB_bij _ hgood.1.1.1))).comp hsc_bij
  have hfmv_core : ∀ t s : ℝ, |t| ≤ t_0 → |s| ≤ s_0 →
      f_moved (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = Ψ_W (whitneyMovedCoreVar δ_mv ε_fun (WithLp.toLp 2 ![t, s])) := by
    intro t s ht hs
    have hthin0 : thinMap (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = WithLp.toLp 2 ![t, s, (0 : ℝ), 0] := by
      have h0 : (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).2 = 0 := by ext i; fin_cases i <;> rfl
      have hcl0 : smoothClamp2DR (3 / 2) (euc4ToEuc2Prod (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])).2 = 0 := by
        rw [h0]; exact smoothClamp2DR_eq_self (by norm_num : (0 : ℝ) < 3 / 2) (by simp; norm_num)
      dsimp only [thinMap]; rw [hcl0]
      ext k; fin_cases k <;> simp [euc2ProdToEuc4, euc4ToEuc2Prod]
    have hKB_ts : K_B (WithLp.toLp 2 ![t, s, (0 : ℝ), 0]) = parabSheetG (WithLp.toLp 2 ![t, s]) :=
      hKB_core (WithLp.toLp 2 ![t, s]) ht hs
    change Ψ_W (S_mv (K_B (thinMap (WithLp.toLp 2 ![t, s, (0 : ℝ), 0])))) = _
    rw [hthin0, hKB_ts]; dsimp only [S_mv]; rw [whitneyShearMove4D_parabSheetG]
  have hfmv_col : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_P ∩ U_col →
      f_moved z = f_B (euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, η • smoothClamp2DR (3 / 2) (euc4ToEuc2Prod z).2)) := by
    intro z ⟨hzP, hzC⟩
    have hgood := hthin_in_good z hzP
    have hfix := hthin_in_fix z hzC
    have hSmv_id : S_mv (K_B (thinMap z)) = K_B (thinMap z) := by
      refine whitneyShearMove4D_eq_self_of_out hδmv hε_pos ?_
      rcases hfix.2 with h1 | h2
      · left; exact (hε_le _).trans h1.le
      · right; exact h2.le
    change Ψ_W (S_mv (K_B (thinMap z))) = f_B (thinMap z)
    rw [hSmv_id, hΨ_eq_top _ hgood.1.1.2]
    dsimp only [K_B]
    rw [htop_cancel (Φ_inv (f_B (thinMap z))) hgood.2, hΦinv_right _ hgood.1.1.1.2]
  have hconvex_lens : Convex ℝ parabLens4D := by
    intro x hx y hy a b ha hb hab
    have hsq : (a * x 1 + b * y 1) ^ 2 ≤ a * x 1 ^ 2 + b * y 1 ^ 2 := by
      have hdiff : a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2 = a * b * (x 1 - y 1) ^ 2 := by
        calc a * x 1 ^ 2 + b * y 1 ^ 2 - (a * x 1 + b * y 1) ^ 2
            = (a + b) * (a * x 1 ^ 2 + b * y 1 ^ 2) - (a * x 1 + b * y 1) ^ 2 := by rw [hab, one_mul]
          _ = a * b * (x 1 - y 1) ^ 2 := by ring
      nlinarith only [hdiff, mul_nonneg ha hb, sq_nonneg (x 1 - y 1)]
    refine ⟨by simp [hx.1, hy.1], by simp [hx.2.1, hy.2.1], ?_, ?_, ?_⟩
    · change |a * x 1 + b * y 1| ≤ 1
      calc |a * x 1 + b * y 1| ≤ |a * x 1| + |b * y 1| := abs_add_le _ _
        _ = a * |x 1| + b * |y 1| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
        _ ≤ a * 1 + b * 1 := by nlinarith only [ha, hb, hx.2.2.1, hy.2.2.1]
        _ = 1 := by linarith only [hab]
    · change (a * x 1 + b * y 1) ^ 2 - 1 ≤ a * x 2 + b * y 2
      nlinarith only [hsq, ha, hb, hab, hx.2.2.2.1, hy.2.2.2.1]
    · change a * x 2 + b * y 2 ≤ 1 - (a * x 1 + b * y 1) ^ 2
      nlinarith only [hsq, ha, hb, hab, hx.2.2.2.2, hy.2.2.2.2]
  have hconvex_th : Convex ℝ (Metric.thickening r_W parabLens4D) := by
    intro x hx y hy a b ha hb hab
    rcases Metric.mem_thickening_iff.mp hx with ⟨x₀, hx₀, hdx⟩
    rcases Metric.mem_thickening_iff.mp hy with ⟨y₀, hy₀, hdy⟩
    refine Metric.mem_thickening_iff.mpr ⟨a • x₀ + b • y₀, hconvex_lens hx₀ hy₀ ha hb hab, ?_⟩
    rw [dist_eq_norm] at hdx hdy ⊢
    have hEq : a • x + b • y - (a • x₀ + b • y₀) = a • (x - x₀) + b • (y - y₀) := by module
    rw [hEq]
    calc ‖a • (x - x₀) + b • (y - y₀)‖ ≤ ‖a • (x - x₀)‖ + ‖b • (y - y₀)‖ := norm_add_le _ _
      _ = a * ‖x - x₀‖ + b * ‖y - y₀‖ := by
          rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg ha, abs_of_nonneg hb]
      _ < a * r_W + b * r_W := by
          rcases eq_or_lt_of_le ha with rfl | ha_pos
          · have hb1 : b = 1 := by linarith only [hab]
            subst hb1; nlinarith only [hdy]
          · nlinarith only [ha_pos, hb, hdx, hdy]
      _ = (a + b) * r_W := by ring
      _ = r_W := by rw [hab, one_mul]
  have hbdry_sub_lens : parabLensBdry4D ⊆ parabLens4D := by
    intro x ⟨hx0, hx3, hx1, hx2⟩
    have hx1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg (x 1), hx1]
    rcases hx2 with h | h <;> exact ⟨hx0, hx3, hx1, by linarith only [h, hx1sq], by linarith only [h, hx1sq]⟩
  let H_moved : ℝ → Euc4 → M := fun τ z =>
    Ψ_W ((1 - Real.smoothTransition τ) • K_B (thinMap z) + Real.smoothTransition τ • S_mv (K_B (thinMap z)))
  have hHmv_mem : ∀ (τ : ℝ) (z : Euc4), (euc4ToEuc2Prod z).1 ∈ U_P →
      (1 - Real.smoothTransition τ) • K_B (thinMap z) + Real.smoothTransition τ • S_mv (K_B (thinMap z)) ∈
        Metric.thickening r_W parabLens4D := fun τ z hz => by
    have hgood := hthin_in_good z hz
    have hKB_th : K_B (thinMap z) ∈ Metric.thickening r_W parabLens4D :=
      Metric.thickening_subset_of_subset r_W hbdry_sub_lens (Metric.thickening_mono hrtop_le _ hgood.1.1.2)
    exact hconvex_th hKB_th hgood.1.2 (sub_nonneg.mpr (Real.smoothTransition.le_one τ))
      (Real.smoothTransition.nonneg τ) (by ring)
  have hHmv_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc4)) (𝓘(ℝ, Euc4)) ∞ (fun p : ℝ × Euc4 => H_moved p.1 p.2)
      (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) := by
    have hKB_comp : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => K_B (thinMap p.2))
        (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) :=
      hKB_sm.comp (hthin_cd.comp contDiff_snd).contDiffOn fun p hp => (hthin_in_good p.2 hp.2).1.1.1
    have hS_comp : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => S_mv (K_B (thinMap p.2)))
        (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) :=
      (whitneyShearMove4D_contDiff δ_mv hε_cd hε_pos).comp_contDiffOn hKB_comp
    have hst : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 => Real.smoothTransition p.1)
        (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) :=
      (Real.smoothTransition.contDiff.comp contDiff_fst).contDiffOn
    have hlin : ContDiffOn ℝ ∞ (fun p : ℝ × Euc4 =>
        (1 - Real.smoothTransition p.1) • K_B (thinMap p.2) + Real.smoothTransition p.1 • S_mv (K_B (thinMap p.2)))
        (Set.univ ×ˢ {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ U_P}) :=
      ((contDiffOn_const.sub hst).smul hKB_comp).add (hst.smul hS_comp)
    exact hΨ_sm.comp hlin.contMDiffOn fun p hp => hHmv_mem p.1 p.2 hp.2
  refine ⟨η, U_P, U_col, f_moved, hη0, hη1, Metric.isOpen_thickening,
    Metric.self_subset_thickening hrsp_pos P_G, Metric.isOpen_thickening,
    Metric.self_subset_thickening hrsp_pos bdyPG, hfmv_sm, hfmv_bij, hfmv_core, hfmv_col, ?_,
    ⟨H_moved, hHmv_sm, ?_, ?_, ?_⟩⟩
  · intro z hz0 hz1 _
    have hgood := hthin_in_good z (Metric.self_subset_thickening hrsp_pos P_G ⟨hz0, hz1⟩)
    exact ⟨S_mv (K_B (thinMap z)), hgood.1.2, rfl⟩
  · intro τ hτ z
    dsimp only [H_moved, f_moved]
    rw [Real.smoothTransition.one_of_one_le hτ, sub_self, zero_smul, one_smul, zero_add]
  · intro τ hτ z hzP
    have hgood := hthin_in_good z hzP
    dsimp only [H_moved]
    rw [Real.smoothTransition.zero_of_nonpos hτ, sub_zero, one_smul, zero_smul, add_zero,
      hΨ_eq_top _ hgood.1.1.2]
    dsimp only [K_B]
    rw [htop_cancel (Φ_inv (f_B (thinMap z))) hgood.2, hΦinv_right _ hgood.1.1.1.2]
  · intro τ z ⟨hzP, hzC⟩
    have hgood := hthin_in_good z hzP
    have hfix := hthin_in_fix z hzC
    have hSmv_id : S_mv (K_B (thinMap z)) = K_B (thinMap z) := by
      refine whitneyShearMove4D_eq_self_of_out hδmv hε_pos ?_
      rcases hfix.2 with h1 | h2
      · left; exact (hε_le _).trans h1.le
      · right; exact h2.le
    dsimp only [H_moved]
    rw [hSmv_id, ← add_smul, sub_add_cancel, one_smul, hΨ_eq_top _ hgood.1.1.2]
    dsimp only [K_B]
    rw [htop_cancel (Φ_inv (f_B (thinMap z))) hgood.2, hΦinv_right _ hgood.1.1.1.2]

end ZeroBlendingPatchMove

/-! ## Section 5 — Two-Scale Immersed Whitney Move & Global Sphere/Disc Wrappers -/

section TwoScaleWhitneyMove

lemma IsAlgebraicallyBalanced.finset_biUnion {α β : Type*} [DecidableEq β]
    {T : Finset β} {F : β → Set α} {sgn : α → ℤ}
    (hbal : ∀ b ∈ T, IsAlgebraicallyBalanced (F b) sgn)
    (hdisj : ∀ b₁ ∈ T, ∀ b₂ ∈ T, b₁ ≠ b₂ → Disjoint (F b₁) (F b₂)) :
    IsAlgebraicallyBalanced (⋃ b ∈ T, F b) sgn := by
  induction T using Finset.induction_on with
  | empty => simpa using IsAlgebraicallyBalanced.empty sgn
  | @insert a s ha ih =>
    have hEq : (⋃ b ∈ insert a s, F b) = F a ∪ (⋃ b ∈ s, F b) := by
      ext x; simp
    rw [hEq]
    refine (hbal a (Finset.mem_insert_self a s)).union_disjoint
      (ih (fun b hb => hbal b (Finset.mem_insert_of_mem hb))
        (fun b₁ hb₁ b₂ hb₂ hne => hdisj b₁ (Finset.mem_insert_of_mem hb₁) b₂ (Finset.mem_insert_of_mem hb₂) hne)) ?_
    rw [Set.disjoint_iUnion₂_right]
    intro b hb
    exact hdisj a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb) (fun h => ha (h ▸ hb))

/-- `whitneyMovedCoreVar δ ε_fun p` NEVER equals `parabSheetF q` for ANY `p, q : Euc 2` (`0 < δ`)! -/
lemma whitneyMovedCoreVar_ne_parabSheetF {δ : ℝ} (hδ : 0 < δ) {ε_fun : ℝ → ℝ} (hε_pos : ∀ s, 0 < ε_fun s)
    (p q : Euc 2) : whitneyMovedCoreVar δ ε_fun p ≠ parabSheetF q := by
  intro hEq
  have h0 : p 0 = 0 := congrArg (fun w : Euc4 => w 0) hEq
  have h1 : p 1 = q 0 := congrArg (fun w : Euc4 => w 1) hEq
  have h2 : whitneyMovedHeightVar δ ε_fun (p 0) (p 1) = q 0 ^ 2 - 1 := congrArg (fun w : Euc4 => w 2) hEq
  rw [h0, h1] at h2
  unfold whitneyMovedHeightVar at h2
  have htr1 : Real.smoothTransition (1 - ((0 : ℝ) / ε_fun (q 0)) ^ 2) = 1 := by
    rw [zero_div, zero_pow (by norm_num), sub_zero]; exact Real.smoothTransition.one_of_one_le le_rfl
  rw [htr1, mul_one] at h2
  by_cases hle1 : q 0 ^ 2 ≤ 1
  · have htr2 : Real.smoothTransition ((1 + δ - q 0 ^ 2) / δ) = 1 :=
      Real.smoothTransition.one_of_one_le ((one_le_div hδ).mpr (by linarith))
    rw [htr2, mul_one] at h2; linarith
  · push Not at hle1
    by_cases hlt : q 0 ^ 2 < 1 + δ
    · have hnn : 0 ≤ 2 * (1 + δ - q 0 ^ 2) * Real.smoothTransition ((1 + δ - q 0 ^ 2) / δ) :=
        mul_nonneg (by linarith) (Real.smoothTransition.nonneg _)
      linarith
    · push Not at hlt
      have hz : Real.smoothTransition ((1 + δ - q 0 ^ 2) / δ) = 0 :=
        Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
      rw [hz, mul_zero, sub_zero] at h2; linarith

private lemma smoothTransition_half_wm : Real.smoothTransition (1 / 2 : ℝ) = 1 / 2 := by
  unfold Real.smoothTransition
  have h1 : (1 : ℝ) - 1 / 2 = 1 / 2 := by norm_num
  have hpos : 0 < expNegInvGlue (1 / 2 : ℝ) := expNegInvGlue.pos_of_pos (by norm_num)
  rw [h1]; field_simp [hpos.ne']; ring

private lemma multiBdyTwist4D_slot_core_eq_wm {k : ℤ} (hk : k ≠ 0) {lam_box x y : ℝ} (r : Fin k.natAbs)
    (hr : |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| < (1 / (2 * (k.natAbs : ℝ))) / 2) :
    let n : ℕ := k.natAbs
    let sgn : ℝ := if 0 ≤ k then 1 else -1
    let c : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (n : ℝ))
    let w_x : ℝ := 1 / (2 * (n : ℝ))
    let z_loc : Euc4 := WithLp.toLp 2 ![(x - c) / w_x, y / lam_box, (0 : ℝ), 0]
    let out := bdyTwistCollarMap sgn 1 z_loc
    multiBdyTwist4D k lam_box (WithLp.toLp 2 ![x, y, (0 : ℝ), 0]) =
      WithLp.toLp 2 ![c + w_x * out 0, lam_box * out 1, lam_box * out 2, lam_box * out 3] := by
  have hn_pos : (0 : ℝ) < (k.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hk
  unfold multiBdyTwist4D
  rw [ite_eq_right hk]
  dsimp only
  let pred : Fin k.natAbs → Bool := fun j : Fin k.natAbs =>
    decide (|(WithLp.toLp 2 ![x, y, (0 : ℝ), 0] : Euc4) 0 - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| <
      1 / (2 * (k.natAbs : ℝ)) / 2)
  have hfind : (List.finRange k.natAbs).find? pred = some r := by
    cases h : (List.finRange k.natAbs).find? pred with
    | none =>
      exfalso
      have hnone := List.find?_eq_none.mp h r (List.mem_finRange r)
      dsimp only [pred] at hnone
      exact hnone (decide_eq_true (by simpa using hr))
    | some j =>
      have hj_bool : pred j = true := List.find?_some h
      have hj := of_decide_eq_true hj_bool
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero] at hj
      by_cases hjeq : j = r
      · subst hjeq; rfl
      · exfalso
        have hge1 : (1 : ℝ) ≤ |(j.1 : ℝ) - (r.1 : ℝ)| := by
          rcases lt_or_gt_of_ne (fun h0 => hjeq (Fin.ext h0)) with hlt | hgt
          · have : (j.1 : ℝ) + 1 ≤ (r.1 : ℝ) := by exact_mod_cast hlt
            rw [abs_of_neg (by linarith only [this])]; linarith only [this]
          · have : (r.1 : ℝ) + 1 ≤ (j.1 : ℝ) := by exact_mod_cast hgt
            rw [abs_of_pos (by linarith only [this])]; linarith only [this]
        have hc_dist : 1 / (2 * (k.natAbs : ℝ)) ≤
            |(-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) -
             (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| := by
          have hsub : (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) -
              (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) =
              ((j.1 : ℝ) - (r.1 : ℝ)) / (2 * (k.natAbs : ℝ)) := by ring
          rw [hsub, abs_div, abs_of_pos (by positivity : (0 : ℝ) < 2 * (k.natAbs : ℝ))]
          exact div_le_div_of_nonneg_right hge1 (by positivity)
        have htri : |(-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) -
            (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| ≤
            |x - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| +
            |x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))| := by
          have : (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) -
              (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ))) =
              (x - (-(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) -
              (x - (-(1 / 4 : ℝ) + ((j.1 : ℝ) + 1 / 2) / (2 * (k.natAbs : ℝ)))) := by ring
          rw [this]; exact (abs_sub _ _).trans (by linarith)
        linarith only [hc_dist, htri, hj, hr]
  dsimp only [pred] at hfind
  rw [hfind]
  simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
    Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons, zero_div]

/-- Explicit evaluation of `bdyTwistP sgn 0 1 0 = 1`: every boundary-twist intersection of
`collarTwistMap m lam_box` with `parabSheetG` occurs at `t = lam_box > 0`! -/
lemma bdyTwistCollarMap_core_meet_G_coord1 {sgn : ℝ} (hsgn : sgn = 1 ∨ sgn = -1) :
    (bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0])) 1 = 1 := by
  have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
    ext i; fin_cases i <;> simp [bdyTwistPreRot]
  have hcos : Real.cos (bdyTwistAngle sgn 0) = -1 := by
    unfold bdyTwistAngle
    have hst : Real.smoothTransition (2 * (0 : ℝ) + 1 / 2) = 1 / 2 := by
      have : 2 * (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
      rw [this]; exact smoothTransition_half_wm
    rw [hst]
    rcases hsgn with rfl | rfl
    · have : (1 : ℝ) * (2 * Real.pi) * (1 / 2) = Real.pi := by ring
      rw [this, Real.cos_pi]
    · have : (-1 : ℝ) * (2 * Real.pi) * (1 / 2) = -Real.pi := by ring
      rw [this, Real.cos_neg, Real.cos_pi]
  have hH1 : bdyTwistH 1 = 1 / 2 := by
    unfold bdyTwistH
    have h1 : ((1 : ℝ) - 1 / 4) / (3 / 2) = 1 / 2 := by norm_num
    have h2 : ((1 : ℝ) - 2) / 32 ≤ 0 := by norm_num
    rw [h1, smoothTransition_half_wm, Real.smoothTransition.zero_of_nonpos h2]; norm_num
  rw [bdyTwistCollarMap, hpre]
  simp only [bdyTwistFramed4D, bdyTwistP, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.head_cons, hH1, hcos]
  norm_num

set_option maxHeartbeats 800000 in
/-- At EVERY one of the `|m|` boundary-twist points `(c_r, 1 - c_r² - lam_box)`, the core of
`collarTwistMap m lam_box` intersects `parabSheetG` **TRANSVERSELY** in `Euc4` at `q_r = (lam_box, c_r)`! -/
lemma collarTwistMap_core_transverse_parabSheetG (m : ℤ) {lam_box : ℝ} (hlam0 : 0 < lam_box)
    (hlam1 : lam_box < 1 / 1000) (r : Fin m.natAbs) :
    let c_r : ℝ := -(1 / 4 : ℝ) + ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ))
    let p_r : Euc 2 := WithLp.toLp 2 ![c_r, 1 - c_r ^ 2 - lam_box]
    let q_r : Euc 2 := WithLp.toLp 2 ![lam_box, c_r]
    collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p_r 0, p_r 1, 0]) = parabSheetG q_r ∧
    LinearMap.range (fderiv ℝ (fun p : Euc 2 => collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) p_r).toLinearMap ⊔
      LinearMap.range (fderiv ℝ parabSheetG q_r).toLinearMap = ⊤ := by
  intro c_r p_r q_r
  have hm : m ≠ 0 := by intro h0; subst h0; exact Fin.elim0 r
  have hn_pos : (0 : ℝ) < (m.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.mpr hm
  let w_x : ℝ := 1 / (2 * (m.natAbs : ℝ))
  have hwx_pos : 0 < w_x := by positivity
  let sgn : ℝ := if 0 ≤ m then 1 else -1
  have hsgn : sgn = 1 ∨ sgn = -1 := by dsimp [sgn]; split_ifs <;> [exact Or.inl rfl; exact Or.inr rfl]
  have hcr_abs : |c_r| < 1 / 4 := by
    have hr_lt : (r.1 : ℝ) + 1 / 2 < (m.natAbs : ℝ) := by
      have : (r.1 : ℝ) + 1 ≤ (m.natAbs : ℝ) := by exact_mod_cast r.2
      linarith
    have hpos : 0 < ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) := by positivity
    have hlt : ((r.1 : ℝ) + 1 / 2) / (2 * (m.natAbs : ℝ)) < 1 / 2 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    rw [abs_lt]; dsimp [c_r]; constructor <;> linarith
  have hy_pos : 0 < 1 - c_r ^ 2 - lam_box := by
    have : c_r ^ 2 < 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg c_r, hcr_abs]
    linarith
  have hcoord1 := bdyTwistCollarMap_core_meet_G_coord1 hsgn
  obtain ⟨h20, h30⟩ := (bdyTwistCollarMap_core_meet_G_iff hsgn 1 0 1 zero_lt_one).mpr ⟨rfl, rfl⟩
  -- Local formula of `collarTwistMap m lam_box (0, p 0, p 1, 0)` near `p_r`!
  let F_loc : Euc 2 → Euc4 := fun p =>
    let u1 := (p 0 - c_r) / w_x
    let u2 := (1 - p 0 ^ 2 - p 1) / lam_box
    WithLp.toLp 2 ![lam_box * bdyTwistP sgn u1 u2 0, p 0,
      1 - p 0 ^ 2 - lam_box * bdyTwistP sgn u1 u2 1,
      lam_box * bdyTwistP sgn u1 u2 2]
  have hFloc_ev : (fun p : Euc 2 => collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) =ᶠ[𝓝 p_r] F_loc := by
    have hopen : IsOpen {p : Euc 2 | 0 < p 1 ∧ |p 0 - c_r| < w_x / 2} :=
      (isOpen_lt continuous_const (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous).inter
        (isOpen_lt (((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.sub continuous_const).abs) continuous_const)
    have hpr_mem : p_r ∈ {p : Euc 2 | 0 < p 1 ∧ |p 0 - c_r| < w_x / 2} := by
      refine ⟨by simpa [p_r] using hy_pos, ?_⟩
      simpa [p_r, sub_self, abs_zero] using half_pos hwx_pos
    filter_upwards [hopen.mem_nhds hpr_mem] with p hp
    unfold collarTwistMap; rw [if_pos (by simpa using hp.1)]
    have harg : (WithLp.toLp 2 ![(WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1,
        1 - (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 1 ^ 2 - (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 2,
        (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 0, (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) 3] : Euc4) =
        WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0] := by ext i; fin_cases i <;> simp
    rw [harg]
    have hmt := multiBdyTwist4D_slot_core_eq_wm hm (lam_box := lam_box) (x := p 0) (y := 1 - p 0 ^ 2 - p 1) r
      (by simpa [c_r, w_x] using hp.2)
    have hmt' : multiBdyTwist4D m lam_box (WithLp.toLp 2 ![p 0, 1 - p 0 ^ 2 - p 1, (0 : ℝ), 0]) =
        WithLp.toLp 2 ![c_r + w_x * (bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0])) 0,
          lam_box * (bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0])) 1,
          lam_box * (bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0])) 2,
          lam_box * (bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0])) 3] := hmt
    have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0]) =
        WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0] := by
      ext i; fin_cases i <;> simp [bdyTwistPreRot]
    have hcol_eq : bdyTwistCollarMap sgn 1 (WithLp.toLp 2 ![(p 0 - c_r) / w_x, (1 - p 0 ^ 2 - p 1) / lam_box, (0 : ℝ), 0]) =
        WithLp.toLp 2 ![(p 0 - c_r) / w_x,
          bdyTwistP sgn ((p 0 - c_r) / w_x) ((1 - p 0 ^ 2 - p 1) / lam_box) 0,
          bdyTwistP sgn ((p 0 - c_r) / w_x) ((1 - p 0 ^ 2 - p 1) / lam_box) 1,
          bdyTwistP sgn ((p 0 - c_r) / w_x) ((1 - p 0 ^ 2 - p 1) / lam_box) 2] := by
      rw [bdyTwistCollarMap, hpre]; ext i; fin_cases i <;> simp [bdyTwistFramed4D]
    have hx_id : c_r + w_x * ((p 0 - c_r) / w_x) = p 0 := by rw [mul_div_cancel₀ _ hwx_pos.ne']; ring
    rw [hmt', hcol_eq]
    ext k; fin_cases k <;> simp [topBoxToParab, F_loc, hx_id]
  have hval_eq : collarTwistMap m lam_box (WithLp.toLp 2 ![(0 : ℝ), p_r 0, p_r 1, 0]) = parabSheetG q_r := by
    rw [hFloc_ev.eq_of_nhds]
    have h1 : (p_r 0 - c_r) / w_x = 0 := by simp [p_r]
    have h2 : (1 - p_r 0 ^ 2 - p_r 1) / lam_box = 1 := by
      simp only [p_r, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
      have : 1 - c_r ^ 2 - (1 - c_r ^ 2 - lam_box) = lam_box := by ring
      rw [this, div_self hlam0.ne']
    have hP0 : bdyTwistP sgn 0 1 0 = 1 := by
      have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        ext i; fin_cases i <;> simp [bdyTwistPreRot]
      simpa [bdyTwistCollarMap, hpre, bdyTwistFramed4D] using hcoord1
    have hP1 : bdyTwistP sgn 0 1 1 = 0 := by
      have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        ext i; fin_cases i <;> simp [bdyTwistPreRot]
      simpa [bdyTwistCollarMap, hpre, bdyTwistFramed4D] using h20
    have hP2 : bdyTwistP sgn 0 1 2 = 0 := by
      have hpre : bdyTwistPreRot sgn (WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0]) = WithLp.toLp 2 ![(0 : ℝ), 1, 0, 0] := by
        ext i; fin_cases i <;> simp [bdyTwistPreRot]
      simpa [bdyTwistCollarMap, hpre, bdyTwistFramed4D] using h30
    dsimp only [F_loc]
    rw [h1, h2, hP0, hP1, hP2]
    ext k; fin_cases k <;> simp [p_r, q_r, parabSheetG]
  refine ⟨hval_eq, ?_⟩
  rw [hFloc_ev.fderiv_eq]
  -- Compute tangent vectors of `parabSheetG` at `q_r` and directional derivatives of `F_loc` at `p_r`!
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  have hG_diff : DifferentiableAt ℝ parabSheetG q_r := parabSheetG_contDiff.differentiable (by simp) q_r
  have hG_e0 : fderiv ℝ parabSheetG q_r e0 = WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] := by
    have hl : HasDerivAt (fun τ : ℝ => q_r + τ • e0) e0 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q_r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e0)
    have h0' : q_r + (0 : ℝ) • e0 = q_r := by simp
    have hfd := hG_diff.hasFDerivAt; rw [← h0'] at hfd
    have hc := hfd.comp_hasDerivAt 0 hl; rw [h0'] at hc
    have htot : HasDerivAt (fun τ : ℝ => parabSheetG (q_r + τ • e0)) (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]) 0 := by
      have hEq : (fun τ : ℝ => parabSheetG (q_r + τ • e0)) = fun τ => parabSheetG q_r + τ • WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] := by
        funext τ; ext k; fin_cases k <;> simp [parabSheetG, q_r, e0, EuclideanSpace.single]
      rw [hEq]; simpa using (hasDerivAt_const (0 : ℝ) (parabSheetG q_r)).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0]))
    exact hc.unique htot
  have hG_e1 : fderiv ℝ parabSheetG q_r e1 = WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0] := by
    have hl : HasDerivAt (fun τ : ℝ => q_r + τ • e1) e1 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) q_r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const e1)
    have h0' : q_r + (0 : ℝ) • e1 = q_r := by simp
    have hfd := hG_diff.hasFDerivAt; rw [← h0'] at hfd
    have hc := hfd.comp_hasDerivAt 0 hl; rw [h0'] at hc
    have htot : HasDerivAt (fun τ : ℝ => parabSheetG (q_r + τ • e1)) (WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0]) 0 := by
      have hEq : (fun τ : ℝ => parabSheetG (q_r + τ • e1)) =
          fun τ => parabSheetG q_r + τ • WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0] + (τ ^ 2) • WithLp.toLp 2 ![(0 : ℝ), 0, -1, 0] := by
        funext τ; ext k; fin_cases k <;> simp [parabSheetG, q_r, e1, EuclideanSpace.single] <;> ring
      rw [hEq]
      have h1 := ((hasDerivAt_const (0 : ℝ) (parabSheetG q_r)).fun_add
        ((hasDerivAt_id (0 : ℝ)).smul_const (WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0]))).fun_add
        ((hasDerivAt_pow 2 (0 : ℝ)).smul_const (WithLp.toLp 2 ![(0 : ℝ), 0, -1, 0]))
      simpa using h1
    exact hc.unique htot
  -- Compute `(fderiv F_loc p_r v) 2 + 2 * c_r * (fderiv F_loc p_r v) 1` and `(fderiv F_loc p_r v) 3` along `e1` and `(w_x, -2 * c_r * w_x)`!
  have hFloc_cd : ContDiff ℝ ∞ F_loc := by
    have hp0 : ContDiff ℝ ∞ (fun p : Euc 2 => p 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun p : Euc 2 => p 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    have hu1 : ContDiff ℝ ∞ (fun p : Euc 2 => (p 0 - c_r) / w_x) := (hp0.sub contDiff_const).div_const w_x
    have hu2 : ContDiff ℝ ∞ (fun p : Euc 2 => (1 - p 0 ^ 2 - p 1) / lam_box) :=
      ((contDiff_const.sub (hp0.pow 2)).sub hp1).div_const lam_box
    have hP_cd : ContDiff ℝ ∞ (fun p : Euc 2 => bdyTwistP sgn ((p 0 - c_r) / w_x) ((1 - p 0 ^ 2 - p 1) / lam_box)) :=
      (bdyTwistP_contDiff sgn).comp (hu1.prodMk hu2)
    refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
    fin_cases k
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).contDiff.comp hP_cd)
    · exact hp0
    · exact (contDiff_const.sub (hp0.pow 2)).sub (contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).contDiff.comp hP_cd))
    · exact contDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.comp hP_cd)
  have hFloc_diff : DifferentiableAt ℝ F_loc p_r := hFloc_cd.differentiable (by simp) p_r
  let d : ℝ := deriv Real.smoothTransition (1 / 2)
  have hd_pos : 0 < d := deriv_smoothTransition_pos (by norm_num) (by norm_num)
  have hθ0 : bdyTwistAngle sgn 0 = sgn * Real.pi := by
    unfold bdyTwistAngle; norm_num [smoothTransition_half_wm]; ring
  have hcos0 : Real.cos (bdyTwistAngle sgn 0) = -1 := by
    rw [hθ0]; rcases hsgn with h | h <;> rw [h] <;> simp [Real.cos_pi]
  have hsin0 : Real.sin (bdyTwistAngle sgn 0) = 0 := by
    rw [hθ0]; rcases hsgn with h | h <;> rw [h] <;> simp [Real.sin_pi]
  have hb1 : bdyTwistB 1 = 1 / 2 := by unfold bdyTwistB; norm_num [smoothTransition_half_wm]
  -- Direction 1: `v_y := -lam_box • e1` moves `u1 = 0`, `u2 = 1 + τ`!
  let v_y : Euc 2 := (-lam_box) • e1
  have hvy_2 : (fderiv ℝ F_loc p_r v_y) 2 = -2 * lam_box * d := by
    have hl : HasDerivAt (fun τ : ℝ => p_r + τ • v_y) v_y 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p_r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v_y)
    have h0' : p_r + (0 : ℝ) • v_y = p_r := by simp
    have hfd := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 4)).hasFDerivAt.comp p_r hFloc_diff.hasFDerivAt
    rw [← h0'] at hfd
    have hc : HasDerivAt (fun τ : ℝ => F_loc (p_r + τ • v_y) 2) ((fderiv ℝ F_loc p_r v_y) 2) 0 := by
      have h := hfd.comp_hasDerivAt 0 hl; rw [h0'] at h; exact h
    have hEq_f : (fun τ : ℝ => F_loc (p_r + τ • v_y) 2) =
        fun τ => 1 - c_r ^ 2 - lam_box * ((1 + τ) * (2 * Real.smoothTransition (1 / 2 + τ) - 1)) := by
      funext τ
      have hp0 : (p_r + τ • v_y) 0 = c_r := by simp [p_r, v_y, e1, EuclideanSpace.single]
      have hp1 : (p_r + τ • v_y) 1 = 1 - c_r ^ 2 - lam_box - τ * lam_box := by
        simp [p_r, v_y, e1, EuclideanSpace.single]; ring
      have hu1 : ((p_r + τ • v_y) 0 - c_r) / w_x = 0 := by rw [hp0, sub_self, zero_div]
      have hu2 : (1 - (p_r + τ • v_y) 0 ^ 2 - (p_r + τ • v_y) 1) / lam_box = 1 + τ := by
        rw [hp0, hp1]
        have hnum : 1 - c_r ^ 2 - (1 - c_r ^ 2 - lam_box - τ * lam_box) = lam_box * (1 + τ) := by ring
        rw [hnum, mul_div_cancel_left₀ _ hlam0.ne']
      dsimp only [F_loc]
      rw [hu1, hu2, hp0]
      simp only [bdyTwistP, bdyTwistB, hcos0, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons]
      have harg : (1 + τ) - 1 / 2 = 1 / 2 + τ := by ring
      rw [harg]; ring
    have hst_hd : HasDerivAt (fun τ : ℝ => Real.smoothTransition (1 / 2 + τ)) d 0 := by
      have harg : HasDerivAt (fun τ : ℝ => (1 / 2 : ℝ) + τ) 1 0 := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 / 2 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      have h1 : HasDerivAt Real.smoothTransition d ((1 / 2 : ℝ) + (0 : ℝ)) := by
        rw [add_zero]; exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 / 2)).hasDerivAt
      have h2 : HasDerivAt (fun τ : ℝ => Real.smoothTransition ((1 / 2 : ℝ) + τ)) (d * 1) 0 := h1.comp (0 : ℝ) harg
      rwa [mul_one] at h2
    have hprod_hd : HasDerivAt (fun τ : ℝ => (1 + τ) * (2 * Real.smoothTransition (1 / 2 + τ) - 1)) (2 * d) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => (1 + τ) * (2 * Real.smoothTransition (1 / 2 + τ) - 1))
          ((0 + 1) * (2 * Real.smoothTransition (1 / 2 + 0) - 1) + (1 + 0) * (2 * d)) 0 :=
        ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))).fun_mul
          ((hst_hd.const_mul 2).sub_const 1)
      convert h1 using 1
      have h12 : (1 / 2 : ℝ) + 0 = 1 / 2 := add_zero _
      rw [h12, smoothTransition_half_wm]; ring
    have htot : HasDerivAt (fun τ : ℝ => 1 - c_r ^ 2 - lam_box * ((1 + τ) * (2 * Real.smoothTransition (1 / 2 + τ) - 1)))
        (-2 * lam_box * d) 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 - c_r ^ 2)).fun_sub (hprod_hd.const_mul lam_box)
      convert h1 using 1; ring
    rw [hEq_f] at hc
    exact hc.unique htot
  have hvy_1 : (fderiv ℝ F_loc p_r v_y) 1 = 0 := by
    have hcol := ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).hasFDerivAt.comp p_r hFloc_diff.hasFDerivAt).fderiv
    have h1 : (fderiv ℝ F_loc p_r v_y) 1 = fderiv ℝ (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)) p_r v_y :=
      (congrArg (fun L : Euc 2 →L[ℝ] ℝ => L v_y) hcol).symm
    rw [h1, ContinuousLinearMap.fderiv]; simp [v_y, e1, EuclideanSpace.single]
  have hvy_3 : (fderiv ℝ F_loc p_r v_y) 3 = 0 := by
    have hl : HasDerivAt (fun τ : ℝ => p_r + τ • v_y) v_y 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p_r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v_y)
    have h0' : p_r + (0 : ℝ) • v_y = p_r := by simp
    have hfd := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp p_r hFloc_diff.hasFDerivAt
    rw [← h0'] at hfd
    have hc : HasDerivAt (fun τ : ℝ => F_loc (p_r + τ • v_y) 3) ((fderiv ℝ F_loc p_r v_y) 3) 0 := by
      have h := hfd.comp_hasDerivAt 0 hl; rw [h0'] at h; exact h
    have hEq_f : (fun τ : ℝ => F_loc (p_r + τ • v_y) 3) = fun _ => (0 : ℝ) := by
      funext τ
      have hu1 : ((p_r + τ • v_y) 0 - c_r) / w_x = 0 := by simp [p_r, v_y, e1, EuclideanSpace.single]
      dsimp only [F_loc]; rw [hu1]; simp [bdyTwistP, hsin0]
    rw [hEq_f] at hc; exact hc.unique (hasDerivAt_const (0 : ℝ) (0 : ℝ))
  -- Direction 2: `v_x := WithLp.toLp 2 ![w_x, -2 * c_r * w_x]` moves `u1 = τ`, `u2 = 1 - τ² w_x² / lam_box`!
  let v_x : Euc 2 := WithLp.toLp 2 ![w_x, -2 * c_r * w_x]
  have hvx_3 : (fderiv ℝ F_loc p_r v_x) 3 = -2 * lam_box * sgn * Real.pi * d := by
    have hl : HasDerivAt (fun τ : ℝ => p_r + τ • v_x) v_x 0 := by
      simpa using (hasDerivAt_const (0 : ℝ) p_r).fun_add ((hasDerivAt_id (0 : ℝ)).smul_const v_x)
    have h0' : p_r + (0 : ℝ) • v_x = p_r := by simp
    have hfd := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 4)).hasFDerivAt.comp p_r hFloc_diff.hasFDerivAt
    rw [← h0'] at hfd
    have hc : HasDerivAt (fun τ : ℝ => F_loc (p_r + τ • v_x) 3) ((fderiv ℝ F_loc p_r v_x) 3) 0 := by
      have h := hfd.comp_hasDerivAt 0 hl; rw [h0'] at h; exact h
    let u2_f : ℝ → ℝ := fun τ => 1 - τ ^ 2 * w_x ^ 2 / lam_box
    have hEq_f : (fun τ : ℝ => F_loc (p_r + τ • v_x) 3) =
        fun τ => lam_box * (u2_f τ * (1 - bdyTwistB (u2_f τ)) * Real.sin (bdyTwistAngle sgn τ)) := by
      funext τ
      have hu1 : ((p_r + τ • v_x) 0 - c_r) / w_x = τ := by
        simp only [p_r, v_x, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, add_sub_cancel_left]
        exact mul_div_cancel_right₀ τ hwx_pos.ne'
      have hu2 : (1 - (p_r + τ • v_x) 0 ^ 2 - (p_r + τ • v_x) 1) / lam_box = u2_f τ := by
        simp only [p_r, v_x, u2_f, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons]
        field_simp [hlam0.ne']; ring
      dsimp only [F_loc]; rw [hu1, hu2]; simp [bdyTwistP]
    have hθ_hd : HasDerivAt (bdyTwistAngle sgn) (sgn * 4 * Real.pi * d) 0 := by
      have harg : HasDerivAt (fun τ : ℝ => 2 * τ + 1 / 2) 2 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).const_mul 2).add_const (1 / 2 : ℝ)
      have hst : HasDerivAt Real.smoothTransition d (2 * (0 : ℝ) + 1 / 2) := by
        have : 2 * (0 : ℝ) + 1 / 2 = 1 / 2 := by norm_num
        rw [this]; exact ((Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).differentiable (by simp) (1 / 2)).hasDerivAt
      have h1 := (hst.comp (0 : ℝ) harg).const_mul (sgn * (2 * Real.pi))
      have hfun : (fun y : ℝ => sgn * (2 * Real.pi) * (Real.smoothTransition ∘ fun τ : ℝ => 2 * τ + 1 / 2) y) = bdyTwistAngle sgn := by
        funext y; rfl
      rw [hfun] at h1
      convert h1 using 1; ring
    have hsin_hd : HasDerivAt (fun τ : ℝ => Real.sin (bdyTwistAngle sgn τ)) (-sgn * 4 * Real.pi * d) 0 := by
      have h1 : HasDerivAt (fun τ : ℝ => Real.sin (bdyTwistAngle sgn τ))
          (Real.cos (bdyTwistAngle sgn 0) * (sgn * 4 * Real.pi * d)) 0 :=
        (Real.hasDerivAt_sin (bdyTwistAngle sgn 0)).comp (0 : ℝ) hθ_hd
      rw [hcos0] at h1; convert h1 using 1; ring
    have hu2_hd : HasDerivAt u2_f 0 0 := by
      have h1 := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub (((hasDerivAt_pow 2 (0 : ℝ)).mul_const (w_x ^ 2)).div_const lam_box)
      convert h1 using 1; simp
    have hfac_hd : HasDerivAt (fun τ : ℝ => u2_f τ * (1 - bdyTwistB (u2_f τ))) 0 0 := by
      have hb_cd : ContDiff ℝ ∞ bdyTwistB :=
        (Real.smoothTransition.contDiff (n := (⊤ : ℕ∞))).comp (contDiff_id.sub contDiff_const)
      have hb_diff : DifferentiableAt ℝ bdyTwistB (u2_f 0) := hb_cd.differentiable (by simp) _
      have hb_comp : HasDerivAt (fun τ : ℝ => bdyTwistB (u2_f τ)) (deriv bdyTwistB (u2_f 0) * 0) 0 :=
        hb_diff.hasDerivAt.comp (0 : ℝ) hu2_hd
      have h1 := hu2_hd.fun_mul ((hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_sub hb_comp)
      convert h1 using 1; simp
    have htot : HasDerivAt (fun τ : ℝ => lam_box * (u2_f τ * (1 - bdyTwistB (u2_f τ)) * Real.sin (bdyTwistAngle sgn τ)))
        (-2 * lam_box * sgn * Real.pi * d) 0 := by
      have h1 := (hfac_hd.fun_mul hsin_hd).const_mul lam_box
      have hu20 : u2_f 0 = 1 := by simp [u2_f]
      rw [hu20, hb1, hsin0] at h1
      convert h1 using 1; ring
    rw [hEq_f] at hc; exact hc.unique htot
  -- Now prove span = ⊤ by explicit linear combination of `e0, e1` (for `parabSheetG`) and `v_y, v_x` (for `F_loc`)!
  rw [eq_top_iff]; intro w _
  let w_x3 := (fderiv ℝ F_loc p_r v_x) 3
  have hwx3_ne : w_x3 ≠ 0 := by
    dsimp [w_x3]; rw [hvx_3]
    have hsgn_ne : sgn ≠ 0 := by rcases hsgn with h | h <;> simp [h]
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hlam0.ne') hsgn_ne) Real.pi_ne_zero) hd_pos.ne'
  let α_x : ℝ := w 3 / w_x3
  let rem1 : Euc4 := w - α_x • fderiv ℝ F_loc p_r v_x
  let w_y2 := (fderiv ℝ F_loc p_r v_y) 2
  have hwy2_ne : w_y2 ≠ 0 := by
    dsimp [w_y2]; rw [hvy_2]
    exact mul_ne_zero (mul_ne_zero (by norm_num) hlam0.ne') hd_pos.ne'
  let α_y : ℝ := (rem1 2 + 2 * c_r * rem1 1) / w_y2
  let rem2 : Euc4 := rem1 - α_y • fderiv ℝ F_loc p_r v_y
  have hrem2_3 : rem2 3 = 0 := by
    simp only [rem2, rem1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvy_3, mul_zero, sub_zero]
    dsimp [α_x]; rw [div_mul_cancel₀ _ hwx3_ne, sub_self]
  have hrem2_2 : rem2 2 = -2 * c_r * rem2 1 := by
    simp only [rem2, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, hvy_1, mul_zero, sub_zero]
    dsimp [α_y, w_y2]; rw [div_mul_cancel₀ _ hwy2_ne]; ring
  have hdecomp : fderiv ℝ F_loc p_r (α_x • v_x + α_y • v_y) +
      fderiv ℝ parabSheetG q_r (rem2 0 • e0 + rem2 1 • e1) = w := by
    have hL : fderiv ℝ F_loc p_r (α_x • v_x + α_y • v_y) =
        α_x • fderiv ℝ F_loc p_r v_x + α_y • fderiv ℝ F_loc p_r v_y := by
      rw [map_add, map_smul, map_smul]
    have hR : fderiv ℝ parabSheetG q_r (rem2 0 • e0 + rem2 1 • e1) =
        rem2 0 • fderiv ℝ parabSheetG q_r e0 + rem2 1 • fderiv ℝ parabSheetG q_r e1 := by
      rw [map_add, map_smul, map_smul]
    rw [hL, hR, hG_e0, hG_e1]
    ext k; fin_cases k
    · change (α_x • fderiv ℝ F_loc p_r v_x + α_y • fderiv ℝ F_loc p_r v_y +
          (rem2 0 • WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] + rem2 1 • WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0])) 0 = w 0
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, mul_one, mul_zero, add_zero]
      simp only [rem2, rem1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · change (α_x • fderiv ℝ F_loc p_r v_x + α_y • fderiv ℝ F_loc p_r v_y +
          (rem2 0 • WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] + rem2 1 • WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0])) 1 = w 1
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons, mul_zero, zero_add, mul_one]
      simp only [rem2, rem1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · change (α_x • fderiv ℝ F_loc p_r v_x + α_y • fderiv ℝ F_loc p_r v_y +
          (rem2 0 • WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] + rem2 1 • WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0])) 2 = w 2
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons, mul_zero, zero_add]
      have h1 : rem2 1 * (-2 * c_r) = rem2 2 := by linarith only [hrem2_2]
      rw [h1]
      simp only [rem2, rem1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul]; ring
    · change (α_x • fderiv ℝ F_loc p_r v_x + α_y • fderiv ℝ F_loc p_r v_y +
          (rem2 0 • WithLp.toLp 2 ![(1 : ℝ), 0, 0, 0] + rem2 1 • WithLp.toLp 2 ![(0 : ℝ), 1, -2 * c_r, 0])) 3 = w 3
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, WithLp.ofLp_toLp,
        Matrix.cons_val_three, Matrix.tail_cons, Matrix.head_cons, mul_zero, add_zero]
      have h3 := hrem2_3
      simp only [rem2, rem1, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul] at h3; linarith only [h3]
  rw [← hdecomp]
  exact Submodule.add_mem_sup ⟨α_x • v_x + α_y • v_y, rfl⟩ ⟨rem2 0 • e0 + rem2 1 • e1, rfl⟩

set_option maxHeartbeats 800000 in
/-- **Sequential-Compactness Envelope Lemma (`exists_env_thickening_for_whitney_move`)**:
Given a `C^∞` immersion `Ψ_W` on `Metric.thickening r_W parabLens4D` (`= Φ_col ∘ topTwistDiffeo m` on
`Metric.thickening r_top parabLensBdry4D`), finite external transverse hits `(j_k, p_k, y_k)` with
open balls `(r_loc_k, r_yk)`, finite self-double points `(a_r, b_r)` with open balls `(r_ar, r_br)`,
and closed `K_disj` disjoint from `wCore '' parabLens2D`, produces `ρ_env ∈ (0, r_W / 2]` such that
on `U_env := Metric.thickening ρ_env parabLens4D`:
1. `Ψ_W '' U_env` is disjoint from `K_disj`,
2. `Ψ_W z = Φ_col (parabSheetF q)` for `z ∈ U_env, q ∈ K_F` forces `z = parabSheetF q`,
3. `Ψ_W z = extSurf j y` for `z ∈ U_env, y ∈ extDom j` forces `(z, y)` inside one of the external balls,
4. `Ψ_W z₁ = Ψ_W z₂` for `z₁, z₂ ∈ U_env, z₁ ≠ z₂` forces `(z₁, z₂)` inside one of the self-double-point ball pairs! -/
theorem exists_env_thickening_for_whitney_move
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {m : ℤ} {ρ_c r_W r_top : ℝ} (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4)
    (hrW : 0 < r_W) (hrtop : 0 < r_top) (hrtop_le : r_top ≤ r_W) (hrtop_lt : r_top < ρ_c / 4)
    {Φ_col Ψ_W : Euc4 → M}
    (hΦ_inj : Set.InjOn Φ_col (Metric.thickening ρ_c parabLensBdry4D))
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Ψ_W (Metric.thickening r_W parabLens4D))
    (hΨ_bij : ∀ z ∈ Metric.thickening r_W parabLens4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Ψ_W z) ∘ Ψ_W) z))
    (hΨ_eq_top : ∀ z ∈ Metric.thickening r_top parabLensBdry4D, Ψ_W z = Φ_col (topTwistDiffeo m z))
    {K_disj : Set M} (hKdisj_cl : IsClosed K_disj)
    (hKdisj_W : ∀ p ∈ parabLens2D, Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ∉ K_disj)
    (hF_disj_int : ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_top / 8 → |q 1| ≤ r_top / 8 →
      Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) ≠ Φ_col (parabSheetF q))
    {N_ext m_ext m_dp : ℕ}
    {extSurf : Fin N_ext → Euc 2 → M} (hext_sm : ∀ j, ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (extSurf j))
    {extDom : Fin N_ext → Set (Euc 2)} (hext_cpt : ∀ j, IsCompact (extDom j))
    {j_ext : Fin m_ext → Fin N_ext} {p_ext y_ext : Fin m_ext → Euc 2}
    {r_loc_ext r_y_ext : Fin m_ext → ℝ}
    (hrle_pos : ∀ k, 0 < r_loc_ext k) (hrye_pos : ∀ k, 0 < r_y_ext k)
    (hext_cover : ∀ j, ∀ p ∈ parabLens2D, ∀ y ∈ extDom j,
      Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = extSurf j y →
      ∃ k : Fin m_ext, j_ext k = j ∧ p = p_ext k ∧ y = y_ext k)
    {a_dp b_dp : Fin m_dp → Euc 2} {r_a r_b : Fin m_dp → ℝ}
    (hra_pos : ∀ r, 0 < r_a r) (hrb_pos : ∀ r, 0 < r_b r)
    (hdp_cover : ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D, p ≠ q →
      Ψ_W (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) = Ψ_W (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) →
      ∃ r : Fin m_dp, (p = a_dp r ∧ q = b_dp r) ∨ (p = b_dp r ∧ q = a_dp r)) :
    ∃ ρ_env : ℝ, 0 < ρ_env ∧ ρ_env ≤ r_W / 2 ∧
      Disjoint (Ψ_W '' Metric.thickening ρ_env parabLens4D) K_disj ∧
      (∀ z ∈ Metric.thickening ρ_env parabLens4D, ∀ q : Euc 2, |q 0| ≤ 1 + r_top / 8 → |q 1| ≤ r_top / 8 →
        Ψ_W z = Φ_col (parabSheetF q) → z = parabSheetF q) ∧
      (∀ j, ∀ z ∈ Metric.thickening ρ_env parabLens4D, ∀ y ∈ extDom j, Ψ_W z = extSurf j y →
        ∃ k : Fin m_ext, j_ext k = j ∧
          z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
          y ∈ Metric.ball (y_ext k) (r_y_ext k)) ∧
      (∀ z₁ ∈ Metric.thickening ρ_env parabLens4D, ∀ z₂ ∈ Metric.thickening ρ_env parabLens4D,
        z₁ ≠ z₂ → Ψ_W z₁ = Ψ_W z₂ →
        ∃ r : Fin m_dp,
          (z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) ∧
           z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r)) ∨
          (z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r) ∧
           z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r))) := by
  classical
  have hPL4_cpt : IsCompact parabLens4D := by
    have hEq : parabLens4D = (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) '' parabLens2D := by
      ext z; constructor
      · rintro ⟨h0, h3, h1, h2a, h2b⟩
        refine ⟨WithLp.toLp 2 ![z 1, z 2], ⟨h1, h2a, h2b⟩, ?_⟩
        ext k; fin_cases k <;> simp [h0, h3]
      · rintro ⟨p, ⟨h1, h2a, h2b⟩, rfl⟩; exact ⟨rfl, rfl, h1, h2a, h2b⟩
    rw [hEq]
    refine isCompact_parabLens2D.image ?_
    have hcd : ContDiff ℝ ∞ (fun p : Euc 2 => WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) := by
      refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun k => ?_)
      fin_cases k
      · exact contDiff_const
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
      · exact (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
      · exact contDiff_const
    exact hcd.continuous
  -- Helper: any sequence `zn ∈ thickening (min (r_W/2) (1/(n+1))) parabLens4D` with `zn ∘ φ → z*` has `z* ∈ parabLens4D`!
  have hlim_in_PL4 : ∀ (zn : ℕ → Euc4) (zstar : Euc4) (φ : ℕ → ℕ), StrictMono φ →
      (∀ n : ℕ, zn n ∈ Metric.thickening (min (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D) →
      Tendsto (zn ∘ φ) atTop (𝓝 zstar) → zstar ∈ parabLens4D := by
    intro zn zstar φ hφ hzn hlim
    by_contra hnot
    obtain ⟨δ, hδ_pos, hδ_disj⟩ := Metric.isOpen_iff.mp hPL4_cpt.isClosed.isOpen_compl zstar hnot
    have hev1 : ∀ᶠ k in atTop, dist (zn (φ k)) zstar < δ / 2 := (Metric.tendsto_nhds.mp hlim) (δ / 2) (half_pos hδ_pos)
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    obtain ⟨k, hk1, hk2⟩ := (hev1.and (eventually_ge_atTop N)).exists
    have hφk_ge : (N : ℝ) ≤ (φ k : ℝ) := by exact_mod_cast hk2.trans (hφ.id_le k)
    rcases Metric.mem_thickening_iff.mp (hzn (φ k)) with ⟨x, hxPL, hdx⟩
    have hdx_lt : dist (zn (φ k)) x < δ / 2 := by
      have h1 : min (r_W / 2) (1 / ((φ k : ℝ) + 1)) ≤ 1 / ((φ k : ℝ) + 1) := min_le_right _ _
      have h2 : 1 / ((φ k : ℝ) + 1) < δ / 2 := by
        rw [div_lt_div_iff₀ (by positivity) two_pos, one_mul]
        have hN' : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
        nlinarith [hN', hφk_ge, hδ_pos]
      linarith
    have hx_ball : x ∈ Metric.ball zstar δ := by
      rw [Metric.mem_ball, dist_comm]
      exact lt_of_le_of_lt (dist_triangle zstar (zn (φ k)) x) (by rw [dist_comm zstar]; linarith)
    exact hδ_disj hx_ball hxPL
  -- Condition 1: `ρ₁` for `Disjoint (Ψ_W '' thickening ρ₁ parabLens4D) K_disj`!
  have h1_ex : ∃ ρ₁ > 0, ρ₁ ≤ r_W / 2 ∧ Disjoint (Ψ_W '' Metric.thickening ρ₁ parabLens4D) K_disj := by
    have hsub : parabLens4D ⊆ Metric.thickening r_W parabLens4D ∩ Ψ_W ⁻¹' K_disjᶜ := fun z hz =>
      ⟨Metric.self_subset_thickening hrW parabLens4D hz, by
        have hEq : z = WithLp.toLp 2 ![(0 : ℝ), z 1, z 2, 0] := by ext k; fin_cases k <;> simp [hz.1, hz.2.1]
        rw [Set.mem_preimage, Set.mem_compl_iff, hEq]
        exact hKdisj_W (WithLp.toLp 2 ![z 1, z 2]) ⟨hz.2.2.1, hz.2.2.2.1, hz.2.2.2.2⟩⟩
    obtain ⟨ρ₁, hρ₁_pos, hρ₁_sub⟩ := hPL4_cpt.exists_thickening_subset_open
      (hΨ_sm.continuousOn.isOpen_inter_preimage Metric.isOpen_thickening hKdisj_cl.isOpen_compl) hsub
    refine ⟨min ρ₁ (r_W / 2), lt_min hρ₁_pos (half_pos hrW), min_le_right _ _, ?_⟩
    rw [Set.disjoint_left]; rintro _ ⟨z, hz, rfl⟩ hyK
    exact (hρ₁_sub (Metric.thickening_mono (min_le_left _ _) _ hz)).2 hyK
  obtain ⟨ρ₁, hρ₁_pos, hρ₁_le, hρ₁_disj⟩ := h1_ex
  -- Condition 2: `ρ₂` for `Ψ_W z = Φ_col (parabSheetF q) → z = parabSheetF q`!
  obtain ⟨ρ_inv, hρinv_pos, hρinv_le, htop_maps, htop_left, _⟩ :=
    topTwistDiffeo_inv_on_thickening m hρc0 hρc1
  let r_colF : ℝ := min r_top ρ_inv
  have hrcolF_pos : 0 < r_colF := lt_min hrtop hρinv_pos
  let K_F : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_top / 8 ∧ |q 1| ≤ r_top / 8}
  have hKF_cpt : IsCompact K_F := (isCompact_closedBall (0 : Euc 2) (2 + r_top)).of_isClosed_subset
    ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const))
    (fun q hq => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖q‖ ^ 2 = q 0 ^ 2 + q 1 ^ 2 := by rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h0 : q 0 ^ 2 ≤ (1 + r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0), hq.1, hrtop]
      have h1 : q 1 ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq.2, hrtop]
      nlinarith [norm_nonneg q, hrtop])
  have hKF_in_th : ∀ q ∈ K_F, parabSheetF q ∈ Metric.thickening r_top parabLensBdry4D := fun q hq => by
    let s_cl : ℝ := max (-1) (min 1 (q 0))
    have hscl_abs : |s_cl| ≤ 1 := abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
    have hscl_diff : |q 0 - s_cl| ≤ r_top / 8 := by
      rcases abs_le.mp hq.1 with ⟨hlo, hhi⟩
      by_cases h1 : q 0 ≤ -1
      · have : s_cl = -1 := by dsimp [s_cl]; rw [min_eq_right (by linarith), max_eq_left h1]
        rw [this, abs_of_nonpos (by linarith)]; linarith
      · by_cases h2 : 1 ≤ q 0
        · have : s_cl = 1 := by dsimp [s_cl]; rw [min_eq_left h2, max_eq_right (by norm_num)]
          rw [this, abs_of_nonneg (by linarith)]; linarith
        · push Not at h1 h2
          have : s_cl = q 0 := by dsimp [s_cl]; rw [min_eq_right h2.le, max_eq_right h1.le]
          rw [this, sub_self, abs_zero]; linarith
    refine Metric.mem_thickening_iff.mpr ⟨WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0], ⟨rfl, rfl, hscl_abs, Or.inl rfl⟩, ?_⟩
    rw [dist_eq_norm]
    have hsq : ‖parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]‖ ^ 2 =
        (q 0 - s_cl) ^ 2 + (q 0 ^ 2 - s_cl ^ 2) ^ 2 + q 1 ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]; simp [parabSheetF, Real.norm_eq_abs, sq_abs]
    have hsum : |q 0 + s_cl| ≤ 3 := (abs_add_le (q 0) s_cl).trans (by linarith [hq.1, hscl_abs, hrtop_lt, hρc1])
    have hsqd : |q 0 ^ 2 - s_cl ^ 2| ≤ 3 * (r_top / 8) := by
      rw [show q 0 ^ 2 - s_cl ^ 2 = (q 0 + s_cl) * (q 0 - s_cl) by ring, abs_mul]
      exact mul_le_mul hsum hscl_diff (abs_nonneg _) (by norm_num)
    have h0' : (q 0 - s_cl) ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 - s_cl), hscl_diff, hrtop]
    have h1' : (q 0 ^ 2 - s_cl ^ 2) ^ 2 ≤ (3 * (r_top / 8)) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0 ^ 2 - s_cl ^ 2), hsqd, hrtop]
    have h2' : q 1 ^ 2 ≤ (r_top / 8) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 1), hq.2, hrtop]
    nlinarith [norm_nonneg (parabSheetF q - WithLp.toLp 2 ![(0 : ℝ), s_cl, s_cl ^ 2 - 1, 0]), hrtop]
  have hF_eq_Ψ : ∀ q ∈ K_F, Φ_col (parabSheetF q) = Ψ_W (parabSheetF q) := fun q hq => by
    rw [hΨ_eq_top _ (hKF_in_th q hq)]
    have hq_eq : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    congr 1; rw [hq_eq]; exact (topTwistDiffeo_fixes_parabSheetF m (q 0) (q 1)).symm
  have h2_ex : ∃ ρ₂ > 0, ρ₂ ≤ r_W / 2 ∧
      ∀ z ∈ Metric.thickening ρ₂ parabLens4D, ∀ q ∈ K_F, Ψ_W z = Φ_col (parabSheetF q) → z = parabSheetF q := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ z q, z ∈ Metric.thickening (min (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D ∧
        q ∈ K_F ∧ Ψ_W z = Φ_col (parabSheetF q) ∧ z ≠ parabSheetF q := fun n => by
      obtain ⟨z, hz, q, hq, h1, h2⟩ :=
        hno (min (r_W / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hrW) (by positivity)) (min_le_left _ _)
      exact ⟨z, q, hz, hq, h1, h2⟩
    choose zn qn hzn hqn hEqn hnen using hseq
    have hcl_cpt : IsCompact (Metric.cthickening (r_W / 2) parabLens4D) := hPL4_cpt.cthickening
    have hpair_mem : ∀ n : ℕ, (zn n, qn n) ∈ Metric.cthickening (r_W / 2) parabLens4D ×ˢ K_F := fun n =>
      ⟨Metric.thickening_subset_cthickening (r_W / 2) parabLens4D
        (Metric.thickening_mono (min_le_left (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D (hzn n)), hqn n⟩
    obtain ⟨⟨zstar, qstar⟩, ⟨_, hqstar_KF⟩, φ, hφ, hlim⟩ :=
      (hcl_cpt.prod hKF_cpt).tendsto_subseq hpair_mem
    have hz_lim : Tendsto (zn ∘ φ) atTop (𝓝 zstar) := (continuous_fst.tendsto _).comp hlim
    have hq_lim : Tendsto (qn ∘ φ) atTop (𝓝 qstar) := (continuous_snd.tendsto _).comp hlim
    have hzstar_PL : zstar ∈ parabLens4D := hlim_in_PL4 zn zstar φ hφ hzn hz_lim
    have hF_lim : Tendsto (fun k => Φ_col (parabSheetF (qn (φ k)))) atTop (𝓝 (Φ_col (parabSheetF qstar))) := by
      have h1 : ∀ k, Φ_col (parabSheetF (qn (φ k))) = Ψ_W (parabSheetF (qn (φ k))) := fun k => hF_eq_Ψ _ (hqn (φ k))
      rw [show (fun k => Φ_col (parabSheetF (qn (φ k)))) = fun k => Ψ_W (parabSheetF (qn (φ k))) from funext h1, hF_eq_Ψ qstar hqstar_KF]
      have hbdry_sub : parabLensBdry4D ⊆ parabLens4D := fun x hx => by
        have hx1sq : x 1 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith only [abs_nonneg (x 1), hx.2.2.1]
        exact ⟨hx.1, hx.2.1, hx.2.2.1,
          hx.2.2.2.elim (fun h => h.symm.le) (fun h => by linarith only [h, hx1sq]),
          hx.2.2.2.elim (fun h => by linarith only [h, hx1sq]) (fun h => h.le)⟩
      have hth_q : parabSheetF qstar ∈ Metric.thickening r_W parabLens4D :=
        Metric.thickening_mono hrtop_le _ (Metric.thickening_subset_of_subset r_top hbdry_sub
          (hKF_in_th qstar hqstar_KF))
      exact ((hΨ_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds hth_q)).comp
        parabSheetF_contDiff.continuous.continuousAt).tendsto.comp hq_lim
    have hΨ_lim : Tendsto (fun k => Ψ_W (zn (φ k))) atTop (𝓝 (Ψ_W zstar)) :=
      (hΨ_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hrW parabLens4D hzstar_PL))).tendsto.comp hz_lim
    have hEq_star : Ψ_W zstar = Φ_col (parabSheetF qstar) :=
      tendsto_nhds_unique hΨ_lim (hF_lim.congr fun k => (hEqn (φ k)).symm)
    have hzstar_bdry : zstar ∈ parabLensBdry4D := by
      have hp_eq : zstar = WithLp.toLp 2 ![(0 : ℝ), zstar 1, zstar 2, 0] := by
        ext k; fin_cases k <;> simp [hzstar_PL.1, hzstar_PL.2.1]
      by_cases h1 : |zstar 1| < 1 ∧ zstar 1 ^ 2 - 1 < zstar 2 ∧ zstar 2 < 1 - zstar 1 ^ 2
      · exfalso
        exact hF_disj_int (WithLp.toLp 2 ![zstar 1, zstar 2]) h1 qstar hqstar_KF.1 hqstar_KF.2 (hp_eq ▸ hEq_star)
      · refine ⟨hzstar_PL.1, hzstar_PL.2.1, hzstar_PL.2.2.1, ?_⟩
        rcases eq_or_lt_of_le hzstar_PL.2.2.1 with h1e | h1lt
        · left; have hsq1 : zstar 1 ^ 2 = 1 := by rw [← sq_abs, h1e]; norm_num
          linarith [hzstar_PL.2.2.2.1, hzstar_PL.2.2.2.2]
        · rcases eq_or_lt_of_le hzstar_PL.2.2.2.1 with hbot | hbotlt
          · exact Or.inl hbot.symm
          · rcases eq_or_lt_of_le hzstar_PL.2.2.2.2 with htop | htoplt
            · exact Or.inr htop
            · exact absurd ⟨h1lt, hbotlt, htoplt⟩ h1
    have hev_col : ∀ᶠ k in atTop, zn (φ k) ∈ Metric.thickening r_colF parabLensBdry4D :=
      hz_lim.eventually (Metric.isOpen_thickening.mem_nhds (Metric.self_subset_thickening hrcolF_pos parabLensBdry4D hzstar_bdry))
    obtain ⟨k, hk⟩ := hev_col.exists
    have hzk_rtop : zn (φ k) ∈ Metric.thickening r_top parabLensBdry4D := Metric.thickening_mono (min_le_left _ _) _ hk
    have hzk_rinv : zn (φ k) ∈ Metric.thickening ρ_inv parabLensBdry4D := Metric.thickening_mono (min_le_right _ _) _ hk
    have htop_mem : topTwistDiffeo m (zn (φ k)) ∈ Metric.thickening ρ_c parabLensBdry4D := htop_maps ⟨_, hzk_rinv, rfl⟩
    have hFq_mem : parabSheetF (qn (φ k)) ∈ Metric.thickening ρ_c parabLensBdry4D :=
      Metric.thickening_mono (by linarith [hrtop_lt, hrtop]) _ (hKF_in_th _ (hqn (φ k)))
    have hΦ_eq : Φ_col (topTwistDiffeo m (zn (φ k))) = Φ_col (parabSheetF (qn (φ k))) := by
      rw [← hΨ_eq_top _ hzk_rtop]; exact hEqn (φ k)
    have htop_eq : topTwistDiffeo m (zn (φ k)) = parabSheetF (qn (φ k)) := hΦ_inj htop_mem hFq_mem hΦ_eq
    have hz_eq : zn (φ k) = parabSheetF (qn (φ k)) := by
      have h1 := congrArg (topTwistDiffeo (-m)) htop_eq
      rw [htop_left _ hzk_rinv] at h1
      have hq_eq : qn (φ k) = WithLp.toLp 2 ![(qn (φ k)) 0, (qn (φ k)) 1] := by ext i; fin_cases i <;> rfl
      rw [h1, hq_eq, topTwistDiffeo_fixes_parabSheetF]
    exact hnen (φ k) hz_eq
  obtain ⟨ρ₂, hρ₂_pos, hρ₂_le, hρ₂_F⟩ := h2_ex
  -- Condition 3: `ρ₃` for external intersections `extSurf j`!
  have h3_ex : ∃ ρ₃ > 0, ρ₃ ≤ r_W / 2 ∧
      ∀ j, ∀ z ∈ Metric.thickening ρ₃ parabLens4D, ∀ y ∈ extDom j, Ψ_W z = extSurf j y →
        ∃ k : Fin m_ext, j_ext k = j ∧
          z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) ∧
          y ∈ Metric.ball (y_ext k) (r_y_ext k) := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ j z y, z ∈ Metric.thickening (min (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D ∧
        y ∈ extDom j ∧ Ψ_W z = extSurf j y ∧
        ∀ k : Fin m_ext, j_ext k = j →
          z ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k) 0, (p_ext k) 1, 0]) (r_loc_ext k) →
          y ∉ Metric.ball (y_ext k) (r_y_ext k) := fun n => by
      obtain ⟨j, z, hz, y, hy, h1, h2⟩ :=
        hno (min (r_W / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hrW) (by positivity)) (min_le_left _ _)
      exact ⟨j, z, y, hz, hy, h1, h2⟩
    choose jn zn yn hzn hyn hEqn hbad using hseq
    -- Pigeonhole on finite `Fin N_ext`: one `j₀` occurs infinitely often!
    have hj_inf : ∃ j₀ : Fin N_ext, Set.Infinite {n : ℕ | jn n = j₀} := by
      by_contra hall; push Not at hall
      have hfin : (Set.univ : Set ℕ).Finite := by
        have hcov : (Set.univ : Set ℕ) = ⋃ j : Fin N_ext, {n : ℕ | jn n = j} := by ext n; simp
        rw [hcov]; exact Set.finite_iUnion hall
      exact Set.infinite_univ hfin
    obtain ⟨j₀, hj₀_inf⟩ := hj_inf
    have hgt : ∀ N : ℕ, ∃ n : ℕ, N < n ∧ jn n = j₀ := fun N => by
      by_contra hnone; push Not at hnone
      have hsub : {n : ℕ | jn n = j₀} ⊆ Set.Iic N := fun n hn => by
        by_contra hlt; exact hnone n (not_le.mp hlt) hn
      exact hj₀_inf ((Set.finite_Iic N).subset hsub)
    let ψ : ℕ → ℕ := Nat.rec (hgt 0).choose (fun _ prev => (hgt prev).choose)
    have hψ_mono : StrictMono ψ := strictMono_nat_of_lt_succ fun k => (hgt (ψ k)).choose_spec.1
    have hψ_mem : ∀ k, jn (ψ k) = j₀ := fun k => by
      cases k with
      | zero => exact (hgt 0).choose_spec.2
      | succ k => exact (hgt (ψ k)).choose_spec.2
    have hcl_cpt : IsCompact (Metric.cthickening (r_W / 2) parabLens4D) := hPL4_cpt.cthickening
    have hpair_mem : ∀ k : ℕ, (zn (ψ k), yn (ψ k)) ∈ Metric.cthickening (r_W / 2) parabLens4D ×ˢ extDom j₀ := fun k => by
      have hz1 : zn (ψ k) ∈ Metric.thickening (r_W / 2) parabLens4D :=
        Metric.thickening_mono (min_le_left (r_W / 2) (1 / (((ψ k : ℕ) : ℝ) + 1))) parabLens4D (hzn (ψ k))
      exact ⟨Metric.thickening_subset_cthickening (r_W / 2) parabLens4D hz1, (hψ_mem k) ▸ hyn (ψ k)⟩
    obtain ⟨⟨zstar, ystar⟩, ⟨_, hystar_dom⟩, φ, hφ, hlim⟩ :=
      (hcl_cpt.prod (hext_cpt j₀)).tendsto_subseq hpair_mem
    have hz_lim : Tendsto (zn ∘ (ψ ∘ φ)) atTop (𝓝 zstar) := (continuous_fst.tendsto _).comp hlim
    have hy_lim : Tendsto (yn ∘ (ψ ∘ φ)) atTop (𝓝 ystar) := (continuous_snd.tendsto _).comp hlim
    have hzstar_PL : zstar ∈ parabLens4D := hlim_in_PL4 zn zstar (ψ ∘ φ) (hψ_mono.comp hφ) hzn hz_lim
    have hΨ_lim : Tendsto (fun k => Ψ_W (zn (ψ (φ k)))) atTop (𝓝 (Ψ_W zstar)) :=
      (hΨ_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hrW parabLens4D hzstar_PL))).tendsto.comp hz_lim
    have hS_lim : Tendsto (fun k => extSurf j₀ (yn (ψ (φ k)))) atTop (𝓝 (extSurf j₀ ystar)) :=
      (hext_sm j₀).continuous.continuousAt.tendsto.comp hy_lim
    have hEq_star : Ψ_W zstar = extSurf j₀ ystar :=
      tendsto_nhds_unique hΨ_lim (hS_lim.congr fun k => by rw [← hψ_mem (φ k)]; exact (hEqn (ψ (φ k))).symm)
    have hz_eq_p : zstar = WithLp.toLp 2 ![(0 : ℝ), zstar 1, zstar 2, 0] := by
      ext k; fin_cases k <;> simp [hzstar_PL.1, hzstar_PL.2.1]
    obtain ⟨k₀, hjk₀, hp_eq, hy_eq⟩ := hext_cover j₀ (WithLp.toLp 2 ![zstar 1, zstar 2])
      ⟨hzstar_PL.2.2.1, hzstar_PL.2.2.2.1, hzstar_PL.2.2.2.2⟩ ystar hystar_dom (hz_eq_p ▸ hEq_star)
    have hzstar_eq : zstar = WithLp.toLp 2 ![(0 : ℝ), (p_ext k₀) 0, (p_ext k₀) 1, 0] := by
      rw [← hp_eq]; exact hz_eq_p
    have hev_z : ∀ᶠ k in atTop, zn (ψ (φ k)) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (p_ext k₀) 0, (p_ext k₀) 1, 0]) (r_loc_ext k₀) :=
      hz_lim.eventually (Metric.isOpen_ball.mem_nhds (hzstar_eq ▸ Metric.mem_ball_self (hrle_pos k₀)))
    have hev_y : ∀ᶠ k in atTop, yn (ψ (φ k)) ∈ Metric.ball (y_ext k₀) (r_y_ext k₀) :=
      hy_lim.eventually (Metric.isOpen_ball.mem_nhds (hy_eq ▸ Metric.mem_ball_self (hrye_pos k₀)))
    obtain ⟨k, hkz, hky⟩ := (hev_z.and hev_y).exists
    exact hbad (ψ (φ k)) k₀ (hjk₀.trans (hψ_mem (φ k)).symm) hkz hky
  obtain ⟨ρ₃, hρ₃_pos, hρ₃_le, hρ₃_ext⟩ := h3_ex
  -- Condition 4: `ρ₄` for self-double points of `Ψ_W`!
  have h4_ex : ∃ ρ₄ > 0, ρ₄ ≤ r_W / 2 ∧
      ∀ z₁ ∈ Metric.thickening ρ₄ parabLens4D, ∀ z₂ ∈ Metric.thickening ρ₄ parabLens4D,
        z₁ ≠ z₂ → Ψ_W z₁ = Ψ_W z₂ →
        ∃ r : Fin m_dp,
          (z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) ∧
           z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r)) ∨
          (z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r) ∧
           z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r)) := by
    by_contra hno; push Not at hno
    have hseq : ∀ n : ℕ, ∃ z₁ z₂, z₁ ∈ Metric.thickening (min (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D ∧
        z₂ ∈ Metric.thickening (min (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D ∧
        z₁ ≠ z₂ ∧ Ψ_W z₁ = Ψ_W z₂ ∧
        ∀ r : Fin m_dp,
          ¬(z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) ∧
            z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r)) ∧
          ¬(z₁ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r) ∧
            z₂ ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r)) := fun n => by
      obtain ⟨z₁, hz₁, z₂, hz₂, hne, hEq, hbad⟩ :=
        hno (min (r_W / 2) (1 / ((n : ℝ) + 1))) (lt_min (half_pos hrW) (by positivity)) (min_le_left _ _)
      exact ⟨z₁, z₂, hz₁, hz₂, hne, hEq, fun r => ⟨fun ⟨h1, h2⟩ => (hbad r).1 h1 h2, fun ⟨h1, h2⟩ => (hbad r).2 h1 h2⟩⟩
    choose z1n z2n hz1n hz2n hnen hEqn hbad using hseq
    have hcl_cpt : IsCompact (Metric.cthickening (r_W / 2) parabLens4D) := hPL4_cpt.cthickening
    have hpair_mem : ∀ n : ℕ, (z1n n, z2n n) ∈ Metric.cthickening (r_W / 2) parabLens4D ×ˢ Metric.cthickening (r_W / 2) parabLens4D := fun n =>
      ⟨Metric.thickening_subset_cthickening (r_W / 2) parabLens4D
        (Metric.thickening_mono (min_le_left (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D (hz1n n)),
       Metric.thickening_subset_cthickening (r_W / 2) parabLens4D
        (Metric.thickening_mono (min_le_left (r_W / 2) (1 / ((n : ℝ) + 1))) parabLens4D (hz2n n))⟩
    obtain ⟨⟨z1star, z2star⟩, _, φ, hφ, hlim⟩ :=
      (hcl_cpt.prod hcl_cpt).tendsto_subseq hpair_mem
    have hz1_lim : Tendsto (z1n ∘ φ) atTop (𝓝 z1star) := (continuous_fst.tendsto _).comp hlim
    have hz2_lim : Tendsto (z2n ∘ φ) atTop (𝓝 z2star) := (continuous_snd.tendsto _).comp hlim
    have hz1_PL : z1star ∈ parabLens4D := hlim_in_PL4 z1n z1star φ hφ hz1n hz1_lim
    have hz2_PL : z2star ∈ parabLens4D := hlim_in_PL4 z2n z2star φ hφ hz2n hz2_lim
    have hΨ1_lim : Tendsto (fun k => Ψ_W (z1n (φ k))) atTop (𝓝 (Ψ_W z1star)) :=
      (hΨ_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hrW parabLens4D hz1_PL))).tendsto.comp hz1_lim
    have hΨ2_lim : Tendsto (fun k => Ψ_W (z2n (φ k))) atTop (𝓝 (Ψ_W z2star)) :=
      (hΨ_sm.continuousOn.continuousAt (Metric.isOpen_thickening.mem_nhds
        (Metric.self_subset_thickening hrW parabLens4D hz2_PL))).tendsto.comp hz2_lim
    have hEq_star : Ψ_W z1star = Ψ_W z2star :=
      tendsto_nhds_unique hΨ1_lim (hΨ2_lim.congr fun k => (hEqn (φ k)).symm)
    by_cases hsame : z1star = z2star
    · subst hsame
      obtain ⟨Wloc, hWloc_open, hz1_W, _, hWloc_inj⟩ := exists_open_nhds_injOn_of_bij_fderiv_4d
        Metric.isOpen_thickening hΨ_sm (Metric.self_subset_thickening hrW parabLens4D hz1_PL)
        (hΨ_bij z1star (Metric.self_subset_thickening hrW parabLens4D hz1_PL))
      have hev1 : ∀ᶠ k in atTop, z1n (φ k) ∈ Wloc := hz1_lim.eventually (hWloc_open.mem_nhds hz1_W)
      have hev2 : ∀ᶠ k in atTop, z2n (φ k) ∈ Wloc := hz2_lim.eventually (hWloc_open.mem_nhds hz1_W)
      obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
      exact hnen (φ k) (hWloc_inj hk1 hk2 (hEqn (φ k)))
    · have hz1_eq : z1star = WithLp.toLp 2 ![(0 : ℝ), z1star 1, z1star 2, 0] := by
        ext k; fin_cases k <;> simp [hz1_PL.1, hz1_PL.2.1]
      have hz2_eq : z2star = WithLp.toLp 2 ![(0 : ℝ), z2star 1, z2star 2, 0] := by
        ext k; fin_cases k <;> simp [hz2_PL.1, hz2_PL.2.1]
      have hp_ne : WithLp.toLp 2 ![z1star 1, z1star 2] ≠ WithLp.toLp 2 ![z2star 1, z2star 2] := fun h => hsame <| by
        have h1eq : z1star 1 = z2star 1 := congrArg (fun v : Euc 2 => v 0) h
        have h2eq : z1star 2 = z2star 2 := congrArg (fun v : Euc 2 => v 1) h
        rw [hz1_eq, hz2_eq, h1eq, h2eq]
      obtain ⟨r, ⟨h1a, h2b⟩ | ⟨h1b, h2a⟩⟩ := hdp_cover
        (WithLp.toLp 2 ![z1star 1, z1star 2]) ⟨hz1_PL.2.2.1, hz1_PL.2.2.2.1, hz1_PL.2.2.2.2⟩
        (WithLp.toLp 2 ![z2star 1, z2star 2]) ⟨hz2_PL.2.2.1, hz2_PL.2.2.2.1, hz2_PL.2.2.2.2⟩
        hp_ne (by simpa only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons,
          ← hz1_eq, ← hz2_eq] using hEq_star)
      · have hz1a : z1star = WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0] := by rw [← h1a]; exact hz1_eq
        have hz2b : z2star = WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0] := by rw [← h2b]; exact hz2_eq
        have hev1 : ∀ᶠ k in atTop, z1n (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) :=
          hz1_lim.eventually (Metric.isOpen_ball.mem_nhds (hz1a ▸ Metric.mem_ball_self (hra_pos r)))
        have hev2 : ∀ᶠ k in atTop, z2n (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r) :=
          hz2_lim.eventually (Metric.isOpen_ball.mem_nhds (hz2b ▸ Metric.mem_ball_self (hrb_pos r)))
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        exact (hbad (φ k) r).1 ⟨hk1, hk2⟩
      · have hz1b : z1star = WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0] := by rw [← h1b]; exact hz1_eq
        have hz2a : z2star = WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0] := by rw [← h2a]; exact hz2_eq
        have hev1 : ∀ᶠ k in atTop, z1n (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (b_dp r) 0, (b_dp r) 1, 0]) (r_b r) :=
          hz1_lim.eventually (Metric.isOpen_ball.mem_nhds (hz1b ▸ Metric.mem_ball_self (hrb_pos r)))
        have hev2 : ∀ᶠ k in atTop, z2n (φ k) ∈ Metric.ball (WithLp.toLp 2 ![(0 : ℝ), (a_dp r) 0, (a_dp r) 1, 0]) (r_a r) :=
          hz2_lim.eventually (Metric.isOpen_ball.mem_nhds (hz2a ▸ Metric.mem_ball_self (hra_pos r)))
        obtain ⟨k, hk1, hk2⟩ := (hev1.and hev2).exists
        exact (hbad (φ k) r).2 ⟨hk1, hk2⟩
  obtain ⟨ρ₄, hρ₄_pos, hρ₄_le, hρ₄_dp⟩ := h4_ex
  let ρ_env : ℝ := min (min ρ₁ ρ₂) (min ρ₃ ρ₄)
  have hρenv_pos : 0 < ρ_env := lt_min (lt_min hρ₁_pos hρ₂_pos) (lt_min hρ₃_pos hρ₄_pos)
  refine ⟨ρ_env, hρenv_pos, ((min_le_left _ _).trans (min_le_left _ _)).trans hρ₁_le,
    Disjoint.mono_left (Set.image_mono (Metric.thickening_mono ((min_le_left _ _).trans (min_le_left _ _)) _)) hρ₁_disj,
    fun z hz q hq0 hq1 hEq => hρ₂_F z (Metric.thickening_mono ((min_le_left _ _).trans (min_le_right _ _)) _ hz) q ⟨hq0, hq1⟩ hEq,
    fun j z hz y hy hEq => hρ₃_ext j z (Metric.thickening_mono ((min_le_right _ _).trans (min_le_left _ _)) _ hz) y hy hEq,
    fun z₁ hz₁ z₂ hz₂ hne hEq => hρ₄_dp z₁ (Metric.thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _ hz₁)
      z₂ (Metric.thickening_mono ((min_le_right _ _).trans (min_le_right _ _)) _ hz₂) hne hEq⟩

end TwoScaleWhitneyMove

end Poincare4DModern.Core
