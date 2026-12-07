import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney04E2_PushoffFamily4D
import Poincare4DModern.Core.BKKPR15_16GlobalProp16Unconditional4D
import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D

/-!
# Swarm Whitney 04H BandTube (Part 2) — Box-Avoiding Mini-Discs & Annulus Framing Restoration

Two self-contained geometric engines powering Frontier #2's band-localized Whitney tubing:

1. **Section 1 (2D Box-Avoiding Diffeomorphisms & Embedded Mini-Discs)**:
   - `swarmW04H_ball_move_diffeo`: elementary `SmoothEucDiffeo 2` supported inside `Metric.ball c ρ`
     moving any `a` to any `b` in `Metric.ball c (ρ / 2)` (via rescaled `exists_2d_disc_moving_diffeo`).
   - `swarmW04H_connected_move_diffeo`: finite ball-chain isotopy along any continuous path in an
     open set `Ω ⊆ Euc 2`, yielding a `SmoothEucDiffeo 2` fixing `Ωᶜ` pointwise and moving `γ 0 ↦ γ 1`.
   - `swarmW04H_path_avoid_boxes_and_finset`: elementary 4-segment path-connectedness of
     `OpenD2 \ (Z ∪ ⋃ j, R j)` for any finite set `Z` and finitely many closed axis-aligned
     rectangles `R j = [-a j, a j] × [y j - b j, y j + b j] ⊆ OpenD2` with pairwise-disjoint
     `y`-intervals.
   - `swarmW04H_exists_miniDisc_avoid_boxes`: builds an embedded mini-disc `F_sub : CInfFramedDisc b_sub`
     inside `F.framing '' handleInterior` connecting `x_start` (`w = 0`) to `x_end` (`w = (1/2, 0)`)
     completely inside `Ω_F = OpenD2 \ (Z ∪ ⋃ j, ψ '' R j)`, isolating `F.core` outside a small open
     neighborhood `U_34 ⊆ Ω_F`.

2. **Section 2 (Annulus Framing Restoration `swarmW04H_restore_band_framing`)**:
   Given two `CInfFramedDisc b` discs `D₀` and `D` on the SAME framed boundary `b` whose cores agree
   on `{r_in ≤ ‖u‖ ≤ 1}` (`0 < r_in < r_band < 1`), with `D₀.extMap` an open embedding on an open
   neighborhood `Ω₀` of `{r_in ≤ ‖u‖ ≤ 1} × ClosedD2`, constructs `D_new : CInfFramedDisc b` with:
   - `D_new.core = D.core` everywhere on `ClosedD2`,
   - `∀ p : StandardHandle, r_band ≤ ‖(p.1 : Euc 2)‖ → D_new.framing p = D₀.framing p` verbatim,
   - `SwarmW04EDiscBij D_new`,
   - `Disjoint (Set.range D_new.framing) Z_obs` for any closed obstacle avoided by `D.core` and by
     `D₀.framing` on `{r_in ≤ ‖p.1‖}`,
   - `Set.range D_new.framing ⊆ Set.range D.framing ∪ D₀.framing '' {p | r_in ≤ ‖(p.1 : Euc 2)‖}`.

All results are unconditional (`[propext, Classical.choice, Quot.sound]`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 1: 2D Box-Avoiding Open-Disc Diffeomorphisms & Embedded Mini-Discs -/

section BoxAvoidingMiniDisc

/-- Elementary `SmoothEucDiffeo 2` supported inside `Metric.ball c ρ` moving `a` to `b`
whenever `a, b ∈ Metric.ball c (ρ / 2)`. -/
lemma swarmW04H_ball_move_diffeo {c a b : Euc 2} {ρ : ℝ} (hρ : 0 < ρ)
    (ha : a ∈ Metric.ball c (ρ / 2)) (hb : b ∈ Metric.ball c (ρ / 2)) :
    ∃ φ : SmoothEucDiffeo 2,
      (∀ z : Euc 2, ρ ≤ ‖z - c‖ → φ.toEquiv z = z) ∧
      φ.toEquiv a = b := by
  let a' : Euc 2 := ρ⁻¹ • (a - c)
  let b' : Euc 2 := ρ⁻¹ • (b - c)
  have ha' : ‖a'‖ < 1 / 2 := by
    dsimp only [a']
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]
    have := Metric.mem_ball.mp ha; rw [dist_eq_norm] at this; linarith
  have hb' : ‖b'‖ < 1 / 2 := by
    dsimp only [b']
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ, inv_mul_lt_iff₀ hρ]
    have := Metric.mem_ball.mp hb; rw [dist_eq_norm] at this; linarith
  obtain ⟨ψ, hfix, hmove⟩ := exists_2d_disc_moving_diffeo (m := 1) (η := 1 / 4)
    (by norm_num) (by norm_num)
    (fun _ => b') (fun _ => a') (fun _ => 1 / 8) (fun _ => 1 / 8)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun _ => by linarith) (fun _ => by linarith)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
    (fun i j h => (h (Subsingleton.elim i j)).elim)
  let φ : SmoothEucDiffeo 2 := {
    toEquiv :=
      { toFun := fun z => c + ρ • ψ.toEquiv (ρ⁻¹ • (z - c))
        invFun := fun z => c + ρ • ψ.toEquiv.symm (ρ⁻¹ • (z - c))
        left_inv := fun z => by
          simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
            Equiv.symm_apply_apply, mul_inv_cancel₀ hρ.ne', add_sub_cancel]
        right_inv := fun z => by
          simp only [add_sub_cancel_left, smul_smul, inv_mul_cancel₀ hρ.ne', one_smul,
            Equiv.apply_symm_apply, mul_inv_cancel₀ hρ.ne', add_sub_cancel] }
    contDiff_toFun := contDiff_const.add ((ψ.contDiff_toFun.comp
      ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)).const_smul ρ)
    contDiff_invFun := contDiff_const.add ((ψ.contDiff_invFun.comp
      ((contDiff_id.sub contDiff_const).const_smul ρ⁻¹)).const_smul ρ)
  }
  refine ⟨φ, fun z hz => ?_, ?_⟩
  · have hge : 1 - (1 / 4 : ℝ) / 4 ≤ ‖ρ⁻¹ • (z - c)‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hρ]
      have h1 : 1 ≤ ρ⁻¹ * ‖z - c‖ := (one_le_inv_mul₀ hρ).mpr hz
      linarith
    change c + ρ • ψ.toEquiv (ρ⁻¹ • (z - c)) = z
    rw [hfix _ hge, smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]
  · change c + ρ • ψ.toEquiv a' = b
    have hm := hmove 0 0 (by simp)
    simp only [smul_zero, add_zero] at hm
    rw [hm]
    dsimp only [b']
    rw [smul_smul, mul_inv_cancel₀ hρ.ne', one_smul, add_sub_cancel]

/-- Finite ball-chain isotopy along a continuous path in an open set `Ω ⊆ Euc 2`: yields a
`SmoothEucDiffeo 2` fixing `Ωᶜ` pointwise, preserving `Ω`, and mapping `γ 0 ↦ γ 1`. -/
lemma swarmW04H_connected_move_diffeo {Ω : Set (Euc 2)} (hΩ : IsOpen Ω)
    {γ : unitInterval → Euc 2} (hγ_cont : Continuous γ) (hγ_mem : ∀ t, γ t ∈ Ω) :
    ∃ Θ : SmoothEucDiffeo 2,
      (∀ z ∉ Ω, Θ.toEquiv z = z) ∧
      (∀ z ∈ Ω, Θ.toEquiv z ∈ Ω) ∧
      Θ.toEquiv (γ 0) = γ 1 := by
  have hK_cpt : IsCompact (γ '' Set.univ) := isCompact_univ.image hγ_cont
  have hK_sub : γ '' Set.univ ⊆ Ω := by rintro _ ⟨t, -, rfl⟩; exact hγ_mem t
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := hK_cpt.exists_thickening_subset_open hΩ hK_sub
  have hball_sub : ∀ t : unitInterval, Metric.ball (γ t) ρ ⊆ Ω := fun t x hx =>
    hρ_sub (Metric.mem_thickening_iff.mpr ⟨γ t, ⟨t, trivial, rfl⟩, Metric.mem_ball.mp hx⟩)
  have huc : UniformContinuous γ := CompactSpace.uniformContinuous_of_continuous hγ_cont
  obtain ⟨δ, hδ_pos, hδ⟩ := Metric.uniformContinuous_iff.mp huc (ρ / 2) (half_pos hρ_pos)
  obtain ⟨N, hN_gt⟩ := exists_nat_gt (1 / δ)
  have hN_pos : 0 < N := by
    by_contra h0; push Not at h0
    have hN0 : N = 0 := Nat.eq_zero_of_le_zero h0
    rw [hN0, Nat.cast_zero] at hN_gt
    linarith [div_pos zero_lt_one hδ_pos]
  have hN_posR : (0 : ℝ) < N := Nat.cast_pos.mpr hN_pos
  have hstep_lt : 1 / (N : ℝ) < δ := by
    rw [div_lt_iff₀ hN_posR]
    have := (div_lt_iff₀ hδ_pos).mp hN_gt
    linarith
  let pt (k : ℕ) : unitInterval :=
    ⟨min 1 ((k : ℝ) / N), ⟨le_min zero_le_one (by positivity), min_le_left _ _⟩⟩
  have hpt0 : pt 0 = 0 := Subtype.ext (by simp [pt])
  have hptN : pt N = 1 := Subtype.ext (by simp [pt, div_self hN_posR.ne'])
  have hstep : ∀ k < N, ∃ φ : SmoothEucDiffeo 2,
      (∀ z ∉ Ω, φ.toEquiv z = z) ∧ φ.toEquiv (γ (pt k)) = γ (pt (k + 1)) := by
    intro k hk
    have ha : γ (pt k) ∈ Metric.ball (γ (pt k)) (ρ / 2) := Metric.mem_ball_self (half_pos hρ_pos)
    have hb : γ (pt (k + 1)) ∈ Metric.ball (γ (pt k)) (ρ / 2) := by
      rw [Metric.mem_ball]
      refine hδ ?_
      change |(pt (k + 1) : ℝ) - (pt k : ℝ)| < δ
      have hk1 : ((k + 1 : ℕ) : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_posR]; exact_mod_cast hk
      have hk0 : (k : ℝ) / N ≤ 1 := by
        rw [div_le_one hN_posR]; exact_mod_cast hk.le
      simp only [pt, min_eq_right hk1, min_eq_right hk0]
      have hsub : ((k + 1 : ℕ) : ℝ) / N - (k : ℝ) / N = 1 / (N : ℝ) := by
        push_cast; ring
      rw [hsub, abs_of_pos (div_pos zero_lt_one hN_posR)]
      exact hstep_lt
    obtain ⟨φ, hfix, hmv⟩ := swarmW04H_ball_move_diffeo hρ_pos ha hb
    refine ⟨φ, fun z hz => hfix z ?_, hmv⟩
    by_contra hlt; push Not at hlt
    exact hz (hball_sub (pt k) (by rw [Metric.mem_ball, dist_eq_norm]; exact hlt))
  have hchain : ∀ m ≤ N, ∃ Θ : SmoothEucDiffeo 2,
      (∀ z ∉ Ω, Θ.toEquiv z = z) ∧ Θ.toEquiv (γ (pt 0)) = γ (pt m) := by
    intro m
    induction m with
    | zero =>
      intro _
      exact ⟨{ toEquiv := Equiv.refl _, contDiff_toFun := contDiff_id, contDiff_invFun := contDiff_id },
        fun _ _ => rfl, rfl⟩
    | succ m ih =>
      intro hm
      obtain ⟨Θ₁, hfix₁, hmv₁⟩ := ih (Nat.le_of_succ_le hm)
      obtain ⟨φ, hfix₂, hmv₂⟩ := hstep m (Nat.lt_of_succ_le hm)
      let Θ₂ : SmoothEucDiffeo 2 := {
        toEquiv := Θ₁.toEquiv.trans φ.toEquiv
        contDiff_toFun := φ.contDiff_toFun.comp Θ₁.contDiff_toFun
        contDiff_invFun := Θ₁.contDiff_invFun.comp φ.contDiff_invFun
      }
      refine ⟨Θ₂, fun z hz => ?_, ?_⟩
      · change φ.toEquiv (Θ₁.toEquiv z) = z
        rw [hfix₁ z hz, hfix₂ z hz]
      · change φ.toEquiv (Θ₁.toEquiv (γ (pt 0))) = γ (pt (m + 1))
        rw [hmv₁, hmv₂]
  obtain ⟨Θ, hfix, hmv⟩ := hchain N le_rfl
  rw [hpt0, hptN] at hmv
  refine ⟨Θ, hfix, fun z hz => ?_, hmv⟩
  by_contra hnot
  have hEq : Θ.toEquiv z = Θ.toEquiv (Θ.toEquiv z) := (hfix _ hnot).symm
  have hzz : z = Θ.toEquiv z := Θ.toEquiv.injective hEq
  exact hnot (hzz ▸ hz)

set_option maxHeartbeats 600000 in
/-- Elementary 4-segment path-connectedness of `OpenD2 \ (Z ∪ ⋃ j, R j)` where `Z` is finite and
`R j = [-a j, a j] × [y j - b j, y j + b j] ⊆ OpenD2` have pairwise-disjoint `y`-intervals. -/
lemma swarmW04H_path_avoid_boxes_and_finset {m : ℕ} (a b y : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (_hb : ∀ j, 0 < b j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → b j₁ + b j₂ < |y j₁ - y j₂|)
    (hR_sub : ∀ j : Fin m, {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j} ⊆ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite)
    {p q : Euc 2}
    (hp : p ∈ OpenD2 \ (Z ∪ ⋃ j : Fin m, {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}))
    (hq : q ∈ OpenD2 \ (Z ∪ ⋃ j : Fin m, {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j})) :
    ∃ γ : unitInterval → Euc 2, Continuous γ ∧ γ 0 = p ∧ γ 1 = q ∧
      ∀ t, γ t ∈ OpenD2 \ (Z ∪ ⋃ j : Fin m, {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}) := by
  classical
  let R (j : Fin m) : Set (Euc 2) := {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}
  let Rall : Set (Euc 2) := ⋃ j : Fin m, R j
  let Ω : Set (Euc 2) := OpenD2 \ (Z ∪ Rall)
  have hR_cl : ∀ j, IsClosed (R j) := fun j =>
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
      (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs
        continuous_const)
  have hR_cpt : ∀ j, IsCompact (R j) := fun j =>
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset (hR_cl j)
      ((hR_sub j).trans Metric.ball_subset_closedBall)
  have hRall_cpt : IsCompact Rall := isCompact_iUnion hR_cpt
  have hΩ_open : IsOpen Ω :=
    Metric.isOpen_ball.sdiff (hZ.isClosed.union hRall_cpt.isClosed)
  -- Find `r_* < 1` bounding all `R j`, `p`, and `q`
  have hr_star_ex : ∃ r_lo : ℝ, 0 ≤ r_lo ∧ r_lo < 1 ∧ ‖p‖ ≤ r_lo ∧ ‖q‖ ≤ r_lo ∧
      Rall ⊆ Metric.closedBall (0 : Euc 2) r_lo := by
    have hpn : ‖p‖ < 1 := mem_ball_zero_iff.mp hp.1
    have hqn : ‖q‖ < 1 := mem_ball_zero_iff.mp hq.1
    by_cases hne : Rall.Nonempty
    · obtain ⟨w₀, hw₀, hmax⟩ := hRall_cpt.exists_isMaxOn hne continuous_norm.continuousOn
      obtain ⟨j₀, hj₀⟩ := mem_iUnion.mp hw₀
      have hw₀_lt : ‖w₀‖ < 1 := mem_ball_zero_iff.mp (hR_sub j₀ hj₀)
      refine ⟨max ‖w₀‖ (max ‖p‖ ‖q‖), le_trans (norm_nonneg w₀) (le_max_left _ _),
        max_lt hw₀_lt (max_lt hpn hqn),
        (le_max_left _ _).trans (le_max_right _ _),
        (le_max_right _ _).trans (le_max_right _ _), fun w hw => ?_⟩
      rw [mem_closedBall_zero_iff]
      exact (hmax hw).trans (le_max_left _ _)
    · rw [Set.not_nonempty_iff_eq_empty] at hne
      refine ⟨max ‖p‖ ‖q‖, le_trans (norm_nonneg p) (le_max_left _ _), max_lt hpn hqn,
        le_max_left _ _, le_max_right _ _, by rw [hne]; exact Set.empty_subset _⟩
  obtain ⟨r_lo, hrlo0, hrlo1, hp_le, hq_le, hR_le⟩ := hr_star_ex
  -- Pick `r_ring ∈ (r_lo, 1)` avoiding `norm '' Z`
  have hring_ex : ∃ r_ring : ℝ, r_lo < r_ring ∧ r_ring < 1 ∧ r_ring ∉ norm '' Z := by
    have hinf : (Set.Ioo r_lo 1 \ norm '' Z).Infinite :=
      (Set.Ioo_infinite hrlo1).sdiff (hZ.image norm)
    obtain ⟨r_ring, hrI, hrZ⟩ := hinf.nonempty
    exact ⟨r_ring, hrI.1, hrI.2, hrZ⟩
  obtain ⟨r_ring, hr_lo, hr_lt1, hr_Z⟩ := hring_ex
  have hr_pos : 0 < r_ring := lt_of_le_of_lt hrlo0 hr_lo
  -- Step A: Connect any `p₀ ∈ Ω` with `‖p₀‖ < r_ring` to a point on `{‖w‖ = r_ring}` inside `Ω`
  have hreach : ∀ p₀ ∈ Ω, ‖p₀‖ < r_ring →
      ∃ (w : Euc 2) (γp : Path p₀ w), ‖w‖ = r_ring ∧ ∀ t, γp t ∈ Ω := by
    intro p₀ hp₀ hp₀_lt
    have hU_open : IsOpen (Ω ∩ Metric.ball (0 : Euc 2) r_ring) := hΩ_open.inter Metric.isOpen_ball
    obtain ⟨ε, hε_pos, hε_sub⟩ :=
      Metric.isOpen_iff.mp hU_open p₀ ⟨hp₀, mem_ball_zero_iff.mpr hp₀_lt⟩
    -- Pick `y' ∈ (p₀ 1 - ε/2, p₀ 1 + ε/2)` avoiding `(· 1) '' Z`
    have hy'_ex : ∃ y' : ℝ, |y' - p₀ 1| < ε / 2 ∧ y' ∉ (fun z : Euc 2 => z 1) '' Z := by
      have hinf : (Set.Ioo (p₀ 1 - ε / 2) (p₀ 1 + ε / 2) \ (fun z : Euc 2 => z 1) '' Z).Infinite :=
        (Set.Ioo_infinite (by linarith)).sdiff (hZ.image _)
      obtain ⟨y', hyI, hyZ⟩ := hinf.nonempty
      exact ⟨y', abs_lt.mpr ⟨by linarith [hyI.1], by linarith [hyI.2]⟩, hyZ⟩
    obtain ⟨y', hy'_near, hy'_Z⟩ := hy'_ex
    let p₁ : Euc 2 := WithLp.toLp 2 ![p₀ 0, y']
    have hp₁_ball : p₁ ∈ Metric.ball p₀ ε := by
      rw [Metric.mem_ball, dist_eq_norm]
      have hsq : ‖p₁ - p₀‖ ^ 2 = (y' - p₀ 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp [p₁, Real.norm_eq_abs, sq_abs]
      have hlt : ‖p₁ - p₀‖ < ε / 2 := by
        have h1 : (y' - p₀ 1) ^ 2 < (ε / 2) ^ 2 := by
          rw [← sq_abs]; nlinarith [abs_nonneg (y' - p₀ 1), hy'_near]
        nlinarith [norm_nonneg (p₁ - p₀), hε_pos]
      linarith
    have hp₁_in : p₁ ∈ Ω ∧ ‖p₁‖ < r_ring := by
      have hm := hε_sub hp₁_ball
      exact ⟨hm.1, mem_ball_zero_iff.mp hm.2⟩
    have hy'_sq_lt : y' ^ 2 < r_ring ^ 2 := by
      have hsq : p₀ 0 ^ 2 + y' ^ 2 = ‖p₁‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₁, Real.norm_eq_abs, sq_abs]
      have h1 : ‖p₁‖ ^ 2 < r_ring ^ 2 := by nlinarith [norm_nonneg p₁, hp₁_in.2]
      nlinarith [sq_nonneg (p₀ 0)]
    let x_rad : ℝ := Real.sqrt (r_ring ^ 2 - y' ^ 2)
    have hxrad_pos : 0 < x_rad := Real.sqrt_pos.mpr (by linarith)
    have hxrad_sq : x_rad ^ 2 = r_ring ^ 2 - y' ^ 2 := Real.sq_sqrt (by linarith)
    have hp0_abs_lt : |p₀ 0| < x_rad := by
      have hsq : p₀ 0 ^ 2 + y' ^ 2 < r_ring ^ 2 := by
        have h1 : p₀ 0 ^ 2 + y' ^ 2 = ‖p₁‖ ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [p₁, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg p₁, hp₁_in.2]
      have h2 : |p₀ 0| ^ 2 < x_rad ^ 2 := by rw [sq_abs, hxrad_sq]; linarith
      nlinarith [abs_nonneg (p₀ 0), hxrad_pos]
    -- Choose horizontal direction `s = ±1` avoiding EVERY box `R j`!
    let s : ℝ := if ∃ j : Fin m, |y' - y j| ≤ b j ∧ p₀ 0 < -a j then -1 else 1
    let x_end : ℝ := s * x_rad
    let w : Euc 2 := WithLp.toLp 2 ![x_end, y']
    have hw_norm : ‖w‖ = r_ring := by
      have hsq : ‖w‖ ^ 2 = r_ring ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        have hs2 : s ^ 2 = 1 := by dsimp only [s]; split_ifs <;> norm_num
        simp only [w, x_end, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        nlinarith [hs2, hxrad_sq]
      nlinarith [norm_nonneg w, hr_pos]
    -- Segment 1: `p₀ → p₁` inside `Metric.ball p₀ ε ⊆ Ω`
    let σ₁ : Path p₀ p₁ := {
      toFun := fun t => (1 - (t : ℝ)) • p₀ + (t : ℝ) • p₁
      continuous_toFun :=
        ((continuous_const.sub continuous_subtype_val).smul continuous_const).add
          (continuous_subtype_val.smul continuous_const)
      source' := by simp
      target' := by simp
    }
    have hσ₁ : ∀ t, σ₁ t ∈ Ω := fun t =>
      (hε_sub (convex_ball p₀ ε (Metric.mem_ball_self hε_pos) hp₁_ball
        (sub_nonneg.mpr t.2.2) t.2.1 (by ring))).1
    -- Segment 2: `p₁ → w` horizontally at height `y'`
    let σ₂ : Path p₁ w := {
      toFun := fun t => WithLp.toLp 2 ![(1 - (t : ℝ)) * p₀ 0 + (t : ℝ) * x_end, y']
      continuous_toFun := by
        refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
        fin_cases i
        · exact ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
            (continuous_subtype_val.mul continuous_const)
        · exact continuous_const
      source' := by ext i; fin_cases i <;> simp [p₁]
      target' := by ext i; fin_cases i <;> simp [w]
    }
    have hσ₂ : ∀ t, σ₂ t ∈ Ω := by
      intro t
      set xt : ℝ := (1 - (t : ℝ)) * p₀ 0 + (t : ℝ) * x_end
      have hxt_abs : |xt| ≤ x_rad := by
        have h1 : |p₀ 0| ≤ x_rad := hp0_abs_lt.le
        have h2 : |x_end| = x_rad := by
          dsimp only [x_end, s]; split_ifs <;> simp [abs_of_pos hxrad_pos]
        have ht0 : 0 ≤ (t : ℝ) := t.2.1
        have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
        calc |xt| ≤ |(1 - (t : ℝ)) * p₀ 0| + |(t : ℝ) * x_end| := abs_add_le _ _
          _ = (1 - (t : ℝ)) * |p₀ 0| + (t : ℝ) * |x_end| := by
              rw [abs_mul, abs_mul, abs_of_nonneg ht1, abs_of_nonneg ht0]
          _ ≤ (1 - (t : ℝ)) * x_rad + (t : ℝ) * x_rad := by nlinarith
          _ = x_rad := by ring
      have hnorm_le : ‖σ₂ t‖ ≤ r_ring := by
        have hsq : ‖σ₂ t‖ ^ 2 ≤ r_ring ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
          simp only [Real.norm_eq_abs, sq_abs]
          change xt ^ 2 + y' ^ 2 ≤ r_ring ^ 2
          have h1 : xt ^ 2 ≤ x_rad ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg xt, hxt_abs]
          linarith [hxrad_sq]
        nlinarith [norm_nonneg (σ₂ t), hr_pos]
      refine ⟨mem_ball_zero_iff.mpr (lt_of_le_of_lt hnorm_le hr_lt1), ?_⟩
      rintro (hZmem | hRmem)
      · exact hy'_Z ⟨σ₂ t, hZmem, rfl⟩
      · obtain ⟨j, hj0, hj1⟩ := mem_iUnion.mp hRmem
        change |xt| ≤ a j at hj0
        change |y' - y j| ≤ b j at hj1
        -- Also `a j < x_rad` because `(a j, y') ∈ R j ⊆ closedBall 0 r_lo`!
        have haj_lt : a j < x_rad := by
          have hpt : (WithLp.toLp 2 ![a j, y'] : Euc 2) ∈ R j :=
            ⟨by change |a j| ≤ a j; rw [abs_of_pos (ha j)], hj1⟩
          have hn := mem_closedBall_zero_iff.mp (hR_le (mem_iUnion.mpr ⟨j, hpt⟩))
          have hsq : a j ^ 2 + y' ^ 2 ≤ r_lo ^ 2 := by
            have h1 : ‖(WithLp.toLp 2 ![a j, y'] : Euc 2)‖ ^ 2 = a j ^ 2 + y' ^ 2 := by
              rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
            nlinarith [norm_nonneg (WithLp.toLp 2 ![a j, y'] : Euc 2), hrlo0]
          have h2 : a j ^ 2 < x_rad ^ 2 := by nlinarith [hr_lo, hrlo0, hxrad_sq]
          nlinarith [ha j, hxrad_pos]
        -- Since `p₁ ∉ R j` and `|y' - y j| ≤ b j`, we have `a j < |p₀ 0|`
        have hp1_notR : ¬ |p₀ 0| ≤ a j := fun hle =>
          hp₁_in.1.2 (Or.inr (mem_iUnion.mpr ⟨j, by simpa [p₁] using hle, by simpa [p₁] using hj1⟩))
        have hj_unique : ∀ j' : Fin m, |y' - y j'| ≤ b j' → j' = j := fun j' hj' => by
          by_contra hne
          have hsp := hsep j' j hne
          have htri : |y j' - y j| ≤ |y' - y j'| + |y' - y j| := by
            rw [show y j' - y j = (y' - y j) - (y' - y j') by ring]
            exact (abs_sub _ _).trans (by rw [add_comm])
          linarith
        by_cases hcond : ∃ j' : Fin m, |y' - y j'| ≤ b j' ∧ p₀ 0 < -a j'
        · obtain ⟨j', hj'1, hj'0⟩ := hcond
          have hjj' : j' = j := hj_unique j' hj'1
          subst hjj'
          have hs_eq : s = -1 := by
            dsimp only [s]; split_ifs with hc
            · rfl
            · exact (hc ⟨j', hj'1, hj'0⟩).elim
          have hxend_lt : x_end < -a j' := by dsimp only [x_end]; rw [hs_eq]; linarith
          have hxt_lt : xt < -a j' := by
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
            have hdef : xt = (1 - (t : ℝ)) * p₀ 0 + (t : ℝ) * x_end := rfl
            rw [hdef]
            rcases eq_or_lt_of_le ht0 with ht0' | ht0'
            · rw [← ht0']; linarith
            · nlinarith only [ht0', ht1, hj'0, hxend_lt]
          have := (abs_le.mp hj0).1; linarith
        · have hp0_gt : a j < p₀ 0 := by
            have hnot_lt : ¬ p₀ 0 < -a j := fun h => hcond ⟨j, hj1, h⟩
            push Not at hp1_notR hnot_lt
            rcases le_or_gt 0 (p₀ 0) with hnn | hneg
            · rwa [abs_of_nonneg hnn] at hp1_notR
            · rw [abs_of_neg hneg] at hp1_notR; linarith
          have hs_eq : s = 1 := by
            dsimp only [s]; split_ifs with hc
            · exact (hcond hc).elim
            · rfl
          have hxend_gt : a j < x_end := by dsimp only [x_end]; rw [hs_eq]; linarith
          have hxt_gt : a j < xt := by
            have ht0 : 0 ≤ (t : ℝ) := t.2.1
            have ht1 : 0 ≤ 1 - (t : ℝ) := sub_nonneg.mpr t.2.2
            have hdef : xt = (1 - (t : ℝ)) * p₀ 0 + (t : ℝ) * x_end := rfl
            rw [hdef]
            rcases eq_or_lt_of_le ht0 with ht0' | ht0'
            · rw [← ht0']; linarith
            · nlinarith only [ht0', ht1, hp0_gt, hxend_gt]
          have := (abs_le.mp hj0).2; linarith
    refine ⟨w, σ₁.trans σ₂, hw_norm, fun t => ?_⟩
    rw [Path.trans_apply]; split_ifs
    · exact hσ₁ _
    · exact hσ₂ _
  obtain ⟨w_p, σ_p, hwp_norm, hσp_mem⟩ := hreach p hp (lt_of_le_of_lt hp_le hr_lo)
  obtain ⟨w_q, σ_q, hwq_norm, hσq_mem⟩ := hreach q hq (lt_of_le_of_lt hq_le hr_lo)
  -- Step B: Circular arc on `{‖w‖ = r_ring}` from `w_p` to `w_q`
  have htrig : ∀ w : Euc 2, ‖w‖ = r_ring → ∃ θ : ℝ, w = WithLp.toLp 2 ![r_ring * Real.cos θ, r_ring * Real.sin θ] := by
    intro w hw
    let c : ℂ := ⟨w 0 / r_ring, w 1 / r_ring⟩
    have hc_norm : ‖c‖ = 1 := by
      have hsq : ‖c‖ ^ 2 = 1 := by
        rw [Complex.sq_norm, Complex.normSq_apply]
        have hws : w 0 ^ 2 + w 1 ^ 2 = r_ring ^ 2 := by
          have := EuclideanSpace.norm_sq_eq w
          rw [Fin.sum_univ_two, hw] at this
          simpa [Real.norm_eq_abs, sq_abs] using this.symm
        change (w 0 / r_ring) * (w 0 / r_ring) + (w 1 / r_ring) * (w 1 / r_ring) = 1
        field_simp [hr_pos.ne']; linarith
      nlinarith [norm_nonneg c]
    refine ⟨Complex.arg c, ?_⟩
    have hre := Complex.cos_arg (show c ≠ 0 from norm_ne_zero_iff.mp (by rw [hc_norm]; norm_num))
    have him := Complex.sin_arg c
    rw [hc_norm, div_one] at hre him
    ext i; fin_cases i
    · change w 0 = r_ring * Real.cos (Complex.arg c)
      rw [hre]; change w 0 = r_ring * (w 0 / r_ring); field_simp [hr_pos.ne']
    · change w 1 = r_ring * Real.sin (Complex.arg c)
      rw [him]; change w 1 = r_ring * (w 1 / r_ring); field_simp [hr_pos.ne']
  obtain ⟨θ_p, hθp⟩ := htrig w_p hwp_norm
  obtain ⟨θ_q, hθq⟩ := htrig w_q hwq_norm
  let σ_arc : Path w_p w_q := {
    toFun := fun t => WithLp.toLp 2
      ![r_ring * Real.cos ((1 - (t : ℝ)) * θ_p + (t : ℝ) * θ_q),
        r_ring * Real.sin ((1 - (t : ℝ)) * θ_p + (t : ℝ) * θ_q)]
    continuous_toFun := by
      have hθc : Continuous (fun t : unitInterval => (1 - (t : ℝ)) * θ_p + (t : ℝ) * θ_q) :=
        ((continuous_const.sub continuous_subtype_val).mul continuous_const).add
          (continuous_subtype_val.mul continuous_const)
      refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
      fin_cases i
      · exact continuous_const.mul (Real.continuous_cos.comp hθc)
      · exact continuous_const.mul (Real.continuous_sin.comp hθc)
    source' := by simp [hθp]
    target' := by simp [hθq]
  }
  have hσarc_mem : ∀ t, σ_arc t ∈ Ω := by
    intro t
    have hnorm : ‖σ_arc t‖ = r_ring := by
      have hsq : ‖σ_arc t‖ ^ 2 = r_ring ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [Real.norm_eq_abs, sq_abs]
        set θ := (1 - (t : ℝ)) * θ_p + (t : ℝ) * θ_q
        change (r_ring * Real.cos θ) ^ 2 + (r_ring * Real.sin θ) ^ 2 = r_ring ^ 2
        linear_combination r_ring ^ 2 * Real.cos_sq_add_sin_sq θ
      nlinarith [norm_nonneg (σ_arc t), hr_pos]
    refine ⟨mem_ball_zero_iff.mpr (hnorm.symm ▸ hr_lt1), ?_⟩
    rintro (hZmem | hRmem)
    · exact hr_Z ⟨σ_arc t, hZmem, hnorm⟩
    · have hle := mem_closedBall_zero_iff.mp (hR_le hRmem)
      linarith
  let σ_tot : Path p q := (σ_p.trans σ_arc).trans σ_q.symm
  refine ⟨σ_tot, σ_tot.continuous, σ_tot.source, σ_tot.target, fun t => ?_⟩
  change ((σ_p.trans σ_arc).trans σ_q.symm) t ∈ Ω
  rw [Path.trans_apply]; split_ifs
  · rw [Path.trans_apply]; split_ifs
    · exact hσp_mem _
    · exact hσarc_mem _
  · exact hσq_mem _

/-- **Box-Avoiding Embedded Mini-Disc Builder**:
Given a regular `CInfFramedDisc b_F`, a `C^∞` diffeomorphism `ψ : Euc 2 ≃ₜ Euc 2` fixing `{‖u‖ ≥ 1}`,
finitely many closed axis-aligned boxes `R j ⊆ OpenD2` with pairwise-disjoint `y`-intervals, a finite
set `Z ⊆ OpenD2` containing ALL self-double-points of `F.core`, and `x_start ≠ x_end` in
`Ω_F := OpenD2 \ (Z ∪ ⋃ j, ψ '' R j)`, builds an embedded mini-disc `F_sub : CInfFramedDisc b_sub`
connecting `x_start` (`w = 0`) to `x_end` (`w = (1/2, 0)`) completely inside `Ω_F`, together with
the open collar `U_34 ⊆ Ω_F` separating `F_sub` from the rest of `F.core`. -/
theorem swarmW04H_exists_miniDisc_avoid_boxes
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b_F : FramedDiskBoundary M K}
    (F : CInfFramedDisc b_F) (hF_bij : SwarmW04EDiscBij F)
    (ψ : Euc 2 ≃ₜ Euc 2) (hψ_sm : ContDiff ℝ ∞ ψ) (hψinv_sm : ContDiff ℝ ∞ ψ.symm)
    (hψ_fix : ∀ u : Euc 2, 1 ≤ ‖u‖ → ψ u = u ∧ ψ.symm u = u)
    {m : ℕ} (a b y : Fin m → ℝ)
    (ha : ∀ j, 0 < a j) (hb : ∀ j, 0 < b j)
    (hsep : ∀ j₁ j₂ : Fin m, j₁ ≠ j₂ → b j₁ + b j₂ < |y j₁ - y j₂|)
    (hR_sub : ∀ j : Fin m, {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j} ⊆ OpenD2)
    {Z : Set (Euc 2)} (hZ : Z.Finite)
    (hZ_dp : ∀ u₁ u₂ : ClosedD2, u₁ ≠ u₂ → F.core u₁ = F.core u₂ → u₁.1 ∈ Z ∧ u₂.1 ∈ Z)
    {x_start x_end : Euc 2}
    (hxs : x_start ∈ OpenD2 \ (Z ∪ ⋃ j : Fin m, ψ '' {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}))
    (hxe : x_end ∈ OpenD2 \ (Z ∪ ⋃ j : Fin m, ψ '' {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}))
    (hne : x_start ≠ x_end) :
    ∃ (b_sub : FramedDiskBoundary M K) (F_sub : CInfFramedDisc b_sub)
      (Ψ_sub : Euc 2 → Euc 2) (U_34 : Set (Euc 2)) (S_far : Set M),
      ContDiff ℝ ∞ Ψ_sub ∧
      (∀ u, Function.Bijective (fderiv ℝ Ψ_sub u)) ∧
      Ψ_sub 0 = x_start ∧
      Ψ_sub (WithLp.toLp 2 ![1 / 2, (0 : ℝ)]) = x_end ∧
      discCoreMap4D F_sub = discCoreMap4D F ∘ Ψ_sub ∧
      SwarmW04EDiscBij F_sub ∧
      Set.InjOn F_sub.core Set.univ ∧
      Set.range F_sub.core ⊆ F.core ''
        (OpenD2 \ (Z ∪ ⋃ j : Fin m, ψ '' {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}) |>.preimage Subtype.val) ∧
      Set.range F_sub.framing ⊆ F.framing '' handleInterior ∧
      IsOpen U_34 ∧ IsCompact S_far ∧
      S_far = F.core '' {w : ClosedD2 | w.1 ∉ U_34} ∧
      Disjoint (Set.range F_sub.core) S_far ∧
      (∀ x_F : Euc 2, x_F ∈ OpenD2 → ∀ b_F : Euc 2, 0 < ‖b_F‖ → ‖b_F‖ < 1 →
        ∀ w : ClosedD2, w.1 ∈ U_34 → F_sub.extMap (euc2ProdToEuc4 (x_F, b_F)) ≠ F.core w) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  have : CompactSpace StandardHandle := swarmW04E_compactSpace_handle
  have : CompactSpace attachingRegion :=
    isCompact_iff_compactSpace.mp
      ((isClosed_sphere (x := (0 : Euc2)) (ε := 1)).preimage
        (continuous_subtype_val.comp continuous_fst)).isCompact
  have hψ_open : ∀ u, u ∈ OpenD2 ↔ ψ u ∈ OpenD2 := fun u => by
    constructor
    · intro hu; by_contra hnot
      have hge : 1 ≤ ‖ψ u‖ := by rwa [OpenD2, mem_ball_zero_iff, not_lt] at hnot
      have hEq := (hψ_fix (ψ u) hge).2
      rw [ψ.symm_apply_apply] at hEq
      have hu_lt : ‖u‖ < 1 := mem_ball_zero_iff.mp hu
      rw [← hEq] at hge; linarith
    · intro hu; by_contra hnot
      have hge : 1 ≤ ‖u‖ := by rwa [OpenD2, mem_ball_zero_iff, not_lt] at hnot
      have hEq := (hψ_fix u hge).1
      have hu_lt : ‖ψ u‖ < 1 := mem_ball_zero_iff.mp hu
      rw [hEq] at hu_lt; linarith
  have hψinv_open : ∀ u, u ∈ OpenD2 ↔ ψ.symm u ∈ OpenD2 := fun u => by
    simpa only [ψ.apply_symm_apply] using (hψ_open (ψ.symm u)).symm
  let R (j : Fin m) : Set (Euc 2) := {w : Euc 2 | |w 0| ≤ a j ∧ |w 1 - y j| ≤ b j}
  let Z_ψ : Set (Euc 2) := ψ.symm '' Z
  have hZψ_fin : Z_ψ.Finite := hZ.image _
  let Ω_ψ : Set (Euc 2) := OpenD2 \ (Z_ψ ∪ ⋃ j : Fin m, R j)
  let Ω_F : Set (Euc 2) := OpenD2 \ (Z ∪ ⋃ j : Fin m, ψ '' R j)
  have hψ_Ω : ∀ w, w ∈ Ω_ψ ↔ ψ w ∈ Ω_F := fun w => by
    refine and_congr (hψ_open w) (not_congr (or_congr ?_ ?_))
    · exact ⟨fun ⟨z, hz, hEq⟩ => by rw [← hEq, ψ.apply_symm_apply]; exact hz,
        fun h => ⟨ψ w, h, ψ.symm_apply_apply w⟩⟩
    · simp only [mem_iUnion, mem_image]
      exact ⟨fun ⟨j, hj⟩ => ⟨j, w, hj, rfl⟩, fun ⟨j, w', hw', hEq⟩ => ⟨j, (ψ.injective hEq) ▸ hw'⟩⟩
  let u₀ : Euc 2 := ψ.symm x_start
  let v₀ : Euc 2 := ψ.symm x_end
  have hu₀_Ω : u₀ ∈ Ω_ψ := (hψ_Ω u₀).mpr (by rw [show ψ u₀ = x_start from ψ.apply_symm_apply x_start]; exact hxs)
  have hv₀_Ω : v₀ ∈ Ω_ψ := (hψ_Ω v₀).mpr (by rw [show ψ v₀ = x_end from ψ.apply_symm_apply x_end]; exact hxe)
  have huv_ne : u₀ ≠ v₀ := fun h => hne (ψ.symm.injective h)
  have hΩψ_open : IsOpen Ω_ψ := by
    refine Metric.isOpen_ball.sdiff (hZψ_fin.isClosed.union (isCompact_iUnion fun j => ?_).isClosed)
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs
          continuous_const))
      ((hR_sub j).trans Metric.ball_subset_closedBall)
  obtain ⟨δ₀, hδ₀_pos, hδ₀_sub⟩ := Metric.isOpen_iff.mp hΩψ_open u₀ hu₀_Ω
  -- Pick `u₁ = u₀ + (δ₀/4) • e₀ ∈ ball u₀ (δ₀/2) \ {u₀}`
  let e₀ : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he₀_norm : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  let u₁ : Euc 2 := u₀ + (δ₀ / 4 : ℝ) • e₀
  have hu₁_ne : u₁ ≠ u₀ := fun h => by
    have h0 : (δ₀ / 4 : ℝ) • e₀ = 0 := by
      have := congrArg (fun z : Euc 2 => z - u₀) h; simpa [u₁] using this
    have hn := congrArg norm h0
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one, norm_zero] at hn
    linarith
  have hu₁_Ω : u₁ ∈ Ω_ψ := hδ₀_sub (by
    rw [Metric.mem_ball, dist_eq_norm]
    have hsub : u₁ - u₀ = (δ₀ / 4 : ℝ) • e₀ := by dsimp only [u₁]; abel
    rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), he₀_norm, mul_one]
    linarith)
  -- Move `u₁ ↦ v₀` inside `Ω_ψ' := OpenD2 \ (insert u₀ Z_ψ ∪ ⋃ R j)` fixing `u₀` and `Ω_ψᶜ`!
  let Z_ψ' : Set (Euc 2) := insert u₀ Z_ψ
  have hu₁_Ω' : u₁ ∈ OpenD2 \ (Z_ψ' ∪ ⋃ j : Fin m, R j) :=
    ⟨hu₁_Ω.1, fun h => by
      rcases h with (heq | hZ') | hR
      · exact hu₁_ne heq
      · exact hu₁_Ω.2 (Or.inl hZ')
      · exact hu₁_Ω.2 (Or.inr hR)⟩
  have hv₀_Ω' : v₀ ∈ OpenD2 \ (Z_ψ' ∪ ⋃ j : Fin m, R j) :=
    ⟨hv₀_Ω.1, fun h => by
      rcases h with (heq | hZ') | hR
      · exact huv_ne heq.symm
      · exact hv₀_Ω.2 (Or.inl hZ')
      · exact hv₀_Ω.2 (Or.inr hR)⟩
  obtain ⟨γ, hγ_cont, hγ0, hγ1, hγ_mem⟩ :=
    swarmW04H_path_avoid_boxes_and_finset a b y ha hb hsep hR_sub (hZψ_fin.insert u₀) hu₁_Ω' hv₀_Ω'
  have hΩψ'_open : IsOpen (OpenD2 \ (Z_ψ' ∪ ⋃ j : Fin m, R j)) := by
    refine Metric.isOpen_ball.sdiff ((hZψ_fin.insert u₀).isClosed.union (isCompact_iUnion fun j => ?_).isClosed)
    exact (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.sub continuous_const).abs
          continuous_const))
      ((hR_sub j).trans Metric.ball_subset_closedBall)
  obtain ⟨Θ, hΘ_fix, hΘ_pres, hΘ_mv⟩ := swarmW04H_connected_move_diffeo hΩψ'_open hγ_cont hγ_mem
  rw [hγ0, hγ1] at hΘ_mv
  have hΘ_u0 : Θ.toEquiv u₀ = u₀ := hΘ_fix u₀ (fun h => h.2 (Or.inl (Set.mem_insert u₀ _)))
  have hΘ_Ω : ∀ w ∈ Ω_ψ, Θ.toEquiv w ∈ Ω_ψ := fun w hw => by
    by_cases hwu : w = u₀
    · rwa [hwu, hΘ_u0]
    · have hw' : w ∈ OpenD2 \ (Z_ψ' ∪ ⋃ j : Fin m, R j) :=
        ⟨hw.1, fun h => by
          rcases h with (rfl | hZ') | hR
          · exact hwu rfl
          · exact hw.2 (Or.inl hZ')
          · exact hw.2 (Or.inr hR)⟩
      have hres := hΘ_pres w hw'
      exact ⟨hres.1, fun h => hres.2 (by rcases h with hZ' | hR; exact Or.inl (Or.inr hZ'); exact Or.inr hR)⟩
  -- Define `Ψ_sub(w) := ψ (Θ (u₀ + (δ₀ / 2) • w))`
  let Ψ_sub : Euc 2 → Euc 2 := fun w => ψ (Θ.toEquiv (u₀ + (δ₀ / 2 : ℝ) • w))
  let Ψ_sub_inv : Euc 2 → Euc 2 := fun x => (2 / δ₀ : ℝ) • (Θ.toEquiv.symm (ψ.symm x) - u₀)
  have hΨ_linv : ∀ w, Ψ_sub_inv (Ψ_sub w) = w := fun w => by
    dsimp only [Ψ_sub, Ψ_sub_inv]
    rw [ψ.symm_apply_apply, Θ.toEquiv.symm_apply_apply, add_sub_cancel_left, smul_smul]
    have h1 : (2 / δ₀ : ℝ) * (δ₀ / 2) = 1 := by field_simp [hδ₀_pos.ne']
    rw [h1, one_smul]
  have hΨ_rinv : ∀ x, Ψ_sub (Ψ_sub_inv x) = x := fun x => by
    dsimp only [Ψ_sub, Ψ_sub_inv]
    rw [smul_smul]
    have h1 : (δ₀ / 2 : ℝ) * (2 / δ₀) = 1 := by field_simp [hδ₀_pos.ne']
    rw [h1, one_smul, add_sub_cancel, Θ.toEquiv.apply_symm_apply, ψ.apply_symm_apply]
  have hΨ_cd : ContDiff ℝ ∞ Ψ_sub :=
    hψ_sm.comp (Θ.contDiff_toFun.comp (contDiff_const.add (contDiff_id.const_smul (δ₀ / 2 : ℝ))))
  have hΨinv_cd : ContDiff ℝ ∞ Ψ_sub_inv :=
    ((Θ.contDiff_invFun.comp hψinv_sm).sub contDiff_const).const_smul (2 / δ₀ : ℝ)
  have hΨ_bij : ∀ u, Function.Bijective (fderiv ℝ Ψ_sub u) := fun u => by
    have hc := fderiv_comp u (hΨinv_cd.differentiable (by simp) _) (hΨ_cd.differentiable (by simp) u)
    rw [show Ψ_sub_inv ∘ Ψ_sub = id from funext hΨ_linv, fderiv_id] at hc
    have hinj : Function.Injective (fderiv ℝ Ψ_sub u).toLinearMap := fun v₁ v₂ hv => by
      have h1 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₁) hc
      have h2 := congrArg (fun L : Euc 2 →L[ℝ] Euc 2 => L v₂) hc
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
      rw [h1, h2]; exact congrArg _ hv
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  have hΨ_0 : Ψ_sub 0 = x_start := by
    dsimp only [Ψ_sub]; rw [smul_zero, add_zero, hΘ_u0]; exact ψ.apply_symm_apply x_start
  have hΨ_half : Ψ_sub (WithLp.toLp 2 ![1 / 2, (0 : ℝ)]) = x_end := by
    have harg : u₀ + (δ₀ / 2 : ℝ) • (WithLp.toLp 2 ![1 / 2, (0 : ℝ)] : Euc 2) = u₁ := by
      dsimp only [u₁, e₀]; ext i; fin_cases i <;> simp; ring
    dsimp only [Ψ_sub]; rw [harg, hΘ_mv]; exact ψ.apply_symm_apply x_end
  have hΨ_mem_Ω : ∀ w : Euc 2, ‖w‖ ≤ 3 / 2 → Ψ_sub w ∈ Ω_F := fun w hw => by
    refine (hψ_Ω _).mp (hΘ_Ω _ (hδ₀_sub ?_))
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos (by positivity)]
    nlinarith [hw, hδ₀_pos]
  -- Local injectivity + injectivity on compact `closedBall 0 (3/2) × {0}` ⇒ global injectivity on `closedBall 0 (3/2) × closedBall 0 ε_v`!
  let G_raw : Euc 2 × Euc 2 → M := fun p => F.extMap (euc2ProdToEuc4 (Ψ_sub p.1, p.2))
  have hGraw_cont : Continuous G_raw :=
    F.contMDiff_extMap.continuous.comp
      (swarmW04C_contDiff_euc2ProdToEuc4.continuous.comp ((hΨ_cd.continuous.comp continuous_fst).prodMk continuous_snd))
  have hGraw_bij : ∀ p : Euc 2 × Euc 2, ‖p.1‖ ≤ 3 / 2 → ‖p.2‖ ≤ 1 →
      Function.Bijective (fderiv ℝ (chartAt Euc4 (G_raw p) ∘ G_raw) p) := by
    intro p hp1 hp2
    have hΨp_cl : Ψ_sub p.1 ∈ ClosedD2 := Metric.ball_subset_closedBall (hΨ_mem_Ω p.1 hp1).1
    let q_sh : StandardHandle := (⟨Ψ_sub p.1, hΨp_cl⟩, ⟨p.2, mem_closedBall_zero_iff.mpr hp2⟩)
    let T_map : Euc 2 × Euc 2 → Euc4 := fun q => euc2ProdToEuc4 (Ψ_sub q.1, q.2)
    have hT_hfd : HasFDerivAt T_map
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          ((fderiv ℝ Ψ_sub p.1).prodMap (ContinuousLinearMap.id ℝ (Euc 2)))) p :=
      euc4ProdCLE.symm.hasFDerivAt.comp p
        (((hΨ_cd.differentiable (by simp) p.1).hasFDerivAt.comp p hasFDerivAt_fst).prodMk hasFDerivAt_snd)
    have hT_bij : Function.Bijective (fderiv ℝ T_map p) := by
      rw [hT_hfd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp ((hΨ_bij p.1).prodMap Function.bijective_id)
    have hF_ch : DifferentiableAt ℝ (chartAt Euc4 (G_raw p) ∘ F.extMap) (T_map p) :=
      (contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
          ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
          (F.contMDiff_extMap (T_map p)))).differentiableAt (by simp)
    have hcomp : HasFDerivAt (chartAt Euc4 (G_raw p) ∘ G_raw)
        ((fderiv ℝ (chartAt Euc4 (G_raw p) ∘ F.extMap) (T_map p)).comp (fderiv ℝ T_map p)) p :=
      hF_ch.hasFDerivAt.comp p hT_hfd.differentiableAt.hasFDerivAt
    rw [hcomp.fderiv]
    exact (hF_bij q_sh).comp hT_bij
  have hGraw_core_inj : Set.InjOn G_raw (Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ ({0} : Set (Euc 2))) := by
    rintro ⟨w₁, v₁⟩ ⟨hw₁, hv₁⟩ ⟨w₂, v₂⟩ ⟨hw₂, hv₂⟩ hEq
    rw [Set.mem_singleton_iff] at hv₁ hv₂; subst hv₁; subst hv₂
    have h1_Ω := hΨ_mem_Ω w₁ (mem_closedBall_zero_iff.mp hw₁)
    have h2_Ω := hΨ_mem_Ω w₂ (mem_closedBall_zero_iff.mp hw₂)
    let u₁' : ClosedD2 := ⟨Ψ_sub w₁, Metric.ball_subset_closedBall h1_Ω.1⟩
    let u₂' : ClosedD2 := ⟨Ψ_sub w₂, Metric.ball_subset_closedBall h2_Ω.1⟩
    have hcore_eq : F.core u₁' = F.core u₂' := by
      change F.framing (u₁', ⟨0, mem_closedBall_self zero_le_one⟩) =
        F.framing (u₂', ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← F.extMap_eq, ← F.extMap_eq]
      exact hEq
    have hu_eq : u₁' = u₂' := by
      by_contra hne'
      exact h1_Ω.2 (Or.inl (hZ_dp u₁' u₂' hne' hcore_eq).1)
    have hw_eq : w₁ = w₂ := by
      have := congrArg Subtype.val hu_eq
      change Ψ_sub w₁ = Ψ_sub w₂ at this
      have := congrArg Ψ_sub_inv this
      rwa [hΨ_linv, hΨ_linv] at this
    exact Prod.ext hw_eq rfl
  -- Compactness extraction of `ε_v ∈ (0, 1)` making `G_raw` injective on `closedBall 0 (3/2) × closedBall 0 ε_v`
  have hεv_ex : ∃ ε_v : ℝ, 0 < ε_v ∧ ε_v < 1 ∧
      Set.InjOn G_raw (Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) ε_v) := by
    by_contra hno
    push Not at hno
    have hseq : ∀ n : ℕ, ∃ p q : Euc 2 × Euc 2,
        p.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ∧ ‖p.2‖ ≤ 1 / (n + 2 : ℝ) ∧
        q.1 ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ∧ ‖q.2‖ ≤ 1 / (n + 2 : ℝ) ∧
        G_raw p = G_raw q ∧ p ≠ q := fun n => by
      have hpos : (0 : ℝ) < 1 / (n + 2 : ℝ) := by positivity
      have hlt : 1 / (n + 2 : ℝ) < 1 := by rw [div_lt_one (by positivity)]; linarith
      have hnot_inj := hno (1 / (n + 2 : ℝ)) hpos hlt
      unfold Set.InjOn at hnot_inj; push Not at hnot_inj
      obtain ⟨p, hp, q, hq, hEq, hne⟩ := hnot_inj
      exact ⟨p, q, hp.1, mem_closedBall_zero_iff.mp hp.2, hq.1, mem_closedBall_zero_iff.mp hq.2, hEq, hne⟩
    choose ps qs hps1 hps2 hqs1 hqs2 hEqs hnes using hseq
    have hK_cpt : IsCompact ((Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1) ×ˢ
        (Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1)) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).prod
        ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _))
    have hmem_K : ∀ n, (ps n, qs n) ∈ (Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1) ×ˢ
        (Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) 1) := fun n =>
      ⟨⟨hps1 n, mem_closedBall_zero_iff.mpr ((hps2 n).trans (by rw [div_le_one (by positivity)]; linarith))⟩,
       ⟨hqs1 n, mem_closedBall_zero_iff.mpr ((hqs2 n).trans (by rw [div_le_one (by positivity)]; linarith))⟩⟩
    obtain ⟨⟨p₀, q₀⟩, hpq_K, φ, hφ_mono, hφ_lim⟩ := hK_cpt.tendsto_subseq hmem_K
    have hp_lim : Tendsto (ps ∘ φ) atTop (𝓝 p₀) := (continuous_fst.tendsto _).comp hφ_lim
    have hq_lim : Tendsto (qs ∘ φ) atTop (𝓝 q₀) := (continuous_snd.tendsto _).comp hφ_lim
    have hzero : Tendsto (fun n : ℕ => 1 / ((φ n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
      have h1 : Tendsto (fun n : ℕ => (n : ℝ) + 2) atTop atTop :=
        tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds
      have h2 := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (h1.comp hφ_mono.tendsto_atTop)
      simpa using h2
    have hp0_2 : p₀.2 = 0 := by
      have hlim_n : Tendsto (fun n => ‖(ps (φ n)).2‖) atTop (𝓝 ‖p₀.2‖) :=
        (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hp_lim
      have hle : ‖p₀.2‖ ≤ 0 := le_of_tendsto_of_tendsto hlim_n hzero (Eventually.of_forall fun n => hps2 (φ n))
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hq0_2 : q₀.2 = 0 := by
      have hlim_n : Tendsto (fun n => ‖(qs (φ n)).2‖) atTop (𝓝 ‖q₀.2‖) :=
        (continuous_norm.comp continuous_snd).continuousAt.tendsto.comp hq_lim
      have hle : ‖q₀.2‖ ≤ 0 := le_of_tendsto_of_tendsto hlim_n hzero (Eventually.of_forall fun n => hqs2 (φ n))
      exact norm_eq_zero.mp (le_antisymm hle (norm_nonneg _))
    have hEq_lim : G_raw p₀ = G_raw q₀ :=
      tendsto_nhds_unique (hGraw_cont.continuousAt.tendsto.comp hp_lim)
        ((hGraw_cont.continuousAt.tendsto.comp hq_lim).congr fun n => (hEqs (φ n)).symm)
    have hpq_eq : p₀ = q₀ :=
      hGraw_core_inj ⟨hpq_K.1.1, hp0_2⟩ ⟨hpq_K.2.1, hq0_2⟩ hEq_lim
    subst hpq_eq
    let G_raw4 : Euc4 → M := fun z => G_raw (euc4ProdCLE z)
    have hGraw4_mdiff : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ G_raw4 :=
      F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
        ((hΨ_cd.comp (contDiff_fst.comp euc4ProdCLE.contDiff)).prodMk
          (contDiff_snd.comp euc4ProdCLE.contDiff))).contMDiff
    let z₀ : Euc4 := euc4ProdCLE.symm p₀
    have hz₀_eq : euc4ProdCLE z₀ = p₀ := euc4ProdCLE.apply_symm_apply p₀
    have hGraw4_bij : Function.Bijective (fderiv ℝ (chartAt Euc4 (G_raw4 z₀) ∘ G_raw4) z₀) := by
      have hG_ch : DifferentiableAt ℝ (chartAt Euc4 (G_raw p₀) ∘ G_raw) p₀ :=
        (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
            ((chartAt Euc4 _).open_source.mem_nhds (mem_chart_source _ _))).comp _
            (F.contMDiff_extMap.comp (euc4ProdCLE.symm.contDiff.comp
              ((hΨ_cd.comp contDiff_fst).prodMk contDiff_snd)).contMDiff).contMDiffAt)).differentiableAt
          (by simp)
      have hcomp : HasFDerivAt (chartAt Euc4 (G_raw p₀) ∘ G_raw4)
          ((fderiv ℝ (chartAt Euc4 (G_raw p₀) ∘ G_raw) p₀).comp euc4ProdCLE.toContinuousLinearMap) z₀ := by
        have h1 : HasFDerivAt (chartAt Euc4 (G_raw p₀) ∘ G_raw)
            (fderiv ℝ (chartAt Euc4 (G_raw p₀) ∘ G_raw) p₀) (euc4ProdCLE z₀) := by
          rw [hz₀_eq]; exact hG_ch.hasFDerivAt
        exact h1.comp z₀ euc4ProdCLE.hasFDerivAt
      have heq0 : G_raw4 z₀ = G_raw p₀ := congrArg G_raw hz₀_eq
      rw [heq0, hcomp.fderiv]
      exact (hGraw_bij p₀ (mem_closedBall_zero_iff.mp hpq_K.1.1)
        (by rw [hp0_2, norm_zero]; norm_num)).comp euc4ProdCLE.bijective
    obtain ⟨U4, hU4_nhds, hU4_inj⟩ := locally_inj_of_bijective_fderiv hGraw4_mdiff.contMDiffAt hGraw4_bij
    have hU_nhds : euc4ProdCLE.symm ⁻¹' U4 ∈ 𝓝 p₀ :=
      euc4ProdCLE.symm.continuous.continuousAt.preimage_mem_nhds hU4_nhds
    have hev : ∀ᶠ n in atTop, ps (φ n) ∈ euc4ProdCLE.symm ⁻¹' U4 ∧ qs (φ n) ∈ euc4ProdCLE.symm ⁻¹' U4 :=
      (hp_lim.eventually hU_nhds).and (hq_lim.eventually hU_nhds)
    obtain ⟨n, hpn, hqn⟩ := hev.exists
    have hEq4 : G_raw4 (euc4ProdCLE.symm (ps (φ n))) = G_raw4 (euc4ProdCLE.symm (qs (φ n))) := by
      dsimp only [G_raw4]; rw [euc4ProdCLE.apply_symm_apply, euc4ProdCLE.apply_symm_apply]
      exact hEqs (φ n)
    exact hnes (φ n) (euc4ProdCLE.symm.injective (hU4_inj hpn hqn hEq4))
  obtain ⟨ε_v, hεv_pos, hεv_lt1, hGraw_inj⟩ := hεv_ex
  -- Build `F_sub` on `ext_sub (z) := F.extMap (Ψ_sub z.1, ε_v • z.2)`
  let ext_sub : Euc4 → M := fun z => F.extMap (euc2ProdToEuc4 (Ψ_sub (euc4ToEuc2Prod z).1, ε_v • (euc4ToEuc2Prod z).2))
  have hext_sm : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_sub :=
    F.contMDiff_extMap.comp (swarmW04C_contDiff_euc2ProdToEuc4.comp
      ((hΨ_cd.comp swarmW04C_contDiff_fst).prodMk (swarmW04C_contDiff_snd.const_smul ε_v))).contMDiff
  have hext_inj_SH : Set.InjOn (fun p : StandardHandle => ext_sub (handleToEuc4 p)) Set.univ := by
    intro p₁ _ p₂ _ hEq
    have h1 : (p₁.1.1, ε_v • p₁.2.1) ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) ε_v :=
      ⟨mem_closedBall_zero_iff.mpr (by linarith [norm_le_one_of_closedD2 p₁.1]),
       mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεv_pos]; nlinarith [norm_le_one_of_closedD2 p₁.2])⟩
    have h2 : (p₂.1.1, ε_v • p₂.2.1) ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) ε_v :=
      ⟨mem_closedBall_zero_iff.mpr (by linarith [norm_le_one_of_closedD2 p₂.1]),
       mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεv_pos]; nlinarith [norm_le_one_of_closedD2 p₂.2])⟩
    have hpair := hGraw_inj h1 h2 (by simpa [ext_sub, G_raw, handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq)
    exact Prod.ext (Subtype.ext (Prod.mk.inj hpair).1)
      (Subtype.ext (smul_right_injective (Euc 2) hεv_pos.ne' (Prod.mk.inj hpair).2))
  have hrng_int : Set.range (fun p : StandardHandle => ext_sub (handleToEuc4 p)) ⊆ F.framing '' handleInterior := by
    rintro _ ⟨p, rfl⟩
    have h1_open : Ψ_sub p.1.1 ∈ OpenD2 := (hΨ_mem_Ω p.1.1 (by linarith [norm_le_one_of_closedD2 p.1])).1
    have h2_open : ε_v • p.2.1 ∈ OpenD2 := by
      rw [OpenD2, mem_ball_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hεv_pos]
      nlinarith [norm_le_one_of_closedD2 p.2, hεv_lt1]
    let q_sh : StandardHandle := (⟨Ψ_sub p.1.1, Metric.ball_subset_closedBall h1_open⟩,
      ⟨ε_v • p.2.1, Metric.ball_subset_closedBall h2_open⟩)
    refine ⟨q_sh, ⟨h1_open, h2_open⟩, ?_⟩
    rw [← F.extMap_eq]; dsimp only [ext_sub, q_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
  let b_sub : FramedDiskBoundary M K := {
    map := fun p => ext_sub (handleToEuc4 p.1)
    isEmbedding :=
      ((hext_sm.continuous.comp (isEmbedding_handleToEuc4.continuous.comp continuous_subtype_val)).isClosedEmbedding
        fun p₁ p₂ hEq => Subtype.ext (hext_inj_SH trivial trivial hEq)).isEmbedding
    disjoint_obstacle := F.disjoint_K.mono_left (by
      rintro _ ⟨p, rfl⟩
      exact Set.image_subset_range _ _ (hrng_int ⟨p.1, rfl⟩))
  }
  let F_sub : CInfFramedDisc b_sub := {
    framing := ⟨fun p => ext_sub (handleToEuc4 p), hext_sm.continuous.comp isEmbedding_handleToEuc4.continuous⟩
    agrees_boundary := fun _ => rfl
    disjoint_K := F.disjoint_K.mono_left (hrng_int.trans (Set.image_subset_range _ _))
    locally_injective := fun _ => ⟨Set.univ, Filter.univ_mem, hext_inj_SH⟩
    extMap := ext_sub
    contMDiff_extMap := hext_sm
    extMap_eq := fun _ => rfl
  }
  have hFsub_bij : SwarmW04EDiscBij F_sub := by
    intro p
    have h1_open : Ψ_sub p.1.1 ∈ OpenD2 := (hΨ_mem_Ω p.1.1 (by linarith [norm_le_one_of_closedD2 p.1])).1
    have h2_cl : ε_v • p.2.1 ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεv_pos]; nlinarith [norm_le_one_of_closedD2 p.2, hεv_lt1])
    let q_sh : StandardHandle := (⟨Ψ_sub p.1.1, Metric.ball_subset_closedBall h1_open⟩, ⟨ε_v • p.2.1, h2_cl⟩)
    let T4 : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (Ψ_sub (euc4ToEuc2Prod z).1, ε_v • (euc4ToEuc2Prod z).2)
    have hT4_hfd : HasFDerivAt T4
        ((euc4ProdCLE.symm : (Euc 2 × Euc 2) →L[ℝ] Euc4).comp
          (((fderiv ℝ Ψ_sub p.1.1).prodMap (ε_v • ContinuousLinearMap.id ℝ (Euc 2))).comp
            (euc4ProdCLE : Euc4 →L[ℝ] (Euc 2 × Euc 2)))) (handleToEuc4 p) := by
      have h1_eq : (euc4ToEuc2Prod (handleToEuc4 p)).1 = p.1.1 := by rw [euc4ToEuc2Prod_handleToEuc4]
      have h1 := ((hΨ_cd.differentiable (by simp) (euc4ToEuc2Prod (handleToEuc4 p)).1).hasFDerivAt.comp
        (handleToEuc4 p) (hasFDerivAt_fst.comp (handleToEuc4 p) euc4ProdCLE.hasFDerivAt))
      rw [h1_eq] at h1
      have h2 := (hasFDerivAt_snd.comp (handleToEuc4 p) euc4ProdCLE.hasFDerivAt).const_smul ε_v
      exact (euc4ProdCLE.symm.hasFDerivAt.comp (handleToEuc4 p) (h1.prodMk h2)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hsc_bij : Function.Bijective (ε_v • ContinuousLinearMap.id ℝ (Euc 2)) :=
      ⟨fun v₁ v₂ h => smul_right_injective (Euc 2) hεv_pos.ne' h,
       fun v => ⟨ε_v⁻¹ • v, by
         change ε_v • (ε_v⁻¹ • v) = v
         rw [smul_smul, mul_inv_cancel₀ hεv_pos.ne', one_smul]⟩⟩
    have hT4_bij : Function.Bijective (fderiv ℝ T4 (handleToEuc4 p)) := by
      rw [hT4_hfd.fderiv]
      exact euc4ProdCLE.symm.bijective.comp (((hΨ_bij p.1.1).prodMap hsc_bij).comp euc4ProdCLE.bijective)
    have hT4_val : T4 (handleToEuc4 p) = handleToEuc4 q_sh := by
      dsimp only [T4, q_sh, handleToEuc4]; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
    exact swarmW04D_bij_comp (F.contMDiff_extMap (T4 (handleToEuc4 p)))
      (by rw [hT4_val]; exact hF_bij q_sh) hT4_hfd.differentiableAt hT4_bij
  let U_34 : Set (Euc 2) := Ψ_sub '' Metric.ball (0 : Euc 2) (3 / 2)
  have hU34_open : IsOpen U_34 := by
    have hEq : U_34 = Ψ_sub_inv ⁻¹' Metric.ball (0 : Euc 2) (3 / 2) := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; rwa [Set.mem_preimage, hΨ_linv]
      · intro hx; exact ⟨Ψ_sub_inv x, hx, hΨ_rinv x⟩
    rw [hEq]; exact Metric.isOpen_ball.preimage hΨinv_cd.continuous
  let S_far : Set M := F.core '' {w : ClosedD2 | w.1 ∉ U_34}
  have hSfar_cpt : IsCompact S_far :=
    ((isClosed_compl_iff.mpr hU34_open).preimage continuous_subtype_val).isCompact.image F.core.continuous
  refine ⟨b_sub, F_sub, Ψ_sub, U_34, S_far, hΨ_cd, hΨ_bij, hΨ_0, hΨ_half, ?_, hFsub_bij, ?_, ?_,
    hrng_int, hU34_open, hSfar_cpt, rfl, ?_, ?_⟩
  · funext u
    change F.extMap (euc2ProdToEuc4 (Ψ_sub (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).1,
      ε_v • (euc4ToEuc2Prod (euc2ProdToEuc4 (u, 0))).2)) = F.extMap (euc2ProdToEuc4 (Ψ_sub u, 0))
    rw [euc4ToEuc2Prod_euc2ProdToEuc4, smul_zero]
  · intro x₁ _ x₂ _ hEq
    exact (Prod.mk.inj (hext_inj_SH trivial trivial hEq)).1
  · rintro _ ⟨x, rfl⟩
    have hx_Ω := hΨ_mem_Ω x.1 (by linarith [norm_le_one_of_closedD2 x])
    refine ⟨⟨Ψ_sub x.1, Metric.ball_subset_closedBall hx_Ω.1⟩, hx_Ω, ?_⟩
    change F.framing (⟨Ψ_sub x.1, _⟩, ⟨0, mem_closedBall_self zero_le_one⟩) = F_sub.core x
    rw [← F.extMap_eq]
    change F.extMap (euc2ProdToEuc4 (Ψ_sub x.1, 0)) =
      F.extMap (euc2ProdToEuc4 (Ψ_sub (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))).1,
        ε_v • (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))).2))
    rw [euc4ToEuc2Prod_handleToEuc4, smul_zero]
  · rw [Set.disjoint_left]
    rintro _ ⟨x, rfl⟩ ⟨w, hw_out, hw_eq⟩
    have hx_Ω := hΨ_mem_Ω x.1 (by linarith [norm_le_one_of_closedD2 x])
    let ux : ClosedD2 := ⟨Ψ_sub x.1, Metric.ball_subset_closedBall hx_Ω.1⟩
    have hEq_core : F.core w = F.core ux := by
      rw [hw_eq]
      change F_sub.core x = F.framing (ux, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [← F.extMap_eq]
      change F.extMap (euc2ProdToEuc4 (Ψ_sub (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))).1,
        ε_v • (euc4ToEuc2Prod (handleToEuc4 (x, ⟨0, _⟩))).2)) = _
      rw [euc4ToEuc2Prod_handleToEuc4, smul_zero]; rfl
    have hne_wu : w ≠ ux := fun h => hw_out (by
      rw [h]; exact ⟨x.1, mem_ball_zero_iff.mpr (by linarith [norm_le_one_of_closedD2 x]), rfl⟩)
    exact hx_Ω.2 (Or.inl (hZ_dp w ux hne_wu hEq_core).2)
  · intro x_F hxF b_F hb_pos hb_lt w hwU hEq
    obtain ⟨x₂, hx₂, hx₂_eq⟩ := hwU
    have h1 : (x_F, ε_v • b_F) ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) ε_v :=
      ⟨mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp hxF]),
       mem_closedBall_zero_iff.mpr (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hεv_pos]; nlinarith)⟩
    have h2 : (x₂, (0 : Euc 2)) ∈ Metric.closedBall (0 : Euc 2) (3 / 2) ×ˢ Metric.closedBall (0 : Euc 2) ε_v :=
      ⟨Metric.ball_subset_closedBall hx₂, mem_closedBall_zero_iff.mpr (by rw [norm_zero]; exact hεv_pos.le)⟩
    have hGeq : G_raw (x_F, ε_v • b_F) = G_raw (x₂, 0) := by
      dsimp only [G_raw]; rw [hx₂_eq]
      have hw_core : F.extMap (euc2ProdToEuc4 (w.1, 0)) = F.core w :=
        F.extMap_eq (w, ⟨0, mem_closedBall_self zero_le_one⟩)
      rw [hw_core]
      simpa [F_sub, ext_sub, euc4ToEuc2Prod_euc2ProdToEuc4] using hEq
    have hzero : ε_v • b_F = 0 := (Prod.mk.inj (hGraw_inj h1 h2 hGeq)).2
    have hb0 : b_F = 0 := smul_right_injective (Euc 2) hεv_pos.ne' (hzero.trans (smul_zero _).symm)
    rw [hb0, norm_zero] at hb_pos; exact lt_irrefl 0 hb_pos

end BoxAvoidingMiniDisc

/-! ## Section 2: Annulus Framing Restoration (`swarmW04H_restore_band_framing`) -/

section AnnulusFramingRestoration

/-- Smooth radial cutoff on `Euc 2` equal to `0` for `‖u‖ ≤ a` and `1` for `‖u‖ ≥ b` (`0 ≤ a < b`). -/
private def swarmW04HRadCut (a b : ℝ) (u : Euc 2) : ℝ :=
  Real.smoothTransition ((‖u‖ ^ 2 - a ^ 2) / (b ^ 2 - a ^ 2))

private lemma swarmW04HRadCut_contDiff (a b : ℝ) : ContDiff ℝ ∞ (swarmW04HRadCut a b) := by
  unfold swarmW04HRadCut
  exact Real.smoothTransition.contDiff.comp (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _)

private lemma swarmW04HRadCut_bounds (a b : ℝ) (u : Euc 2) :
    0 ≤ swarmW04HRadCut a b u ∧ swarmW04HRadCut a b u ≤ 1 :=
  ⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩

private lemma swarmW04HRadCut_zero {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : ‖u‖ ≤ a) :
    swarmW04HRadCut a b u = 0 := by
  unfold swarmW04HRadCut
  refine Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg ?_ ?_) <;> nlinarith [norm_nonneg u]

private lemma swarmW04HRadCut_one {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) {u : Euc 2} (hu : b ≤ ‖u‖) :
    swarmW04HRadCut a b u = 1 := by
  unfold swarmW04HRadCut
  have hden : 0 < b ^ 2 - a ^ 2 := by nlinarith
  refine Real.smoothTransition.one_of_one_le ((one_le_div hden).mpr ?_)
  nlinarith [norm_nonneg u]

/-- Smooth wide normal squash equal to `id` on `‖v‖ ≤ 17/16` and with `‖·‖ < 5/4` everywhere. -/
private def swarmW04HSqV (v : Euc 2) : Euc 2 :=
  swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) v

private lemma swarmW04HSqV_contDiff : ContDiff ℝ ∞ swarmW04HSqV :=
  swarmW04D_contDiff_sqR (by norm_num)

private lemma swarmW04HSqV_eq {v : Euc 2} (hv : ‖v‖ ≤ 17 / 16) : swarmW04HSqV v = v :=
  swarmW04D_sqR_eq (by norm_num) (by norm_num) hv

private lemma swarmW04HSqV_norm_lt (v : Euc 2) : ‖swarmW04HSqV v‖ < 5 / 4 := by
  unfold swarmW04HSqV
  have hsq : ‖swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) v‖ ^ 2 ≤ (17 / 16 : ℝ) ^ 2 * (1 + 1 / 16) :=
    swarmW04D_sqR_normSq_le (a := 17 / 16) (τ := 1 / 16) (by norm_num) (by norm_num) v
  have hlt : (17 / 16 : ℝ) ^ 2 * (1 + 1 / 16) < (5 / 4 : ℝ) ^ 2 := by norm_num
  nlinarith [norm_nonneg (swarmW04DSqR (17 / 16 : ℝ) (1 / 16 : ℝ) v)]

private lemma swarmW04HSqV_zero : swarmW04HSqV 0 = 0 :=
  swarmW04HSqV_eq (by norm_num)

/-- Block-matrix bijectivity perturbation lemma on `Euc 2 × Euc 2`: if `L : Euc 2 →L[ℝ] Euc 2`
satisfies `∀ y, ‖y‖ ≤ M * ‖L y‖` (`M > 0`), and `A : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)` is
sufficiently close to `[[Id, 0], [*, L]]` with bounded lower-left block `C`, then `A` is bijective! -/
private lemma swarmW04H_block_bijective {L : Euc 2 →L[ℝ] Euc 2} {A : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)}
    {M C η : ℝ} (hM : 0 < M) (hC : 0 ≤ C) (_hη0 : 0 ≤ η) (hη_half : η < 1 / 2)
    (hη_small : M * (2 * C + 1) * η < 1)
    (hL : ∀ y : Euc 2, ‖y‖ ≤ M * ‖L y‖)
    (h1 : ∀ du dv : Euc 2, ‖(A (du, dv)).1 - du‖ ≤ η * ‖du‖ + η * ‖dv‖)
    (h2 : ∀ du dv : Euc 2, ‖(A (du, dv)).2 - L dv‖ ≤ C * ‖du‖ + η * ‖dv‖) :
    Function.Bijective A := by
  have hinj : Function.Injective A.toLinearMap := by
    rw [injective_iff_map_eq_zero]
    rintro ⟨du, dv⟩ hEq
    have hEq1 : (A (du, dv)).1 = 0 := congrArg Prod.fst hEq
    have hEq2 : (A (du, dv)).2 = 0 := congrArg Prod.snd hEq
    have hdu_bd : ‖du‖ ≤ η * ‖du‖ + η * ‖dv‖ := by
      have := h1 du dv; rw [hEq1, zero_sub, norm_neg] at this; exact this
    have hdu_le : ‖du‖ ≤ 2 * η * ‖dv‖ := by nlinarith [norm_nonneg du, norm_nonneg dv]
    have hLdv_bd : ‖L dv‖ ≤ C * ‖du‖ + η * ‖dv‖ := by
      have := h2 du dv; rw [hEq2, zero_sub, norm_neg] at this; exact this
    have hdv_bd : ‖dv‖ ≤ M * (2 * C + 1) * η * ‖dv‖ := by
      have h3 := hL dv
      have h4 : C * ‖du‖ + η * ‖dv‖ ≤ (2 * C + 1) * η * ‖dv‖ := by
        nlinarith [hdu_le, hC, norm_nonneg dv]
      nlinarith
    have hdv0 : ‖dv‖ = 0 := by
      by_contra hne
      have hpos : 0 < ‖dv‖ := lt_of_le_of_ne (norm_nonneg dv) (Ne.symm hne)
      nlinarith
    have hdu0 : ‖du‖ = 0 := le_antisymm (by rw [hdv0, mul_zero] at hdu_le; exact hdu_le) (norm_nonneg du)
    exact Prod.ext (norm_eq_zero.mp hdu0) (norm_eq_zero.mp hdv0)
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

/-- Uniform compactness bound for a continuous function `g : X × Y → E` vanishing on `X × {0}`:
given compact `K ⊆ X` and open `U ⊇ K × {0}` on which `g` is continuous and `g (x, 0) = 0`,
for any `η > 0` there is `δ > 0` such that `‖g (x, v)‖ < η` for all `x ∈ K, ‖v‖ < δ`. -/
private lemma swarmW04H_uniform_small_of_zero {X E : Type*} [TopologicalSpace X] [SeminormedAddCommGroup E]
    {K : Set X} (hK : IsCompact K) {U : Set (X × Euc 2)} (hU : IsOpen U)
    (hKU : K ×ˢ ({0} : Set (Euc 2)) ⊆ U) {g : X × Euc 2 → E} (hg : ContinuousOn g U)
    (hg0 : ∀ x ∈ K, g (x, 0) = 0) {η : ℝ} (hη : 0 < η) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ K, ∀ v : Euc 2, ‖v‖ < δ → (x, v) ∈ U ∧ ‖g (x, v)‖ < η := by
  let W : Set (X × Euc 2) := U ∩ g ⁻¹' {e | ‖e‖ < η}
  have hW_open : IsOpen W := hg.isOpen_inter_preimage hU (isOpen_lt continuous_norm continuous_const)
  have hKW : K ×ˢ ({0} : Set (Euc 2)) ⊆ W := by
    rintro ⟨x, v⟩ ⟨hx, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    exact ⟨hKU ⟨hx, rfl⟩, by change ‖g (x, 0)‖ < η; rw [hg0 x hx, norm_zero]; exact hη⟩
  obtain ⟨u, v, -, hv_open, hKu, h0v, huv⟩ :=
    generalized_tube_lemma hK isCompact_singleton hW_open hKW
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.isOpen_iff.mp hv_open 0 (h0v rfl)
  refine ⟨δ, hδ_pos, fun x hx w hw => ?_⟩
  exact huv ⟨hKu hx, hball (mem_ball_zero_iff.mpr hw)⟩

set_option maxHeartbeats 400000 in
private lemma swarmW04H_uniform_clm_lower
    {A : Set (Euc 2)} (hA_cpt : IsCompact A) (hA_ne : A.Nonempty)
    {L : Euc 2 → (Euc 2 →L[ℝ] Euc 2)} (hL_cont : ContinuousOn L A)
    (hL_bij : ∀ u ∈ A, Function.Bijective (L u)) :
    ∃ M_inv : ℝ, 0 < M_inv ∧ ∀ u ∈ A, ∀ y : Euc 2, ‖y‖ ≤ M_inv * ‖L u y‖ := by
  let S1 : Set (Euc 2) := Metric.sphere (0 : Euc 2) 1
  have hAS_cpt : IsCompact (A ×ˢ S1) := hA_cpt.prod (isCompact_sphere _ _)
  let e1 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
  have he1_norm : ‖e1‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e1]
  obtain ⟨u₀, hu₀⟩ := hA_ne
  have hAS_ne : (A ×ˢ S1).Nonempty := ⟨(u₀, e1), hu₀, mem_sphere_zero_iff_norm.mpr he1_norm⟩
  have hcont_ev : ContinuousOn (fun p : Euc 2 × Euc 2 => ‖L p.1 p.2‖) (A ×ˢ S1) :=
    ((hL_cont.comp continuousOn_fst (fun _ hp => hp.1)).clm_apply continuousOn_snd).norm
  obtain ⟨p₀, hp₀, hp₀_min⟩ := hAS_cpt.exists_isMinOn hAS_ne hcont_ev
  have hm_pos : 0 < ‖L p₀.1 p₀.2‖ := by
    refine norm_pos_iff.mpr fun h0 => ?_
    have hp2_0 : p₀.2 = 0 := (hL_bij p₀.1 hp₀.1).1 (h0.trans (map_zero _).symm)
    have := mem_sphere_zero_iff_norm.mp hp₀.2
    rw [hp2_0, norm_zero] at this; norm_num at this
  refine ⟨‖L p₀.1 p₀.2‖⁻¹, inv_pos.mpr hm_pos, fun u hu y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  · have hy_pos : 0 < ‖y‖ := norm_pos_iff.mpr hy
    have hy_unit : ‖y‖⁻¹ • y ∈ S1 := by
      rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos),
        inv_mul_cancel₀ hy_pos.ne']
    have hmin : ‖L p₀.1 p₀.2‖ ≤ ‖L u (‖y‖⁻¹ • y)‖ := by
      rw [isMinOn_iff] at hp₀_min
      exact hp₀_min (u, ‖y‖⁻¹ • y) ⟨hu, hy_unit⟩
    rw [map_smul, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hy_pos)] at hmin
    have hmul : ‖L p₀.1 p₀.2‖ * ‖y‖ ≤ ‖L u y‖ := by
      have := mul_le_mul_of_nonneg_right hmin hy_pos.le
      rwa [mul_right_comm, inv_mul_cancel₀ hy_pos.ne', one_mul] at this
    rw [inv_mul_eq_div, le_div_iff₀ hm_pos, mul_comm]; exact hmul

private lemma swarmW04H_chart_transition_bij
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {e₀ : OpenPartialHomeomorph M Euc4}
    (he₀_max : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {x₀ : M} (hx_e : x₀ ∈ e₀.source) :
    let c := chartAt Euc4 x₀
    DifferentiableAt ℝ (e₀ ∘ c.symm) (c x₀) ∧
      Function.Bijective (fderiv ℝ (e₀ ∘ c.symm) (c x₀)) := by
  intro c
  have hx_c : x₀ ∈ c.source := mem_chart_source _ _
  have hc_max : c ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas _
  have hf1_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e₀ ∘ c.symm) (c x₀) :=
    ((contMDiffOn_of_mem_maximalAtlas he₀_max).contMDiffAt
      (by rw [c.left_inv hx_c]; exact e₀.open_source.mem_nhds hx_e)).comp (c x₀)
      ((contMDiffOn_symm_of_mem_maximalAtlas hc_max).contMDiffAt
        (c.open_target.mem_nhds (c.map_source hx_c)))
  have hf2_md : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (c ∘ e₀.symm) (e₀ x₀) :=
    ((contMDiffOn_of_mem_maximalAtlas hc_max).contMDiffAt
      (by rw [e₀.left_inv hx_e]; exact c.open_source.mem_nhds hx_c)).comp (e₀ x₀)
      ((contMDiffOn_symm_of_mem_maximalAtlas he₀_max).contMDiffAt
        (e₀.open_target.mem_nhds (e₀.map_source hx_e)))
  have hf1_diff : DifferentiableAt ℝ (e₀ ∘ c.symm) (c x₀) :=
    (contMDiffAt_iff_contDiffAt.mp hf1_md).differentiableAt (by simp)
  have hf2_diff : DifferentiableAt ℝ (c ∘ e₀.symm) (e₀ x₀) :=
    (contMDiffAt_iff_contDiffAt.mp hf2_md).differentiableAt (by simp)
  refine ⟨hf1_diff, ?_⟩
  have hev : (c ∘ e₀.symm) ∘ (e₀ ∘ c.symm) =ᶠ[𝓝 (c x₀)] id := by
    have h1 : c.target ∈ 𝓝 (c x₀) := c.open_target.mem_nhds (c.map_source hx_c)
    have h2 : c.symm ⁻¹' e₀.source ∈ 𝓝 (c x₀) :=
      (c.continuousAt_symm (c.map_source hx_c)).preimage_mem_nhds
        (by rw [c.left_inv hx_c]; exact e₀.open_source.mem_nhds hx_e)
    filter_upwards [Filter.inter_mem h1 h2] with y hy
    simp only [Function.comp_apply, id_eq]
    rw [e₀.left_inv hy.2, c.right_inv hy.1]
  have hf1_eq : (e₀ ∘ c.symm) (c x₀) = e₀ x₀ := by simp [c.left_inv hx_c]
  have h2 : HasFDerivAt (c ∘ e₀.symm) (fderiv ℝ (c ∘ e₀.symm) (e₀ x₀)) ((e₀ ∘ c.symm) (c x₀)) := by
    rw [hf1_eq]; exact hf2_diff.hasFDerivAt
  have hcomp := h2.comp (c x₀) hf1_diff.hasFDerivAt
  have hEqId := (hcomp.congr_of_eventuallyEq hev.symm).unique (hasFDerivAt_id (𝕜 := ℝ) (c x₀))
  have hinj : Function.Injective (fderiv ℝ (e₀ ∘ c.symm) (c x₀)).toLinearMap := fun a b hab => by
    calc a = (fderiv ℝ (c ∘ e₀.symm) (e₀ x₀)) ((fderiv ℝ (e₀ ∘ c.symm) (c x₀)) a) := by
            simpa using (congrArg (fun L : Euc4 →L[ℝ] Euc4 => L a) hEqId).symm
      _ = (fderiv ℝ (c ∘ e₀.symm) (e₀ x₀)) ((fderiv ℝ (e₀ ∘ c.symm) (c x₀)) b) := congrArg _ hab
      _ = b := by simpa using congrArg (fun L : Euc4 →L[ℝ] Euc4 => L b) hEqId
  exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

private lemma swarmW04H_contDiffOn_diffAt {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] {f : E → F} {s : Set E}
    (hs : IsOpen s) (hf : ContDiffOn ℝ ∞ f s) {x : E} (hx : x ∈ s) :
    DifferentiableAt ℝ f x :=
  (hf.contDiffAt (hs.mem_nhds hx)).differentiableAt (by simp)

set_option maxHeartbeats 600000 in
private lemma swarmW04H_annulus_deriv_props
    {r_in δ₁ : ℝ} (hr_in_pos : 0 < r_in) (hr_in_lt1 : r_in < 1) (hδ1_pos : 0 < δ₁)
    {U_ann : Set (Euc 2)} (hUann_open : IsOpen U_ann)
    (hA_sub : {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ U_ann)
    {H : Euc 2 × Euc 2 → Euc 2 × Euc 2}
    (hH_cd : ContDiffOn ℝ ∞ H (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁))
    (hH_core : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → H (u, 0) = (u, 0))
    (hH_bdy : ∀ u : Euc 2, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ < δ₁ → H (u, v) = (u, v))
    (hH_bij : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → Function.Bijective (fderiv ℝ H (u, 0))) :
    let L_H : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun u =>
      (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
        ((fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
    ContDiffOn ℝ ∞ L_H U_ann ∧
      (∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 →
        (fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) =
          ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) ∧
      (∀ u : Euc 2, ‖u‖ = 1 → L_H u = ContinuousLinearMap.id ℝ (Euc 2)) ∧
      (∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → Function.Bijective (L_H u)) := by
  intro L_H
  have hW_open : IsOpen (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁) := hUann_open.prod Metric.isOpen_ball
  have hfdH_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁) :=
    hH_cd.fderiv_of_isOpen hW_open (by simp)
  have hLH_cd : ContDiffOn ℝ ∞ L_H U_ann := by
    have hfd_u : ContDiffOn ℝ ∞ (fun u : Euc 2 => fderiv ℝ H (u, 0)) U_ann :=
      hfdH_cd.comp (contDiffOn_id.prodMk contDiffOn_const)
        (fun u hu => ⟨hu, Metric.mem_ball_self hδ1_pos⟩)
    let post : ((Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2)) →L[ℝ] (Euc 2 →L[ℝ] Euc 2) :=
      (ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2)
        (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
        ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2 × Euc 2)).flip
          (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
    exact post.contDiff.comp_contDiffOn hfd_u
  have hH_fd_core : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 →
      (fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) =
        ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2) := by
    let U_oa : Set (Euc 2) := {u : Euc 2 | r_in < ‖u‖ ∧ ‖u‖ < 1}
    have hUoa_open : IsOpen U_oa :=
      (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
    have hon_open : ∀ u ∈ U_oa,
        (fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) =
          ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2) := by
      intro u hu
      have hev : (fun x : Euc 2 => H (x, 0)) =ᶠ[𝓝 u] (fun x : Euc 2 => (x, (0 : Euc 2))) :=
        Filter.eventually_of_mem (hUoa_open.mem_nhds hu) fun x hx => hH_core x hx.1.le hx.2.le
      have hmem : (u, (0 : Euc 2)) ∈ U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁ :=
        ⟨hA_sub ⟨hu.1.le, hu.2.le⟩, Metric.mem_ball_self hδ1_pos⟩
      have hH_at : DifferentiableAt ℝ H (u, (0 : Euc 2)) :=
        swarmW04H_contDiffOn_diffAt hW_open hH_cd hmem
      have hlin : (ContinuousLinearMap.id ℝ (Euc 2)).prod (0 : Euc 2 →L[ℝ] Euc 2) =
          ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2) := by
        apply ContinuousLinearMap.ext; intro v; rfl
      have hinl : HasFDerivAt (fun x : Euc 2 => (x, (0 : Euc 2)))
          (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) u := by
        rw [← hlin]
        exact (hasFDerivAt_id (𝕜 := ℝ) u).prodMk (hasFDerivAt_const (𝕜 := ℝ) (0 : Euc 2) u)
      have hfd1 : fderiv ℝ (fun x : Euc 2 => H (x, 0)) u =
          (fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) :=
        (HasFDerivAt.comp (f := fun x : Euc 2 => (x, (0 : Euc 2))) (g := H) u
          hH_at.hasFDerivAt hinl).fderiv
      rw [← hfd1, hev.fderiv_eq, hinl.fderiv]
    intro u hu1 hu2
    have hu_pos : 0 < ‖u‖ := lt_of_lt_of_le hr_in_pos hu1
    let seq : ℕ → Euc 2 := fun n =>
      let t_n : ℝ := if ‖u‖ = 1 then 1 - (1 - r_in) / (n + 2 : ℝ)
        else if ‖u‖ = r_in then r_in + (1 - r_in) / (n + 2 : ℝ) else ‖u‖
      (t_n / ‖u‖) • u
    have hseq_in : ∀ n, seq n ∈ U_oa := fun n => by
      dsimp only [seq]
      have hpos : (0 : ℝ) < (1 - r_in) / (n + 2 : ℝ) := by
        have : 0 < 1 - r_in := by linarith
        positivity
      have hlt : (1 - r_in) / (n + 2 : ℝ) < 1 - r_in := by
        rw [div_lt_iff₀ (by positivity : (0 : ℝ) < n + 2)]
        nlinarith
      split_ifs with h1 h2
      · have ht_pos : 0 < 1 - (1 - r_in) / (n + 2 : ℝ) := by linarith
        change r_in < _ ∧ _ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hu_pos), div_mul_cancel₀ _ hu_pos.ne']
        exact ⟨by linarith, by linarith⟩
      · have ht_pos : 0 < r_in + (1 - r_in) / (n + 2 : ℝ) := by linarith
        change r_in < _ ∧ _ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos ht_pos hu_pos), div_mul_cancel₀ _ hu_pos.ne']
        exact ⟨by linarith, by linarith⟩
      · rw [div_self hu_pos.ne', one_smul]
        exact ⟨lt_of_le_of_ne hu1 (Ne.symm h2), lt_of_le_of_ne hu2 h1⟩
    have hseq_lim : Tendsto seq atTop (𝓝 u) := by
      dsimp only [seq]
      have hzero : Tendsto (fun n : ℕ => (1 - r_in) / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) :=
        tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
      split_ifs with h1 h2
      · have ht : Tendsto (fun n : ℕ => (1 - (1 - r_in) / ((n : ℝ) + 2)) / ‖u‖) atTop (𝓝 1) := by
          rw [h1]; simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub hzero).div_const 1
        simpa using ht.smul (tendsto_const_nhds (x := u))
      · have ht : Tendsto (fun n : ℕ => (r_in + (1 - r_in) / ((n : ℝ) + 2)) / ‖u‖) atTop (𝓝 1) := by
          rw [h2]; have h' := ((tendsto_const_nhds (x := r_in)).add hzero).div_const r_in
          simpa [div_self hr_in_pos.ne'] using h'
        simpa using ht.smul (tendsto_const_nhds (x := u))
      · simp [div_self hu_pos.ne']
    have hcont : ContinuousAt
        (fun x : Euc 2 => (fderiv ℝ H (x, 0)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) u := by
      have hfd_cont := hfdH_cd.continuousOn.comp
        (continuous_id.prodMk continuous_const).continuousOn
        (fun x hx => ⟨hx, Metric.mem_ball_self hδ1_pos⟩)
      have hpost : Continuous (fun L : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) =>
          L.comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))) :=
        ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2 × Euc 2)).flip
          (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous
      exact (hpost.comp_continuousOn hfd_cont).continuousAt (hUann_open.mem_nhds (hA_sub ⟨hu1, hu2⟩))
    exact tendsto_nhds_unique (hcont.tendsto.comp hseq_lim)
      (tendsto_const_nhds.congr fun n => (hon_open _ (hseq_in n)).symm)
  have hLH_bdy : ∀ u : Euc 2, ‖u‖ = 1 → L_H u = ContinuousLinearMap.id ℝ (Euc 2) := fun u hu => by
    have hev : (fun v : Euc 2 => (H (u, v)).2) =ᶠ[𝓝 (0 : Euc 2)] id :=
      Filter.eventually_of_mem (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hδ1_pos)) fun v hv => by
        dsimp only [id_eq]; rw [hH_bdy u hu v (mem_ball_zero_iff.mp hv)]
    have hH_at : DifferentiableAt ℝ H (u, (0 : Euc 2)) :=
      swarmW04H_contDiffOn_diffAt hW_open hH_cd ⟨hA_sub ⟨by linarith, hu.le⟩, Metric.mem_ball_self hδ1_pos⟩
    have hinr : HasFDerivAt (fun v : Euc 2 => (u, v))
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) (0 : Euc 2) :=
      ((hasFDerivAt_const (𝕜 := ℝ) u (0 : Euc 2)).prodMk (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2))).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    have hfd1 : HasFDerivAt (fun v : Euc 2 => (H (u, v)).2) (L_H u) (0 : Euc 2) :=
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := H (u, 0))).comp (0 : Euc 2)
        (hH_at.hasFDerivAt.comp (0 : Euc 2) hinr)
    rw [← hfd1.fderiv, hev.fderiv_eq, (hasFDerivAt_id (𝕜 := ℝ) (0 : Euc 2)).fderiv]
  have hLH_bij : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → Function.Bijective (L_H u) := fun u hu1 hu2 => by
    have hinj : Function.Injective (L_H u).toLinearMap := by
      rw [injective_iff_map_eq_zero]
      intro v hv
      have h1 : (fderiv ℝ H (u, 0) (0, v)).2 = 0 := hv
      let w := (fderiv ℝ H (u, 0) (0, v)).1
      have h2 : fderiv ℝ H (u, 0) (w, 0) = (w, 0) :=
        congrArg (fun L : Euc 2 →L[ℝ] (Euc 2 × Euc 2) => L w) (hH_fd_core u hu1 hu2)
      have h3 : fderiv ℝ H (u, 0) (-w, v) = (0, 0) := by
        have hsub : ((-w, v) : Euc 2 × Euc 2) = (0, v) - (w, 0) := by ext <;> simp
        rw [hsub, map_sub, h2]
        refine Prod.ext ?_ ?_
        · change w - w = 0; exact sub_self w
        · change (fderiv ℝ H (u, 0) (0, v)).2 - 0 = 0; rw [h1, sub_zero]
      have hzero : (-w, v) = (0, 0) := (hH_bij u hu1 hu2).1 (h3.trans (map_zero _).symm)
      exact (Prod.mk.inj hzero).2
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  exact ⟨hLH_cd, hH_fd_core, hLH_bdy, hLH_bij⟩

private lemma swarmW04H_ball_mvt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r C : ℝ} (hr : 0 < r)
    {f : Euc 2 → E}
    (hf_diff : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, DifferentiableAt ℝ f x)
    (hf_bd : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, ‖fderiv ℝ f x‖ ≤ C)
    {w : Euc 2} (hw : w ∈ Metric.closedBall (0 : Euc 2) r) :
    ‖f w - f 0‖ ≤ C * ‖w‖ := by
  have hmvt := (convex_closedBall (0 : Euc 2) r).norm_image_sub_le_of_norm_fderiv_le
    hf_diff hf_bd (mem_closedBall_self hr.le) hw
  simpa only [sub_zero] using hmvt

private lemma swarmW04H_ball_mvt_zero
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {r C : ℝ} (hr : 0 < r) (_hC : 0 ≤ C)
    {f : Euc 2 → E} (hf0 : f 0 = 0)
    (hf_diff : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, DifferentiableAt ℝ f x)
    (hf_bd : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, ‖fderiv ℝ f x‖ ≤ C)
    {w : Euc 2} (hw : w ∈ Metric.closedBall (0 : Euc 2) r) :
    ‖f w‖ ≤ C * ‖w‖ := by
  simpa [hf0] using swarmW04H_ball_mvt hr hf_diff hf_bd hw

private lemma swarmW04H_snd_slice_mvt
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {W : Set (Euc 2 × Euc 2)} (hW : IsOpen W)
    {F : Euc 2 × Euc 2 → E} (hF : ContDiffOn ℝ ∞ F W)
    {u : Euc 2} {r C : ℝ} (hr : 0 < r) (hC : 0 ≤ C)
    (hsub : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, (u, x) ∈ W)
    (hbd : ∀ x ∈ Metric.closedBall (0 : Euc 2) r, ‖fderiv ℝ F (u, x)‖ ≤ C)
    {w : Euc 2} (hw : w ∈ Metric.closedBall (0 : Euc 2) r) :
    ‖F (u, w) - F (u, 0)‖ ≤ C * ‖w‖ := by
  have hfd : ∀ x ∈ Metric.closedBall (0 : Euc 2) r,
      HasFDerivAt (fun y : Euc 2 => F (u, y))
        ((fderiv ℝ F (u, x)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) x := fun x hx => by
    have hinr : HasFDerivAt (fun y : Euc 2 => (u, y))
        (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) x :=
      ((hasFDerivAt_const (𝕜 := ℝ) u x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv
        (ContinuousLinearMap.ext fun _ => rfl)
    exact (swarmW04H_contDiffOn_diffAt hW hF (hsub x hx)).hasFDerivAt.comp x hinr
  refine swarmW04H_ball_mvt (f := fun y : Euc 2 => F (u, y)) hr
    (fun x hx => (hfd x hx).differentiableAt) (fun x hx => ?_) hw
  rw [(hfd x hx).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ hC fun y => calc
    ‖fderiv ℝ F (u, x) (0, y)‖
        ≤ ‖fderiv ℝ F (u, x)‖ * ‖((0 : Euc 2), y)‖ := ContinuousLinearMap.le_opNorm _ _
    _ ≤ C * ‖y‖ := by
        rw [show ‖((0 : Euc 2), y)‖ = ‖y‖ by simp [Prod.norm_def]]
        exact mul_le_mul_of_nonneg_right (hbd x hx) (norm_nonneg y)

private lemma swarmW04H_prod_conj_bij
    {U : Set (Euc 2 × Euc 2)} (hU : IsOpen U)
    {G : Euc 2 × Euc 2 → Euc 2 × Euc 2} (hG : ContDiffOn ℝ ∞ G U)
    {z : Euc4} (hz : euc4ToEuc2Prod z ∈ U)
    (hbij : Function.Bijective (fderiv ℝ G (euc4ToEuc2Prod z))) :
    let G4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (G (euc4ToEuc2Prod w))
    DifferentiableAt ℝ G4 z ∧ Function.Bijective (fderiv ℝ G4 z) := by
  intro G4
  have hGd : DifferentiableAt ℝ G (euc4ToEuc2Prod z) := swarmW04H_contDiffOn_diffAt hU hG hz
  have hcomp : HasFDerivAt G4
      (euc4ProdCLE.symm.toContinuousLinearMap.comp
        ((fderiv ℝ G (euc4ToEuc2Prod z)).comp euc4ProdCLE.toContinuousLinearMap)) z :=
    euc4ProdCLE.symm.hasFDerivAt.comp z (hGd.hasFDerivAt.comp z euc4ProdCLE.hasFDerivAt)
  exact ⟨hcomp.differentiableAt, by
    rw [hcomp.fderiv]
    exact euc4ProdCLE.symm.bijective.comp (hbij.comp euc4ProdCLE.bijective)⟩

private def swarmW04HSmulCLE {c : ℝ} (hc : c ≠ 0) : Euc 2 ≃L[ℝ] Euc 2 :=
  { toFun := fun v => c • v
    invFun := fun v => c⁻¹ • v
    map_add' := fun _ _ => smul_add c _ _
    map_smul' := fun r v => by change c • (r • v) = r • (c • v); rw [smul_comm]
    left_inv := fun v => by simp [smul_smul, inv_mul_cancel₀ hc]
    right_inv := fun v => by simp [smul_smul, mul_inv_cancel₀ hc]
    continuous_toFun := continuous_const_smul c
    continuous_invFun := continuous_const_smul c⁻¹ }

private lemma swarmW04H_subband1_bij
    {a₁ a₂ ε M_inv M_L C_χ C_L C_H C_H2 η : ℝ}
    (hε_pos : 0 < ε) (hMinv_pos : 0 < M_inv) (hML_pos : 0 < M_L)
    (hCχ_nn : 0 ≤ C_χ) (hCL_nn : 0 ≤ C_L) (hCH_nn : 0 ≤ C_H) (hCH2_nn : 0 ≤ C_H2)
    (hη_pos : 0 < η) (hη_half : η < 1 / 2)
    (hη_small : M_inv * (2 * (C_L + C_χ * (C_H + M_L) + (C_H2 + C_L)) + 1) * η < 1)
    {H : Euc 2 × Euc 2 → Euc 2 × Euc 2} {L_H : Euc 2 → (Euc 2 →L[ℝ] Euc 2)}
    {u v : Euc 2} (hv_le1 : ‖v‖ ≤ 1)
    (hH_at : DifferentiableAt ℝ H (u, ε • v))
    (hLH_at : DifferentiableAt ℝ L_H u)
    (hL_low : ∀ y : Euc 2, ‖y‖ ≤ M_inv * ‖L_H u y‖)
    (hL_up : ‖L_H u‖ ≤ M_L)
    (hχ_bd : ‖fderiv ℝ (swarmW04HRadCut a₁ a₂) u‖ ≤ C_χ)
    (hCL_bd : ‖fderiv ℝ L_H u‖ ≤ C_L)
    (hCH_bd : ‖fderiv ℝ H (u, ε • v)‖ ≤ C_H)
    (hεCH : ε * C_H ≤ η / 3)
    (hHsnd : ‖(H (u, ε • v)).2‖ ≤ C_H * ε)
    (hHfst : ‖(H (u, ε • v)).1 - u‖ ≤ η / (3 * (C_χ + 1)))
    (hdu1 : ‖(fderiv ℝ H (u, ε • v)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) -
        ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)‖ ≤ η / 3)
    (hdu2 : ∀ du : Euc 2, ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖ ≤ C_H2 * ε * ‖du‖)
    (hdv2 : ‖(ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
        ((fderiv ℝ H (u, ε • v)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) - L_H u‖ ≤ η) :
    Function.Bijective (fderiv ℝ
      (fun q : Euc 2 × Euc 2 =>
        (1 - swarmW04HRadCut a₁ a₂ q.1) • H (q.1, ε • q.2) +
          swarmW04HRadCut a₁ a₂ q.1 • (q.1, ε • L_H q.1 q.2)) (u, v)) := by
  let χ₁ := swarmW04HRadCut a₁ a₂
  let G₁ : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun q =>
    (1 - χ₁ q.1) • H (q.1, ε • q.2) + χ₁ q.1 • (q.1, ε • L_H q.1 q.2)
  have hχ1_at : DifferentiableAt ℝ χ₁ u :=
    (swarmW04HRadCut_contDiff a₁ a₂).differentiable (by simp) u
  have hχ1_b := swarmW04HRadCut_bounds a₁ a₂ u
  let dχ : (Euc 2 × Euc 2) →L[ℝ] ℝ :=
    (fderiv ℝ χ₁ u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))
  let Sε : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)) +
    (ε • ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))
  have hdH : HasFDerivAt (fun q : Euc 2 × Euc 2 => H (q.1, ε • q.2))
      ((fderiv ℝ H (u, ε • v)).comp Sε) (u, v) := by
    have hS : HasFDerivAt (fun q : Euc 2 × Euc 2 => (q.1, ε • q.2)) Sε (u, v) :=
      ((hasFDerivAt_fst (𝕜 := ℝ) (p := (u, v))).prodMk
        ((hasFDerivAt_snd (𝕜 := ℝ) (p := (u, v))).const_smul ε)).congr_fderiv
        (ContinuousLinearMap.ext fun ⟨_, _⟩ => by ext <;> simp [Sε])
    exact hH_at.hasFDerivAt.comp (u, v) hS
  have hdχ : HasFDerivAt (fun q : Euc 2 × Euc 2 => χ₁ q.1) dχ (u, v) :=
    HasFDerivAt.comp (f := Prod.fst) (g := χ₁) (u, v) hχ1_at.hasFDerivAt
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := (u, v)))
  have hdL : HasFDerivAt (fun q : Euc 2 × Euc 2 => L_H q.1 q.2)
      (((fderiv ℝ L_H u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).flip v +
        (L_H u).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))) (u, v) :=
    ((HasFDerivAt.comp (f := Prod.fst) (g := L_H) (u, v) hLH_at.hasFDerivAt
      (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := (u, v)))).clm_apply
      (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := (u, v)))).congr_fderiv (add_comm _ _)
  have hdT := (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, v))).prodMk (hdL.const_smul ε)
  have hd1 := ((hasFDerivAt_const (𝕜 := ℝ) (1 : ℝ) (u, v)).sub hdχ).smul hdH
  have hd2 := hdχ.smul hdT
  have hdG1 := hd1.add hd2
  have hG1_eval : ∀ du dv : Euc 2,
      fderiv ℝ G₁ (u, v) (du, dv) =
        (1 - χ₁ u) • fderiv ℝ H (u, ε • v) (du, ε • dv) +
        χ₁ u • (du, ε • (fderiv ℝ L_H u du v + L_H u dv)) -
        (fderiv ℝ χ₁ u du) • (H (u, ε • v) - (u, ε • L_H u v)) := by
    intro du dv
    have hfdG : fderiv ℝ G₁ (u, v) = _ := hdG1.fderiv
    rw [hfdG]
    have hS_ev : Sε (du, dv) = (du, ε • dv) := by ext <;> simp [Sε]
    have hdχ_ev : dχ (du, dv) = fderiv ℝ χ₁ u du := rfl
    change ((1 - χ₁ u) • fderiv ℝ H (u, ε • v) (Sε (du, dv)) +
        (0 - dχ (du, dv)) • H (u, ε • v)) +
        (χ₁ u • (du, ε • (fderiv ℝ L_H u du v + L_H u dv)) +
          dχ (du, dv) • (u, ε • L_H u v)) = _
    rw [hS_ev, hdχ_ev, zero_sub, neg_smul]
    module
  let D_inv : (Euc 2 × Euc 2) ≃L[ℝ] (Euc 2 × Euc 2) :=
    (ContinuousLinearEquiv.refl ℝ (Euc 2)).prodCongr
      (swarmW04HSmulCLE (inv_ne_zero hε_pos.ne'))
  let A_mat : (Euc 2 × Euc 2) →L[ℝ] (Euc 2 × Euc 2) :=
    D_inv.toContinuousLinearMap.comp (fderiv ℝ G₁ (u, v))
  have hsplit : ∀ du dv : Euc 2, fderiv ℝ H (u, ε • v) (du, ε • dv) =
      fderiv ℝ H (u, ε • v) (du, 0) + ε • fderiv ℝ H (u, ε • v) (0, dv) := fun du dv => by
    rw [← map_smul, ← map_add]; congr 1; ext <;> simp
  have hCbig_nn : 0 ≤ C_L + C_χ * (C_H + M_L) + (C_H2 + C_L) := by positivity
  have hA_bij : Function.Bijective A_mat := by
    refine swarmW04H_block_bijective (L := L_H u) (M := M_inv)
      (C := C_L + C_χ * (C_H + M_L) + (C_H2 + C_L)) (η := η)
      hMinv_pos hCbig_nn hη_pos.le hη_half hη_small hL_low ?_ ?_
    · intro du dv
      have hEq : (A_mat (du, dv)).1 - du =
          (1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (du, 0)).1 - du) +
          ((1 - χ₁ u) * ε) • (fderiv ℝ H (u, ε • v) (0, dv)).1 -
          (fderiv ℝ χ₁ u du) • ((H (u, ε • v)).1 - u) := by
        change (fderiv ℝ G₁ (u, v) (du, dv)).1 - du = _
        rw [hG1_eval du dv, hsplit]
        simp only [Prod.fst_sub, Prod.fst_add, Prod.smul_fst]; module
      rw [hEq]
      have ht1 : ‖(1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (du, 0)).1 - du)‖ ≤ (η / 3) * ‖du‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [hχ1_b.2])]
        have hle : ‖(fderiv ℝ H (u, ε • v) (du, 0)).1 - du‖ ≤ (η / 3) * ‖du‖ := calc
          ‖(fderiv ℝ H (u, ε • v) (du, 0)).1 - du‖
              = ‖(((fderiv ℝ H (u, ε • v)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) -
                  ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) du).1‖ := by simp
          _ ≤ ‖((fderiv ℝ H (u, ε • v)).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) -
                  ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) du‖ := norm_fst_le _
          _ ≤ _ * ‖du‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (η / 3) * ‖du‖ := mul_le_mul_of_nonneg_right hdu1 (norm_nonneg du)
        calc (1 - χ₁ u) * ‖(fderiv ℝ H (u, ε • v) (du, 0)).1 - du‖
            ≤ 1 * ((η / 3) * ‖du‖) :=
              mul_le_mul (by linarith only [hχ1_b.1]) hle (norm_nonneg _) zero_le_one
          _ = (η / 3) * ‖du‖ := one_mul _
      have ht2 : ‖((1 - χ₁ u) * ε) • (fderiv ℝ H (u, ε • v) (0, dv)).1‖ ≤ η * ‖dv‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith only [hχ1_b.2]) hε_pos.le)]
        have hle : ‖(fderiv ℝ H (u, ε • v) (0, dv)).1‖ ≤ C_H * ‖dv‖ := calc
          ‖(fderiv ℝ H (u, ε • v) (0, dv)).1‖ ≤ ‖fderiv ℝ H (u, ε • v) (0, dv)‖ := norm_fst_le _
          _ ≤ ‖fderiv ℝ H (u, ε • v)‖ * ‖((0 : Euc 2), dv)‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ C_H * ‖dv‖ := by
              rw [show ‖((0 : Euc 2), dv)‖ = ‖dv‖ by simp [Prod.norm_def]]
              exact mul_le_mul_of_nonneg_right hCH_bd (norm_nonneg dv)
        calc (1 - χ₁ u) * ε * ‖(fderiv ℝ H (u, ε • v) (0, dv)).1‖
            ≤ 1 * ε * (C_H * ‖dv‖) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (by linarith only [hχ1_b.1]) hε_pos.le) hle
                (norm_nonneg _) (by positivity)
          _ = (ε * C_H) * ‖dv‖ := by ring
          _ ≤ (η / 3) * ‖dv‖ := mul_le_mul_of_nonneg_right hεCH (norm_nonneg dv)
          _ ≤ η * ‖dv‖ := by nlinarith only [hη_pos, norm_nonneg dv]
      have ht3 : ‖(fderiv ℝ χ₁ u du) • ((H (u, ε • v)).1 - u)‖ ≤ (η / 3) * ‖du‖ := by
        rw [norm_smul]
        have hχdu : ‖fderiv ℝ χ₁ u du‖ ≤ C_χ * ‖du‖ :=
          (ContinuousLinearMap.le_opNorm _ _).trans
            (mul_le_mul_of_nonneg_right hχ_bd (norm_nonneg du))
        have hprod : C_χ * (η / (3 * (C_χ + 1))) ≤ η / 3 := by
          calc C_χ * (η / (3 * (C_χ + 1))) = (η / 3) * (C_χ / (C_χ + 1)) := by
                field_simp [(show C_χ + 1 ≠ 0 by linarith only [hCχ_nn])]
            _ ≤ (η / 3) * 1 := mul_le_mul_of_nonneg_left
                ((div_le_one (by linarith only [hCχ_nn])).mpr (by linarith only [hCχ_nn])) (by positivity)
            _ = η / 3 := mul_one _
        calc ‖fderiv ℝ χ₁ u du‖ * ‖(H (u, ε • v)).1 - u‖
            ≤ (C_χ * ‖du‖) * (η / (3 * (C_χ + 1))) :=
              mul_le_mul hχdu hHfst (norm_nonneg _) (mul_nonneg hCχ_nn (norm_nonneg du))
          _ = (C_χ * (η / (3 * (C_χ + 1)))) * ‖du‖ := by ring
          _ ≤ (η / 3) * ‖du‖ := mul_le_mul_of_nonneg_right hprod (norm_nonneg du)
      have htri := norm_sub_le
        ((1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (du, 0)).1 - du) +
          ((1 - χ₁ u) * ε) • (fderiv ℝ H (u, ε • v) (0, dv)).1)
        ((fderiv ℝ χ₁ u du) • ((H (u, ε • v)).1 - u))
      have htri2 := norm_add_le
        ((1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (du, 0)).1 - du))
        (((1 - χ₁ u) * ε) • (fderiv ℝ H (u, ε • v) (0, dv)).1)
      have hηdu : 0 ≤ (η / 3) * ‖du‖ := mul_nonneg (by linarith only [hη_pos]) (norm_nonneg du)
      linarith only [htri, htri2, ht1, ht2, ht3, hηdu]
    · intro du dv
      have hEq : (A_mat (du, dv)).2 - L_H u dv =
          ((1 - χ₁ u) * ε⁻¹) • (fderiv ℝ H (u, ε • v) (du, 0)).2 +
          χ₁ u • (fderiv ℝ L_H u du v) -
          (fderiv ℝ χ₁ u du * ε⁻¹) • ((H (u, ε • v)).2 - ε • L_H u v) +
          (1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv) := by
        change ε⁻¹ • (fderiv ℝ G₁ (u, v) (du, dv)).2 - L_H u dv = _
        rw [hG1_eval du dv, hsplit]
        simp only [Prod.snd_sub, Prod.snd_add, Prod.smul_snd, smul_sub, smul_add, smul_smul]
        rw [mul_comm (1 - χ₁ u) ε⁻¹, mul_comm (fderiv ℝ χ₁ u du) ε⁻¹]
        have h1' : ε⁻¹ * (1 - χ₁ u) * ε = 1 - χ₁ u := by field_simp [hε_pos.ne']
        have h2' : ε⁻¹ * χ₁ u * ε = χ₁ u := by field_simp [hε_pos.ne']
        simp only [← mul_assoc]
        rw [h1', h2']; module
      rw [hEq]
      have hs1 : ‖((1 - χ₁ u) * ε⁻¹) • (fderiv ℝ H (u, ε • v) (du, 0)).2‖ ≤ C_H2 * ‖du‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by linarith only [hχ1_b.2]) (inv_nonneg.mpr hε_pos.le))]
        have hle : ε⁻¹ * ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖ ≤ C_H2 * ‖du‖ := by
          calc ε⁻¹ * ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖
              ≤ ε⁻¹ * (C_H2 * ε * ‖du‖) :=
                mul_le_mul_of_nonneg_left (hdu2 du) (inv_nonneg.mpr hε_pos.le)
            _ = C_H2 * ‖du‖ := by field_simp [hε_pos.ne']
        calc (1 - χ₁ u) * ε⁻¹ * ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖
            = (1 - χ₁ u) * (ε⁻¹ * ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖) := mul_assoc _ _ _
          _ ≤ 1 * (C_H2 * ‖du‖) :=
              mul_le_mul (by linarith only [hχ1_b.1]) hle (mul_nonneg (inv_nonneg.mpr hε_pos.le) (norm_nonneg _)) zero_le_one
          _ = C_H2 * ‖du‖ := one_mul _
      have hs2 : ‖χ₁ u • (fderiv ℝ L_H u du v)‖ ≤ C_L * ‖du‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hχ1_b.1]
        have hle : ‖fderiv ℝ L_H u du v‖ ≤ C_L * ‖du‖ := calc
          ‖fderiv ℝ L_H u du v‖ ≤ ‖fderiv ℝ L_H u du‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ (‖fderiv ℝ L_H u‖ * ‖du‖) * 1 := mul_le_mul (ContinuousLinearMap.le_opNorm _ _)
              hv_le1 (norm_nonneg v) (by positivity)
          _ ≤ C_L * ‖du‖ := by rw [mul_one]; exact mul_le_mul_of_nonneg_right hCL_bd (norm_nonneg du)
        calc χ₁ u * ‖fderiv ℝ L_H u du v‖
            ≤ 1 * (C_L * ‖du‖) := mul_le_mul hχ1_b.2 hle (norm_nonneg _) zero_le_one
          _ = C_L * ‖du‖ := one_mul _
      have hs3 : ‖(fderiv ℝ χ₁ u du * ε⁻¹) • ((H (u, ε • v)).2 - ε • L_H u v)‖ ≤
          C_χ * (C_H + M_L) * ‖du‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos (inv_pos.mpr hε_pos)]
        have hχdu : |fderiv ℝ χ₁ u du| ≤ C_χ * ‖du‖ := by
          simpa [Real.norm_eq_abs] using (ContinuousLinearMap.le_opNorm (fderiv ℝ χ₁ u) du).trans
            (mul_le_mul_of_nonneg_right hχ_bd (norm_nonneg du))
        have hrem : ‖(H (u, ε • v)).2 - ε • L_H u v‖ ≤ (C_H + M_L) * ε := by
          have hLv : ‖L_H u v‖ ≤ M_L := calc
            ‖L_H u v‖ ≤ ‖L_H u‖ * ‖v‖ := ContinuousLinearMap.le_opNorm _ _
            _ ≤ M_L * 1 := mul_le_mul hL_up hv_le1 (norm_nonneg v) hML_pos.le
            _ = M_L := mul_one _
          have h2' : ‖ε • L_H u v‖ ≤ M_L * ε := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos, mul_comm]
            exact mul_le_mul_of_nonneg_right hLv hε_pos.le
          have hsub := norm_sub_le (H (u, ε • v)).2 (ε • L_H u v)
          linarith only [hsub, hHsnd, h2']
        calc |fderiv ℝ χ₁ u du| * ε⁻¹ * ‖(H (u, ε • v)).2 - ε • L_H u v‖
            ≤ (C_χ * ‖du‖) * ε⁻¹ * ((C_H + M_L) * ε) :=
              mul_le_mul (mul_le_mul_of_nonneg_right hχdu (inv_nonneg.mpr hε_pos.le))
                hrem (norm_nonneg _) (by positivity)
          _ = C_χ * (C_H + M_L) * ‖du‖ := by field_simp [hε_pos.ne']
      have hs4 : ‖(1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv)‖ ≤ η * ‖dv‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hχ1_b.2])]
        have hle : ‖(fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv‖ ≤ η * ‖dv‖ := calc
          ‖(fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv‖
              = ‖((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
                  ((fderiv ℝ H (u, ε • v)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) -
                  L_H u) dv‖ := by simp
          _ ≤ _ * ‖dv‖ := ContinuousLinearMap.le_opNorm _ _
          _ ≤ η * ‖dv‖ := mul_le_mul_of_nonneg_right hdv2 (norm_nonneg dv)
        calc (1 - χ₁ u) * ‖(fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv‖
            ≤ 1 * (η * ‖dv‖) := mul_le_mul (by linarith only [hχ1_b.1]) hle (norm_nonneg _) zero_le_one
          _ = η * ‖dv‖ := one_mul _
      have htri1 := norm_add_le
        (((1 - χ₁ u) * ε⁻¹) • (fderiv ℝ H (u, ε • v) (du, 0)).2 +
          χ₁ u • (fderiv ℝ L_H u du v) -
          (fderiv ℝ χ₁ u du * ε⁻¹) • ((H (u, ε • v)).2 - ε • L_H u v))
        ((1 - χ₁ u) • ((fderiv ℝ H (u, ε • v) (0, dv)).2 - L_H u dv))
      have htri2 := norm_sub_le
        (((1 - χ₁ u) * ε⁻¹) • (fderiv ℝ H (u, ε • v) (du, 0)).2 +
          χ₁ u • (fderiv ℝ L_H u du v))
        ((fderiv ℝ χ₁ u du * ε⁻¹) • ((H (u, ε • v)).2 - ε • L_H u v))
      have htri3 := norm_add_le
        (((1 - χ₁ u) * ε⁻¹) • (fderiv ℝ H (u, ε • v) (du, 0)).2)
        (χ₁ u • (fderiv ℝ L_H u du v))
      have hCLdu : 0 ≤ C_L * ‖du‖ := mul_nonneg hCL_nn (norm_nonneg du)
      linarith only [htri1, htri2, htri3, hs1, hs2, hs3, hs4, hCLdu]
  have hfact : fderiv ℝ G₁ (u, v) = D_inv.symm.toContinuousLinearMap.comp A_mat := by
    ext q <;> simp [A_mat]
  rw [hfact]
  exact D_inv.symm.bijective.comp hA_bij

set_option maxHeartbeats 1200000 in
private lemma swarmW04H_exists_annulus_blend
    {r_in r_band δ₁ ε_cap : ℝ}
    (hr_in_pos : 0 < r_in) (hr_lt : r_in < r_band) (hr_band_lt : r_band < 1)
    (hδ1_pos : 0 < δ₁) (hδ1_le1 : δ₁ ≤ 1) (hεcap_pos : 0 < ε_cap)
    {U_ann : Set (Euc 2)} (hUann_open : IsOpen U_ann)
    (hA_sub : {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1} ⊆ U_ann)
    {H : Euc 2 × Euc 2 → Euc 2 × Euc 2}
    (hH_cd : ContDiffOn ℝ ∞ H (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁))
    (hH_core : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → H (u, 0) = (u, 0))
    (hH_bdy : ∀ u : Euc 2, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ < δ₁ → H (u, v) = (u, v))
    (hH_bij : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → Function.Bijective (fderiv ℝ H (u, 0))) :
    ∃ (a₁ ε : ℝ) (G : Euc 2 × Euc 2 → Euc 2 × Euc 2),
      r_in < a₁ ∧ a₁ < r_band ∧ 0 < ε ∧ ε ≤ δ₁ / 2 ∧ ε < ε_cap ∧ ε ≤ 1 ∧
      ContDiffOn ℝ ∞ G ({u : Euc 2 | r_in < ‖u‖ ∧ ‖u‖ < (r_band + 1) / 2} ×ˢ Set.univ) ∧
      (∀ u v : Euc 2, ‖u‖ ≤ a₁ → G (u, v) = H (u, ε • swarmW04HSqV v)) ∧
      (∀ u v : Euc 2, r_band ≤ ‖u‖ → G (u, v) = (u, v)) ∧
      (∀ u : Euc 2, r_in < ‖u‖ → ‖u‖ < (r_band + 1) / 2 → G (u, 0) = (u, 0)) ∧
      (∀ u v : Euc 2, a₁ ≤ ‖u‖ → ‖u‖ ≤ r_band → ‖v‖ ≤ 1 →
        r_in ≤ ‖(G (u, v)).1‖ ∧ ‖(G (u, v)).1‖ ≤ 1 ∧ ‖(G (u, v)).2‖ ≤ 1) ∧
      (∀ u v : Euc 2, a₁ ≤ ‖u‖ → ‖u‖ ≤ r_band → ‖v‖ ≤ 1 →
        Function.Bijective (fderiv ℝ G (u, v))) := by
  let A_ann : Set (Euc 2) := {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hA_cpt : IsCompact A_ann :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  have hW_open : IsOpen (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁) := hUann_open.prod Metric.isOpen_ball
  obtain ⟨hLH_cd, hH_fd_core, hLH_bdy, hLH_bij⟩ :=
    swarmW04H_annulus_deriv_props hr_in_pos (hr_lt.trans hr_band_lt) hδ1_pos hUann_open hA_sub
      hH_cd hH_core hH_bdy hH_bij
  set L_H : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun u =>
    (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
      ((fderiv ℝ H (u, 0)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))
  let Δ : ℝ := (r_band - r_in) / 5
  have hΔ_pos : 0 < Δ := by dsimp only [Δ]; linarith
  let a₁ : ℝ := r_in + Δ
  let a₂ : ℝ := r_in + 2 * Δ
  let a₂' : ℝ := r_in + 3 * Δ
  let a₃ : ℝ := r_in + 4 * Δ
  let r_hi : ℝ := (r_band + 1) / 2
  let χ₁ : Euc 2 → ℝ := swarmW04HRadCut a₁ a₂
  let χ₂ : Euc 2 → ℝ := swarmW04HRadCut a₂' a₃
  let χ₃ : Euc 2 → ℝ := swarmW04HRadCut a₃ r_band
  let ray : Euc 2 → Euc 2 := fun u => ((1 - χ₂ u) + χ₂ u / ‖u‖) • u
  let U_mid : Set (Euc 2) := {u : Euc 2 | r_in < ‖u‖ ∧ ‖u‖ < r_hi}
  have hUmid_open : IsOpen U_mid :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hUmid_sub : U_mid ⊆ U_ann := fun u hu =>
    hA_sub ⟨hu.1.le, hu.2.le.trans (by dsimp only [r_hi]; linarith)⟩
  have hray_norm : ∀ u ∈ U_mid, ‖ray u‖ = (1 - χ₂ u) * ‖u‖ + χ₂ u := fun u hu => by
    have hu_pos : 0 < ‖u‖ := lt_trans hr_in_pos hu.1
    have hχ := swarmW04HRadCut_bounds a₂' a₃ u
    have hs_pos : 0 < (1 - χ₂ u) + χ₂ u / ‖u‖ := by
      by_cases h0 : χ₂ u = 0
      · rw [h0]; norm_num
      · linarith [div_pos (lt_of_le_of_ne hχ.1 (Ne.symm h0)) hu_pos]
    dsimp only [ray]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, add_mul, div_mul_cancel₀ _ hu_pos.ne']
  have hray_mem : ∀ u ∈ U_mid, ray u ∈ A_ann := fun u hu => by
    have hχ := swarmW04HRadCut_bounds a₂' a₃ u
    have hrn := hray_norm u hu
    have hu_lt1 : ‖u‖ < 1 := lt_trans hu.2 (by dsimp only [r_hi]; linarith)
    exact ⟨by rw [hrn]; nlinarith [hu.1, hu_lt1, hχ.1, hχ.2],
           by rw [hrn]; nlinarith [hu_lt1, hχ.1, hχ.2]⟩
  have hray_self : ∀ u : Euc 2, ‖u‖ ≤ a₂' → ray u = u := fun u hu => by
    have h0 : χ₂ u = 0 := swarmW04HRadCut_zero (by dsimp only [a₂']; linarith)
      (by dsimp only [a₂', a₃]; linarith) hu
    dsimp only [ray]; rw [h0]; simp
  have hray_unit : ∀ u ∈ U_mid, a₃ ≤ ‖u‖ → ‖ray u‖ = 1 := fun u hu ha => by
    have h1 : χ₂ u = 1 := swarmW04HRadCut_one (by dsimp only [a₂']; linarith)
      (by dsimp only [a₂', a₃]; linarith) ha
    rw [hray_norm u hu, h1]; ring
  have hLHray_cd : ContDiffOn ℝ ∞ (fun u => L_H (ray u)) U_mid := by
    refine hLH_cd.comp (fun u hu => ?_) (fun u hu => hA_sub (hray_mem u hu))
    have hu_ne : u ≠ 0 := norm_pos_iff.mp (lt_trans hr_in_pos hu.1)
    have hχ2_cd := (swarmW04HRadCut_contDiff a₂' a₃).contDiffAt (x := u)
    exact (((contDiffAt_const.sub hχ2_cd).add
      (hχ2_cd.div (contDiffAt_norm ℝ hu_ne) (norm_pos_iff.mpr hu_ne).ne')).smul
      contDiffAt_id).contDiffWithinAt
  -- Uniform bounds on `A_ann` and `A₁₂`
  obtain ⟨M_L_raw, hML_raw⟩ := hA_cpt.exists_bound_of_continuousOn (hLH_cd.continuousOn.mono hA_sub)
  let M_L : ℝ := max M_L_raw 1
  have hML_pos : 0 < M_L := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hML_bd : ∀ u ∈ A_ann, ‖L_H u‖ ≤ M_L := fun u hu => (hML_raw u hu).trans (le_max_left _ _)
  have hA_ne : A_ann.Nonempty := by
    let e1 : Euc 2 := WithLp.toLp 2 ![(1 : ℝ), 0]
    have he1 : ‖e1‖ = 1 := by rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; simp [e1]
    exact ⟨e1, by rw [he1]; linarith, by rw [he1]⟩
  obtain ⟨M_inv, hMinv_pos, hMinv_bd⟩ :=
    swarmW04H_uniform_clm_lower hA_cpt hA_ne (hLH_cd.continuousOn.mono hA_sub)
      (fun u hu => hLH_bij u hu.1 hu.2)
  let A₁₂ : Set (Euc 2) := {u : Euc 2 | a₁ ≤ ‖u‖ ∧ ‖u‖ ≤ a₂}
  have hA12_cpt : IsCompact A₁₂ :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr (hu.2.trans (by dsimp only [a₂, Δ]; linarith)))
  have hA12_sub_A : A₁₂ ⊆ A_ann := fun _ hu =>
    ⟨by have h1 : a₁ ≤ _ := hu.1; dsimp only [a₁, Δ] at h1; linarith,
     by have h2 : _ ≤ a₂ := hu.2; dsimp only [a₂, Δ] at h2; linarith⟩
  let B_half : Set (Euc 2) := Metric.closedBall (0 : Euc 2) (δ₁ / 2)
  have hAB_sub_W : A₁₂ ×ˢ B_half ⊆ U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁ := fun _ hp =>
    ⟨hA_sub (hA12_sub_A hp.1),
     mem_ball_zero_iff.mpr (lt_of_le_of_lt (mem_closedBall_zero_iff.mp hp.2) (by linarith))⟩
  have hfdH_cd : ContDiffOn ℝ ∞ (fderiv ℝ H) (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁) :=
    hH_cd.fderiv_of_isOpen hW_open (by simp)
  have hfd2H_cd : ContDiffOn ℝ ∞ (fderiv ℝ (fderiv ℝ H)) (U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁) :=
    hfdH_cd.fderiv_of_isOpen hW_open (by simp)
  have hfdLH_cd : ContDiffOn ℝ ∞ (fderiv ℝ L_H) U_ann :=
    hLH_cd.fderiv_of_isOpen hUann_open (by simp)
  obtain ⟨C_χ_r, hCχ_r⟩ := hA12_cpt.exists_bound_of_continuousOn
    ((swarmW04HRadCut_contDiff a₁ a₂).continuous_fderiv (by simp)).continuousOn
  have hCL_cont : ContinuousOn (fun u => ‖fderiv ℝ L_H u‖) A₁₂ :=
    (hfdLH_cd.continuousOn.mono (hA12_sub_A.trans hA_sub)).norm
  have hCH_cont : ContinuousOn (fun p => ‖fderiv ℝ H p‖) (A₁₂ ×ˢ B_half) :=
    (hfdH_cd.continuousOn.mono hAB_sub_W).norm
  have hCH2_cont : ContinuousOn (fun p => ‖fderiv ℝ (fderiv ℝ H) p‖) (A₁₂ ×ˢ B_half) :=
    (hfd2H_cd.continuousOn.mono hAB_sub_W).norm
  obtain ⟨C_L_r, hCL_r'⟩ := hA12_cpt.exists_bound_of_continuousOn hCL_cont
  obtain ⟨C_H_r, hCH_r'⟩ := (hA12_cpt.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hCH_cont
  obtain ⟨C_H2_r, hCH2_r'⟩ := (hA12_cpt.prod (isCompact_closedBall _ _)).exists_bound_of_continuousOn hCH2_cont
  have hCL_r : ∀ u ∈ A₁₂, ‖fderiv ℝ L_H u‖ ≤ C_L_r := fun u hu =>
    Real.norm_of_nonneg (norm_nonneg _) ▸ hCL_r' u hu
  have hCH_r : ∀ p ∈ A₁₂ ×ˢ B_half, ‖fderiv ℝ H p‖ ≤ C_H_r := fun p hp =>
    Real.norm_of_nonneg (norm_nonneg _) ▸ hCH_r' p hp
  have hCH2_r : ∀ p ∈ A₁₂ ×ˢ B_half, ‖fderiv ℝ (fderiv ℝ H) p‖ ≤ C_H2_r := fun p hp =>
    Real.norm_of_nonneg (norm_nonneg _) ▸ hCH2_r' p hp
  let C_χ := max C_χ_r 0; let C_L := max C_L_r 0; let C_H := max C_H_r 0; let C_H2 := max C_H2_r 0
  have hCχ_nn : 0 ≤ C_χ := le_max_right _ _
  have hCL_nn : 0 ≤ C_L := le_max_right _ _
  have hCH_nn : 0 ≤ C_H := le_max_right _ _
  have hCH2_nn : 0 ≤ C_H2 := le_max_right _ _
  let C_big : ℝ := C_L + C_χ * (C_H + M_L) + (C_H2 + C_L)
  have hCbig_nn : 0 ≤ C_big := by dsimp only [C_big]; positivity
  let η : ℝ := min (1 / 4 : ℝ) (1 / (2 * M_inv * (2 * C_big + 1)))
  have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
  have hη_half : η < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hη_small : M_inv * (2 * C_big + 1) * η < 1 := by
    have hle : η ≤ 1 / (2 * M_inv * (2 * C_big + 1)) := min_le_right _ _
    calc M_inv * (2 * C_big + 1) * η
        ≤ M_inv * (2 * C_big + 1) * (1 / (2 * M_inv * (2 * C_big + 1))) :=
          mul_le_mul_of_nonneg_left hle (by positivity)
      _ = 1 / 2 := by field_simp [hMinv_pos.ne', (show (0 : ℝ) < 2 * C_big + 1 by linarith).ne']
      _ < 1 := by norm_num
  have hA12_zero : A₁₂ ×ˢ ({0} : Set (Euc 2)) ⊆ U_ann ×ˢ Metric.ball (0 : Euc 2) δ₁ :=
    fun ⟨_, _⟩ ⟨hu, hv⟩ => ⟨hA_sub (hA12_sub_A hu), by rw [Set.mem_singleton_iff.mp hv]; exact Metric.mem_ball_self hδ1_pos⟩
  obtain ⟨δ_r1, hδr1_pos, hδr1_bd⟩ := swarmW04H_uniform_small_of_zero hA12_cpt hW_open hA12_zero
    (g := fun p : Euc 2 × Euc 2 => (H p).1 - p.1)
    ((continuousOn_fst.comp hH_cd.continuousOn (fun _ _ => mem_univ _)).sub continuousOn_fst)
    (fun u hu => by rw [hH_core u (hA12_sub_A hu).1 (hA12_sub_A hu).2, sub_self])
    (lt_min (by positivity : 0 < η / (3 * (C_χ + 1))) hΔ_pos)
  obtain ⟨δ_du1, hδdu1_pos, hδdu1_bd⟩ := swarmW04H_uniform_small_of_zero hA12_cpt hW_open hA12_zero
    (g := fun p : Euc 2 × Euc 2 =>
      (fderiv ℝ H p).comp (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2)) -
        ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))
    ((((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2 × Euc 2)).flip
        (ContinuousLinearMap.inl ℝ (Euc 2) (Euc 2))).continuous.comp_continuousOn hfdH_cd.continuousOn).sub
      continuousOn_const)
    (fun u hu => by rw [hH_fd_core u (hA12_sub_A hu).1 (hA12_sub_A hu).2, sub_self])
    (by positivity : 0 < η / 3)
  obtain ⟨δ_dv2, hδdv2_pos, hδdv2_bd⟩ := swarmW04H_uniform_small_of_zero hA12_cpt hW_open hA12_zero
    (g := fun p : Euc 2 × Euc 2 =>
      (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
        ((fderiv ℝ H p).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2))) - L_H p.1)
    ((((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2)
          (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2))).comp
        ((ContinuousLinearMap.compL ℝ (Euc 2) (Euc 2 × Euc 2) (Euc 2 × Euc 2)).flip
          (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))).continuous.comp_continuousOn
        hfdH_cd.continuousOn).sub
      (hLH_cd.continuousOn.comp continuousOn_fst (fun _ hp => hp.1)))
    (fun _ _ => sub_self _) hη_pos
  let ε : ℝ := min (min (δ₁ / 2) (ε_cap / 2))
    (min (min (1 / (M_L + 1)) (1 / (C_H + 1)))
      (min (min (δ_r1 / 2) (δ_du1 / 2)) (min (δ_dv2 / 2) (η / (3 * (C_H + 1))))))
  have hε_pos : 0 < ε := lt_min (lt_min (by positivity) (by positivity))
    (lt_min (lt_min (by positivity) (by positivity))
      (lt_min (lt_min (by positivity) (by positivity)) (lt_min (by positivity) (by positivity))))
  have hε_δ1 : ε ≤ δ₁ / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hε_cap : ε < ε_cap := lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hε_ML : ε ≤ 1 / (M_L + 1) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _))
  have hε_CH : ε ≤ 1 / (C_H + 1) :=
    (min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _))
  have hε_dr1 : ε < δ_r1 := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_left _ _)))) (by linarith)
  have hε_ddu1 : ε < δ_du1 := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_left _ _).trans (min_le_right _ _)))) (by linarith)
  have hε_ddv2 : ε < δ_dv2 := lt_of_le_of_lt
    ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))) (by linarith)
  have hε_ηCH : ε ≤ η / (3 * (C_H + 1)) :=
    (min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hε_le1 : ε ≤ 1 := hε_δ1.trans (by linarith)
  have hMLε : ε * M_L ≤ 1 := by
    calc ε * M_L ≤ 1 / (M_L + 1) * M_L := mul_le_mul_of_nonneg_right hε_ML hML_pos.le
      _ = M_L / (M_L + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hCHε : C_H * ε ≤ 1 := by
    calc C_H * ε ≤ C_H * (1 / (C_H + 1)) := mul_le_mul_of_nonneg_left hε_CH hCH_nn
      _ = C_H / (C_H + 1) := by ring
      _ ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  have hεCH_η : ε * C_H ≤ η / 3 := by
    calc ε * C_H ≤ η / (3 * (C_H + 1)) * C_H := mul_le_mul_of_nonneg_right hε_ηCH hCH_nn
      _ = (η / 3) * (C_H / (C_H + 1)) := by field_simp [(show C_H + 1 ≠ 0 by linarith)]
      _ ≤ (η / 3) * 1 := mul_le_mul_of_nonneg_left
          ((div_le_one (by linarith)).mpr (by linarith)) (by positivity)
      _ = η / 3 := mul_one _
  have hH_snd_bd : ∀ u ∈ A₁₂, ∀ w ∈ B_half, ‖(H (u, w)).2‖ ≤ C_H * ‖w‖ := fun u hu w hw => by
    have hfd_at : ∀ x ∈ B_half, HasFDerivAt (fun y : Euc 2 => (H (u, y)).2)
        ((ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)).comp
          ((fderiv ℝ H (u, x)).comp (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)))) x := fun x hx => by
      have hinr : HasFDerivAt (fun y : Euc 2 => (u, y))
          (ContinuousLinearMap.inr ℝ (Euc 2) (Euc 2)) x :=
        ((hasFDerivAt_const (𝕜 := ℝ) u x).prodMk (hasFDerivAt_id (𝕜 := ℝ) x)).congr_fderiv
          (ContinuousLinearMap.ext fun _ => rfl)
      have hHx : DifferentiableAt ℝ H (u, x) :=
        swarmW04H_contDiffOn_diffAt hW_open hH_cd (hAB_sub_W ⟨hu, hx⟩)
      exact (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := H (u, x))).comp x
        (hHx.hasFDerivAt.comp x hinr)
    refine swarmW04H_ball_mvt_zero (f := fun y : Euc 2 => (H (u, y)).2)
      (by positivity : 0 < δ₁ / 2) hCH_nn
      (by change (H (u, 0)).2 = 0; rw [hH_core u (hA12_sub_A hu).1 (hA12_sub_A hu).2])
      (fun x hx => (hfd_at x hx).differentiableAt) (fun x hx => ?_) hw
    rw [(hfd_at x hx).fderiv]
    refine ContinuousLinearMap.opNorm_le_bound _ hCH_nn fun y => calc
      ‖(fderiv ℝ H (u, x) (0, y)).2‖ ≤ ‖fderiv ℝ H (u, x) (0, y)‖ := norm_snd_le _
      _ ≤ ‖fderiv ℝ H (u, x)‖ * ‖((0 : Euc 2), y)‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ C_H * ‖y‖ := by
          rw [show ‖((0 : Euc 2), y)‖ = ‖y‖ by simp [Prod.norm_def]]
          exact mul_le_mul_of_nonneg_right ((hCH_r (u, x) ⟨hu, hx⟩).trans (le_max_left _ _)) (norm_nonneg y)
  let G : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p =>
    (1 - χ₁ p.1) • H (p.1, ε • swarmW04HSqV p.2) +
      χ₁ p.1 • (p.1, ((1 - χ₃ p.1) * ε) • L_H (ray p.1) (swarmW04HSqV p.2) + χ₃ p.1 • p.2)
  have hε_sq_lt : ∀ v : Euc 2, ‖ε • swarmW04HSqV v‖ < δ₁ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    nlinarith [swarmW04HSqV_norm_lt v, hε_δ1, hδ1_pos]
  refine ⟨a₁, ε, G, by dsimp only [a₁, Δ]; linarith, by dsimp only [a₁, Δ]; linarith,
    hε_pos, hε_δ1, hε_cap, hε_le1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have hχ1c : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => χ₁ p.1) (U_mid ×ˢ Set.univ) :=
      ((swarmW04HRadCut_contDiff a₁ a₂).comp contDiff_fst).contDiffOn
    have hχ3c : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => χ₃ p.1) (U_mid ×ˢ Set.univ) :=
      ((swarmW04HRadCut_contDiff a₃ r_band).comp contDiff_fst).contDiffOn
    have hsqc : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => swarmW04HSqV p.2) (U_mid ×ˢ Set.univ) :=
      (swarmW04HSqV_contDiff.comp contDiff_snd).contDiffOn
    have hHc : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => H (p.1, ε • swarmW04HSqV p.2))
        (U_mid ×ˢ Set.univ) :=
      hH_cd.comp (contDiffOn_fst.prodMk (hsqc.const_smul ε))
        (fun p hp => ⟨hUmid_sub hp.1, mem_ball_zero_iff.mpr (hε_sq_lt p.2)⟩)
    have hLHc : ContDiffOn ℝ ∞ (fun p : Euc 2 × Euc 2 => L_H (ray p.1)) (U_mid ×ˢ Set.univ) :=
      hLHray_cd.comp contDiffOn_fst (fun _ hp => hp.1)
    exact ((contDiffOn_const.sub hχ1c).smul hHc).add
      (hχ1c.smul (contDiffOn_fst.prodMk
        ((((contDiffOn_const.sub hχ3c).mul contDiffOn_const).smul (hLHc.clm_apply hsqc)).add
          (hχ3c.smul contDiffOn_snd))))
  · intro u v hu
    have h0 : χ₁ u = 0 := swarmW04HRadCut_zero (by dsimp only [a₁, Δ]; linarith)
      (by dsimp only [a₁, a₂, Δ]; linarith) hu
    dsimp only [G]; rw [h0]; simp
  · intro u v hu
    have h1 : χ₁ u = 1 := swarmW04HRadCut_one (by dsimp only [a₁, Δ]; linarith)
      (by dsimp only [a₁, a₂, Δ]; linarith) (by dsimp only [a₂, Δ]; linarith)
    have h3 : χ₃ u = 1 := swarmW04HRadCut_one (by dsimp only [a₃, Δ]; linarith)
      (by dsimp only [a₃, Δ]; linarith) hu
    dsimp only [G]; rw [h1, h3]; simp
  · intro u hu1 hu2
    dsimp only [G]
    rw [swarmW04HSqV_zero, smul_zero, hH_core u hu1.le (hu2.le.trans (by linarith)),
      map_zero, smul_zero, smul_zero, add_zero, ← add_smul, sub_add_cancel, one_smul]
  · intro u v hu1 hu2 hv
    have ha1_gt : r_in < a₁ := by dsimp only [a₁, Δ]; linarith
    have hu_mid : u ∈ U_mid := ⟨lt_of_lt_of_le ha1_gt hu1, by dsimp only [r_hi]; linarith⟩
    have hsq : swarmW04HSqV v = v := swarmW04HSqV_eq (hv.trans (by norm_num))
    by_cases ha : ‖u‖ ≤ a₂
    · have hu12 : u ∈ A₁₂ := ⟨hu1, ha⟩
      have hχ1 := swarmW04HRadCut_bounds a₁ a₂ u
      have hχ3_0 : χ₃ u = 0 := swarmW04HRadCut_zero (by dsimp only [a₃, Δ]; linarith)
        (by dsimp only [a₃, Δ]; linarith) (ha.trans (by dsimp only [a₂, a₃, Δ]; linarith))
      have hεv_n : ‖ε • v‖ ≤ ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]; nlinarith only [hε_pos, hv]
      have hfst_d : ‖(G (u, v)).1 - u‖ < Δ := by
        have hEq : (G (u, v)).1 - u = (1 - χ₁ u) • ((H (u, ε • v)).1 - u) := by
          dsimp only [G]; rw [hsq]; simp only [Prod.fst_add, Prod.smul_fst]; module
        rw [hEq, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith only [hχ1.2])]
        have hr1 := (hδr1_bd u hu12 (ε • v) (lt_of_le_of_lt hεv_n hε_dr1)).2.trans_le (min_le_right _ _)
        nlinarith only [hχ1.1, hχ1.2, hr1, hΔ_pos, norm_nonneg ((H (u, ε • v)).1 - u)]
      refine ⟨?_, ?_, ?_⟩
      · have htri := norm_sub_norm_le u (G (u, v)).1; rw [norm_sub_rev] at htri
        have ha1_def : a₁ = r_in + Δ := rfl
        linarith only [htri, hfst_d, hu1, ha1_def]
      · have htri := norm_sub_norm_le (G (u, v)).1 u
        have ha2_lt : a₂ + Δ ≤ 1 := by dsimp only [a₂, Δ]; linarith only [hr_lt, hr_band_lt]
        linarith only [htri, hfst_d, ha, ha2_lt]
      · have hEq : (G (u, v)).2 = (1 - χ₁ u) • (H (u, ε • v)).2 + χ₁ u • (ε • L_H u v) := by
          dsimp only [G]; rw [hsq, hχ3_0, hray_self u (ha.trans (by dsimp only [a₂, a₂', Δ]; linarith))]; simp
        rw [hEq]
        have hb1 : ‖(H (u, ε • v)).2‖ ≤ 1 :=
          (hH_snd_bd u hu12 (ε • v) (mem_closedBall_zero_iff.mpr (hεv_n.trans hε_δ1))).trans
            (by nlinarith only [hεv_n, hCH_nn, hCHε])
        have hb2 : ‖ε • L_H u v‖ ≤ 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          have hLv : ‖L_H u v‖ ≤ M_L := (ContinuousLinearMap.le_opNorm _ _).trans
            (by nlinarith only [hML_bd u (hA12_sub_A hu12), hv, hML_pos, norm_nonneg v])
          nlinarith only [hε_pos, hMLε, hLv]
        calc ‖(1 - χ₁ u) • (H (u, ε • v)).2 + χ₁ u • (ε • L_H u v)‖
            ≤ ‖(1 - χ₁ u) • (H (u, ε • v)).2‖ + ‖χ₁ u • (ε • L_H u v)‖ := norm_add_le _ _
          _ = (1 - χ₁ u) * ‖(H (u, ε • v)).2‖ + χ₁ u * ‖ε • L_H u v‖ := by
              rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
                abs_of_nonneg (by linarith only [hχ1.2]), abs_of_nonneg hχ1.1]
          _ ≤ 1 := by nlinarith only [hχ1.1, hχ1.2, hb1, hb2]
    · have hχ1_1 : χ₁ u = 1 := swarmW04HRadCut_one (by dsimp only [a₁, Δ]; linarith)
        (by dsimp only [a₁, a₂, Δ]; linarith) (not_le.mp ha).le
      have hfst : (G (u, v)).1 = u := by dsimp only [G]; rw [hχ1_1]; simp
      refine ⟨by rw [hfst]; linarith only [ha1_gt, hu1], by rw [hfst]; linarith only [hu2, hr_band_lt], ?_⟩
      have hsnd : (G (u, v)).2 = ((1 - χ₃ u) * ε) • L_H (ray u) v + χ₃ u • v := by
        dsimp only [G]; rw [hχ1_1, hsq]; simp
      rw [hsnd]
      by_cases ha3 : ‖u‖ ≤ a₃
      · have hχ3_0 : χ₃ u = 0 := swarmW04HRadCut_zero (by dsimp only [a₃, Δ]; linarith)
          (by dsimp only [a₃, Δ]; linarith) ha3
        rw [hχ3_0]; simp only [sub_zero, one_mul, zero_smul, add_zero, norm_smul, Real.norm_eq_abs,
          abs_of_pos hε_pos]
        have hLv : ‖L_H (ray u) v‖ ≤ M_L := (ContinuousLinearMap.le_opNorm _ _).trans
          (by nlinarith only [hML_bd _ (hray_mem u hu_mid), hv, hML_pos, norm_nonneg v])
        nlinarith only [hε_pos, hMLε, hLv]
      · rw [hLH_bdy (ray u) (hray_unit u hu_mid (not_le.mp ha3).le), ContinuousLinearMap.id_apply,
          ← add_smul, norm_smul, Real.norm_eq_abs]
        have hχ3 := swarmW04HRadCut_bounds a₃ r_band u
        rw [abs_of_nonneg (by nlinarith only [hχ3.1, hχ3.2, hε_pos])]
        calc ((1 - χ₃ u) * ε + χ₃ u) * ‖v‖
            ≤ 1 * 1 := mul_le_mul (by nlinarith only [hχ3.1, hχ3.2, hε_le1]) hv (norm_nonneg v) zero_le_one
          _ = 1 := one_mul 1
  · intro u v hu1 hu2 hv
    have ha1_gt : r_in < a₁ := by dsimp only [a₁, Δ]; linarith only [hr_lt]
    have ha2_lt : a₂ < a₂' := by dsimp only [a₂, a₂', Δ]; linarith only [hr_lt]
    have hu_mid : u ∈ U_mid := ⟨lt_of_lt_of_le ha1_gt hu1, by dsimp only [r_hi]; linarith only [hu2, hr_band_lt]⟩
    by_cases ha2 : ‖u‖ ≤ a₂
    · have hu12 : u ∈ A₁₂ := ⟨hu1, ha2⟩
      let U₁₂ : Set (Euc 2 × Euc 2) :=
        {q : Euc 2 × Euc 2 | r_in < ‖q.1‖ ∧ ‖q.1‖ < a₂' ∧ ‖q.2‖ < 17 / 16}
      have hU12_open : IsOpen U₁₂ :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
          ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
      have hevG : G =ᶠ[𝓝 (u, v)] fun q : Euc 2 × Euc 2 =>
          (1 - χ₁ q.1) • H (q.1, ε • q.2) + χ₁ q.1 • (q.1, ε • L_H q.1 q.2) :=
        Filter.eventually_of_mem (hU12_open.mem_nhds
          ⟨lt_of_lt_of_le ha1_gt hu1, lt_of_le_of_lt ha2 ha2_lt,
           lt_of_le_of_lt hv (by norm_num)⟩) fun q hq => by
          have hχ3_0 : χ₃ q.1 = 0 := swarmW04HRadCut_zero (by dsimp only [a₃, Δ]; linarith only [hr_in_pos, hr_lt])
            (by dsimp only [a₃, Δ]; linarith only [hr_lt]) (hq.2.1.le.trans (by dsimp only [a₂', a₃, Δ]; linarith only [hr_lt]))
          dsimp only [G]; rw [swarmW04HSqV_eq hq.2.2.le, hχ3_0, hray_self q.1 hq.2.1.le]; simp
      rw [hevG.fderiv_eq]
      have hεv_n : ‖ε • v‖ ≤ ε := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]; nlinarith only [hε_pos, hv]
      have hεv_B : ε • v ∈ B_half := mem_closedBall_zero_iff.mpr (hεv_n.trans hε_δ1)
      have hmvt : ‖fderiv ℝ H (u, ε • v) - fderiv ℝ H (u, 0)‖ ≤ C_H2 * ‖ε • v‖ :=
        swarmW04H_snd_slice_mvt hW_open hfdH_cd (by positivity : 0 < δ₁ / 2) hCH2_nn
          (fun x hx => hAB_sub_W ⟨hu12, hx⟩)
          (fun x hx => (hCH2_r (u, x) ⟨hu12, hx⟩).trans (le_max_left _ _)) hεv_B
      have hdu2_bd : ∀ du : Euc 2, ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖ ≤ C_H2 * ε * ‖du‖ := by
        intro du
        have h0_snd : (fderiv ℝ H (u, 0) (du, 0)).2 = 0 :=
          congrArg (fun L : Euc 2 →L[ℝ] (Euc 2 × Euc 2) => (L du).2)
            (hH_fd_core u (hA12_sub_A hu12).1 (hA12_sub_A hu12).2)
        calc ‖(fderiv ℝ H (u, ε • v) (du, 0)).2‖
            = ‖((fderiv ℝ H (u, ε • v) - fderiv ℝ H (u, 0)) (du, 0)).2‖ := by simp [h0_snd]
          _ ≤ ‖(fderiv ℝ H (u, ε • v) - fderiv ℝ H (u, 0)) (du, 0)‖ := norm_snd_le _
          _ ≤ ‖fderiv ℝ H (u, ε • v) - fderiv ℝ H (u, 0)‖ * ‖(du, (0 : Euc 2))‖ :=
              ContinuousLinearMap.le_opNorm _ _
          _ ≤ C_H2 * ‖ε • v‖ * ‖du‖ := by
              rw [show ‖(du, (0 : Euc 2))‖ = ‖du‖ by simp [Prod.norm_def]]
              exact mul_le_mul_of_nonneg_right hmvt (norm_nonneg du)
          _ ≤ C_H2 * ε * ‖du‖ :=
              mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hεv_n hCH2_nn) (norm_nonneg du)
      exact swarmW04H_subband1_bij hε_pos hMinv_pos hML_pos hCχ_nn hCL_nn hCH_nn hCH2_nn
        hη_pos hη_half hη_small hv
        (swarmW04H_contDiffOn_diffAt hW_open hH_cd (hAB_sub_W ⟨hu12, hεv_B⟩))
        (swarmW04H_contDiffOn_diffAt hUann_open hLH_cd (hA_sub (hA12_sub_A hu12)))
        (hMinv_bd u (hA12_sub_A hu12))
        (hML_bd u (hA12_sub_A hu12))
        ((hCχ_r u hu12).trans (le_max_left _ _))
        ((hCL_r u hu12).trans (le_max_left _ _))
        ((hCH_r (u, ε • v) ⟨hu12, hεv_B⟩).trans (le_max_left _ _))
        hεCH_η
        ((hH_snd_bd u hu12 (ε • v) hεv_B).trans (mul_le_mul_of_nonneg_left hεv_n hCH_nn))
        ((hδr1_bd u hu12 (ε • v) (lt_of_le_of_lt hεv_n hε_dr1)).2.le.trans (min_le_left _ _))
        (hδdu1_bd u hu12 (ε • v) (lt_of_le_of_lt hεv_n hε_ddu1)).2.le
        hdu2_bd
        (hδdv2_bd u hu12 (ε • v) (lt_of_le_of_lt hεv_n hε_ddv2)).2.le
    · let U₂₃ : Set (Euc 2 × Euc 2) :=
        {q : Euc 2 × Euc 2 | a₂ < ‖q.1‖ ∧ ‖q.1‖ < r_hi ∧ ‖q.2‖ < 17 / 16}
      have hU23_open : IsOpen U₂₃ :=
        (isOpen_lt continuous_const (continuous_norm.comp continuous_fst)).inter
          ((isOpen_lt (continuous_norm.comp continuous_fst) continuous_const).inter
            (isOpen_lt (continuous_norm.comp continuous_snd) continuous_const))
      let B_op : Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun x =>
        ((1 - χ₃ x) * ε) • L_H (ray x) + χ₃ x • ContinuousLinearMap.id ℝ (Euc 2)
      have hevG : G =ᶠ[𝓝 (u, v)] fun q => (q.1, B_op q.1 q.2) :=
        Filter.eventually_of_mem (hU23_open.mem_nhds
          ⟨not_le.mp ha2, by dsimp only [r_hi]; linarith, lt_of_le_of_lt hv (by norm_num)⟩)
          fun q hq => by
            have hχ1_1 : χ₁ q.1 = 1 := swarmW04HRadCut_one (by dsimp only [a₁, Δ]; linarith)
              (by dsimp only [a₁, a₂, Δ]; linarith) hq.1.le
            dsimp only [G, B_op]; rw [hχ1_1, swarmW04HSqV_eq hq.2.2.le]; simp
      have hB_diff : DifferentiableAt ℝ B_op u :=
        ((((differentiableAt_const (1 : ℝ)).sub
          ((swarmW04HRadCut_contDiff a₃ r_band).differentiable (by simp) u)).mul
            (differentiableAt_const ε)).smul
          (swarmW04H_contDiffOn_diffAt hUmid_open hLHray_cd hu_mid)).add
          (((swarmW04HRadCut_contDiff a₃ r_band).differentiable (by simp) u).smul
            (differentiableAt_const _))
      have hfdB : HasFDerivAt (fun q : Euc 2 × Euc 2 => (q.1, B_op q.1 q.2))
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
            (((fderiv ℝ B_op u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).flip v +
              (B_op u).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))) (u, v) :=
        (hasFDerivAt_fst (𝕜 := ℝ) (p := (u, v))).prodMk
          (((HasFDerivAt.comp (f := Prod.fst) (g := B_op) (u, v) hB_diff.hasFDerivAt
            (hasFDerivAt_fst (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := (u, v)))).clm_apply
            (hasFDerivAt_snd (𝕜 := ℝ) (E := Euc 2) (F := Euc 2) (p := (u, v)))).congr_fderiv
              (add_comm _ _))
      rw [hevG.fderiv_eq, hfdB.fderiv]
      have hBu_inj : Function.Injective (B_op u) := by
        by_cases ha3 : ‖u‖ ≤ a₃
        · have hχ3_0 : χ₃ u = 0 := swarmW04HRadCut_zero (by dsimp only [a₃, Δ]; linarith)
            (by dsimp only [a₃, Δ]; linarith) ha3
          intro y₁ y₂ hy
          have hy' : ε • L_H (ray u) y₁ = ε • L_H (ray u) y₂ := by simpa [B_op, hχ3_0] using hy
          exact (hLH_bij _ (hray_mem u hu_mid).1 (hray_mem u hu_mid).2).1
            (smul_right_injective (Euc 2) hε_pos.ne' hy')
        · have hχ3 := swarmW04HRadCut_bounds a₃ r_band u
          have hc_pos : 0 < (1 - χ₃ u) * ε + χ₃ u := by
            by_cases h0 : χ₃ u = 0
            · rw [h0]; linarith
            · nlinarith [lt_of_le_of_ne hχ3.1 (Ne.symm h0), hχ3.2, hε_pos]
          intro y₁ y₂ hy
          have hy' : ((1 - χ₃ u) * ε + χ₃ u) • y₁ = ((1 - χ₃ u) * ε + χ₃ u) • y₂ := by
            simpa [B_op, hLH_bdy (ray u) (hray_unit u hu_mid (not_le.mp ha3).le), add_smul] using hy
          exact smul_right_injective (Euc 2) hc_pos.ne' hy'
      have hinj : Function.Injective
          ((ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2)).prod
            (((fderiv ℝ B_op u).comp (ContinuousLinearMap.fst ℝ (Euc 2) (Euc 2))).flip v +
              (B_op u).comp (ContinuousLinearMap.snd ℝ (Euc 2) (Euc 2)))).toLinearMap := by
        rw [injective_iff_map_eq_zero]
        rintro ⟨du, dv⟩ hEq
        have hdu : du = 0 := congrArg Prod.fst hEq
        subst hdu
        exact Prod.ext rfl (hBu_inj ((by simpa using congrArg Prod.snd hEq : B_op u dv = 0).trans (map_zero _).symm))
      exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩

set_option maxHeartbeats 1200000 in
/-- **Annulus Framing Restoration (`swarmW04H_restore_band_framing`)**:
Given `D₀, D : CInfFramedDisc b` on the SAME framed boundary `b` with `D.core = D₀.core` on
`{r_in ≤ ‖u‖ ≤ 1}` (`0 < r_in < r_band < 1`), `D` regular (`SwarmW04EDiscBij D`), and `D₀.extMap`
a regular open embedding on an open neighborhood `Ω₀` of `{r_in ≤ ‖u‖ ≤ 1} × ClosedD2`, constructs
`D_new : CInfFramedDisc b` with:
- `D_new.core = D.core` everywhere on `ClosedD2`,
- `∀ p : StandardHandle, r_band ≤ ‖(p.1 : Euc 2)‖ → D_new.framing p = D₀.framing p` verbatim,
- `SwarmW04EDiscBij D_new`,
- `Disjoint (Set.range D_new.framing) Z_obs` (for any closed obstacle avoided by `D.core` and by
  `D₀.framing` on `{r_in ≤ ‖p.1‖}`),
- `Set.range D_new.framing ⊆ Set.range D.framing ∪ D₀.framing '' {p | r_in ≤ ‖(p.1 : Euc 2)‖}`. -/
theorem swarmW04H_restore_band_framing
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K : Set M} {b : FramedDiskBoundary M K}
    (D₀ D : CInfFramedDisc b) (hD_bij : SwarmW04EDiscBij D)
    {r_in r_band : ℝ} (hr_in_pos : 0 < r_in) (hr_lt : r_in < r_band) (hr_band_lt : r_band < 1)
    {Ω₀ : Set Euc4} (hΩ₀_open : IsOpen Ω₀)
    (hΩ₀_sub : {z : Euc4 | r_in ≤ ‖(euc4ToEuc2Prod z).1‖ ∧
      ‖(euc4ToEuc2Prod z).1‖ ≤ 1 ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ 1} ⊆ Ω₀)
    (hD₀_inj : Set.InjOn D₀.extMap Ω₀)
    (hD₀_bij : ∀ z ∈ Ω₀, Function.Bijective (fderiv ℝ (chartAt Euc4 (D₀.extMap z) ∘ D₀.extMap) z))
    (hcore_eq : ∀ x : ClosedD2, r_in ≤ ‖(x : Euc 2)‖ → D.core x = D₀.core x)
    {Z_obs : Set M} (hZ_closed : IsClosed Z_obs)
    (hcore_obs : ∀ x : ClosedD2, D.core x ∉ Z_obs)
    (hband_obs : ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc 2)‖ → D₀.framing p ∉ Z_obs) :
    ∃ D_new : CInfFramedDisc b,
      D_new.core = D.core ∧
      (∀ p : StandardHandle, r_band ≤ ‖(p.1 : Euc 2)‖ → D_new.framing p = D₀.framing p) ∧
      SwarmW04EDiscBij D_new ∧
      Disjoint (Set.range D_new.framing) Z_obs ∧
      Set.range D_new.framing ⊆ Set.range D.framing ∪
        D₀.framing '' {p : StandardHandle | r_in ≤ ‖(p.1 : Euc 2)‖} := by
  classical
  obtain ⟨e₀, he₀_max, he₀_src, he₀_tgt, he₀_symm, he₀_left⟩ :=
    openPartialHomeomorph_of_injOn_bijective_fderiv hΩ₀_open D₀.contMDiff_extMap.contMDiffOn hD₀_inj hD₀_bij
  let A_ann : Set (Euc 2) := {u : Euc 2 | r_in ≤ ‖u‖ ∧ ‖u‖ ≤ 1}
  have hA_cpt : IsCompact A_ann :=
    (isCompact_closedBall (0 : Euc 2) 1).of_isClosed_subset
      ((isClosed_le continuous_const continuous_norm).inter (isClosed_le continuous_norm continuous_const))
      (fun _ hu => mem_closedBall_zero_iff.mpr hu.2)
  let D_pair : Euc 2 × Euc 2 → M := fun p => D.extMap (euc2ProdToEuc4 p)
  have hDpair_mdiff : ContMDiff (𝓘(ℝ, Euc 2 × Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_pair :=
    D.contMDiff_extMap.comp euc4ProdCLE.symm.contDiff.contMDiff
  have hA_in_src : A_ann ×ˢ ({0} : Set (Euc 2)) ⊆ D_pair ⁻¹' e₀.source := by
    rintro ⟨u, v⟩ ⟨hu, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu.2
    have hD0_eq : D_pair (u, 0) = D₀.extMap (euc2ProdToEuc4 (u, 0)) := by
      change D.extMap (handleToEuc4 (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D₀.extMap (handleToEuc4 (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.extMap_eq, D₀.extMap_eq]; exact hcore_eq ⟨u, hu_cl⟩ hu.1
    rw [Set.mem_preimage, hD0_eq, he₀_src]
    exact ⟨euc2ProdToEuc4 (u, 0), hΩ₀_sub (by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · exact hu.1
      · exact hu.2
      · norm_num), rfl⟩
  obtain ⟨U_u, V_v, hUu_open, hVv_open, hA_sub_Uu, h0_Vv, hUV_sub⟩ :=
    generalized_tube_lemma hA_cpt isCompact_singleton (e₀.open_source.preimage hDpair_mdiff.continuous) hA_in_src
  obtain ⟨δ₁_raw, hδ1_raw_pos, hδ1_raw_sub⟩ := Metric.isOpen_iff.mp hVv_open 0 (h0_Vv rfl)
  let δ₁ : ℝ := min δ₁_raw 1
  have hδ1_pos : 0 < δ₁ := lt_min hδ1_raw_pos one_pos
  have hδ1_le1 : δ₁ ≤ 1 := min_le_right _ _
  have hW_src : ∀ p ∈ U_u ×ˢ Metric.ball (0 : Euc 2) δ₁, D_pair p ∈ e₀.source := fun _ hp =>
    hUV_sub ⟨hp.1, hδ1_raw_sub (Metric.ball_subset_ball (min_le_left _ _) hp.2)⟩
  let H : Euc 2 × Euc 2 → Euc 2 × Euc 2 := fun p => euc4ToEuc2Prod (e₀ (D_pair p))
  have hH_cd : ContDiffOn ℝ ∞ H (U_u ×ˢ Metric.ball (0 : Euc 2) δ₁) :=
    euc4ProdCLE.contDiff.comp_contDiffOn (contMDiffOn_iff_contDiffOn.mp
      ((contMDiffOn_of_mem_maximalAtlas he₀_max).comp hDpair_mdiff.contMDiffOn hW_src))
  have hH_D0 : ∀ p ∈ U_u ×ˢ Metric.ball (0 : Euc 2) δ₁, D₀.extMap (euc2ProdToEuc4 (H p)) = D_pair p :=
    fun p hp => by
      dsimp only [H]; rw [euc2ProdToEuc4_euc4ToEuc2Prod]
      have htgt : e₀ (D_pair p) ∈ Ω₀ := he₀_tgt ▸ e₀.map_source (hW_src p hp)
      rw [← he₀_symm _ htgt, e₀.left_inv (hW_src p hp)]
  have hH_core : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → H (u, 0) = (u, 0) := fun u hu1 hu2 => by
    have hu_cl : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr hu2
    have hD0_eq : D_pair (u, 0) = D₀.extMap (euc2ProdToEuc4 (u, 0)) := by
      change D.extMap (handleToEuc4 (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) =
        D₀.extMap (handleToEuc4 (⟨u, hu_cl⟩, ⟨0, mem_closedBall_self zero_le_one⟩))
      rw [D.extMap_eq, D₀.extMap_eq]; exact hcore_eq ⟨u, hu_cl⟩ hu1
    dsimp only [H]; rw [hD0_eq, he₀_left _ (hΩ₀_sub (by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · exact hu1
      · exact hu2
      · norm_num)), euc4ToEuc2Prod_euc2ProdToEuc4]
  have hH_bdy : ∀ u : Euc 2, ‖u‖ = 1 → ∀ v : Euc 2, ‖v‖ < δ₁ → H (u, v) = (u, v) := fun u hu v hv => by
    let p_att : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu.le⟩,
       ⟨v, mem_closedBall_zero_iff.mpr (hv.le.trans hδ1_le1)⟩)
    have hp_att : p_att ∈ attachingRegion := mem_sphere_zero_iff_norm.mpr hu
    have hD0_eq : D_pair (u, v) = D₀.extMap (euc2ProdToEuc4 (u, v)) := by
      change D.extMap (handleToEuc4 p_att) = D₀.extMap (handleToEuc4 p_att)
      rw [D.extMap_eq, D₀.extMap_eq]
      exact (D.agrees_boundary ⟨p_att, hp_att⟩).trans (D₀.agrees_boundary ⟨p_att, hp_att⟩).symm
    dsimp only [H]; rw [hD0_eq, he₀_left _ (hΩ₀_sub (by
      refine ⟨?_, ?_, ?_⟩ <;> rw [euc4ToEuc2Prod_euc2ProdToEuc4]
      · linarith
      · exact hu.le
      · exact hv.le.trans hδ1_le1)), euc4ToEuc2Prod_euc2ProdToEuc4]
  have hH_bij : ∀ u : Euc 2, r_in ≤ ‖u‖ → ‖u‖ ≤ 1 → Function.Bijective (fderiv ℝ H (u, 0)) := by
    intro u hu1 hu2
    let p_sh : StandardHandle :=
      (⟨u, mem_closedBall_zero_iff.mpr hu2⟩, ⟨0, mem_closedBall_self zero_le_one⟩)
    let c := chartAt Euc4 (D_pair (u, 0))
    obtain ⟨hf1_diff, hf1_bij⟩ := swarmW04H_chart_transition_bij he₀_max
      (hW_src (u, 0) ⟨hA_sub_Uu ⟨hu1, hu2⟩, Metric.mem_ball_self hδ1_pos⟩)
    have hD_md_at : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (c ∘ D.extMap) (handleToEuc4 p_sh) :=
      ((contMDiffOn_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas _)).contMDiffAt
        (c.open_source.mem_nhds (mem_chart_source _ _))).comp (handleToEuc4 p_sh)
        (D.contMDiff_extMap (handleToEuc4 p_sh))
    have hD_diff_euc : DifferentiableAt ℝ (c ∘ D.extMap) (handleToEuc4 p_sh) :=
      (contMDiffAt_iff_contDiffAt.mp hD_md_at).differentiableAt (by simp)
    have hD_hfd : HasFDerivAt (c ∘ D_pair)
        ((fderiv ℝ (c ∘ D.extMap) (handleToEuc4 p_sh)).comp euc4ProdCLE.symm.toContinuousLinearMap)
        (u, 0) :=
      hD_diff_euc.hasFDerivAt.comp (u, 0) euc4ProdCLE.symm.hasFDerivAt
    have hevH : H =ᶠ[𝓝 (u, (0 : Euc 2))] fun p => euc4ProdCLE ((e₀ ∘ c.symm) ((c ∘ D_pair) p)) := by
      filter_upwards [(c.open_source.preimage hDpair_mdiff.continuous).mem_nhds
        (mem_chart_source _ _)] with p hp
      change euc4ProdCLE (e₀ (D_pair p)) = euc4ProdCLE (e₀ (c.symm (c (D_pair p))))
      rw [c.left_inv hp]
    have hcomp := (euc4ProdCLE.hasFDerivAt.comp (u, 0)
      (hf1_diff.hasFDerivAt.comp (u, 0) hD_hfd)).congr_of_eventuallyEq hevH
    rw [hcomp.fderiv]
    exact euc4ProdCLE.bijective.comp (hf1_bij.comp ((hD_bij p_sh).comp euc4ProdCLE.symm.bijective))
  -- Obstacle avoidance radius for `D` on `ClosedD2`
  obtain ⟨_, V_obs, -, hVobs_open, hCU_obs, h0V_obs, hsub_obs⟩ :=
    generalized_tube_lemma (isCompact_closedBall (0 : Euc 2) 1) isCompact_singleton
      (hZ_closed.isOpen_compl.preimage hDpair_mdiff.continuous) (by
        rintro ⟨u, v⟩ ⟨hu, hv⟩
        rw [Set.mem_singleton_iff] at hv; subst hv
        change D.extMap (handleToEuc4 (⟨u, hu⟩, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ Z_obs
        rw [D.extMap_eq]; exact hcore_obs ⟨u, hu⟩)
  obtain ⟨ε_obs, hεobs_pos, hεobs_sub⟩ := Metric.isOpen_iff.mp hVobs_open 0 (h0V_obs rfl)
  -- Invoke Euclidean annulus blend
  obtain ⟨a₁, ε, G, ha1_gt, ha1_lt, hε_pos, hε_δ1, hε_obs, hε_le1, hG_cd, hG_le, hG_ge,
    hG_core, hG_rng, hG_bij⟩ :=
    swarmW04H_exists_annulus_blend hr_in_pos hr_lt hr_band_lt hδ1_pos hδ1_le1 hεobs_pos
      hUu_open hA_sub_Uu hH_cd hH_core hH_bdy hH_bij
  let r_hi : ℝ := (r_band + 1) / 2
  let U_mid : Set (Euc 2) := {u : Euc 2 | r_in < ‖u‖ ∧ ‖u‖ < r_hi}
  have hUmid_open : IsOpen U_mid :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  have hε_sq_lt : ∀ v : Euc 2, ‖ε • swarmW04HSqV v‖ < δ₁ := fun v => by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
    nlinarith [swarmW04HSqV_norm_lt v, hε_δ1, hδ1_pos]
  let ext_new : Euc4 → M := fun z =>
    let p := euc4ToEuc2Prod z
    if ‖p.1‖ ≤ a₁ then D_pair (p.1, ε • swarmW04HSqV p.2)
    else if ‖p.1‖ < r_band then D₀.extMap (euc2ProdToEuc4 (G p))
    else D₀.extMap z
  have hext_mid : ∀ z : Euc4, (euc4ToEuc2Prod z).1 ∈ U_mid →
      ext_new z = D₀.extMap (euc2ProdToEuc4 (G (euc4ToEuc2Prod z))) := fun z hz => by
    dsimp only [ext_new]; split_ifs with h1 h2
    · have hmem : ((euc4ToEuc2Prod z).1, ε • swarmW04HSqV (euc4ToEuc2Prod z).2) ∈
          U_u ×ˢ Metric.ball (0 : Euc 2) δ₁ :=
        ⟨hA_sub_Uu ⟨hz.1.le, hz.2.le.trans (by dsimp only [r_hi]; linarith only [hr_band_lt])⟩,
         mem_ball_zero_iff.mpr (hε_sq_lt (euc4ToEuc2Prod z).2)⟩
      rw [hG_le _ _ h1]
      exact (hH_D0 _ hmem).symm
    · rfl
    · rw [hG_ge _ _ (not_lt.mp h2), euc2ProdToEuc4_euc4ToEuc2Prod]
  have hext_smooth : ContMDiff (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ext_new := by
    intro z
    by_cases h1 : ‖(euc4ToEuc2Prod z).1‖ < a₁
    · have hev : ext_new =ᶠ[𝓝 z] fun w =>
          D_pair ((euc4ToEuc2Prod w).1, ε • swarmW04HSqV (euc4ToEuc2Prod w).2) :=
        Filter.eventually_of_mem
          ((isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous))
            continuous_const).mem_nhds h1)
          (fun w hw => by
            have hw' : ‖(euc4ToEuc2Prod w).1‖ < a₁ := hw
            dsimp only [ext_new]; simp [hw'.le])
      have harg_cd : ContDiff ℝ ∞ (fun w : Euc4 =>
          ((euc4ToEuc2Prod w).1, ε • swarmW04HSqV (euc4ToEuc2Prod w).2)) :=
        (contDiff_fst.comp euc4ProdCLE.contDiff).prodMk
          ((swarmW04HSqV_contDiff.comp (contDiff_snd.comp euc4ProdCLE.contDiff)).const_smul ε)
      exact (hDpair_mdiff.comp harg_cd.contMDiff).contMDiffAt.congr_of_eventuallyEq hev
    · by_cases h2 : ‖(euc4ToEuc2Prod z).1‖ < r_hi
      · have hz_mid : (euc4ToEuc2Prod z).1 ∈ U_mid := ⟨lt_of_lt_of_le ha1_gt (not_lt.mp h1), h2⟩
        have hev : ext_new =ᶠ[𝓝 z] fun w => D₀.extMap (euc2ProdToEuc4 (G (euc4ToEuc2Prod w))) :=
          Filter.eventually_of_mem
            ((hUmid_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)).mem_nhds hz_mid)
            hext_mid
        have hG_at : ContDiffAt ℝ ∞ (fun w : Euc4 => euc2ProdToEuc4 (G (euc4ToEuc2Prod w))) z :=
          euc4ProdCLE.symm.contDiff.contDiffAt.comp z
            ((hG_cd.contDiffAt ((hUmid_open.prod isOpen_univ).mem_nhds ⟨hz_mid, mem_univ _⟩)).comp z
              euc4ProdCLE.contDiff.contDiffAt)
        exact (D₀.contMDiff_extMap.contMDiffAt.comp z hG_at.contMDiffAt).congr_of_eventuallyEq hev
      · have hz_gt : r_band < ‖(euc4ToEuc2Prod z).1‖ :=
          lt_of_lt_of_le (by dsimp only [r_hi]; linarith) (not_lt.mp h2)
        have hev : ext_new =ᶠ[𝓝 z] D₀.extMap :=
          Filter.eventually_of_mem
            ((isOpen_lt continuous_const
              (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous))).mem_nhds hz_gt)
            (fun w hw => by
              have hw' : r_band < ‖(euc4ToEuc2Prod w).1‖ := hw
              dsimp only [ext_new]
              split_ifs with h1' h2'
              · linarith only [hw', ha1_lt, h1']
              · linarith only [hw', h2']
              · rfl)
        exact D₀.contMDiff_extMap.contMDiffAt.congr_of_eventuallyEq hev
  have hext_bij : ∀ p : StandardHandle, Function.Bijective
      (fderiv ℝ (chartAt Euc4 (ext_new (handleToEuc4 p)) ∘ ext_new) (handleToEuc4 p)) := by
    intro p
    let z : Euc4 := handleToEuc4 p
    have hz_euc : euc4ToEuc2Prod z = (p.1.1, p.2.1) := euc4ToEuc2Prod_handleToEuc4 p
    by_cases hlt1 : ‖(p.1 : Euc 2)‖ < a₁
    · let S_e : Euc4 ≃L[ℝ] Euc4 :=
        (euc4ProdCLE.trans ((ContinuousLinearEquiv.refl ℝ (Euc 2)).prodCongr
          (swarmW04HSmulCLE hε_pos.ne'))).trans euc4ProdCLE.symm
      have hopen : IsOpen {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ < a₁ ∧ ‖(euc4ToEuc2Prod w).2‖ < 17 / 16} :=
        (isOpen_lt (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous)) continuous_const).inter
          (isOpen_lt (continuous_norm.comp (continuous_snd.comp euc4ProdCLE.continuous)) continuous_const)
      have hev : ext_new =ᶠ[𝓝 z] fun w => D.extMap (S_e w) :=
        Filter.eventually_of_mem (hopen.mem_nhds (by
          change ‖(euc4ToEuc2Prod z).1‖ < a₁ ∧ ‖(euc4ToEuc2Prod z).2‖ < 17 / 16
          rw [hz_euc]; exact ⟨hlt1, lt_of_le_of_lt (norm_le_one_of_closedD2 p.2) (by norm_num)⟩))
          fun w hw => by dsimp only [ext_new]; simp [hw.1.le, swarmW04HSqV_eq hw.2.le]; rfl
      let q : StandardHandle := (p.1, ⟨ε • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        nlinarith [norm_le_one_of_closedD2 p.2, hε_le1])⟩)
      have hSz : S_e z = handleToEuc4 q := by
        change euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, ε • (euc4ToEuc2Prod z).2) = _
        rw [hz_euc]; rfl
      rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (D.extMap (S_e z)))).fderiv_eq]
      exact swarmW04D_bij_comp (D.contMDiff_extMap (S_e z))
        (by rw [hSz]; exact hD_bij q) S_e.differentiableAt
        (by rw [S_e.hasFDerivAt.fderiv]; exact S_e.bijective)
    · by_cases hgt_rb : r_band < ‖(p.1 : Euc 2)‖
      · have hev : ext_new =ᶠ[𝓝 z] D₀.extMap :=
          Filter.eventually_of_mem
            ((isOpen_lt continuous_const
              (continuous_norm.comp (continuous_fst.comp euc4ProdCLE.continuous))).mem_nhds
              (by change r_band < ‖(euc4ToEuc2Prod z).1‖; rw [hz_euc]; exact hgt_rb))
            (fun w hw => by
              have hw' : r_band < ‖(euc4ToEuc2Prod w).1‖ := hw
              dsimp only [ext_new]
              split_ifs with h1' h2'
              · linarith only [hw', ha1_lt, h1']
              · linarith only [hw', h2']
              · rfl)
        rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (D₀.extMap z))).fderiv_eq]
        exact hD₀_bij z (hΩ₀_sub (by
          refine ⟨?_, ?_, ?_⟩ <;> rw [hz_euc]
          · linarith
          · exact norm_le_one_of_closedD2 p.1
          · exact norm_le_one_of_closedD2 p.2))
      · have hu_ge : a₁ ≤ ‖(p.1 : Euc 2)‖ := not_lt.mp hlt1
        have hu_le : ‖(p.1 : Euc 2)‖ ≤ r_band := not_lt.mp hgt_rb
        have hu_mid : (p.1 : Euc 2) ∈ U_mid :=
          ⟨lt_of_lt_of_le ha1_gt hu_ge, lt_of_le_of_lt hu_le (by dsimp only [r_hi]; linarith)⟩
        have hev : ext_new =ᶠ[𝓝 z] fun w => D₀.extMap (euc2ProdToEuc4 (G (euc4ToEuc2Prod w))) :=
          Filter.eventually_of_mem
            ((hUmid_open.preimage (continuous_fst.comp euc4ProdCLE.continuous)).mem_nhds
              (by change (euc4ToEuc2Prod z).1 ∈ U_mid; rw [hz_euc]; exact hu_mid))
            hext_mid
        let G4 : Euc4 → Euc4 := fun w => euc2ProdToEuc4 (G (euc4ToEuc2Prod w))
        have hG4_pair := swarmW04H_prod_conj_bij (hUmid_open.prod isOpen_univ) hG_cd
          (z := z) (by rw [hz_euc]; exact ⟨hu_mid, Set.mem_univ _⟩)
          (by rw [hz_euc]; exact hG_bij p.1.1 p.2.1 hu_ge hu_le (norm_le_one_of_closedD2 p.2))
        have hG4_mem : G4 z ∈ Ω₀ := by
          obtain ⟨hr1, hr2, hr3⟩ := hG_rng p.1.1 p.2.1 hu_ge hu_le (norm_le_one_of_closedD2 p.2)
          exact hΩ₀_sub (by
            change r_in ≤ ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (G (euc4ToEuc2Prod z)))).1‖ ∧ _
            rw [euc4ToEuc2Prod_euc2ProdToEuc4, hz_euc]; exact ⟨hr1, hr2, hr3⟩)
        rw [hev.eq_of_nhds, (hev.fun_comp (chartAt Euc4 (D₀.extMap (G4 z)))).fderiv_eq]
        exact swarmW04D_bij_comp (D₀.contMDiff_extMap (G4 z)) (hD₀_bij _ hG4_mem)
          hG4_pair.1 hG4_pair.2
  have hext_handle_mem : ∀ p : StandardHandle,
      (‖(p.1 : Euc 2)‖ ≤ a₁ ∧
        ext_new (handleToEuc4 p) = D.framing (p.1, ⟨ε • p.2.1, mem_closedBall_zero_iff.mpr (by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
          nlinarith [norm_le_one_of_closedD2 p.2, hε_le1])⟩)) ∨
      (a₁ < ‖(p.1 : Euc 2)‖ ∧
        ext_new (handleToEuc4 p) ∈ D₀.framing '' {q : StandardHandle | r_in ≤ ‖(q.1 : Euc 2)‖}) := by
    intro p
    have hpe := euc4ToEuc2Prod_handleToEuc4 p
    have hsq := swarmW04HSqV_eq ((norm_le_one_of_closedD2 p.2).trans (by norm_num : (1 : ℝ) ≤ 17 / 16))
    by_cases h1 : ‖(p.1 : Euc 2)‖ ≤ a₁
    · left; refine ⟨h1, ?_⟩
      dsimp only [ext_new]; rw [hpe]; simp only [h1, ite_true, hsq]
      exact D.extMap_eq (p.1, ⟨ε • p.2.1, mem_closedBall_zero_iff.mpr (by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        nlinarith only [norm_le_one_of_closedD2 p.2, hε_le1, hε_pos])⟩)
    · right; refine ⟨not_le.mp h1, ?_⟩
      by_cases h2 : ‖(p.1 : Euc 2)‖ < r_band
      · obtain ⟨hr1, hr2, hr3⟩ := hG_rng p.1.1 p.2.1 (not_le.mp h1).le h2.le
          (norm_le_one_of_closedD2 p.2)
        let qG : StandardHandle :=
          (⟨(G (p.1.1, p.2.1)).1, mem_closedBall_zero_iff.mpr hr2⟩,
           ⟨(G (p.1.1, p.2.1)).2, mem_closedBall_zero_iff.mpr hr3⟩)
        refine ⟨qG, hr1, ?_⟩
        dsimp only [ext_new]; rw [hpe]; simp only [h1, h2, ite_false, ite_true]
        exact (D₀.extMap_eq qG).symm
      · refine ⟨p, lt_of_lt_of_le ha1_gt (not_le.mp h1).le |>.le, ?_⟩
        dsimp only [ext_new]; rw [hpe]; simp only [h1, h2, ite_false]
        exact (D₀.extMap_eq p).symm
  let D_new : CInfFramedDisc b :=
    { framing := ⟨fun p => ext_new (handleToEuc4 p),
        hext_smooth.continuous.comp isEmbedding_handleToEuc4.continuous⟩
      disjoint_K := by
        rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hK
        rcases hext_handle_mem p with ⟨-, hEq⟩ | ⟨-, q, -, hEq⟩
        · exact Set.disjoint_left.mp D.disjoint_K ⟨_, hEq.symm⟩ hK
        · exact Set.disjoint_left.mp D₀.disjoint_K ⟨q, hEq⟩ hK
      agrees_boundary := fun p => by
        have h1 : ‖(p.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
        change ext_new (handleToEuc4 p.1) = b.map p
        dsimp only [ext_new]; rw [euc4ToEuc2Prod_handleToEuc4]
        split_ifs <;> first | linarith | (rw [D₀.extMap_eq]; exact D₀.agrees_boundary p)
      locally_injective := fun p => by
        obtain ⟨U, hU_nhds, hU_inj⟩ :=
          locally_inj_of_bijective_fderiv hext_smooth.contMDiffAt (hext_bij p)
        exact ⟨handleToEuc4 ⁻¹' U,
          isEmbedding_handleToEuc4.continuous.continuousAt.preimage_mem_nhds hU_nhds,
          fun q₁ hq₁ q₂ hq₂ hEq => isEmbedding_handleToEuc4.injective (hU_inj hq₁ hq₂ hEq)⟩
      extMap := ext_new
      contMDiff_extMap := hext_smooth
      extMap_eq := fun _ => rfl }
  refine ⟨D_new, ?_, ?_, hext_bij, ?_, ?_⟩
  · ext x
    change ext_new (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.core x
    dsimp only [ext_new]; rw [euc4ToEuc2Prod_handleToEuc4]
    split_ifs with h1 h2
    · rw [swarmW04HSqV_zero, smul_zero]
      exact D.extMap_eq (x, ⟨0, mem_closedBall_self zero_le_one⟩)
    · rw [hG_core x.1 (lt_of_lt_of_le ha1_gt (not_le.mp h1).le)
        (lt_trans h2 (by linarith only [hr_band_lt]))]
      change D₀.extMap (handleToEuc4 (x, ⟨0, mem_closedBall_self zero_le_one⟩)) = D.core x
      rw [D₀.extMap_eq]
      exact (hcore_eq x (lt_of_lt_of_le ha1_gt (not_le.mp h1).le).le).symm
    · rw [D₀.extMap_eq]; exact (hcore_eq x (by linarith only [hr_lt, not_lt.mp h2])).symm
  · intro p hp
    change ext_new (handleToEuc4 p) = D₀.framing p
    dsimp only [ext_new]; rw [euc4ToEuc2Prod_handleToEuc4]
    split_ifs <;> first | linarith only [ha1_lt, hp, ‹_›] | exact D₀.extMap_eq p
  · rw [Set.disjoint_left]; rintro _ ⟨p, rfl⟩ hZ
    rcases hext_handle_mem p with ⟨-, hEq⟩ | ⟨-, q, hq, hEq⟩
    · change ext_new (handleToEuc4 p) ∈ Z_obs at hZ
      rw [hEq, ← D.extMap_eq] at hZ
      have hZ' : D_pair (p.1.1, ε • p.2.1) ∈ Z_obs := hZ
      have hnv : ‖ε • (p.2 : Euc 2)‖ < ε_obs := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hε_pos]
        nlinarith only [norm_le_one_of_closedD2 p.2, hε_obs, hε_pos]
      have hmem_uv : (p.1.1, ε • p.2.1) ∈ D_pair ⁻¹' Z_obsᶜ :=
        hsub_obs ⟨hCU_obs p.1.2, hεobs_sub (mem_ball_zero_iff.mpr hnv)⟩
      exact hmem_uv hZ'
    · change ext_new (handleToEuc4 p) ∈ Z_obs at hZ
      rw [← hEq] at hZ; exact hband_obs q hq hZ
  · rintro _ ⟨p, rfl⟩
    rcases hext_handle_mem p with ⟨-, hEq⟩ | ⟨-, hmem⟩
    · exact Or.inl ⟨_, hEq.symm⟩
    · exact Or.inr hmem

end AnnulusFramingRestoration

end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.swarmW04H_ball_move_diffeo
#print axioms Poincare4DModern.Core.swarmW04H_connected_move_diffeo
#print axioms Poincare4DModern.Core.swarmW04H_path_avoid_boxes_and_finset
#print axioms Poincare4DModern.Core.swarmW04H_exists_miniDisc_avoid_boxes
#print axioms Poincare4DModern.Core.swarmW04H_restore_band_framing
