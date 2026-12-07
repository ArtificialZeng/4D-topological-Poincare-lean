import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_03B_OwnProbeAndGraphShear4D

/-!
# Frontier #3 `Sub2.5` `ChildB` — Module S32C_09A1: Straightening Shear & 2D Disc Ambient Isotopy
(`BKKPR15_16Stage4_SwarmP1AF3_S32C_09A1_StraightenAnd2DDiscIsotopy4D`)

Self-contained geometric diffeomorphism engines feeding `S32C_09A2` (unconditional closure of `P1c`):

1. **Arbitrary-Size Normal-Preserving 2D Graph Shear (`s32c_exists_box_2d_graph_shear4D`)**:
   Iterates compiled `S2B_03A1.s2b_exists_flat_graph_shear4D` (with `δ = r_str_box / 5`) `N` times
   along coordinate 1 and `N` times along coordinate 0 (via `s2bSwap01`) to produce a global
   `Φ_str : SmoothEucDiffeo 4` that:
   - preserves `euc4SndCLM` identically everywhere,
   - fixes `(u, v)` identically whenever `u ∉ ball x_hit r_str_box`,
   - acts as `(u, v) ↦ (u + (g_hit v - x_hit), v)` on `closedBall x_hit (r_str_box / 20) × closedBall 0 (3/2)`
     for ANY smooth `g_hit` satisfying `‖g_hit v - x_hit‖ ≤ r_str_box / 8` on `‖v‖ ≤ 7/4`!
2. **Compactly-Supported Local `GL⁺(2, ℝ)` Realization (`s32c_exists_local_gl2_diffeo`)**:
   Factors any `L : Euc 2 ≃L[ℝ] Euc 2` with `det L > 0` via 2×2 QR decomposition into positive
   diagonal scalings, a horizontal shear, and an exact radial-cutoff rotation `rotAngle2D (χ(‖x‖²)*θ)`,
   realizing `x ↦ L x` on `closedBall 0 r_in` via a `SmoothEucDiffeo 2` supported in `ball 0 r_out`.
3. **Zero-ODE 2D Disc Ambient Diffeomorphism (`s32c_exists_2d_disc_ambient_diffeo`)**:
   Given any `C^∞` embedding `f : closedBall 0 R_2 ↪ Euc 2` (`f 0 = 0`, `det(Df(0)) > 0`, `0 < R_1 < R_2`)
   and any upper bound `r_max > 0`, composes `Ψ_L` (local `GL⁺(2, ℝ)`), `ψ_lin` (tiny-scale
   linearization via `banachContractionDiffeoEuc`), and `ψ_step^[N]` (`N`-fold radial pullback
   scaling `f(λ • f⁻¹(x))`) to produce `0 < r_round < r_max` and `Ψ : SmoothEucDiffeo 2`
   supported strictly inside `f '' ball 0 R_2` such that `∀ v, ‖v‖ ≤ R_1 → Ψ (r_round • v) = f v`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: `SmoothEucDiffeo` Iteration & Box 2D Graph Shear (`Φ_str`) -/

section BoxGraphShear4D

/-- `n`-fold composition of a `SmoothEucDiffeo d`. -/
def s32cDiffeoIterate {d : ℕ} (φ : SmoothEucDiffeo d) : ℕ → SmoothEucDiffeo d
  | 0 => SmoothEucDiffeo.refl d
  | n + 1 => (s32cDiffeoIterate φ n).trans φ

lemma s32cDiffeoIterate_apply {d : ℕ} (φ : SmoothEucDiffeo d) (n : ℕ) (z : DiffTop.Euc d) :
    (s32cDiffeoIterate φ n).toEquiv z = (φ.toEquiv)^[n] z := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change φ.toEquiv ((s32cDiffeoIterate φ n).toEquiv z) = (φ.toEquiv)^[n + 1] z
    rw [ih, Function.iterate_succ_apply']

lemma s32cDiffeoIterate_fix {d : ℕ} (φ : SmoothEucDiffeo d) (n : ℕ) {z : DiffTop.Euc d}
    (hfix : φ.toEquiv z = z) :
    (s32cDiffeoIterate φ n).toEquiv z = z := by
  rw [s32cDiffeoIterate_apply]
  induction n with
  | zero => rfl
  | succ n ih => rw [Function.iterate_succ_apply', ih, hfix]

/-- **Arbitrary-Size Normal-Preserving Box 2D Graph Shear (`s32c_exists_box_2d_graph_shear4D`)**:
Given `x_hit : Euc 2`, `r_str_box > 0`, and smooth `g_hit : Euc 2 → Euc 2` with
`∀ v, ‖v‖ ≤ 7/4 → ‖g_hit v - x_hit‖ ≤ r_str_box / 8`, produces `Φ_str : SmoothEucDiffeo 4`
preserving `euc4SndCLM` identically, fixing everything outside `u ∈ ball x_hit r_str_box`, and
shifting `(u, v) ↦ (u + (g_hit v - x_hit), v)` on `closedBall x_hit (r_str_box / 20) × closedBall 0 (3/2)`. -/
theorem s32c_exists_box_2d_graph_shear4D
    (x_hit : Euc 2) {r_str_box : ℝ} (hr_pos : 0 < r_str_box)
    {g_hit : Euc 2 → Euc 2} (hg_cd : ContDiff ℝ ∞ g_hit)
    (hg_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → ‖g_hit v - x_hit‖ ≤ r_str_box / 8) :
    ∃ Φ_str : SmoothEucDiffeo 4,
      (∀ z : Euc4, euc4SndCLM (Φ_str.toEquiv z) = euc4SndCLM z) ∧
      (∀ u v : Euc 2, u ∉ Metric.ball x_hit r_str_box →
        Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) ∧
      (∀ u v : Euc 2, u ∈ Metric.closedBall x_hit (r_str_box / 20) → ‖v‖ ≤ 3 / 2 →
        Φ_str.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + (g_hit v - x_hit), v)) := by
  let δ : ℝ := r_str_box / 5
  have hδ : 0 < δ := by positivity
  obtain ⟨c₁, hc₁0, hSh₁⟩ := s2b_exists_flat_graph_shear4D
    (a₀ := x_hit 0) (b₀ := x_hit 1) (R_mid := 3 / 2) (R_out := 7 / 4) hδ (by norm_num) (by norm_num)
  obtain ⟨c₀, hc₀0, hSh₀⟩ := s2b_exists_flat_graph_shear4D
    (a₀ := x_hit 1) (b₀ := x_hit 0) (R_mid := 3 / 2) (R_out := 7 / 4) hδ (by norm_num) (by norm_num)
  let c_min : ℝ := min c₀ c₁
  have hcmin : 0 < c_min := lt_min hc₀0 hc₁0
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt ((r_str_box / 8) / c_min)
  let N : ℕ := N₀ + 1
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hStep_le : (r_str_box / 8) / (N : ℝ) ≤ c_min := by
    rw [div_le_iff₀ hN_pos]
    have hgt : (r_str_box / 8) / c_min < (N : ℝ) := lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
    have hmul := (div_lt_iff₀ hcmin).mp hgt
    linarith
  let Δ₁ : Euc 2 → ℝ := fun v => ((g_hit v - x_hit) 1) / (N : ℝ)
  let Δ₀ : Euc 2 → ℝ := fun v => ((g_hit v - x_hit) 0) / (N : ℝ)
  have hΔ₁_cd : ContDiff ℝ ∞ Δ₁ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff.comp (hg_cd.sub contDiff_const)).div_const _
  have hΔ₀_cd : ContDiff ℝ ∞ Δ₀ :=
    ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff.comp (hg_cd.sub contDiff_const)).div_const _
  have hΔ₁_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → |Δ₁ v| ≤ c₁ := fun v hv => by
    dsimp only [Δ₁]
    rw [abs_div, abs_of_pos hN_pos]
    have hcoord : |(g_hit v - x_hit) 1| ≤ r_str_box / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (g_hit v - x_hit) 1).trans (hg_bd v hv)
    exact ((div_le_div_iff_of_pos_right hN_pos).mpr hcoord).trans
      (hStep_le.trans (min_le_right _ _))
  have hΔ₀_bd : ∀ v : Euc 2, ‖v‖ ≤ 7 / 4 → |Δ₀ v| ≤ c₀ := fun v hv => by
    dsimp only [Δ₀]
    rw [abs_div, abs_of_pos hN_pos]
    have hcoord : |(g_hit v - x_hit) 0| ≤ r_str_box / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (g_hit v - x_hit) 0).trans (hg_bd v hv)
    exact ((div_le_div_iff_of_pos_right hN_pos).mpr hcoord).trans
      (hStep_le.trans (min_le_left _ _))
  obtain ⟨Sh₁, hSh1_fix, hSh1_out, hSh1_in⟩ := hSh₁ hΔ₁_cd hΔ₁_bd
  obtain ⟨Sh₀_sw, hSh0_fix, hSh0_out, hSh0_in⟩ := hSh₀ hΔ₀_cd hΔ₀_bd
  let Sh₀ : SmoothEucDiffeo 4 := (s2bSwap01.trans Sh₀_sw).trans s2bSwap01
  have hSh0_snd (z : Euc4) : euc4SndCLM (Sh₀.toEquiv z) = euc4SndCLM z := by
    change euc4SndCLM (s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z))) = _
    have hsw : ∀ w : Euc4, euc4SndCLM (s2bSwap01.toEquiv w) = euc4SndCLM w := fun w => by
      ext i; fin_cases i <;> rfl
    rw [hsw, (hSh0_fix _).2, hsw]
  have hSh0_c1 (z : Euc4) : Sh₀.toEquiv z 1 = z 1 := by
    change s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z)) 1 = z 1
    change Sh₀_sw.toEquiv (s2bSwap01.toEquiv z) 0 = z 1
    rw [(hSh0_fix _).1]; rfl
  have hSh0_out' (z : Euc4)
      (hz : ¬ (z 0 ∈ Set.Ioo (x_hit 0 - 3 * δ) (x_hit 0 + 3 * δ) ∧
        z 1 ∈ Set.Ioo (x_hit 1 - 3 * δ) (x_hit 1 + 3 * δ) ∧ ‖euc4SndCLM z‖ < 7 / 4)) :
      Sh₀.toEquiv z = z := by
    change s2bSwap01.toEquiv (Sh₀_sw.toEquiv (s2bSwap01.toEquiv z)) = z
    have hsw : Sh₀_sw.toEquiv (s2bSwap01.toEquiv z) = s2bSwap01.toEquiv z := by
      apply hSh0_out
      intro ⟨h0, h1, hv⟩
      apply hz
      refine ⟨h1, h0, ?_⟩
      have hss : euc4SndCLM (s2bSwap01.toEquiv z) = euc4SndCLM z := by ext i; fin_cases i <;> rfl
      rwa [hss] at hv
    rw [hsw]; exact s2bSwap01.toEquiv.left_inv z
  have hSh0_in' (z : Euc4) (hz0 : z 0 ∈ Set.Icc (x_hit 0 - δ) (x_hit 0 + δ))
      (hz1 : z 1 ∈ Set.Icc (x_hit 1 - δ) (x_hit 1 + δ)) (hv : ‖euc4SndCLM z‖ ≤ 3 / 2) :
      Sh₀.toEquiv z 0 = z 0 + Δ₀ (euc4SndCLM z) := by
    change Sh₀_sw.toEquiv (s2bSwap01.toEquiv z) 1 = z 0 + Δ₀ (euc4SndCLM z)
    have hss : euc4SndCLM (s2bSwap01.toEquiv z) = euc4SndCLM z := by ext i; fin_cases i <;> rfl
    have h := hSh0_in (s2bSwap01.toEquiv z) hz1 hz0 (by rw [hss]; exact hv)
    rwa [hss] at h
  let Φ₁ : SmoothEucDiffeo 4 := s32cDiffeoIterate Sh₁ N
  let Φ₀ : SmoothEucDiffeo 4 := s32cDiffeoIterate Sh₀ N
  let Φ_str : SmoothEucDiffeo 4 := Φ₁.trans Φ₀
  have hIt1_snd : ∀ (m : ℕ) (z : Euc4), euc4SndCLM ((s32cDiffeoIterate Sh₁ m).toEquiv z) = euc4SndCLM z := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro z; change euc4SndCLM (Sh₁.toEquiv _) = _; rw [(hSh1_fix _).2, ih]
  have hIt0_snd : ∀ (m : ℕ) (z : Euc4), euc4SndCLM ((s32cDiffeoIterate Sh₀ m).toEquiv z) = euc4SndCLM z := by
    intro m; induction m with
    | zero => intro _; rfl
    | succ m ih => intro z; change euc4SndCLM (Sh₀.toEquiv _) = _; rw [hSh0_snd, ih]
  refine ⟨Φ_str, ?_, ?_, ?_⟩
  · intro z
    change euc4SndCLM (Φ₀.toEquiv (Φ₁.toEquiv z)) = euc4SndCLM z
    rw [hIt0_snd N, hIt1_snd N]
  · intro u v hu
    have hout : ¬ ((euc2ProdToEuc4 (u, v)) 0 ∈ Set.Ioo (x_hit 0 - 3 * δ) (x_hit 0 + 3 * δ) ∧
        (euc2ProdToEuc4 (u, v)) 1 ∈ Set.Ioo (x_hit 1 - 3 * δ) (x_hit 1 + 3 * δ) ∧
        ‖euc4SndCLM (euc2ProdToEuc4 (u, v))‖ < 7 / 4) := by
      intro ⟨h0, h1, _⟩
      apply hu
      rw [Metric.mem_ball, dist_eq_norm]
      have h0' : |u 0 - x_hit 0| < 3 * δ := abs_lt.mpr ⟨by linarith [h0.1], by linarith [h0.2]⟩
      have h1' : |u 1 - x_hit 1| < 3 * δ := abs_lt.mpr ⟨by linarith [h1.1], by linarith [h1.2]⟩
      have hsq : ‖u - x_hit‖ ^ 2 < r_str_box ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
        simp only [PiLp.sub_apply, Real.norm_eq_abs, sq_abs]
        have hs0 : (u 0 - x_hit 0) ^ 2 < (3 * δ) ^ 2 := by nlinarith [abs_nonneg (u 0 - x_hit 0), sq_abs (u 0 - x_hit 0)]
        have hs1 : (u 1 - x_hit 1) ^ 2 < (3 * δ) ^ 2 := by nlinarith [abs_nonneg (u 1 - x_hit 1), sq_abs (u 1 - x_hit 1)]
        dsimp only [δ] at hs0 hs1
        nlinarith
      nlinarith [norm_nonneg (u - x_hit)]
    change Φ₀.toEquiv (Φ₁.toEquiv (euc2ProdToEuc4 (u, v))) = euc2ProdToEuc4 (u, v)
    rw [s32cDiffeoIterate_fix Sh₁ N (hSh1_out _ hout), s32cDiffeoIterate_fix Sh₀ N (hSh0_out' _ hout)]
  · intro u v hu hv
    have hu_norm : ‖u - x_hit‖ ≤ r_str_box / 20 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu
    have hu0_abs : |u 0 - x_hit 0| ≤ r_str_box / 20 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - x_hit) 0).trans hu_norm
    have hu1_abs : |u 1 - x_hit 1| ≤ r_str_box / 20 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (u - x_hit) 1).trans hu_norm
    have hg_v : ‖g_hit v - x_hit‖ ≤ r_str_box / 8 := hg_bd v (hv.trans (by norm_num))
    have hg0_abs : |(g_hit v - x_hit) 0| ≤ r_str_box / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (g_hit v - x_hit) 0).trans hg_v
    have hg1_abs : |(g_hit v - x_hit) 1| ≤ r_str_box / 8 :=
      (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (g_hit v - x_hit) 1).trans hg_v
    have hStep1 : ∀ m : ℕ, m ≤ N →
        (s32cDiffeoIterate Sh₁ m).toEquiv (euc2ProdToEuc4 (u, v)) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![u 0, u 1 + (m : ℝ) * Δ₁ v], v) := by
      intro m hm
      induction m with
      | zero =>
        ext i; fin_cases i <;> simp [s32cDiffeoIterate, SmoothEucDiffeo.refl, euc2ProdToEuc4]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        change Sh₁.toEquiv ((s32cDiffeoIterate Sh₁ m).toEquiv (euc2ProdToEuc4 (u, v))) = _
        rw [hprev]
        set z_m := euc2ProdToEuc4 (WithLp.toLp 2 ![u 0, u 1 + (m : ℝ) * Δ₁ v], v)
        have hzm_snd : euc4SndCLM z_m = v := by ext i; fin_cases i <;> rfl
        have hzm0 : z_m 0 ∈ Set.Icc (x_hit 0 - δ) (x_hit 0 + δ) := by
          have := abs_le.mp hu0_abs
          exact ⟨by change x_hit 0 - r_str_box / 5 ≤ u 0; linarith,
            by change u 0 ≤ x_hit 0 + r_str_box / 5; linarith⟩
        have hmd1_abs : |(m : ℝ) * Δ₁ v| ≤ r_str_box / 8 := by
          dsimp only [Δ₁]
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos hN_pos]
          have hmle : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
          calc (m : ℝ) * (|(g_hit v - x_hit) 1| / (N : ℝ))
              = ((m : ℝ) / (N : ℝ)) * |(g_hit v - x_hit) 1| := by ring
            _ ≤ 1 * (r_str_box / 8) := mul_le_mul hmle hg1_abs (abs_nonneg _) zero_le_one
            _ = r_str_box / 8 := one_mul _
        have hzm1 : z_m 1 ∈ Set.Icc (x_hit 1 - δ) (x_hit 1 + δ) := by
          have h1 := abs_le.mp hu1_abs; have h2 := abs_le.mp hmd1_abs
          exact ⟨by change x_hit 1 - r_str_box / 5 ≤ u 1 + (m : ℝ) * Δ₁ v; linarith,
            by change u 1 + (m : ℝ) * Δ₁ v ≤ x_hit 1 + r_str_box / 5; linarith⟩
        have h1_val := hSh1_in z_m hzm0 hzm1 (by rw [hzm_snd]; exact hv)
        rw [hzm_snd] at h1_val
        have hfix := hSh1_fix z_m
        rw [hzm_snd] at hfix
        ext i; fin_cases i
        · exact hfix.1
        · rw [h1_val]; change u 1 + (m : ℝ) * Δ₁ v + Δ₁ v = u 1 + ((m + 1 : ℕ) : ℝ) * Δ₁ v
          push_cast; ring
        · exact congrArg (fun w : Euc 2 => w 0) hfix.2
        · exact congrArg (fun w : Euc 2 => w 1) hfix.2
    have hAfter1 : Φ₁.toEquiv (euc2ProdToEuc4 (u, v)) =
        euc2ProdToEuc4 (WithLp.toLp 2 ![u 0, u 1 + (g_hit v - x_hit) 1], v) := by
      have h := hStep1 N le_rfl
      have hmul : (N : ℝ) * Δ₁ v = (g_hit v - x_hit) 1 := mul_div_cancel₀ _ hN_pos.ne'
      rwa [hmul] at h
    have hStep0 : ∀ m : ℕ, m ≤ N →
        (s32cDiffeoIterate Sh₀ m).toEquiv
          (euc2ProdToEuc4 (WithLp.toLp 2 ![u 0, u 1 + (g_hit v - x_hit) 1], v)) =
          euc2ProdToEuc4 (WithLp.toLp 2 ![u 0 + (m : ℝ) * Δ₀ v, u 1 + (g_hit v - x_hit) 1], v) := by
      intro m hm
      induction m with
      | zero =>
        ext i; fin_cases i <;> simp [s32cDiffeoIterate, SmoothEucDiffeo.refl, euc2ProdToEuc4]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        change Sh₀.toEquiv ((s32cDiffeoIterate Sh₀ m).toEquiv _) = _
        rw [hprev]
        set z_m := euc2ProdToEuc4 (WithLp.toLp 2 ![u 0 + (m : ℝ) * Δ₀ v, u 1 + (g_hit v - x_hit) 1], v)
        have hzm_snd : euc4SndCLM z_m = v := by ext i; fin_cases i <;> rfl
        have hmd0_abs : |(m : ℝ) * Δ₀ v| ≤ r_str_box / 8 := by
          dsimp only [Δ₀]
          rw [abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos hN_pos]
          have hmle : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_pos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
          calc (m : ℝ) * (|(g_hit v - x_hit) 0| / (N : ℝ))
              = ((m : ℝ) / (N : ℝ)) * |(g_hit v - x_hit) 0| := by ring
            _ ≤ 1 * (r_str_box / 8) := mul_le_mul hmle hg0_abs (abs_nonneg _) zero_le_one
            _ = r_str_box / 8 := one_mul _
        have hzm0 : z_m 0 ∈ Set.Icc (x_hit 0 - δ) (x_hit 0 + δ) := by
          have h1 := abs_le.mp hu0_abs; have h2 := abs_le.mp hmd0_abs
          exact ⟨by change x_hit 0 - r_str_box / 5 ≤ u 0 + (m : ℝ) * Δ₀ v; linarith,
            by change u 0 + (m : ℝ) * Δ₀ v ≤ x_hit 0 + r_str_box / 5; linarith⟩
        have hzm1 : z_m 1 ∈ Set.Icc (x_hit 1 - δ) (x_hit 1 + δ) := by
          have h1 := abs_le.mp hu1_abs; have h2 := abs_le.mp hg1_abs
          exact ⟨by change x_hit 1 - r_str_box / 5 ≤ u 1 + (g_hit v - x_hit) 1; linarith,
            by change u 1 + (g_hit v - x_hit) 1 ≤ x_hit 1 + r_str_box / 5; linarith⟩
        have h0_val := hSh0_in' z_m hzm0 hzm1 (by rw [hzm_snd]; exact hv)
        rw [hzm_snd] at h0_val
        have hsnd := hSh0_snd z_m
        rw [hzm_snd] at hsnd
        ext i; fin_cases i
        · rw [h0_val]; change u 0 + (m : ℝ) * Δ₀ v + Δ₀ v = u 0 + ((m + 1 : ℕ) : ℝ) * Δ₀ v
          push_cast; ring
        · exact hSh0_c1 z_m
        · exact congrArg (fun w : Euc 2 => w 0) hsnd
        · exact congrArg (fun w : Euc 2 => w 1) hsnd
    change Φ₀.toEquiv (Φ₁.toEquiv (euc2ProdToEuc4 (u, v))) = _
    rw [hAfter1, hStep0 N le_rfl]
    have hmul : (N : ℝ) * Δ₀ v = (g_hit v - x_hit) 0 := mul_div_cancel₀ _ hN_pos.ne'
    ext i; fin_cases i
    · change u 0 + (N : ℝ) * Δ₀ v = u 0 + (g_hit v - x_hit) 0; rw [hmul]
    · rfl
    · rfl
    · rfl

end BoxGraphShear4D

/-! ## Section 2: Compactly-Supported Local `GL⁺(2, ℝ)` Realization (`s32c_exists_local_gl2_diffeo`) -/

section LocalGL2Diffeo

/-- Smooth radial cutoff on `Euc 2`: `1` on `‖x‖ ≤ r₁`, `0` on `‖x‖ ≥ r₂`. -/
def s32cRadBump2D (r₁ r₂ : ℝ) (x : Euc 2) : ℝ :=
  1 - Real.smoothTransition ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))

lemma contDiff_s32cRadBump2D (r₁ r₂ : ℝ) : ContDiff ℝ ∞ (s32cRadBump2D r₁ r₂) := by
  unfold s32cRadBump2D
  exact contDiff_const.sub (Real.smoothTransition.contDiff.comp
    (((contDiff_norm_sq ℝ).sub contDiff_const).div_const _))

lemma s32cRadBump2D_bounds (r₁ r₂ : ℝ) (x : Euc 2) :
    0 ≤ s32cRadBump2D r₁ r₂ x ∧ s32cRadBump2D r₁ r₂ x ≤ 1 := by
  unfold s32cRadBump2D
  exact ⟨sub_nonneg.mpr (Real.smoothTransition.le_one _),
    by linarith [Real.smoothTransition.nonneg ((‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2))]⟩

lemma s32cRadBump2D_eq_one {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {x : Euc 2} (hx : ‖x‖ ≤ r₁) :
    s32cRadBump2D r₁ r₂ x = 1 := by
  unfold s32cRadBump2D
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hnum : ‖x‖ ^ 2 - r₁ ^ 2 ≤ 0 := by nlinarith [norm_nonneg x]
  rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg hnum hden.le), sub_zero]

lemma s32cRadBump2D_eq_zero {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) {x : Euc 2} (hx : r₂ ≤ ‖x‖) :
    s32cRadBump2D r₁ r₂ x = 0 := by
  unfold s32cRadBump2D
  have hden : 0 < r₂ ^ 2 - r₁ ^ 2 := by nlinarith
  have hge : 1 ≤ (‖x‖ ^ 2 - r₁ ^ 2) / (r₂ ^ 2 - r₁ ^ 2) := (one_le_div hden).mpr (by nlinarith)
  rw [Real.smoothTransition.one_of_one_le hge, sub_self]

/-- Exact compactly-supported 2D radial-cutoff rotation `x ↦ rotAngle2D (χ(‖x‖²) * θ) x`. -/
def s32cLocalRotDiffeo (θ : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) : SmoothEucDiffeo 2 := by
  let rotFn (s : ℝ) (x : Euc 2) : Euc 2 := rotAngle2D (s32cRadBump2D r₁ r₂ x * s) x
  have hnorm : ∀ (s : ℝ) (x : Euc 2), ‖rotFn s x‖ = ‖x‖ := fun s x =>
    norm_rotAngle2D _ x
  have hcd : ∀ s : ℝ, ContDiff ℝ ∞ (rotFn s) := fun s => by
    unfold rotFn rotAngle2D
    have hθ : ContDiff ℝ ∞ (fun x : Euc 2 => s32cRadBump2D r₁ r₂ x * s) :=
      (contDiff_s32cRadBump2D r₁ r₂).mul contDiff_const
    have hp0 : ContDiff ℝ ∞ (fun x : Euc 2 => x 0) := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
    have hp1 : ContDiff ℝ ∞ (fun x : Euc 2 => x 1) := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
    refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.contDiff.comp (contDiff_pi.mpr fun i => ?_)
    fin_cases i
    · exact ((Real.contDiff_cos.comp hθ).mul hp0).sub ((Real.contDiff_sin.comp hθ).mul hp1)
    · exact ((Real.contDiff_sin.comp hθ).mul hp0).add ((Real.contDiff_cos.comp hθ).mul hp1)
  have hcomp : ∀ (s t : ℝ) (x : Euc 2), rotFn t (rotFn s x) = rotFn (s + t) x := fun s t x => by
    have hχ : s32cRadBump2D r₁ r₂ (rotFn s x) = s32cRadBump2D r₁ r₂ x := by
      unfold s32cRadBump2D; rw [hnorm s x]
    dsimp only [rotFn]
    rw [hχ, ← rotAngle2D_add]
    congr 1; ring
  have hzero : ∀ x : Euc 2, rotFn 0 x = x := fun x => by
    dsimp only [rotFn]; simp [rotAngle2D_zero]
  exact {
    toEquiv :=
      { toFun := rotFn θ
        invFun := rotFn (-θ)
        left_inv := fun x => by rw [hcomp, add_neg_cancel, hzero]
        right_inv := fun x => by rw [hcomp, neg_add_cancel, hzero] }
    contDiff_toFun := hcd θ
    contDiff_invFun := hcd (-θ) }

/-- Compactly-supported tiny linear step `x ↦ x + χ(‖x‖²) • A x` via `banachContractionDiffeoEuc`. -/
lemma s32c_exists_linear_step_diffeo {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ c_A : ℝ, 0 < c_A ∧
      ∀ (A : Euc 2 →L[ℝ] Euc 2), ‖A‖ ≤ c_A →
        ∃ ψ : SmoothEucDiffeo 2,
          (∀ x : Euc 2, r₂ ≤ ‖x‖ → ψ.toEquiv x = x) ∧
          (∀ x : Euc 2, ‖x‖ ≤ r₁ → ψ.toEquiv x = x + A x) := by
  let χ := s32cRadBump2D r₁ r₂
  have hχ_cd : ContDiff ℝ ∞ χ := contDiff_s32cRadBump2D r₁ r₂
  obtain ⟨M₀, hM₀⟩ := (isCompact_closedBall (0 : Euc 2) r₂).exists_bound_of_continuousOn
    (hχ_cd.continuous_fderiv (by simp)).continuousOn
  let M : ℝ := max 0 M₀
  have hM_nn : 0 ≤ M := le_max_left _ _
  let c_A : ℝ := 1 / (2 * (M * r₂ + 1))
  refine ⟨c_A, by positivity, fun A hA => ?_⟩
  let g : Euc 2 → Euc 2 := fun x => χ x • A x
  have hg_cd : ContDiff ℝ ∞ g := hχ_cd.smul A.contDiff
  have hg_lip : ∀ x : Euc 2, ‖fderiv ℝ g x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : ‖x‖ ≤ r₂
    · have hfd : HasFDerivAt g ((fderiv ℝ χ x).smulRight (A x) + χ x • A) x := by
        simpa [g, ContinuousLinearMap.fderiv] using
          ((hχ_cd.differentiable (by simp) x).hasFDerivAt).smul A.hasFDerivAt
      rw [hfd.fderiv]
      have h1 : ‖fderiv ℝ χ x‖ ≤ M :=
        (hM₀ x (mem_closedBall_zero_iff.mpr hx)).trans (le_max_right _ _)
      have h2 : ‖(fderiv ℝ χ x).smulRight (A x)‖ ≤ M * (c_A * r₂) := by
        calc ‖(fderiv ℝ χ x).smulRight (A x)‖
            ≤ ‖fderiv ℝ χ x‖ * ‖A x‖ := ContinuousLinearMap.opNorm_smulRight_le _ _
          _ ≤ M * (‖A‖ * ‖x‖) := mul_le_mul h1 (A.le_opNorm x) (norm_nonneg _) hM_nn
          _ ≤ M * (c_A * r₂) := mul_le_mul_of_nonneg_left
                (mul_le_mul hA hx (norm_nonneg _) (by positivity)) hM_nn
      have h3 : ‖χ x • A‖ ≤ c_A := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (s32cRadBump2D_bounds r₁ r₂ x).1]
        calc χ x * ‖A‖ ≤ 1 * c_A := mul_le_mul (s32cRadBump2D_bounds r₁ r₂ x).2 hA (norm_nonneg _) zero_le_one
          _ = c_A := one_mul _
      have h4 : ‖(fderiv ℝ χ x).smulRight (A x) + χ x • A‖ ≤ c_A * (M * r₂ + 1) := by
        have htri := norm_add_le ((fderiv ℝ χ x).smulRight (A x)) (χ x • A)
        linarith
      have h5 : c_A * (M * r₂ + 1) = 1 / 2 := by
        dsimp only [c_A]; field_simp [show M * r₂ + 1 ≠ 0 by positivity]
      linarith
    · push Not at hx
      have hev : g =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        change χ y • A y = 0
        rw [s32cRadBump2D_eq_zero hr₁ hr₁₂ hy.le, zero_smul]
      rw [hev.fderiv_eq, fderiv_const, norm_zero]; norm_num
  let ψ := banachContractionDiffeoEuc g hg_cd hg_lip
  refine ⟨ψ, fun x hx => ?_, fun x hx => ?_⟩
  · change x + χ x • A x = x
    rw [s32cRadBump2D_eq_zero hr₁ hr₁₂ hx, zero_smul, add_zero]
  · change x + χ x • A x = x + A x
    rw [s32cRadBump2D_eq_one hr₁ hr₁₂ hx, one_smul]

/-- Helper: positive 1-coordinate scaling on `Euc 2` via `N`-fold iteration of
`s32c_exists_linear_step_diffeo`. -/
private lemma s32c_exists_coord_scale_diffeo
    (i : Fin 2) {α r₁ r₂ : ℝ} (hα : 0 < α) (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ x : Euc 2, r₂ ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ x : Euc 2, max 1 α * ‖x‖ ≤ r₁ →
        ψ.toEquiv x = WithLp.toLp 2 (Function.update (fun j => x j) i (α * x i))) := by
  obtain ⟨c_A, hcA, hStep⟩ := s32c_exists_linear_step_diffeo hr₁ hr₁₂
  let M_α : ℝ := max α α⁻¹
  have hMα_ge1 : 1 ≤ M_α := by
    by_cases h1 : 1 ≤ α
    · exact h1.trans (le_max_left _ _)
    · have h1' : α ≤ 1 := le_of_not_ge h1
      exact ((one_le_inv₀ hα).mpr h1').trans (le_max_right _ _)
  have hStep_ex : ∃ N : ℕ, 0 < N ∧ |α ^ ((1 : ℝ) / (N : ℝ)) - 1| ≤ c_A := by
    obtain ⟨N₀, hN₀⟩ := exists_pow_gt (show 1 < 1 + min c_A (1 / 2) by
      have : 0 < min c_A (1 / 2) := lt_min hcA (by norm_num); linarith) M_α
    let N : ℕ := N₀ + 1
    have hN_pos : 0 < N := Nat.succ_pos N₀
    have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
    let δ := min c_A (1 / 2)
    have hδ_pos : 0 < δ := lt_min hcA (by norm_num)
    have hδ_le_c : δ ≤ c_A := min_le_left _ _
    have hδ_le_half : δ ≤ 1 / 2 := min_le_right _ _
    have hpow : M_α ≤ (1 + δ) ^ N := by
      have h1 : M_α < (1 + δ) ^ N₀ := hN₀
      have h2 : (1 + δ) ^ N₀ ≤ (1 + δ) ^ N := by
        rw [pow_succ]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + δ by linarith) N₀]
      linarith
    let lam : ℝ := α ^ ((1 : ℝ) / (N : ℝ))
    have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hα _
    have hlam_pow : lam ^ N = α := by
      rw [← Real.rpow_natCast lam N, ← Real.rpow_mul hα.le]
      simp [hN_rpos.ne']
    have hlam_le : lam ≤ 1 + δ := by
      by_contra hgt
      push Not at hgt
      have h1 : (1 + δ) ^ N < lam ^ N := pow_lt_pow_left₀ hgt (by linarith) hN_pos.ne'
      rw [hlam_pow] at h1
      linarith [le_max_left α α⁻¹]
    have hlam_ge : 1 - δ ≤ lam := by
      have hinv_le : lam⁻¹ ≤ 1 + δ := by
        by_contra hgt
        push Not at hgt
        have h1 : (1 + δ) ^ N < (lam⁻¹) ^ N := pow_lt_pow_left₀ hgt (by linarith) hN_pos.ne'
        rw [inv_pow, hlam_pow] at h1
        linarith [le_max_right α α⁻¹]
      have hmul : 1 ≤ (1 + δ) * lam := by
        have := (inv_le_iff_one_le_mul₀ hlam_pos).mp hinv_le
        linarith
      nlinarith
    exact ⟨N, hN_pos, abs_le.mpr ⟨by linarith, by linarith⟩⟩
  obtain ⟨N, hN_pos, hlam_bd⟩ := hStep_ex
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let lam : ℝ := α ^ ((1 : ℝ) / (N : ℝ))
  have hlam_pos : 0 < lam := Real.rpow_pos_of_pos hα _
  let P_i : Euc 2 →L[ℝ] Euc 2 :=
    (ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) i) (EuclideanSpace.single i (1 : ℝ)))
  let A : Euc 2 →L[ℝ] Euc 2 := (lam - 1) • P_i
  have hPi_norm : ‖P_i‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖x i • EuclideanSpace.single i (1 : ℝ)‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x i
  have hA_norm : ‖A‖ ≤ c_A := by
    rw [norm_smul, Real.norm_eq_abs]
    calc |lam - 1| * ‖P_i‖ ≤ c_A * 1 := mul_le_mul hlam_bd hPi_norm (norm_nonneg _) hcA.le
      _ = c_A := mul_one _
  obtain ⟨ψ₁, hψ1_out, hψ1_in⟩ := hStep A hA_norm
  refine ⟨s32cDiffeoIterate ψ₁ N, fun x hx => s32cDiffeoIterate_fix ψ₁ N (hψ1_out x hx), fun x hx => ?_⟩
  have hIter : ∀ m : ℕ, m ≤ N →
      (s32cDiffeoIterate ψ₁ m).toEquiv x =
        WithLp.toLp 2 (Function.update (fun j => x j) i (lam ^ m * x i)) := by
    intro m hm
    induction m with
    | zero =>
      ext j
      change x j = Function.update (fun j => x j) i (lam ^ 0 * x i) j
      by_cases hj : j = i
      · subst hj; simp
      · simp [hj]
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      change ψ₁.toEquiv ((s32cDiffeoIterate ψ₁ m).toEquiv x) = _
      rw [hprev]
      set y := WithLp.toLp 2 (Function.update (fun j => x j) i (lam ^ m * x i))
      have hlam_m_le : lam ^ m ≤ max 1 α := by
        by_cases hα1 : 1 ≤ α
        · have hlam1 : 1 ≤ lam := Real.one_le_rpow hα1 (by positivity)
          have h1 : lam ^ m ≤ lam ^ N := pow_le_pow_right₀ hlam1 (Nat.le_of_succ_le hm)
          have hpow : lam ^ N = α := by
            rw [← Real.rpow_natCast lam N, ← Real.rpow_mul hα.le]; simp [hN_rpos.ne']
          rw [hpow] at h1
          exact h1.trans (le_max_right _ _)
        · have hα1' : α ≤ 1 := le_of_not_ge hα1
          have hlam1 : lam ≤ 1 := Real.rpow_le_one hα.le hα1' (by positivity)
          exact (pow_le_one₀ hlam_pos.le hlam1).trans (le_max_left _ _)
      have hy_norm : ‖y‖ ≤ r₁ := by
        have hsq : ‖y‖ ^ 2 ≤ (max 1 α * ‖x‖) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
          have hmax_ge1 : 1 ≤ max 1 α := le_max_left _ _
          have hsq_le : (lam ^ m) ^ 2 ≤ (max 1 α) ^ 2 := by nlinarith [pow_nonneg hlam_pos.le m]
          fin_cases i
          · simp only [y, Real.norm_eq_abs, sq_abs, Function.update_self,
              Function.update_of_ne (by decide : (1 : Fin 2) ≠ 0)]
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (max 1 α)]
          · simp only [y, Real.norm_eq_abs, sq_abs, Function.update_self,
              Function.update_of_ne (by decide : (0 : Fin 2) ≠ 1)]
            nlinarith [sq_nonneg (x 0), sq_nonneg (x 1), sq_nonneg (max 1 α)]
        have hle : ‖y‖ ≤ max 1 α * ‖x‖ := by
          nlinarith [norm_nonneg y, mul_nonneg (le_trans zero_le_one (le_max_left 1 α)) (norm_nonneg x)]
        exact hle.trans hx
      rw [hψ1_in y hy_norm]
      ext j
      by_cases hj : j = i
      · subst hj
        change y i + (lam - 1) * (y i * (EuclideanSpace.single i (1 : ℝ)) i) =
          Function.update (fun j => x j) i (lam ^ (m + 1) * x i) i
        simp only [y, Function.update_self, EuclideanSpace.single_apply, ↓reduceIte]
        rw [pow_succ]; ring
      · change y j + (lam - 1) * (y i * (EuclideanSpace.single i (1 : ℝ)) j) =
          Function.update (fun j => x j) i (lam ^ (m + 1) * x i) j
        simp [y, hj, EuclideanSpace.single_apply]
  have hfinal := hIter N le_rfl
  have hpow : lam ^ N = α := by
    rw [← Real.rpow_natCast lam N, ← Real.rpow_mul hα.le]; simp [hN_rpos.ne']
  rwa [hpow] at hfinal

/-- Helper: horizontal shear `(x 0, x 1) ↦ (x 0 + s * x 1, x 1)` via `N`-fold iteration of
`s32c_exists_linear_step_diffeo`. -/
private lemma s32c_exists_horiz_shear_diffeo
    (s : ℝ) {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₁₂ : r₁ < r₂) :
    ∃ ψ : SmoothEucDiffeo 2,
      (∀ x : Euc 2, r₂ ≤ ‖x‖ → ψ.toEquiv x = x) ∧
      (∀ x : Euc 2, (1 + |s|) * ‖x‖ ≤ r₁ →
        ψ.toEquiv x = WithLp.toLp 2 ![x 0 + s * x 1, x 1]) := by
  obtain ⟨c_A, hcA, hStep⟩ := s32c_exists_linear_step_diffeo hr₁ hr₁₂
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (|s| / c_A)
  let N : ℕ := N₀ + 1
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by positivity
  let S_clm : Euc 2 →L[ℝ] Euc 2 :=
    ContinuousLinearMap.smulRight (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2))
      (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))
  have hS_norm : ‖S_clm‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x => ?_
    change ‖x 1 • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ≤ 1 * ‖x‖
    rw [one_mul, norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
    exact Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1
  let A : Euc 2 →L[ℝ] Euc 2 := (s / (N : ℝ)) • S_clm
  have hA_norm : ‖A‖ ≤ c_A := by
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos hN_rpos]
    have hgt : |s| / c_A < (N : ℝ) := lt_trans hN₀ (by exact_mod_cast Nat.lt_succ_self N₀)
    have hle : |s| / (N : ℝ) ≤ c_A := (div_le_iff₀ hN_rpos).mpr (by linarith [(div_lt_iff₀ hcA).mp hgt])
    calc |s| / (N : ℝ) * ‖S_clm‖ ≤ c_A * 1 := mul_le_mul hle hS_norm (norm_nonneg _) hcA.le
      _ = c_A := mul_one _
  obtain ⟨ψ₁, hψ1_out, hψ1_in⟩ := hStep A hA_norm
  refine ⟨s32cDiffeoIterate ψ₁ N, fun x hx => s32cDiffeoIterate_fix ψ₁ N (hψ1_out x hx), fun x hx => ?_⟩
  have hIter : ∀ m : ℕ, m ≤ N →
      (s32cDiffeoIterate ψ₁ m).toEquiv x =
        WithLp.toLp 2 ![x 0 + (m : ℝ) * (s / (N : ℝ)) * x 1, x 1] := by
    intro m hm
    induction m with
    | zero => ext i; fin_cases i <;> simp [s32cDiffeoIterate, SmoothEucDiffeo.refl]
    | succ m ih =>
      have hprev := ih (Nat.le_of_succ_le hm)
      change ψ₁.toEquiv ((s32cDiffeoIterate ψ₁ m).toEquiv x) = _
      rw [hprev]
      set y := (WithLp.toLp 2 ![x 0 + (m : ℝ) * (s / (N : ℝ)) * x 1, x 1] : Euc 2)
      have hy_eq : y = x + ((m : ℝ) * (s / (N : ℝ)) * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp [y, EuclideanSpace.single_apply]
      have hy_norm : ‖y‖ ≤ r₁ := by
        have hmN : (m : ℝ) / (N : ℝ) ≤ 1 := (div_le_one hN_rpos).mpr (by exact_mod_cast Nat.le_of_succ_le hm)
        have h1 : ‖y‖ ≤ ‖x‖ + |(m : ℝ) * (s / (N : ℝ)) * x 1| := by
          rw [hy_eq]
          calc ‖x + _‖ ≤ ‖x‖ + ‖((m : ℝ) * (s / (N : ℝ)) * x 1) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
                norm_add_le _ _
            _ = ‖x‖ + |(m : ℝ) * (s / (N : ℝ)) * x 1| := by
                rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
        have h2 : |(m : ℝ) * (s / (N : ℝ)) * x 1| ≤ |s| * ‖x‖ := by
          rw [abs_mul, abs_mul, abs_div, abs_of_nonneg (Nat.cast_nonneg m), abs_of_pos hN_rpos]
          have hx1 : |x 1| ≤ ‖x‖ := Real.norm_eq_abs _ ▸ PiLp.norm_apply_le x 1
          calc (m : ℝ) * (|s| / (N : ℝ)) * |x 1|
              = ((m : ℝ) / (N : ℝ)) * (|s| * |x 1|) := by ring
            _ ≤ 1 * (|s| * ‖x‖) := mul_le_mul hmN
                (mul_le_mul_of_nonneg_left hx1 (abs_nonneg _)) (by positivity) zero_le_one
            _ = |s| * ‖x‖ := one_mul _
        linarith
      rw [hψ1_in y hy_norm]
      ext j; fin_cases j
      · change y 0 + (s / (N : ℝ)) * (y 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 0) =
          x 0 + ((m + 1 : ℕ) : ℝ) * (s / (N : ℝ)) * x 1
        simp only [y, Matrix.cons_val_zero, Matrix.cons_val_one, EuclideanSpace.single_apply, ↓reduceIte]
        push_cast; ring
      · change y 1 + (s / (N : ℝ)) * (y 1 * (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) 1) = x 1
        simp [y, EuclideanSpace.single_apply]
  have hfinal := hIter N le_rfl
  have hmul : (N : ℝ) * (s / (N : ℝ)) = s := mul_div_cancel₀ _ hN_rpos.ne'
  rwa [hmul] at hfinal

/-- **Compactly-Supported Local `GL⁺(2, ℝ)` Realization (`s32c_exists_local_gl2_diffeo`)**:
Given any orientation-preserving linear isomorphism `L : Euc 2 ≃L[ℝ] Euc 2` (`det L > 0`) and any
radius `r_out > 0`, constructs `0 < r_in ≤ r_out / 2` and `Ψ_L : SmoothEucDiffeo 2` fixing
`‖x‖ ≥ r_out` and satisfying `∀ x, ‖x‖ ≤ r_in → Ψ_L x = L x`! -/
theorem s32c_exists_local_gl2_diffeo
    (L : Euc 2 ≃L[ℝ] Euc 2) (hdet : 0 < LinearMap.det (L : Euc 2 →L[ℝ] Euc 2).toLinearMap)
    {r_out : ℝ} (hrout : 0 < r_out) :
    ∃ (r_in : ℝ) (Ψ_L : SmoothEucDiffeo 2), 0 < r_in ∧ r_in ≤ r_out / 2 ∧
      (∀ x : Euc 2, r_out ≤ ‖x‖ → Ψ_L.toEquiv x = x) ∧
      (∀ x : Euc 2, ‖x‖ ≤ r_in → Ψ_L.toEquiv x = L x) := by
  let e0 : Euc 2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  let e1 : Euc 2 := EuclideanSpace.single (1 : Fin 2) (1 : ℝ)
  let v0 : Euc 2 := L e0
  let v1 : Euc 2 := L e1
  have hv0_ne : v0 ≠ 0 := by
    intro h0
    have he0 : e0 = 0 := L.injective (h0.trans (map_zero L).symm)
    have : (e0 : Euc 2) 0 = 0 := congrArg (fun w : Euc 2 => w 0) he0
    simp [e0] at this
  let a : ℝ := ‖v0‖
  have ha_pos : 0 < a := norm_pos_iff.mpr hv0_ne
  let q0 : Euc 2 := a⁻¹ • v0
  have hq0_norm : ‖q0‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ha_pos), inv_mul_cancel₀ ha_pos.ne']
  let zq : ℂ := ⟨q0 0, q0 1⟩
  have hzq_norm : ‖zq‖ = 1 := by
    have hsq : ‖zq‖ ^ 2 = 1 := by
      rw [Complex.sq_norm, Complex.normSq_apply]
      have h1 : ‖q0‖ ^ 2 = 1 := by rw [hq0_norm, one_pow]
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at h1
      simp only [Real.norm_eq_abs, sq_abs] at h1
      dsimp only [zq]; nlinarith
    nlinarith [norm_nonneg zq]
  have hzq_ne : zq ≠ 0 := fun h => by rw [h, norm_zero] at hzq_norm; norm_num at hzq_norm
  let θ : ℝ := Complex.arg zq
  have hcos : Real.cos θ = q0 0 := by
    have h := Complex.cos_arg hzq_ne; rw [hzq_norm, div_one] at h; exact h
  have hsin : Real.sin θ = q0 1 := by
    have h := Complex.sin_arg zq; rw [hzq_norm, div_one] at h; exact h
  -- Upper-triangular matrix `U x := rotAngle2D (-θ) (L x)`:
  let U : Euc 2 → Euc 2 := fun x => rotAngle2D (-θ) (L x)
  have hU_e0 : U e0 = WithLp.toLp 2 ![a, 0] := by
    have hv0_eq : v0 = a • q0 := by dsimp only [q0]; rw [smul_smul, mul_inv_cancel₀ ha_pos.ne', one_smul]
    dsimp only [U, v0] at hv0_eq ⊢
    change rotAngle2D (-θ) v0 = WithLp.toLp 2 ![a, 0]
    rw [hv0_eq]
    have hq0_eq : q0 = rotAngle2D θ torusBaseE0 := by
      ext i; fin_cases i <;> simp [rotAngle2D_torusBaseE0, hcos, hsin]
    rw [hq0_eq, rotAngle2D_smul, ← rotAngle2D_add, add_neg_cancel, rotAngle2D_zero]
    ext i; fin_cases i <;> simp [torusBaseE0]
  let b : ℝ := (U e1) 0
  let d : ℝ := (U e1) 1
  -- Compute `a * d = det L > 0` to get `d > 0`:
  have hdet_eq : a * d = LinearMap.det (L : Euc 2 →L[ℝ] Euc 2).toLinearMap := by
    let b2 : Module.Basis (Fin 2) ℝ (Euc 2) := (EuclideanSpace.basisFun (Fin 2) ℝ).toBasis
    have hb20 : b2 0 = e0 := by ext i; fin_cases i <;> simp [b2, e0, EuclideanSpace.basisFun_apply]
    have hb21 : b2 1 = e1 := by ext i; fin_cases i <;> simp [b2, e1, EuclideanSpace.basisFun_apply]
    have hLdet : LinearMap.det (L : Euc 2 →L[ℝ] Euc 2).toLinearMap = v0 0 * v1 1 - v1 0 * v0 1 := by
      rw [← LinearMap.det_toMatrix b2, Matrix.det_fin_two]
      have hm : ∀ i j : Fin 2, LinearMap.toMatrix b2 b2 (L : Euc 2 →L[ℝ] Euc 2).toLinearMap i j =
          (L (b2 j)) i := fun i j => by rw [LinearMap.toMatrix_apply]; rfl
      simp only [hm, hb20, hb21]; rfl
    rw [hLdet]
    have hv0_0 : v0 0 = a * Real.cos θ := by
      have : q0 0 = a⁻¹ * v0 0 := rfl
      rw [hcos, this]; field_simp [ha_pos.ne']
    have hv0_1 : v0 1 = a * Real.sin θ := by
      have : q0 1 = a⁻¹ * v0 1 := rfl
      rw [hsin, this]; field_simp [ha_pos.ne']
    have hd_eq : d = -Real.sin θ * v1 0 + Real.cos θ * v1 1 := by
      change (rotAngle2D (-θ) v1) 1 = _
      simp only [rotAngle2D, Real.sin_neg, Real.cos_neg, Matrix.cons_val_one, Matrix.head_cons]
      ring
    rw [hv0_0, hv0_1, hd_eq]; ring
  have hd_pos : 0 < d := by nlinarith [hdet_eq, hdet, ha_pos]
  -- Factor `L x = rotAngle2D θ (S_shear (D_y (D_x x)))`:
  have hL_factor : ∀ x : Euc 2,
      L x = rotAngle2D θ (WithLp.toLp 2 ![a * x 0 + (b / d) * (d * x 1), d * x 1]) := fun x => by
    have hx_decomp : x = x 0 • e0 + x 1 • e1 := by
      ext i; fin_cases i <;> simp [e0, e1, EuclideanSpace.single_apply]
    have hUx : U x = WithLp.toLp 2 ![a * x 0 + b * x 1, d * x 1] := by
      have hlin : U x = x 0 • U e0 + x 1 • U e1 := by
        dsimp only [U]
        conv_lhs => rw [hx_decomp]
        rw [map_add, map_smul, map_smul, rotAngle2D_add_vec, rotAngle2D_smul, rotAngle2D_smul]
      rw [hlin, hU_e0]
      ext i; fin_cases i <;> simp [b, d] <;> ring
    have hmul : (b / d) * (d * x 1) = b * x 1 := by field_simp [hd_pos.ne']
    rw [hmul, ← hUx]
    dsimp only [U]
    rw [← rotAngle2D_add, add_neg_cancel_right, rotAngle2D_zero]
  -- Compose the four compactly-supported diffeomorphisms inside `ball 0 r_out`:
  let r₁ : ℝ := r_out / 2
  have hr₁ : 0 < r₁ := by positivity
  have hr₁₂ : r₁ < r_out := by linarith
  obtain ⟨ψ_x, hψx_out, hψx_in⟩ := s32c_exists_coord_scale_diffeo 0 ha_pos hr₁ hr₁₂
  obtain ⟨ψ_y, hψy_out, hψy_in⟩ := s32c_exists_coord_scale_diffeo 1 hd_pos hr₁ hr₁₂
  obtain ⟨ψ_sh, hψsh_out, hψsh_in⟩ := s32c_exists_horiz_shear_diffeo (b / d) hr₁ hr₁₂
  let ψ_rot : SmoothEucDiffeo 2 := s32cLocalRotDiffeo θ hr₁ hr₁₂
  let Ψ_L : SmoothEucDiffeo 2 := ((ψ_x.trans ψ_y).trans ψ_sh).trans ψ_rot
  let C : ℝ := max 1 a * max 1 d * (1 + |b / d|)
  have hC_ge1 : 1 ≤ C := by
    have h1 : 1 ≤ max 1 a := le_max_left _ _
    have h2 : 1 ≤ max 1 d := le_max_left _ _
    have h3 : 1 ≤ 1 + |b / d| := by linarith [abs_nonneg (b / d)]
    nlinarith
  let r_in : ℝ := r₁ / C
  have hrin_pos : 0 < r_in := by positivity
  have hrin_le : r_in ≤ r_out / 2 := (div_le_iff₀ (by linarith)).mpr (by nlinarith)
  refine ⟨r_in, Ψ_L, hrin_pos, hrin_le, ?_, ?_⟩
  · intro x hx
    change ψ_rot.toEquiv (ψ_sh.toEquiv (ψ_y.toEquiv (ψ_x.toEquiv x))) = x
    rw [hψx_out x hx, hψy_out x hx, hψsh_out x hx]
    change rotAngle2D (s32cRadBump2D r₁ r_out x * θ) x = x
    rw [s32cRadBump2D_eq_zero hr₁ hr₁₂ hx, zero_mul, rotAngle2D_zero]
  · intro x hx
    have h1a : 1 ≤ max 1 a := le_max_left _ _
    have h1d : 1 ≤ max 1 d := le_max_left _ _
    have h1s : 1 ≤ 1 + |b / d| := by linarith [abs_nonneg (b / d)]
    have hC_mul : C * ‖x‖ ≤ r₁ := by
      have := (le_div_iff₀ (by linarith)).mp hx; linarith
    have hx_b1 : max 1 a * ‖x‖ ≤ r₁ := by
      have : max 1 a ≤ C := by dsimp only [C]; nlinarith
      nlinarith [norm_nonneg x]
    have hstep1 : ψ_x.toEquiv x = WithLp.toLp 2 ![a * x 0, x 1] := by
      rw [hψx_in x hx_b1]; ext i; fin_cases i <;> simp
    set y1 : Euc 2 := WithLp.toLp 2 ![a * x 0, x 1]
    have hy1_norm : ‖y1‖ ≤ max 1 a * ‖x‖ := by
      have hsq : ‖y1‖ ^ 2 ≤ (max 1 a * ‖x‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [y1, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have ha2 : a ^ 2 ≤ (max 1 a) ^ 2 := by nlinarith [le_max_right 1 a]
        nlinarith [sq_nonneg (x 0), sq_nonneg (x 1)]
      nlinarith [norm_nonneg y1, mul_nonneg (by linarith : (0 : ℝ) ≤ max 1 a) (norm_nonneg x)]
    have hy1_b2 : max 1 d * ‖y1‖ ≤ r₁ := by
      have hle : max 1 d * ‖y1‖ ≤ max 1 a * max 1 d * ‖x‖ := by nlinarith
      have hle2 : max 1 a * max 1 d * ‖x‖ ≤ C * ‖x‖ := by dsimp only [C]; nlinarith [norm_nonneg x]
      linarith
    have hstep2 : ψ_y.toEquiv y1 = WithLp.toLp 2 ![a * x 0, d * x 1] := by
      rw [hψy_in y1 hy1_b2]; ext i; fin_cases i <;> simp [y1]
    set y2 : Euc 2 := WithLp.toLp 2 ![a * x 0, d * x 1]
    have hy2_norm : ‖y2‖ ≤ max 1 d * ‖y1‖ := by
      have hsq : ‖y2‖ ^ 2 ≤ (max 1 d * ‖y1‖) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp only [y2, y1, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
        have hd2 : d ^ 2 ≤ (max 1 d) ^ 2 := by nlinarith [le_max_right 1 d]
        nlinarith [sq_nonneg (a * x 0), sq_nonneg (x 1)]
      nlinarith [norm_nonneg y2, mul_nonneg (by linarith : (0 : ℝ) ≤ max 1 d) (norm_nonneg y1)]
    have hy2_b3 : (1 + |b / d|) * ‖y2‖ ≤ r₁ := by
      have hle : (1 + |b / d|) * ‖y2‖ ≤ C * ‖x‖ := by dsimp only [C]; nlinarith
      linarith
    have hstep3 : ψ_sh.toEquiv y2 = WithLp.toLp 2 ![a * x 0 + (b / d) * (d * x 1), d * x 1] := by
      rw [hψsh_in y2 hy2_b3]
    set y3 : Euc 2 := WithLp.toLp 2 ![a * x 0 + (b / d) * (d * x 1), d * x 1]
    have hy3_norm : ‖y3‖ ≤ r₁ := by
      have hy3_eq : y3 = y2 + ((b / d) * (d * x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) := by
        ext j; fin_cases j <;> simp [y3, y2, EuclideanSpace.single_apply]
      have h1 : ‖y3‖ ≤ ‖y2‖ + |(b / d) * (d * x 1)| := by
        rw [hy3_eq]
        calc ‖y2 + _‖ ≤ ‖y2‖ + ‖((b / d) * (d * x 1)) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ :=
              norm_add_le _ _
          _ = ‖y2‖ + |(b / d) * (d * x 1)| := by
              rw [norm_smul, EuclideanSpace.norm_single, norm_one, mul_one, Real.norm_eq_abs]
      have h2 : |d * x 1| ≤ ‖y2‖ := by
        have := PiLp.norm_apply_le y2 1
        simpa [y2, Real.norm_eq_abs] using this
      rw [abs_mul] at h1
      nlinarith [abs_nonneg (b / d)]
    change ψ_rot.toEquiv (ψ_sh.toEquiv (ψ_y.toEquiv (ψ_x.toEquiv x))) = L x
    rw [hstep1, hstep2, hstep3, hL_factor x]
    change rotAngle2D (s32cRadBump2D r₁ r_out y3 * θ) y3 = rotAngle2D θ y3
    rw [s32cRadBump2D_eq_one hr₁ hr₁₂ hy3_norm, one_mul]

end LocalGL2Diffeo

/-! ## Section 3: Zero-ODE 2D Disc Ambient Diffeomorphism (`s32c_exists_2d_disc_ambient_diffeo`) -/

section DiscAmbientIsotopy2D

/-- Smooth local inverse `finv : Euc 2 → Euc 2` on the open image `f '' U` of an injective
regular `C^∞` map `f : Euc 2 → Euc 2` on an open set `U`. -/
lemma s32c_exists_open_localInv_euc2
    {f : Euc 2 → Euc 2} {U : Set (Euc 2)} (hU_open : IsOpen U)
    (hf_cd : ContDiffOn ℝ ∞ f U)
    (hf_bij : ∀ v ∈ U, Function.Bijective (fderiv ℝ f v))
    (hf_inj : Set.InjOn f U) :
    ∃ finv : Euc 2 → Euc 2,
      IsOpen (f '' U) ∧
      ContDiffOn ℝ ∞ finv (f '' U) ∧
      (∀ v ∈ U, finv (f v) = v) ∧
      (∀ x ∈ f '' U, f (finv x) = x) := by
  classical
  have hLoc : ∀ v ∈ U, ∃ V : Set (Euc 2), IsOpen V ∧ f v ∈ V ∧ V ⊆ f '' U ∧
      ∃ g : Euc 2 → Euc 2, ContDiffAt ℝ ∞ g (f v) ∧ ∀ x ∈ V, g x ∈ U ∧ f (g x) = x := fun v hv => by
    have hf_at : ContDiffAt ℝ ∞ f v := hf_cd.contDiffAt (hU_open.mem_nhds hv)
    let L : Euc 2 ≃L[ℝ] Euc 2 :=
      (LinearEquiv.ofBijective (fderiv ℝ f v).toLinearMap (hf_bij v hv)).toContinuousLinearEquiv
    have hL : HasFDerivAt f (L : Euc 2 →L[ℝ] Euc 2) v := by
      have : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ f v := ContinuousLinearMap.ext fun _ => rfl
      rw [this]; exact (hf_at.differentiableAt (by simp)).hasFDerivAt
    let ph := hf_at.toOpenPartialHomeomorph f hL (by simp)
    have hv_src : v ∈ ph.source := hf_at.mem_toOpenPartialHomeomorph_source hL (by simp)
    have hcoe : ∀ y, ph y = f y := fun y => congrFun (hf_at.toOpenPartialHomeomorph_coe hL (by simp)) y
    let W_s := ph.source ∩ U
    have hWs_open : IsOpen W_s := ph.open_source.inter hU_open
    have hv_Ws : v ∈ W_s := ⟨hv_src, hv⟩
    let V := ph.target ∩ ph.symm ⁻¹' W_s
    have hV_open : IsOpen V := ph.continuousOn_symm.isOpen_inter_preimage ph.open_target hWs_open
    have hfv_V : f v ∈ V := by
      have h1 : f v ∈ ph.target := by rw [← hcoe v]; exact ph.map_source hv_src
      have h2 : ph.symm (f v) = v := by rw [← hcoe v]; exact ph.left_inv hv_src
      exact ⟨h1, by rw [Set.mem_preimage, h2]; exact hv_Ws⟩
    have hV_sub : V ⊆ f '' U := fun x hx =>
      ⟨ph.symm x, hx.2.2, (hcoe (ph.symm x)).symm.trans (ph.right_inv hx.1)⟩
    have hg_at : ContDiffAt ℝ ∞ ph.symm (f v) := hf_at.to_localInverse hL (by simp)
    exact ⟨V, hV_open, hfv_V, hV_sub, ph.symm, hg_at, fun x hx =>
      ⟨hx.2.2, (hcoe (ph.symm x)).symm.trans (ph.right_inv hx.1)⟩⟩
  have hOpen : IsOpen (f '' U) := isOpen_iff_mem_nhds.mpr fun x hx => by
    rcases hx with ⟨v, hv, rfl⟩
    obtain ⟨V, hVo, hfv, hVsub, _⟩ := hLoc v hv
    exact Filter.mem_of_superset (hVo.mem_nhds hfv) hVsub
  let finv : Euc 2 → Euc 2 := fun x => if hx : x ∈ f '' U then Classical.choose hx else 0
  have hright : ∀ x ∈ f '' U, f (finv x) = x := fun x hx => by
    dsimp only [finv]; rw [dite_eq_left hx]; exact (Classical.choose_spec hx).2
  have hmem : ∀ x ∈ f '' U, finv x ∈ U := fun x hx => by
    dsimp only [finv]; rw [dite_eq_left hx]; exact (Classical.choose_spec hx).1
  have hleft : ∀ v ∈ U, finv (f v) = v := fun v hv =>
    hf_inj (hmem (f v) ⟨v, hv, rfl⟩) hv (hright (f v) ⟨v, hv, rfl⟩)
  have hcd : ContDiffOn ℝ ∞ finv (f '' U) := fun x hx => by
    rcases hx with ⟨v, hv, rfl⟩
    obtain ⟨V, hVo, hfv, hVsub, g, hg_at, hg_spec⟩ := hLoc v hv
    have hev : finv =ᶠ[𝓝 (f v)] g := by
      filter_upwards [hVo.mem_nhds hfv] with y hy
      have hy_im : y ∈ f '' U := hVsub hy
      exact hf_inj (hmem y hy_im) (hg_spec y hy).1 ((hright y hy_im).trans (hg_spec y hy).2.symm)
    exact (hg_at.congr_of_eventuallyEq hev).contDiffWithinAt
  exact ⟨finv, hOpen, hcd, hleft, hright⟩

/-- **Zero-ODE 2D Disc Ambient Diffeomorphism (`s32c_exists_2d_disc_ambient_diffeo`)**:
Given any `C^∞` map `f : Euc 2 → Euc 2` with `f 0 = 0`, `det(Df(0)) > 0`, injective with bijective
derivative on `closedBall 0 R_2` (`0 < R_1 < R_2`), and any upper bound `r_max > 0`, constructs
`0 < r_round < r_max` and `Ψ : SmoothEucDiffeo 2` supported strictly inside `f '' ball 0 R_2` such
that `∀ v, ‖v‖ ≤ R_1 → Ψ (r_round • v) = f v`! -/
theorem s32c_exists_2d_disc_ambient_diffeo
    {f : Euc 2 → Euc 2} (hf_cd : ContDiff ℝ ∞ f) (hf_0 : f 0 = 0)
    {R₁ R₂ r_max : ℝ} (hR1 : 0 < R₁) (hR12 : R₁ < R₂) (hrmax : 0 < r_max)
    (hf_inj : Set.InjOn f (Metric.closedBall (0 : Euc 2) R₂))
    (hf_bij : ∀ v ∈ Metric.closedBall (0 : Euc 2) R₂, Function.Bijective (fderiv ℝ f v))
    (hdet0 : 0 < LinearMap.det (fderiv ℝ f 0).toLinearMap) :
    ∃ (r_round : ℝ) (Ψ : SmoothEucDiffeo 2),
      0 < r_round ∧ r_round < r_max ∧
      (∀ x : Euc 2, x ∉ f '' Metric.ball (0 : Euc 2) R₂ → Ψ.toEquiv x = x) ∧
      (∀ v : Euc 2, ‖v‖ ≤ R₁ → Ψ.toEquiv (r_round • v) = f v) := by
  classical
  -- Step 1: Smooth local inverse `finv` on open `W := f '' ball 0 R₂`.
  let W : Set (Euc 2) := f '' Metric.ball (0 : Euc 2) R₂
  obtain ⟨finv, hW_open, hfinv_cd, hfinv_left, hfinv_right⟩ :=
    s32c_exists_open_localInv_euc2 Metric.isOpen_ball hf_cd.contDiffOn
      (fun v hv => hf_bij v (Metric.ball_subset_closedBall hv))
      (hf_inj.mono Metric.ball_subset_closedBall)
  have h0_W : (0 : Euc 2) ∈ W := ⟨0, Metric.mem_ball_self (by linarith), hf_0⟩
  obtain ⟨r_W, hrW_pos, hrW_sub⟩ := Metric.isOpen_iff.mp hW_open 0 h0_W
  -- Step 2: Tiny-scale linearization `ψ_lin` sending `x ↦ f (L⁻¹ x)` on `‖x‖ ≤ ρ`, supported in `ball 0 (2*ρ) ⊆ W`.
  let L : Euc 2 ≃L[ℝ] Euc 2 :=
    (LinearEquiv.ofBijective (fderiv ℝ f 0).toLinearMap
      (hf_bij 0 (Metric.mem_closedBall_self (by linarith)))).toContinuousLinearEquiv
  have hL_eq : (L : Euc 2 →L[ℝ] Euc 2) = fderiv ℝ f 0 := ContinuousLinearMap.ext fun _ => rfl
  let e_err : Euc 2 → Euc 2 := fun x => f (L.symm x) - x
  have he_cd : ContDiff ℝ ∞ e_err := (hf_cd.comp L.symm.contDiff).sub contDiff_id
  have he_0 : e_err 0 = 0 := by simp [e_err, hf_0]
  have he_fd0 : fderiv ℝ e_err 0 = 0 := by
    have hf0 : HasFDerivAt f (L : Euc 2 →L[ℝ] Euc 2) 0 := by
      rw [hL_eq]; exact (hf_cd.differentiable (by simp) 0).hasFDerivAt
    have hcomp : HasFDerivAt (fun x => f (L.symm x)) ((L : Euc 2 →L[ℝ] Euc 2).comp (L.symm : Euc 2 →L[ℝ] Euc 2)) 0 := by
      have := hf0.comp (0 : Euc 2) (by simpa using L.symm.hasFDerivAt (x := (0 : Euc 2)))
      exact this
    have hsub := hcomp.sub (hasFDerivAt_id (0 : Euc 2))
    rw [hsub.fderiv]
    ext v; simp
  -- Bound `|deriv Real.smoothTransition|` globally by `M_st ≥ 0`:
  obtain ⟨M₀, hM₀⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).exists_bound_of_continuousOn
    (Real.smoothTransition.contDiff.continuous_deriv (by simp)).continuousOn
  let M_st : ℝ := max 0 M₀
  have hMst_nn : 0 ≤ M_st := le_max_left _ _
  have hst_deriv : ∀ t : ℝ, |deriv Real.smoothTransition t| ≤ M_st := fun t => by
    by_cases ht : t ∈ Set.Icc (0 : ℝ) 1
    · exact (by simpa [Real.norm_eq_abs] using hM₀ t ht : |deriv Real.smoothTransition t| ≤ M₀).trans
        (le_max_right _ _)
    · have hev : Real.smoothTransition =ᶠ[𝓝 t] fun _ => Real.smoothTransition t := by
        rcases lt_or_gt_of_ne (show t ≠ 0 from fun h => ht (by rw [h]; exact ⟨le_rfl, zero_le_one⟩)) with hlt | hgt
        · filter_upwards [(isOpen_Iio (a := (0 : ℝ))).mem_nhds hlt] with s hs
          rw [Real.smoothTransition.zero_of_nonpos hs.le, Real.smoothTransition.zero_of_nonpos hlt.le]
        · have h1lt : 1 < t := lt_of_not_ge fun hle => ht ⟨hgt.le, hle⟩
          filter_upwards [(isOpen_Ioi (a := (1 : ℝ))).mem_nhds h1lt] with s hs
          rw [Real.smoothTransition.one_of_one_le hs.le, Real.smoothTransition.one_of_one_le h1lt.le]
      rw [hev.deriv_eq, deriv_const, abs_zero]; exact hMst_nn
  let η_lin : ℝ := 1 / (2 * (8 * M_st / 3 + 1))
  have hηlin_pos : 0 < η_lin := by positivity
  have hfe_cont : ContinuousAt (fderiv ℝ e_err) 0 := (he_cd.continuous_fderiv (by simp)).continuousAt
  obtain ⟨ρ₀, hρ₀_pos, hρ₀_bd⟩ := Metric.continuousAt_iff.mp hfe_cont η_lin hηlin_pos
  let ρ : ℝ := min (ρ₀ / 3) (r_W / 3)
  have hρ_pos : 0 < ρ := lt_min (by positivity) (by positivity)
  have h2ρ_lt_ρ₀ : 2 * ρ < ρ₀ := by
    have : ρ ≤ ρ₀ / 3 := min_le_left _ _; linarith
  have h2ρ_lt_rW : 2 * ρ < r_W := by
    have : ρ ≤ r_W / 3 := min_le_right _ _; linarith
  let χ_ρ := s32cRadBump2D ρ (2 * ρ)
  let q_lin : Euc 2 → Euc 2 := fun x => χ_ρ x • e_err x
  have hqlin_cd : ContDiff ℝ ∞ q_lin := (contDiff_s32cRadBump2D ρ (2 * ρ)).smul he_cd
  have hqlin_lip : ∀ x : Euc 2, ‖fderiv ℝ q_lin x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : ‖x‖ ≤ 2 * ρ
    · have hfe_x : ∀ y ∈ Metric.closedBall (0 : Euc 2) (2 * ρ), ‖fderiv ℝ e_err y‖ ≤ η_lin := fun y hy => by
        have hy_lt : dist y 0 < ρ₀ := by
          rw [dist_zero_right]; exact (mem_closedBall_zero_iff.mp hy).trans_lt h2ρ_lt_ρ₀
        have h := hρ₀_bd hy_lt
        rw [he_fd0, dist_zero_right] at h; exact h.le
      have he_x_bd : ‖e_err x‖ ≤ 2 * η_lin * ρ := by
        have h1 : ‖e_err x - e_err 0‖ ≤ η_lin * ‖x - 0‖ :=
          (convex_closedBall (0 : Euc 2) (2 * ρ)).norm_image_sub_le_of_norm_fderiv_le
            (fun y _ => he_cd.differentiable (by simp) y) hfe_x
            (Metric.mem_closedBall_self (by positivity)) (mem_closedBall_zero_iff.mpr hx)
        rw [he_0, sub_zero, sub_zero] at h1
        calc ‖e_err x‖ ≤ η_lin * ‖x‖ := h1
          _ ≤ η_lin * (2 * ρ) := mul_le_mul_of_nonneg_left hx hηlin_pos.le
          _ = 2 * η_lin * ρ := by ring
      have hχ_fd_bd : ‖fderiv ℝ χ_ρ x‖ ≤ (4 * M_st) / (3 * ρ) := by
        let u_fn : Euc 2 → ℝ := fun y => (‖y‖ ^ 2 - ρ ^ 2) / ((2 * ρ) ^ 2 - ρ ^ 2)
        have hnsq_fd : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
          hasFDerivAt_norm_sq x
        have hu_fd : HasFDerivAt u_fn (((3 * ρ ^ 2)⁻¹ * 2) • innerSL ℝ x) x := by
          have hden : (2 * ρ) ^ 2 - ρ ^ 2 = 3 * ρ ^ 2 := by ring
          have h1 : HasFDerivAt (fun y : Euc 2 => ‖y‖ ^ 2 - ρ ^ 2) ((2 : ℝ) • innerSL ℝ x) x :=
            hnsq_fd.sub_const (ρ ^ 2)
          have h2 := h1.div_const (3 * ρ ^ 2)
          convert h2 using 1
          · ext y; dsimp only [u_fn]; rw [hden]
          · ext v; simp [div_eq_inv_mul, mul_assoc]
        have hst_fd : HasDerivAt Real.smoothTransition (deriv Real.smoothTransition (u_fn x)) (u_fn x) :=
          (Real.smoothTransition.contDiff.differentiable (by simp) _).hasDerivAt
        have hχ_fd : HasFDerivAt χ_ρ
            (-(deriv Real.smoothTransition (u_fn x) * ((3 * ρ ^ 2)⁻¹ * 2)) • innerSL ℝ x) x := by
          have hcomp := (hst_fd.comp_hasFDerivAt x hu_fd).const_sub (1 : ℝ)
          convert hcomp using 1
          ext v; simp [mul_assoc]
        rw [hχ_fd.fderiv, norm_smul, Real.norm_eq_abs, abs_neg, abs_mul,
          abs_of_pos (show 0 < (3 * ρ ^ 2)⁻¹ * 2 by positivity), innerSL_apply_norm]
        have h3ρ : 0 < 3 * ρ ^ 2 := by positivity
        calc |deriv Real.smoothTransition (u_fn x)| * ((3 * ρ ^ 2)⁻¹ * 2) * ‖x‖
            ≤ M_st * ((3 * ρ ^ 2)⁻¹ * 2) * (2 * ρ) :=
              mul_le_mul (mul_le_mul_of_nonneg_right (hst_deriv _) (by positivity)) hx
                (norm_nonneg _) (by positivity)
          _ = (4 * M_st) / (3 * ρ) := by field_simp [hρ_pos.ne']; ring
      have hfd : HasFDerivAt q_lin ((fderiv ℝ χ_ρ x).smulRight (e_err x) + χ_ρ x • fderiv ℝ e_err x) x :=
        ((contDiff_s32cRadBump2D ρ (2 * ρ)).differentiable (by simp) x).hasFDerivAt.smul
          (he_cd.differentiable (by simp) x).hasFDerivAt
      rw [hfd.fderiv]
      have h1 : ‖(fderiv ℝ χ_ρ x).smulRight (e_err x)‖ ≤ (8 * M_st / 3) * η_lin := by
        calc ‖(fderiv ℝ χ_ρ x).smulRight (e_err x)‖
            ≤ ‖fderiv ℝ χ_ρ x‖ * ‖e_err x‖ := ContinuousLinearMap.opNorm_smulRight_le _ _
          _ ≤ ((4 * M_st) / (3 * ρ)) * (2 * η_lin * ρ) :=
              mul_le_mul hχ_fd_bd he_x_bd (norm_nonneg _) (by positivity)
          _ = (8 * M_st / 3) * η_lin := by field_simp [hρ_pos.ne']; ring
      have h2 : ‖χ_ρ x • fderiv ℝ e_err x‖ ≤ η_lin := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (s32cRadBump2D_bounds ρ (2 * ρ) x).1]
        calc χ_ρ x * ‖fderiv ℝ e_err x‖ ≤ 1 * η_lin :=
              mul_le_mul (s32cRadBump2D_bounds ρ (2 * ρ) x).2
                (hfe_x x (mem_closedBall_zero_iff.mpr hx)) (norm_nonneg _) zero_le_one
          _ = η_lin := one_mul _
      have h3 : ((8 * M_st / 3) + 1) * η_lin = 1 / 2 := by
        dsimp only [η_lin]; field_simp [show 8 * M_st / 3 + 1 ≠ 0 by positivity]
      have htri := norm_add_le ((fderiv ℝ χ_ρ x).smulRight (e_err x)) (χ_ρ x • fderiv ℝ e_err x)
      linarith
    · push Not at hx
      have hev : q_lin =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
        filter_upwards [(isOpen_lt continuous_const continuous_norm).mem_nhds hx] with y hy
        change χ_ρ y • e_err y = 0
        rw [s32cRadBump2D_eq_zero hρ_pos (by linarith) hy.le, zero_smul]
      rw [hev.fderiv_eq, fderiv_const, norm_zero]; norm_num
  let ψ_lin : SmoothEucDiffeo 2 := banachContractionDiffeoEuc q_lin hqlin_cd hqlin_lip
  have hψlin_out : ∀ x : Euc 2, 2 * ρ ≤ ‖x‖ → ψ_lin.toEquiv x = x := fun x hx => by
    change x + χ_ρ x • e_err x = x
    rw [s32cRadBump2D_eq_zero hρ_pos (by linarith) hx, zero_smul, add_zero]
  have hψlin_in : ∀ x : Euc 2, ‖x‖ ≤ ρ → ψ_lin.toEquiv x = f (L.symm x) := fun x hx => by
    change x + χ_ρ x • (f (L.symm x) - x) = f (L.symm x)
    rw [s32cRadBump2D_eq_one hρ_pos (by linarith) hx, one_smul, add_sub_cancel]
  -- Step 3: Local `GL⁺(2, ℝ)` realization `Ψ_L` supported inside `ball 0 (2 * ρ) ⊆ W`.
  have hdetL : 0 < LinearMap.det (L : Euc 2 →L[ℝ] Euc 2).toLinearMap := by rwa [hL_eq]
  obtain ⟨r_in, Ψ_L, hrin_pos, _, hΨL_out, hΨL_in⟩ :=
    s32c_exists_local_gl2_diffeo L hdetL (show 0 < 2 * ρ by positivity)
  -- Choose `δ = r_round` small enough for all three conditions + `< r_max`:
  let δ : ℝ := min (min (1 / 2) (r_max / 2)) (min (r_in / R₁) (ρ / ((‖(L : Euc 2 →L[ℝ] Euc 2)‖ + 1) * R₁)))
  have hδ_pos : 0 < δ :=
    lt_min (lt_min (by norm_num) (by positivity))
      (lt_min (by positivity) (div_pos hρ_pos (mul_pos (by linarith [norm_nonneg (L : Euc 2 →L[ℝ] Euc 2)]) hR1)))
  have hδ_le_half : δ ≤ 1 / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have hδ_lt_rmax : δ < r_max :=
    lt_of_le_of_lt ((min_le_left _ _).trans (min_le_right _ _)) (by linarith)
  have hδ_rin : δ * R₁ ≤ r_in :=
    (le_div_iff₀ hR1).mp ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Lρ : δ * ((‖(L : Euc 2 →L[ℝ] Euc 2)‖ + 1) * R₁) ≤ ρ :=
    (le_div_iff₀ (mul_pos (by linarith [norm_nonneg (L : Euc 2 →L[ℝ] Euc 2)]) hR1)).mp
      ((min_le_right _ _).trans (min_le_right _ _))
  -- Step 4: `N`-fold radial scaling diffeomorphism `ψ_step^[N]` supported strictly in `W`:
  let R_mid : ℝ := (R₁ + R₂) / 2
  have hR1_mid : R₁ < R_mid := by dsimp only [R_mid]; linarith
  have hRmid_2 : R_mid < R₂ := by dsimp only [R_mid]; linarith
  let K_mid : Set (Euc 2) := f '' Metric.closedBall (0 : Euc 2) R_mid
  have hKmid_cpt : IsCompact K_mid := (isCompact_closedBall (0 : Euc 2) R_mid).image hf_cd.continuous
  have hKmid_sub_W : K_mid ⊆ W := Set.image_mono (Metric.closedBall_subset_ball hRmid_2)
  let χ_W : Euc 2 → ℝ := fun x => if x ∈ W then s32cRadBump2D R₁ R_mid (finv x) else 0
  have hχW_cd : ContDiff ℝ ∞ χ_W := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x ∈ W
    · have h1 : ContDiffAt ℝ ∞ (fun y => s32cRadBump2D R₁ R_mid (finv y)) x :=
        (contDiff_s32cRadBump2D R₁ R_mid).contDiffAt.comp x (hfinv_cd.contDiffAt (hW_open.mem_nhds hx))
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [hW_open.mem_nhds hx] with y hy
      simp only [χ_W, hy, ↓reduceIte]
    · have hnot : x ∉ K_mid := fun hm => hx (hKmid_sub_W hm)
      refine contDiffAt_const.congr_of_eventuallyEq ?_
      filter_upwards [hKmid_cpt.isClosed.isOpen_compl.mem_nhds hnot] with y hy
      by_cases hyW : y ∈ W
      · simp only [χ_W, hyW, ↓reduceIte]
        have hge : R_mid ≤ ‖finv y‖ := by
          by_contra hlt; push Not at hlt
          exact hy ⟨finv y, mem_closedBall_zero_iff.mpr hlt.le, hfinv_right y hyW⟩
        exact s32cRadBump2D_eq_zero hR1 hR1_mid hge
      · simp only [χ_W, hyW, ↓reduceIte]
  let h_joint : ℝ × Euc 2 → Euc 2 := fun p =>
    if p.2 ∈ W then χ_W p.2 • (f (p.1 • finv p.2) - p.2) else 0
  have hh_joint_cd : ContDiff ℝ ∞ h_joint := by
    rw [contDiff_iff_contDiffAt]
    rintro ⟨lam, x⟩
    by_cases hx : x ∈ W
    · have hfinv_at : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => finv p.2) (lam, x) :=
        (hfinv_cd.contDiffAt (hW_open.mem_nhds hx)).comp (lam, x) contDiffAt_snd
      have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × Euc 2 => χ_W p.2 • (f (p.1 • finv p.2) - p.2)) (lam, x) :=
        (hχW_cd.contDiffAt.comp (lam, x) contDiffAt_snd).smul
          ((hf_cd.contDiffAt.comp (lam, x) (contDiffAt_fst.smul hfinv_at)).sub contDiffAt_snd)
      refine h1.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hW_open).mem_nhds ⟨trivial, hx⟩] with p hp
      simp only [h_joint, hp.2, ↓reduceIte]
    · have hnot : x ∉ K_mid := fun hm => hx (hKmid_sub_W hm)
      refine contDiffAt_const.congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_univ.prod hKmid_cpt.isClosed.isOpen_compl).mem_nhds ⟨trivial, hnot⟩] with p hp
      by_cases hpW : p.2 ∈ W
      · have hge : R_mid ≤ ‖finv p.2‖ := by
          by_contra hlt; push Not at hlt
          exact hp.2 ⟨finv p.2, mem_closedBall_zero_iff.mpr hlt.le, hfinv_right p.2 hpW⟩
        have hχ0 : χ_W p.2 = 0 := by
          simp only [χ_W, hpW, ↓reduceIte]; exact s32cRadBump2D_eq_zero hR1 hR1_mid hge
        simp only [h_joint, hpW, hχ0, ↓reduceIte, zero_smul]
      · simp only [h_joint, hpW, ↓reduceIte]
  -- Continuity of partial derivative `x ↦ fderiv ℝ (fun y => h_joint (lam, y)) x` in `(lam, x)`:
  let D_x : ℝ × Euc 2 → (Euc 2 →L[ℝ] Euc 2) := fun p =>
    (fderiv ℝ h_joint p).comp (ContinuousLinearMap.inr ℝ ℝ (Euc 2))
  have hDx_eq : ∀ (lam : ℝ) (x : Euc 2), fderiv ℝ (fun y => h_joint (lam, y)) x = D_x (lam, x) := by
    intro lam x
    have h1 : HasFDerivAt h_joint (fderiv ℝ h_joint (lam, x)) (lam, x) :=
      (hh_joint_cd.differentiable (by simp) (lam, x)).hasFDerivAt
    have h2 : HasFDerivAt (fun y : Euc 2 => (lam, y)) (ContinuousLinearMap.inr ℝ ℝ (Euc 2)) x :=
      (hasFDerivAt_const lam x).prodMk (hasFDerivAt_id x)
    exact (h1.comp x h2).fderiv
  have hDx_cont : Continuous D_x :=
    ((ContinuousLinearMap.compL ℝ (Euc 2) (ℝ × Euc 2) (Euc 2)).flip
      (ContinuousLinearMap.inr ℝ ℝ (Euc 2))).continuous.comp (hh_joint_cd.continuous_fderiv (by simp))
  have hDx_one : ∀ x : Euc 2, D_x (1, x) = 0 := fun x => by
    rw [← hDx_eq 1 x]
    have h0 : (fun y : Euc 2 => h_joint (1, y)) = fun _ => (0 : Euc 2) := by
      ext y
      by_cases hy : y ∈ W
      · simp [h_joint, hy, hfinv_right y hy]
      · simp [h_joint, hy]
    rw [h0, fderiv_const]
  -- Tube lemma on `{1} × K_mid` gives `η_lam > 0` with `‖D_x (lam, x)‖ < 1/2`:
  have hOpen_small : IsOpen {p : ℝ × Euc 2 | ‖D_x p‖ < 1 / 2} :=
    isOpen_lt hDx_cont.norm continuous_const
  have hSub_small : ({(1 : ℝ)} : Set ℝ) ×ˢ K_mid ⊆ {p : ℝ × Euc 2 | ‖D_x p‖ < 1 / 2} := by
    rintro ⟨lam, x⟩ ⟨hlam, _⟩
    rcases Set.mem_singleton_iff.mp hlam with rfl
    change ‖D_x (1, x)‖ < 1 / 2
    rw [hDx_one x, norm_zero]; norm_num
  obtain ⟨U_lam, U_x, hUlam_open, _, h1_Ulam, hKmid_Ux, hProd⟩ :=
    generalized_tube_lemma isCompact_singleton hKmid_cpt hOpen_small hSub_small
  obtain ⟨η_lam, hηlam_pos, hηlam_sub⟩ := Metric.isOpen_iff.mp hUlam_open 1 (h1_Ulam rfl)
  -- Pick `N ≥ 1` so `lam := (1 / δ) ^ (1 / N) ∈ [1, 1 + η_lam / 2]`:
  obtain ⟨N₀, hN₀⟩ := exists_pow_gt (show (1 : ℝ) < 1 + η_lam / 2 by linarith) (1 / δ)
  let N : ℕ := N₀ + 1
  have hN_pos : 0 < N := Nat.succ_pos N₀
  have hN_rpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast hN_pos
  let lam : ℝ := (1 / δ) ^ ((1 : ℝ) / (N : ℝ))
  have h1δ_ge1 : 1 ≤ 1 / δ := (one_le_div hδ_pos).mpr (by linarith)
  have hlam_ge1 : 1 ≤ lam := Real.one_le_rpow h1δ_ge1 (by positivity)
  have hlam_pow : lam ^ N = 1 / δ := by
    rw [← Real.rpow_natCast lam N, ← Real.rpow_mul (by positivity)]
    simp [hN_rpos.ne']
  have hlam_le : lam ≤ 1 + η_lam / 2 := by
    by_contra hgt; push Not at hgt
    have h1 : (1 + η_lam / 2) ^ N < lam ^ N := pow_lt_pow_left₀ hgt (by positivity) hN_pos.ne'
    have h2 : (1 / δ) < (1 + η_lam / 2) ^ N := by
      have hle : (1 + η_lam / 2) ^ N₀ ≤ (1 + η_lam / 2) ^ N := by
        rw [pow_succ]; nlinarith [pow_nonneg (show (0 : ℝ) ≤ 1 + η_lam / 2 by linarith) N₀]
      linarith
    rw [hlam_pow] at h1; linarith
  have hlam_U : lam ∈ U_lam := hηlam_sub (by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (by linarith)]; linarith)
  let h_step : Euc 2 → Euc 2 := fun y => h_joint (lam, y)
  have hhstep_cd : ContDiff ℝ ∞ h_step := hh_joint_cd.comp (contDiff_const.prodMk contDiff_id)
  have hhstep_lip : ∀ x : Euc 2, ‖fderiv ℝ h_step x‖ ≤ 1 / 2 := fun x => by
    by_cases hx : x ∈ K_mid
    · rw [show fderiv ℝ h_step x = D_x (lam, x) from hDx_eq lam x]
      exact (hProd (Set.mk_mem_prod hlam_U (hKmid_Ux hx))).le
    · have hev : h_step =ᶠ[𝓝 x] fun _ => (0 : Euc 2) := by
        filter_upwards [hKmid_cpt.isClosed.isOpen_compl.mem_nhds hx] with y hy
        by_cases hyW : y ∈ W
        · have hge : R_mid ≤ ‖finv y‖ := by
            by_contra hlt; push Not at hlt
            exact hy ⟨finv y, mem_closedBall_zero_iff.mpr hlt.le, hfinv_right y hyW⟩
          have hχ0 : χ_W y = 0 := by
            simp only [χ_W, hyW, ↓reduceIte]; exact s32cRadBump2D_eq_zero hR1 hR1_mid hge
          simp only [h_step, h_joint, hyW, hχ0, ↓reduceIte, zero_smul]
        · simp only [h_step, h_joint, hyW, ↓reduceIte]
      rw [hev.fderiv_eq, fderiv_const, norm_zero]; norm_num
  let ψ_step : SmoothEucDiffeo 2 := banachContractionDiffeoEuc h_step hhstep_cd hhstep_lip
  have hψstep_out : ∀ x : Euc 2, x ∉ W → ψ_step.toEquiv x = x := fun x hx => by
    change x + h_step x = x
    simp [h_step, h_joint, hx]
  have hψstep_in : ∀ u : Euc 2, ‖u‖ ≤ R₁ → ψ_step.toEquiv (f u) = f (lam • u) := fun u hu => by
    have huW : f u ∈ W := ⟨u, mem_ball_zero_iff.mpr (hu.trans_lt hR12), rfl⟩
    have hfinv_u : finv (f u) = u := hfinv_left u (mem_ball_zero_iff.mpr (hu.trans_lt hR12))
    have hχ1 : χ_W (f u) = 1 := by
      simp only [χ_W, huW, ↓reduceIte, hfinv_u]
      exact s32cRadBump2D_eq_one hR1 hR1_mid hu
    change f u + h_step (f u) = f (lam • u)
    simp only [h_step, h_joint, huW, hχ1, hfinv_u, ↓reduceIte, one_smul, add_sub_cancel]
  -- Step 5: Compose `Ψ := (Ψ_L.trans ψ_lin).trans (ψ_step^[N])`!
  let Ψ : SmoothEucDiffeo 2 := (Ψ_L.trans ψ_lin).trans (s32cDiffeoIterate ψ_step N)
  refine ⟨δ, Ψ, hδ_pos, hδ_lt_rmax, ?_, ?_⟩
  · intro x hx
    have hx_ge : 2 * ρ ≤ ‖x‖ := by
      by_contra hlt; push Not at hlt
      exact hx (hrW_sub (by rw [Metric.mem_ball, dist_zero_right]; linarith))
    change (s32cDiffeoIterate ψ_step N).toEquiv (ψ_lin.toEquiv (Ψ_L.toEquiv x)) = x
    rw [hΨL_out x hx_ge, hψlin_out x hx_ge, s32cDiffeoIterate_fix ψ_step N (hψstep_out x hx)]
  · intro v hv
    have h1 : ‖δ • v‖ ≤ r_in := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      exact (mul_le_mul_of_nonneg_left hv hδ_pos.le).trans hδ_rin
    have h2 : ‖δ • L v‖ ≤ ρ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hδ_pos]
      have hLv : ‖L v‖ ≤ (‖(L : Euc 2 →L[ℝ] Euc 2)‖ + 1) * R₁ :=
        (L.toContinuousLinearMap.le_opNorm v).trans
          (mul_le_mul (by linarith) hv (norm_nonneg _) (by linarith [norm_nonneg (L : Euc 2 →L[ℝ] Euc 2)]))
      exact (mul_le_mul_of_nonneg_left hLv hδ_pos.le).trans hδ_Lρ
    have hstepL : Ψ_L.toEquiv (δ • v) = δ • L v := by
      rw [hΨL_in (δ • v) h1, map_smul]
    have hstepLin : ψ_lin.toEquiv (δ • L v) = f (δ • v) := by
      rw [hψlin_in (δ • L v) h2, map_smul, L.symm_apply_apply]
    have hIter : ∀ m : ℕ, m ≤ N →
        (s32cDiffeoIterate ψ_step m).toEquiv (f (δ • v)) = f ((lam ^ m * δ) • v) := by
      intro m hm
      induction m with
      | zero => simp [s32cDiffeoIterate, SmoothEucDiffeo.refl]
      | succ m ih =>
        have hprev := ih (Nat.le_of_succ_le hm)
        change ψ_step.toEquiv ((s32cDiffeoIterate ψ_step m).toEquiv (f (δ • v))) = _
        rw [hprev]
        have hlm_le : lam ^ m * δ ≤ 1 := by
          have h1 : lam ^ m ≤ lam ^ N := pow_le_pow_right₀ hlam_ge1 (Nat.le_of_succ_le hm)
          rw [hlam_pow] at h1
          have := mul_le_mul_of_nonneg_right h1 hδ_pos.le
          rwa [one_div_mul_cancel hδ_pos.ne'] at this
        have hnorm_u : ‖(lam ^ m * δ) • v‖ ≤ R₁ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
          calc lam ^ m * δ * ‖v‖ ≤ 1 * R₁ := mul_le_mul hlm_le hv (norm_nonneg _) zero_le_one
            _ = R₁ := one_mul _
        rw [hψstep_in _ hnorm_u, smul_smul, pow_succ]
        congr 2; ring
    change (s32cDiffeoIterate ψ_step N).toEquiv (ψ_lin.toEquiv (Ψ_L.toEquiv (δ • v))) = f v
    rw [hstepL, hstepLin, hIter N le_rfl, hlam_pow, one_div_mul_cancel hδ_pos.ne', one_smul]

end DiscAmbientIsotopy2D

#print axioms s32c_exists_box_2d_graph_shear4D
#print axioms s32c_exists_local_gl2_diffeo
#print axioms s32c_exists_open_localInv_euc2
#print axioms s32c_exists_2d_disc_ambient_diffeo

end Poincare4DModern.Core
