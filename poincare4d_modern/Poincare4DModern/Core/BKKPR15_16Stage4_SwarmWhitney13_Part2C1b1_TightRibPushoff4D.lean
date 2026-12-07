import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part1F_SingleHitRibbonFinish4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney09C_Part6A3_UnifiedFourTubing4D

/-!
# Swarm Whitney 13 (Part 2C1b1) — Tight `‖z‖ ≤ 15/8` 4D Ribbon Push-Off Diffeomorphisms

Tightens the box-slide endpoints of `Part1C.swarmW13_exists_ribPushoff{B,A}_euc4` from `‖z‖ < 2`
to `‖z‖ ≤ 15 / 8` (without modifying frozen `Part1C`!), so that `symRibBox{B,A}_tight` embeds
simultaneously into `symRibBox{B,A}`, `Metric.ball 0 2 ∩ swarmW09CSymRibUnivBox`, **and**
`swarmW09CSymCoreUnivBox` (directly matching ALL `SwarmV5FinalM1Pre` clearances with zero extra hyps!).

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-- Tight B-side compact ribbon support box (`‖z‖ ≤ 15/8 < 2`). -/
def symRibBoxB_tight : Set Euc4 :=
  {z : Euc4 | ‖z‖ ≤ 15 / 8 ∧ z 0 ≤ -(1 / 4 : ℝ) ∧ z 2 ≤ -(5 / 64 : ℝ) ∧ |z 3| ≤ 1 / 64}

/-- Tight A-side compact ribbon support box (`‖z‖ ≤ 15/8 < 2`). -/
def symRibBoxA_tight : Set Euc4 :=
  {z : Euc4 | ‖z‖ ≤ 15 / 8 ∧ z 2 ≤ -(1 / 4 : ℝ) ∧ z 0 ≤ -(5 / 64 : ℝ) ∧ |z 1| ≤ 1 / 64}

lemma symRibBoxB_tight_sub_box : symRibBoxB_tight ⊆ symRibBoxB :=
  fun _ h => ⟨h.1.trans (by norm_num), h.2⟩

lemma symRibBoxA_tight_sub_box : symRibBoxA_tight ⊆ symRibBoxA :=
  fun _ h => ⟨h.1.trans (by norm_num), h.2⟩

lemma symRibBoxB_tight_sub_univ :
    symRibBoxB_tight ⊆ Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox :=
  fun _ h => ⟨mem_ball_zero_iff.mpr (h.1.trans_lt (by norm_num)),
    mem_closedBall_zero_iff.mpr (h.1.trans (by norm_num)),
    Or.inl ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩⟩

lemma symRibBoxA_tight_sub_univ :
    symRibBoxA_tight ⊆ Metric.ball (0 : Euc4) 2 ∩ swarmW09CSymRibUnivBox :=
  fun _ h => ⟨mem_ball_zero_iff.mpr (h.1.trans_lt (by norm_num)),
    mem_closedBall_zero_iff.mpr (h.1.trans (by norm_num)),
    Or.inr ⟨by linarith [h.2.1], by linarith [h.2.2.1]⟩⟩

lemma symRibBoxB_tight_sub_coreUniv : symRibBoxB_tight ⊆ swarmW09CSymCoreUnivBox :=
  fun z h => ⟨mem_closedBall_zero_iff.mpr h.1,
    Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1]),
    Or.inl (by rw [abs_of_neg (by linarith [h.2.2.1])]; linarith [h.2.2.1])⟩

lemma symRibBoxA_tight_sub_coreUniv : symRibBoxA_tight ⊆ swarmW09CSymCoreUnivBox :=
  fun z h => ⟨mem_closedBall_zero_iff.mpr h.1,
    Or.inl (by rw [abs_of_neg (by linarith [h.2.2.1])]; linarith [h.2.2.1]),
    Or.inl (by rw [abs_of_neg (by linarith [h.2.1])]; linarith [h.2.1])⟩

private lemma symCore_0_of_z_le' {ε : ℝ} {q : Euc 3} (hz : |q 2| ≤ 3 / 4) :
    symCore ε q 0 = q 0 := by
  simp [symCore, symB1_eq_zero hz]

private lemma symCore_2_of_y_le' {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 3 / 4) :
    symCore ε q 2 = q 0 := by
  simp [symCore, symB1_eq_zero hy]

private lemma symCore_3_of_y_le' {ε : ℝ} {q : Euc 3} (hy : |q 1| ≤ 13 / 16) :
    symCore ε q 3 = q 1 := by
  simp [symCore, symB2_eq_zero hy]

set_option maxHeartbeats 800000 in
theorem swarmW13_part2C_exists_ribPushoffB_tight {ε r₁ δ₀ y₀ δ_y : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hr₁_lo : 4 * ε ≤ r₁) (hr₁_hi : r₁ ≤ 1 / 4)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 32) (hδ₀_r₁ : δ₀ ≤ r₁ / 8)
    (hy₀ : |y₀| ≤ 1 / 128) (hδy_pos : 0 < δ_y) (hδy_le : δ_y ≤ 1 / 128)
    (hmargin : ∀ q : SphereS2, |q.1 1 - y₀| ≤ δ_y → |symCore ε q.1 0 - symZ0Curve (q.1 0)| < δ₀ / 2) :
    ∃ (K_rib : Set Euc4) (Φ : Euc4 ≃ₜ Euc4),
      IsCompact K_rib ∧
      K_rib ⊆ Metric.closedBall (0 : Euc4) (15 / 8) ∧
      (∀ z ∈ K_rib, z 0 ≤ -1 / 4 ∧ z 2 ≤ -5 / 64 ∧ |z 3 - y₀| ≤ δ_y ∧
        |z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀) ∧
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 0 + 1| ≤ 3 * δ₀ → z 2 = -3 / 32 → |z 3 - y₀| ≤ δ_y / 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) ∧
      (∀ z : Euc4, -3 / 32 ≤ z 2 → z 2 ≤ -5 / 64 → |z 3 - y₀| ≤ δ_y / 2 →
        r₁ ^ 2 ≤ (z 0 + 1) ^ 2 + z 1 ^ 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) := by
  have hr₁_pos : 0 < r₁ := by linarith
  -- Step 1: Build the `u₁`-expansion on `u₁ > 0` (`3/4 r₁ ↦ 1.04`, supported in `[r₁/4, 1.08]`)
  -- and on `u₁ < 0` (`-3/4 r₁ ↦ -1.04`, supported in `[-1.08, -r₁/4]`), in sheared coords `(u₀, u₁, x, y)`:
  let loP : Fin 4 → ℝ := ![-3 * δ₀, r₁ / 4, -65 / 64, y₀ - δ_y]
  let iloP : Fin 4 → ℝ := ![-2 * δ₀, 3 / 4 * r₁, -129 / 128, y₀ - δ_y / 2]
  let ihiP : Fin 4 → ℝ := ![2 * δ₀, 102 / 100, -11 / 128, y₀ + δ_y / 2]
  let hiP : Fin 4 → ℝ := ![3 * δ₀, 104 / 100, -5 / 64, y₀ + δ_y]
  obtain ⟨Ep, hEp_cd, hEp_scd, hEp_oth, hEp_mv, hEp_mono, hEp_out⟩ :=
    exists_euc4_boxSlide (1 : Fin 4) loP iloP ihiP hiP
      (fun j => by fin_cases j <;> dsimp [loP, iloP] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloP, ihiP] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiP, hiP] <;> linarith)
      (p := 3 / 4 * r₁) (q := 102 / 100)
      ⟨by dsimp [iloP]; linarith, by dsimp [ihiP]; linarith⟩
      ⟨by dsimp [iloP]; linarith, by dsimp [ihiP]; linarith⟩
  let loN : Fin 4 → ℝ := ![-3 * δ₀, -(104 / 100), -65 / 64, y₀ - δ_y]
  let iloN : Fin 4 → ℝ := ![-2 * δ₀, -(102 / 100), -129 / 128, y₀ - δ_y / 2]
  let ihiN : Fin 4 → ℝ := ![2 * δ₀, -(3 / 4 * r₁), -11 / 128, y₀ + δ_y / 2]
  let hiN : Fin 4 → ℝ := ![3 * δ₀, -(r₁ / 4), -5 / 64, y₀ + δ_y]
  obtain ⟨En, hEn_cd, hEn_scd, hEn_oth, hEn_mv, hEn_mono, hEn_out⟩ :=
    exists_euc4_boxSlide (1 : Fin 4) loN iloN ihiN hiN
      (fun j => by fin_cases j <;> dsimp [loN, iloN] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloN, ihiN] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiN, hiN] <;> linarith)
      (p := -(3 / 4 * r₁)) (q := -(102 / 100))
      ⟨by dsimp [iloN]; linarith, by dsimp [ihiN]; linarith⟩
      ⟨by dsimp [iloN]; linarith, by dsimp [ihiN]; linarith⟩
  -- Step 2: Build the `x`-push (`-3/32 ↦ -33/32`, supported in `x ∈ [-17/16, -11/128]`):
  let loX : Fin 4 → ℝ := ![-2 * δ₀, -(103 / 100), -65 / 64, y₀ - δ_y]
  let iloX : Fin 4 → ℝ := ![-δ₀, -(101 / 100), -129 / 128, y₀ - δ_y / 2]
  let ihiX : Fin 4 → ℝ := ![δ₀, 101 / 100, -3 / 32, y₀ + δ_y / 2]
  let hiX : Fin 4 → ℝ := ![2 * δ₀, 103 / 100, -11 / 128, y₀ + δ_y]
  obtain ⟨Px, hPx_cd, hPx_scd, hPx_oth, hPx_mv, _, hPx_out⟩ :=
    exists_euc4_boxSlide (2 : Fin 4) loX iloX ihiX hiX
      (fun j => by fin_cases j <;> dsimp [loX, iloX] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [iloX, ihiX] <;> linarith)
      (fun j => by fin_cases j <;> dsimp [ihiX, hiX] <;> linarith)
      (p := -3 / 32) (q := -129 / 128)
      ⟨by dsimp [iloX]; norm_num, by dsimp [ihiX]; norm_num⟩
      ⟨by dsimp [iloX]; norm_num, by dsimp [ihiX]; norm_num⟩
  -- Compose in sheared coordinates and conjugate by `symShearB`:
  let G_sh : Euc4 ≃ₜ Euc4 := (Ep.trans En).trans Px
  let Φ : Euc4 ≃ₜ Euc4 := (symShearB.symm.trans G_sh).trans symShearB
  -- Enclosing compact box in sheared coordinates:
  let B_sh : Set Euc4 := {u : Euc4 |
    -3 * δ₀ ≤ u 0 ∧ u 0 ≤ 3 * δ₀ ∧
    -(104 / 100) ≤ u 1 ∧ u 1 ≤ 104 / 100 ∧
    -65 / 64 ≤ u 2 ∧ u 2 ≤ -5 / 64 ∧
    y₀ - δ_y ≤ u 3 ∧ u 3 ≤ y₀ + δ_y}
  have hBsh_cpt : IsCompact B_sh := by
    have hEq : B_sh = (EuclideanSpace.equiv (Fin 4) ℝ).symm ''
        Set.pi Set.univ (![Set.Icc (-3 * δ₀) (3 * δ₀), Set.Icc (-(104 / 100)) (104 / 100),
          Set.Icc (-65 / 64) (-5 / 64), Set.Icc (y₀ - δ_y) (y₀ + δ_y)]) := by
      ext u; constructor
      · rintro ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩
        refine ⟨u.ofLp, fun j _ => by fin_cases j <;> exact ⟨‹_›, ‹_›⟩, rfl⟩
      · rintro ⟨f, hf, rfl⟩
        have h0 := hf 0 (Set.mem_univ _); have h1 := hf 1 (Set.mem_univ _)
        have h2 := hf 2 (Set.mem_univ _); have h3 := hf 3 (Set.mem_univ _)
        exact ⟨h0.1, h0.2, h1.1, h1.2, h2.1, h2.2, h3.1, h3.2⟩
    rw [hEq]
    exact (isCompact_univ_pi fun j : Fin 4 => by fin_cases j <;> exact isCompact_Icc).image
      (EuclideanSpace.equiv (Fin 4) ℝ).symm.continuous
  let K_rib : Set Euc4 := symShearB '' B_sh
  have hK_cpt : IsCompact K_rib := hBsh_cpt.image symShearB.continuous
  have hsymZ_bounds_ext : ∀ x : ℝ, -65 / 64 ≤ x → x ≤ -5 / 64 →
      -17 / 16 ≤ symZ0Curve x ∧ symZ0Curve x ≤ -1 / 2 := fun x hlo hhi =>
    symZ0Curve_bounds_neg (by linarith) (by linarith)
  have hK_ball2 : K_rib ⊆ Metric.closedBall (0 : Euc4) (15 / 8) := by
    rintro _ ⟨u, ⟨h0l, h0h, h1l, h1h, h2l, h2h, h3l, h3h⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hz0_c := hsymZ_bounds_ext (u 2) h2l h2h
    have hz0_abs : |u 0 + symZ0Curve (u 2)| ≤ 37 / 32 := by
      rw [abs_le]; constructor <;> linarith
    have hu1_abs : |u 1| ≤ 104 / 100 := abs_le.mpr ⟨h1l, h1h⟩
    have hu2_abs : |u 2| ≤ 65 / 64 := abs_le.mpr ⟨by linarith, by linarith⟩
    have hu3_abs : |u 3| ≤ 1 / 64 := abs_le.mpr ⟨by linarith [(abs_le.mp hy₀).1], by linarith [(abs_le.mp hy₀).2]⟩
    have hnsq : ‖symShearB u‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2 := by
      change ‖(WithLp.toLp 2 ![u 0 + symZ0Curve (u 2), u 1, u 2, u 3] : Euc4)‖ ^ 2 ≤ (15 / 8 : ℝ) ^ 2
      rw [norm_sq_toLp4]
      have s0 := sq_le_sq_of_abs_le hz0_abs
      have s1 := sq_le_sq_of_abs_le hu1_abs
      have s2 := sq_le_sq_of_abs_le hu2_abs
      have s3 := sq_le_sq_of_abs_le hu3_abs
      linarith
    nlinarith [norm_nonneg (symShearB u)]
  have hK_props : ∀ z ∈ K_rib, z 0 ≤ -1 / 4 ∧ z 2 ≤ -5 / 64 ∧ |z 3 - y₀| ≤ δ_y ∧
      |z 0 - symZ0Curve (z 2)| ≤ 3 * δ₀ := by
    rintro _ ⟨u, ⟨h0l, h0h, _, _, h2l, h2h, h3l, h3h⟩, rfl⟩
    have hz0_c := hsymZ_bounds_ext (u 2) h2l h2h
    refine ⟨by change u 0 + symZ0Curve (u 2) ≤ -1 / 4; linarith,
      by change u 2 ≤ -5 / 64; linarith,
      by change |u 3 - y₀| ≤ δ_y; rw [abs_le]; constructor <;> linarith,
      by change |(u 0 + symZ0Curve (u 2)) - symZ0Curve (u 2)| ≤ 3 * δ₀
         rw [add_sub_cancel_right, abs_le]; exact ⟨by linarith, h0h⟩⟩
  have hG_out : ∀ u : Euc4, u ∉ B_sh → G_sh u = u ∧ G_sh.symm u = u := fun u hu => by
    have hout_coord :
        (u 0 ≤ -3 * δ₀ ∨ 3 * δ₀ ≤ u 0) ∨
        (u 1 ≤ -(104 / 100) ∨ 104 / 100 ≤ u 1) ∨
        (u 2 ≤ -65 / 64 ∨ -5 / 64 ≤ u 2) ∨
        (u 3 ≤ y₀ - δ_y ∨ y₀ + δ_y ≤ u 3) := by
      by_contra hnot
      push Not at hnot
      rcases hnot with ⟨⟨h0l, h0h⟩, ⟨h1l, h1h⟩, ⟨h2l, h2h⟩, ⟨h3l, h3h⟩⟩
      exact hu ⟨h0l.le, h0h.le, h1l.le, h1h.le, h2l.le, h2h.le, h3l.le, h3h.le⟩
    have hcases : (∃ j, u j ≤ loP j ∨ hiP j ≤ u j) ∧ (∃ j, u j ≤ loN j ∨ hiN j ≤ u j) ∧
        (∃ j, u j ≤ loX j ∨ hiX j ≤ u j) := by
      rcases hout_coord with h0 | h1 | h2 | h3
      · exact ⟨⟨(0 : Fin 4), h0⟩, ⟨(0 : Fin 4), h0⟩,
          ⟨(0 : Fin 4), by rcases h0 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loP, hiP] <;> linarith⟩,
          ⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loN, hiN] <;> linarith⟩,
          ⟨(1 : Fin 4), by rcases h1 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loP, hiP] <;> linarith⟩,
          ⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loN, hiN] <;> linarith⟩,
          ⟨(2 : Fin 4), by rcases h2 with h | h <;> [left; right] <;> dsimp [loX, hiX] <;> linarith⟩⟩
      · exact ⟨⟨(3 : Fin 4), h3⟩, ⟨(3 : Fin 4), h3⟩, ⟨(3 : Fin 4), h3⟩⟩
    exact ⟨by change Px (En (Ep u)) = u; rw [(hEp_out u hcases.1).1, (hEn_out u hcases.2.1).1, (hPx_out u hcases.2.2).1],
      by change Ep.symm (En.symm (Px.symm u)) = u; rw [(hPx_out u hcases.2.2).2, (hEn_out u hcases.2.1).2, (hEp_out u hcases.1).2]⟩
  have hΦ_out : ∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z := fun z hz => by
    have hu : symShearB.symm z ∉ B_sh := fun h => hz ⟨symShearB.symm z, h, symShearB.apply_symm_apply z⟩
    exact ⟨by change symShearB (G_sh (symShearB.symm z)) = z; rw [(hG_out _ hu).1, symShearB.apply_symm_apply],
      by change symShearB (G_sh.symm (symShearB.symm z)) = z; rw [(hG_out _ hu).2, symShearB.apply_symm_apply]⟩
  have hsc1_le_one : ∀ q : SphereS2, |symCore ε q.1 1| ≤ 1 := fun q => by
    have hsq := sphereS2_coord_sq_sum q
    have hz_le : |q.1 2| ≤ 1 := abs_le_of_sq_le zero_le_one (by nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)])
    have hb := symB2_bounds (q.1 2)
    change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| ≤ 1
    calc _ ≤ |(1 - symB2 (q.1 2)) * q.1 2| + |ε * (symB2 (q.1 2) * symSign (q.1 2))| := abs_add_le _ _
      _ = (1 - symB2 (q.1 2)) * |q.1 2| + ε * symB2 (q.1 2) := by
          rw [abs_mul, abs_mul, abs_mul, abs_of_nonneg (by linarith), abs_of_pos hε0,
            abs_of_nonneg hb.1, abs_symSign, mul_one]
      _ ≤ (1 - symB2 (q.1 2)) * 1 + 1 * symB2 (q.1 2) := by nlinarith
      _ = 1 := by ring
  refine ⟨K_rib, Φ, hK_cpt, hK_ball2, hK_props,
    contDiff_symShearB.comp ((hPx_cd.comp (hEn_cd.comp hEp_cd)).comp contDiff_symShearB_symm),
    contDiff_symShearB.comp ((hEp_scd.comp (hEn_scd.comp hPx_scd)).comp contDiff_symShearB_symm),
    hΦ_out, ?_, ?_⟩
  · -- Claim 1: Cap `{|z₀ + 1| ≤ 3 δ₀, z₂ = -3/32, |z₃ - y₀| ≤ δ_y / 2}` avoids `symCore ε`:
    intro z hz0 hz2 hz3 q hEq
    set u : Euc4 := symShearB.symm z
    have hu2 : u 2 = -3 / 32 := by simpa [u, symShearB] using hz2
    have hu0 : u 0 = z 0 + 1 := by
      change z 0 - symZ0Curve (z 2) = z 0 + 1
      rw [hz2, symZ0Curve_eq_neg_one (by norm_num)]; ring
    have hu3 : u 3 = z 3 := rfl
    set u1 : Euc4 := Ep u
    set u2 : Euc4 := En u1
    set u3 : Euc4 := Px u2
    have hΦz : Φ z = symShearB u3 := rfl
    have hu1_0 : u1 0 = u 0 := (hEp_oth u 0 (by decide)).1
    have hu1_2 : u1 2 = -3 / 32 := by rw [(hEp_oth u 2 (by decide)).1, hu2]
    have hu1_3 : u1 3 = u 3 := (hEp_oth u 3 (by decide)).1
    have hu2_0 : u2 0 = u 0 := by rw [(hEn_oth u1 0 (by decide)).1, hu1_0]
    have hu2_2 : u2 2 = -3 / 32 := by rw [(hEn_oth u1 2 (by decide)).1, hu1_2]
    have hu2_3 : u2 3 = u 3 := by rw [(hEn_oth u1 3 (by decide)).1, hu1_3]
    have hu3_0 : u3 0 = u 0 := by rw [(hPx_oth u2 0 (by decide)).1, hu2_0]
    have hu3_1 : u3 1 = u2 1 := (hPx_oth u2 1 (by decide)).1
    have hu3_3 : u3 3 = u 3 := by rw [(hPx_oth u2 3 (by decide)).1, hu2_3]
    have hc0 : u3 0 + symZ0Curve (u3 2) = symCore ε q.1 0 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 0) hEq
    have hc1 : u3 1 = symCore ε q.1 1 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 1) hEq
    have hc2 : u3 2 = symCore ε q.1 2 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 2) hEq
    have hc3 : u3 3 = symCore ε q.1 3 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 3) hEq
    have hq3_small : |symCore ε q.1 3| < 1 / 64 := by
      rw [← hc3, hu3_3, hu3]
      have h1 := abs_le.mp hz3
      have h2 := abs_le.mp hy₀
      rw [abs_lt]; constructor <;> linarith
    have hqy_le : |q.1 1| ≤ 3 / 4 := by
      by_contra hgt; push Not at hgt
      by_cases h13 : |q.1 1| ≤ 13 / 16
      · have := symCore_3_of_y_le' (ε := ε) h13; rw [this] at hq3_small; linarith
      · push Not at h13
        have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
        have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
        have hqz : |q.1 2| < 23 / 32 := sphereS2_z_small_of_y_ge (by linarith)
        have hsc0 : symCore ε q.1 0 = q.1 0 := symCore_0_of_z_le' (by linarith)
        have hq0_sq : q.1 0 ^ 2 < (5 / 8 : ℝ) ^ 2 := by
          have hsq := sphereS2_coord_sq_sum q
          have hy2 := sq_lt_sq_of_lt_abs (by norm_num : (0 : ℝ) ≤ 13 / 16) h13
          linarith [sq_nonneg (q.1 2)]
        have hq0_gt : -(5 / 8 : ℝ) < q.1 0 := (abs_lt.mp (abs_lt_of_sq_lt (by norm_num) hq0_sq)).1
        have hzu3 : symZ0Curve (u3 2) = -1 := by
          rw [hc2, hsc2]; unfold symZ0Curve; simp [symB1Sq]
        rw [hu3_0, hzu3, hsc0, hu0] at hc0
        have := (abs_le.mp hz0).2
        linarith
    have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
    have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith)
    have hq1_near : |q.1 1 - y₀| ≤ δ_y := by
      rw [← hsc3, ← hc3, hu3_3, hu3]; linarith
    have hq0_eq : q.1 0 = u3 2 := by rw [← hsc2, hc2]
    have hu0_small : |u 0| < δ₀ / 2 := by
      have hm := hmargin q hq1_near
      rw [hq0_eq, ← hc0, hu3_0] at hm
      simpa using hm
    have hu2_1_le : |u2 1| ≤ 1 := by rw [← hu3_1, hc1]; exact hsc1_le_one q
    have hu3_2 : u3 2 = -129 / 128 := by
      refine hPx_mv u2 (fun j hj => ?_) hu2_2
      fin_cases j
      · dsimp [iloX, ihiX]; rw [hu2_0]; have := abs_lt.mp hu0_small; constructor <;> linarith
      · dsimp [iloX, ihiX]; have := abs_le.mp hu2_1_le; constructor <;> linarith
      · exact absurd rfl hj
      · dsimp [iloX, ihiX]; rw [hu2_3, hu3]; have := abs_le.mp hz3; constructor <;> linarith
    have hq0_ge : -1 ≤ q.1 0 := by
      have hsq := sphereS2_coord_sq_sum q
      nlinarith only [hsq, sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
    linarith
  · -- Claim 2: Hollow cylinder wall `{z₂ ∈ [-3/32, -3/64], |z₃ - y₀| ≤ δ_y / 2, (z₀ + 1)² + z₁² ≥ r₁²}` avoids `symCore ε`:
    intro z hz2_lo hz2_hi hz3 hwall q hEq
    set u : Euc4 := symShearB.symm z
    have hu2 : u 2 = z 2 := rfl
    have hu0 : u 0 = z 0 + 1 := by
      change z 0 - symZ0Curve (z 2) = z 0 + 1
      rw [symZ0Curve_eq_neg_one (abs_le.mpr ⟨by linarith, by linarith⟩)]; ring
    have hu1 : u 1 = z 1 := rfl
    have hu3 : u 3 = z 3 := rfl
    set u1 : Euc4 := Ep u
    set u2 : Euc4 := En u1
    set u3 : Euc4 := Px u2
    have hΦz : Φ z = symShearB u3 := rfl
    have hu1_0 : u1 0 = u 0 := (hEp_oth u 0 (by decide)).1
    have hu1_2 : u1 2 = u 2 := (hEp_oth u 2 (by decide)).1
    have hu1_3 : u1 3 = u 3 := (hEp_oth u 3 (by decide)).1
    have hu2_0 : u2 0 = u 0 := by rw [(hEn_oth u1 0 (by decide)).1, hu1_0]
    have hu2_2 : u2 2 = u 2 := by rw [(hEn_oth u1 2 (by decide)).1, hu1_2]
    have hu2_3 : u2 3 = u 3 := by rw [(hEn_oth u1 3 (by decide)).1, hu1_3]
    have hu3_0 : u3 0 = u 0 := by rw [(hPx_oth u2 0 (by decide)).1, hu2_0]
    have hu3_1 : u3 1 = u2 1 := (hPx_oth u2 1 (by decide)).1
    have hu3_3 : u3 3 = u 3 := by rw [(hPx_oth u2 3 (by decide)).1, hu2_3]
    have hc0 : u3 0 + symZ0Curve (u3 2) = symCore ε q.1 0 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 0) hEq
    have hc1 : u3 1 = symCore ε q.1 1 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 1) hEq
    have hc2 : u3 2 = symCore ε q.1 2 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 2) hEq
    have hc3 : u3 3 = symCore ε q.1 3 := by
      simpa [hΦz, symShearB] using congrArg (fun w : Euc4 => w 3) hEq
    have hq3_small : |symCore ε q.1 3| < 1 / 64 := by
      rw [← hc3, hu3_3, hu3]
      have h1 := abs_le.mp hz3; have h2 := abs_le.mp hy₀
      rw [abs_lt]; constructor <;> linarith
    by_cases hu0_big : 2 * δ₀ ≤ |u 0|
    · -- Outside `Px`'s `u₀`-support `[-2 δ₀, 2 δ₀]`, so `Px u2 = u2` and `u3 2 = z 2 ∈ [-3/32, -3/64]`:
      have hPx_fix : u3 = u2 := (hPx_out u2 ⟨(0 : Fin 4), by
        dsimp [loX, hiX]; rw [hu2_0]
        rcases le_abs.mp hu0_big with h | h
        · right; linarith
        · left; linarith⟩).1
      have hu3_2 : u3 2 = z 2 := by rw [hPx_fix, hu2_2, hu2]
      have hqy_le : |q.1 1| ≤ 3 / 4 := by
        by_contra hgt; push Not at hgt
        by_cases h13 : |q.1 1| ≤ 13 / 16
        · have := symCore_3_of_y_le' (ε := ε) h13; rw [this] at hq3_small; linarith
        · push Not at h13
          have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
          have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
          linarith [hc2, hu3_2, hsc2]
      have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
      have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith)
      have hq1_near : |q.1 1 - y₀| ≤ δ_y := by rw [← hsc3, ← hc3, hu3_3, hu3]; linarith
      have hm := hmargin q hq1_near
      have hq0_eq : q.1 0 = u3 2 := by rw [← hsc2, hc2]
      rw [hq0_eq, ← hc0, hu3_0] at hm
      have hu0_sm : |u 0| < δ₀ / 2 := by simpa using hm
      linarith
    · -- `|u 0| < 2 * δ₀ ≤ r₁ / 4`, so `|u 1| > (3/4) * r₁`:
      push Not at hu0_big
      have hu1_big : 3 / 4 * r₁ < |u 1| := by
        have h0sq : u 0 ^ 2 < (r₁ / 4) ^ 2 := by
          have hab := abs_lt.mp hu0_big
          nlinarith only [hab.1, hab.2, hδ₀_r₁, hr₁_pos]
        have h1sq : (3 / 4 * r₁) ^ 2 < u 1 ^ 2 := by
          have hr1_sq : (3 / 4 * r₁) ^ 2 + (r₁ / 4) ^ 2 ≤ r₁ ^ 2 := by nlinarith only [hr₁_pos]
          rw [← hu0, ← hu1] at hwall
          linarith only [hwall, h0sq, hr1_sq]
        by_contra hle; push Not at hle
        have hsqle := sq_le_sq_of_abs_le hle
        linarith only [h1sq, hsqle]
      by_cases hx_in : z 2 ≤ -11 / 128
      · -- `z 2 ∈ [-3/32, -11/128]` is inside the core of `Ep`/`En`, so `|u3 1| > 104/100 > 1`, contradicting `|symCore ε q 1| ≤ 1`:
        have hle1 := hsc1_le_one q
        rw [← hc1, hu3_1] at hle1
        rcases lt_or_gt_of_ne (show u 1 ≠ 0 by intro h; rw [h, abs_zero] at hu1_big; linarith only [hu1_big, hr₁_pos]) with hneg | hpos
        · have hu1_lt : u 1 < -(3 / 4 * r₁) := by rw [abs_of_neg hneg] at hu1_big; linarith only [hu1_big]
          have hEp_fix : u1 = u := (hEp_out u ⟨(1 : Fin 4), Or.inl (by dsimp [loP]; linarith only [hu1_lt, hr₁_pos])⟩).1
          let u' : Euc4 := WithLp.toLp 2 ![u 0, -(3 / 4 * r₁), u 2, u 3]
          have hEn_u' : En u' 1 = -(102 / 100) := hEn_mv u' (fun j hj => by
            fin_cases j
            · dsimp [iloN, ihiN, u']; have h := abs_lt.mp hu0_big; exact ⟨by linarith only [h.1], h.2.le⟩
            · exact absurd rfl hj
            · dsimp [iloN, ihiN, u']; rw [hu2]; exact ⟨by linarith only [hz2_lo], hx_in⟩
            · dsimp [iloN, ihiN, u']; rw [hu3]; have h := abs_le.mp hz3
              exact ⟨by linarith only [h.1], by linarith only [h.2]⟩) rfl
          have hlt : u2 1 < -(102 / 100) := by
            rw [← hEn_u']
            exact hEn_mono u1 u' (fun j hj => by fin_cases j <;> simp [hEp_fix, u'] at hj ⊢) (by simpa [hEp_fix, u'] using hu1_lt)
          have h := (abs_le.mp hle1).1; linarith only [h, hlt]
        · have hu1_gt : 3 / 4 * r₁ < u 1 := by rw [abs_of_pos hpos] at hu1_big; linarith only [hu1_big]
          let u' : Euc4 := WithLp.toLp 2 ![u 0, 3 / 4 * r₁, u 2, u 3]
          have hEp_u' : Ep u' 1 = 102 / 100 := hEp_mv u' (fun j hj => by
            fin_cases j
            · dsimp [iloP, ihiP, u']; have h := abs_lt.mp hu0_big; exact ⟨by linarith only [h.1], h.2.le⟩
            · exact absurd rfl hj
            · dsimp [iloP, ihiP, u']; rw [hu2]; exact ⟨by linarith only [hz2_lo], hx_in⟩
            · dsimp [iloP, ihiP, u']; rw [hu3]; have h := abs_le.mp hz3
              exact ⟨by linarith only [h.1], by linarith only [h.2]⟩) rfl
          have hgt : 102 / 100 < u1 1 := by
            rw [← hEp_u']
            exact hEp_mono u' u (fun j hj => by fin_cases j <;> simp [u'] at hj ⊢) (by simpa [u'] using hu1_gt)
          have hEn_fix : u2 = u1 := (hEn_out u1 ⟨(1 : Fin 4), Or.inr (by dsimp [hiN]; linarith only [hgt, hr₁_pos])⟩).1
          rw [hEn_fix] at hle1
          have h := (abs_le.mp hle1).2; linarith only [h, hgt]
      · -- `z 2 ∈ (-1/16, -3/64]`: `Px` fixes `u2`, so `u3 2 = z 2 ∈ (-1/16, -3/64]`, forcing `|symCore ε q 1| = ε`,
        -- while `Ep`/`En` preserve `|u2 1| > r₁ / 4 ≥ ε` by monotonicity!
        push Not at hx_in
        have hPx_fix : u3 = u2 := (hPx_out u2 ⟨(2 : Fin 4), Or.inr (by dsimp [hiX]; rw [hu2_2, hu2]; exact hx_in.le)⟩).1
        have hu3_2 : u3 2 = z 2 := by rw [hPx_fix, hu2_2, hu2]
        have hqy_le : |q.1 1| ≤ 3 / 4 := by
          by_contra hgt; push Not at hgt
          by_cases h13 : |q.1 1| ≤ 13 / 16
          · have h := symCore_3_of_y_le' (ε := ε) h13; rw [h] at hq3_small; linarith only [hq3_small, hgt]
          · push Not at h13
            have hb1y : symB1 (q.1 1) = 1 := symB1_eq_one h13.le
            have hsc2 : symCore ε q.1 2 = -1 := by simp [symCore, hb1y]
            linarith only [hc2, hu3_2, hsc2, hz2_lo]
        have hsc2 : symCore ε q.1 2 = q.1 0 := symCore_2_of_y_le' hqy_le
        have hsc3 : symCore ε q.1 3 = q.1 1 := symCore_3_of_y_le' (by linarith only [hqy_le])
        have hq0_sm : |q.1 0| ≤ 11 / 128 := by
          rw [← hsc2, ← hc2, hu3_2, abs_le]; exact ⟨by linarith only [hx_in], by linarith only [hz2_hi]⟩
        have hq1_sm : |q.1 1| < 1 / 64 := by rwa [← hsc3]
        have hq2_ge : 7 / 8 ≤ |q.1 2| := by
          have hsq := sphereS2_coord_sq_sum q
          have s0 := sq_le_sq_of_abs_le hq0_sm
          have s1 := sq_le_sq_of_abs_le hq1_sm.le
          have h2sq : (7 / 8 : ℝ) ^ 2 ≤ q.1 2 ^ 2 := by linarith only [hsq, s0, s1]
          by_contra hlt; push Not at hlt
          have hab := abs_lt.mp hlt
          nlinarith only [h2sq, hab.1, hab.2]
        have hsc1_eq : |symCore ε q.1 1| = ε := by
          have hb2 := symB2_eq_one hq2_ge
          change |(1 - symB2 (q.1 2)) * q.1 2 + ε * (symB2 (q.1 2) * symSign (q.1 2))| = ε
          rw [hb2, sub_self, zero_mul, zero_add, one_mul, abs_mul, abs_of_pos hε0, abs_symSign, mul_one]
        rw [← hc1, hu3_1] at hsc1_eq
        rcases lt_or_gt_of_ne (show u 1 ≠ 0 by intro h; rw [h, abs_zero] at hu1_big; linarith only [hu1_big, hr₁_pos]) with hneg | hpos
        · have hu1_lt : u 1 < -(r₁ / 4) := by rw [abs_of_neg hneg] at hu1_big; linarith only [hu1_big, hr₁_pos]
          have hEp_fix : u1 = u := (hEp_out u ⟨(1 : Fin 4), Or.inl (by dsimp [loP]; linarith only [hu1_lt, hr₁_pos])⟩).1
          let u' : Euc4 := WithLp.toLp 2 ![u 0, -(r₁ / 4), u 2, u 3]
          have hEn_u' : En u' = u' := (hEn_out u' ⟨(1 : Fin 4), Or.inr (by dsimp [hiN, u']; exact le_rfl)⟩).1
          have hlt : u2 1 < -(r₁ / 4) := by
            have h1 := hEn_mono u1 u' (fun j hj => by fin_cases j <;> simp [hEp_fix, u'] at hj ⊢) (by simpa [hEp_fix, u'] using hu1_lt)
            simpa [hEn_u', u'] using h1
          have h := (abs_le.mp hsc1_eq.le).1; linarith only [h, hlt, hr₁_lo]
        · have hu1_gt : r₁ / 4 < u 1 := by rw [abs_of_pos hpos] at hu1_big; linarith only [hu1_big, hr₁_pos]
          let u' : Euc4 := WithLp.toLp 2 ![u 0, r₁ / 4, u 2, u 3]
          have hEp_u' : Ep u' = u' := (hEp_out u' ⟨(1 : Fin 4), Or.inl (by dsimp [loP, u']; exact le_rfl)⟩).1
          have hgt : r₁ / 4 < u1 1 := by
            have h1 := hEp_mono u' u (fun j hj => by fin_cases j <;> simp [u'] at hj ⊢) (by simpa [u'] using hu1_gt)
            simpa [hEp_u', u'] using h1
          have hEn_fix : u2 = u1 := (hEn_out u1 ⟨(1 : Fin 4), Or.inr (by dsimp [hiN]; linarith only [hgt, hr₁_pos])⟩).1
          rw [hEn_fix] at hsc1_eq
          have h := (abs_le.mp hsc1_eq.le).2; linarith only [h, hgt, hr₁_lo]

/-- **4D A-Side Ribbon Push-Off Diffeomorphism (`swarmW13_exists_ribPushoffA_euc4`)**:
Immediate isometric `symSwap4D`-conjugate of `swarmW13_exists_ribPushoffB_euc4`! -/
theorem swarmW13_part2C_exists_ribPushoffA_tight {ε r₁ δ₀ z₀ δ_z : ℝ}
    (hε0 : 0 < ε) (hε1 : ε ≤ 1 / 4) (hr₁_lo : 4 * ε ≤ r₁) (hr₁_hi : r₁ ≤ 1 / 4)
    (hδ₀_pos : 0 < δ₀) (hδ₀_le : δ₀ ≤ 1 / 32) (hδ₀_r₁ : δ₀ ≤ r₁ / 8)
    (hz₀ : |z₀| ≤ 1 / 128) (hδz_pos : 0 < δ_z) (hδz_le : δ_z ≤ 1 / 128)
    (hmargin : ∀ q : SphereS2, |q.1 2 - z₀| ≤ δ_z → |symCore ε q.1 2 - symZ0Curve (q.1 0)| < δ₀ / 2) :
    ∃ (K_rib : Set Euc4) (Φ : Euc4 ≃ₜ Euc4),
      IsCompact K_rib ∧
      K_rib ⊆ Metric.closedBall (0 : Euc4) (15 / 8) ∧
      (∀ z ∈ K_rib, z 2 ≤ -1 / 4 ∧ z 0 ≤ -5 / 64 ∧ |z 1 - z₀| ≤ δ_z ∧
        |z 2 - symZ0Curve (z 0)| ≤ 3 * δ₀) ∧
      ContDiff ℝ ∞ Φ ∧ ContDiff ℝ ∞ Φ.symm ∧
      (∀ z : Euc4, z ∉ K_rib → Φ z = z ∧ Φ.symm z = z) ∧
      (∀ z : Euc4, |z 2 + 1| ≤ 3 * δ₀ → z 0 = -3 / 32 → |z 1 - z₀| ≤ δ_z / 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) ∧
      (∀ z : Euc4, -3 / 32 ≤ z 0 → z 0 ≤ -5 / 64 → |z 1 - z₀| ≤ δ_z / 2 →
        r₁ ^ 2 ≤ (z 2 + 1) ^ 2 + z 3 ^ 2 →
        ∀ q : SphereS2, Φ z ≠ symCore ε q.1) := by
  have hmargin' : ∀ q : SphereS2, |q.1 1 - z₀| ≤ δ_z →
      |symCore ε q.1 0 - symZ0Curve (q.1 0)| < δ₀ / 2 := fun q hq => by
    let q' : SphereS2 := ⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], by
      rw [mem_sphere_zero_iff_norm]
      have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
        simp [Real.norm_eq_abs, sq_abs]
        have := sphereS2_coord_sq_sum q; linarith
      nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]⟩
    have hm := hmargin q' (by simpa [q'] using hq)
    have hEq0 : symCore ε q'.1 2 = symCore ε q.1 0 := by simp [symCore, q']
    simpa [q', hEq0] using hm
  obtain ⟨KB, ΦB, hKB_cpt, hKB_b2, hKB_p, hΦB_cd, hΦB_scd, hΦB_out, hΦB_cap, hΦB_wall⟩ :=
    swarmW13_part2C_exists_ribPushoffB_tight hε0 hε1 hr₁_lo hr₁_hi hδ₀_pos hδ₀_le hδ₀_r₁ hz₀ hδz_pos hδz_le hmargin'
  have hq_swap : ∀ (q : SphereS2), ∃ q' : SphereS2, symSwap4D (symCore ε q.1) = symCore ε q'.1 := fun q => by
    refine ⟨⟨WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1], ?_⟩, symSwap4D_symCore ε q.1⟩
    rw [mem_sphere_zero_iff_norm]
    have hsq : ‖(WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
      simp [Real.norm_eq_abs, sq_abs]
      have := sphereS2_coord_sq_sum q; linarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![q.1 0, q.1 2, q.1 1] : Euc 3)]
  refine ⟨symSwap4D '' KB, (symSwap4D.trans ΦB).trans symSwap4D,
    hKB_cpt.image symSwap4D.continuous,
    by rintro _ ⟨w, hw, rfl⟩; rw [Metric.mem_closedBall, dist_zero_right, symSwap4D_norm]
       have hwb := Metric.mem_closedBall.mp (hKB_b2 hw); rwa [dist_zero_right] at hwb,
    by rintro _ ⟨w, hw, rfl⟩; exact hKB_p w hw,
    contDiff_symSwap4D.comp (hΦB_cd.comp contDiff_symSwap4D),
    contDiff_symSwap4D.comp (hΦB_scd.comp contDiff_symSwap4D),
    fun z hz => by
      have hw : symSwap4D z ∉ KB := fun h => hz ⟨symSwap4D z, h, symSwap4D_invol z⟩
      exact ⟨by change symSwap4D (ΦB (symSwap4D z)) = z; rw [(hΦB_out _ hw).1, symSwap4D_invol],
        by change symSwap4D (ΦB.symm (symSwap4D z)) = z; rw [(hΦB_out _ hw).2, symSwap4D_invol]⟩,
    fun z hz2 hz0 hz1 q hEq => ?_,
    fun z hz0_lo hz0_hi hz1 hwall q hEq => ?_⟩
  · obtain ⟨q', hq'⟩ := hq_swap q
    have h1 := congrArg symSwap4D hEq
    change symSwap4D (symSwap4D (ΦB (symSwap4D z))) = symSwap4D (symCore ε q.1) at h1
    rw [symSwap4D_invol, hq'] at h1
    exact hΦB_cap (symSwap4D z) hz2 hz0 hz1 q' h1
  · obtain ⟨q', hq'⟩ := hq_swap q
    have h1 := congrArg symSwap4D hEq
    change symSwap4D (symSwap4D (ΦB (symSwap4D z))) = symSwap4D (symCore ε q.1) at h1
    rw [symSwap4D_invol, hq'] at h1
    exact hΦB_wall (symSwap4D z) hz0_lo hz0_hi hz1 hwall q' h1


end Poincare4DModern.Core
