import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C3A_SingleCapPatchMove4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` Engine — Part 3B: Sequential Multi-Patch Top-Cap Whitney Move
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03C3B_SeqCapPatchMove4D`)

Iterates `v6attack_cancel_one_cap_patch_step` (`03C3A`) by clean induction on `m : ℕ` across all
`m` Whitney discs `W : Fin m → FramedWhitneyDiscOnCollar4D` attached to a single Stage-2 top cap
`A₀ : SmoothCap4D b_A`, simultaneously producing `A' : SmoothCap4D b_A` and per-patch rectangles
`P_G i = {|p 0| ≤ t_0 i ∧ |p 1| ≤ s_0 i}` (`0 < t_0 i ≤ δ_s i`, `1 < s_0 i ≤ 1 + δ_s i`) with:
1. Full outer half-collar framing preservation on `{1/2 ≤ ‖p.1‖}`,
2. `A'.disc.core x = A₀.disc.core x` outside `⋃ i, φ_A i '' P_G i`,
3. On each moved patch `φ_A i '' P_G i`: `A'.disc.core x ∉ K_disj i` AND
   `∀ q, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i → A'.disc.core x ≠ Φ_col i (parabSheetF q)`!
4. `A'.disc.doublePoints.Finite`!
5. `swarmTwoRoundOpenCap A' ⊆ swarmTwoRoundOpenCap A₀ ∪ S_all` with `Disjoint S_all L_global`,
6. Single-`chainControlRadius _ 3` diameter control `HasControlDiameter r η_out (Set.range A'.disc.framing)`
   (completely independent of `m` via `v6attack_star_union_hasControlDiameter`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SequentialCapMove

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
private lemma v6attack_stripG_isCompact
    {ρ_c δ_s : ℝ} (hδs0 : 0 < δ_s) (hρc0 : 0 < ρ_c) (hρc1 : ρ_c < 1 / 4) (hδs_le : δ_s ≤ ρ_c / 8)
    {Φ_col : Euc4 → M}
    (hΦ_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ_col (Metric.thickening ρ_c parabLensBdry4D)) :
    IsCompact (Φ_col '' (parabSheetG '' {p : Euc 2 | |p 0| ≤ δ_s ∧ |p 1| ≤ 1 + δ_s})) := by
  let R : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ δ_s ∧ |p 1| ≤ 1 + δ_s}
  have hR_cpt : IsCompact R := by
    have hsub : R ⊆ Metric.closedBall (0 : Euc 2) (δ_s + (1 + δ_s)) := fun p hp => by
      rw [mem_closedBall_zero_iff]
      have hsq : ‖p‖ ^ 2 = (p 0) ^ 2 + (p 1) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
      have h1 : (p 0) ^ 2 ≤ δ_s ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 0)]) hp.1
      have h2 : (p 1) ^ 2 ≤ (1 + δ_s) ^ 2 := by rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (p 1)]) hp.2
      nlinarith [norm_nonneg p]
    have hcl : IsClosed R :=
      (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    exact (isCompact_closedBall (0 : Euc 2) (δ_s + (1 + δ_s))).of_isClosed_subset hcl hsub
  have hmap : Set.MapsTo parabSheetG R (Metric.thickening ρ_c parabLensBdry4D) := fun q hq => by
    have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext i; fin_cases i <;> rfl
    rw [hqv]
    exact stage3_parabSheetG_mem_bdryThickening hρc0 (by linarith) (q 0) (q 1)
      (hq.2.trans (by linarith)) (hq.1.trans hδs_le)
  exact (hR_cpt.image parabSheetG_contDiff.continuous).image_of_continuousOn
    (hΦ_sm.continuousOn.mono fun _ ⟨q, hq, hEq⟩ => hEq ▸ hmap hq)

omit [SecondCountableTopology M] in
private lemma v6attack_wCore_bdry_isCompact
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col) :
    IsCompact (W.wCore '' parabLensBdry2D) := by
  have hcl : IsClosed parabLensBdry2D := by
    have hEq : parabLensBdry2D = {p : Euc 2 | |p 0| ≤ 1} ∩
        ({p : Euc 2 | p 1 = p 0 ^ 2 - 1} ∪ {p : Euc 2 | p 1 = 1 - p 0 ^ 2}) := by
      ext p; simp [parabLensBdry2D]
    rw [hEq]
    have h0 : Continuous fun p : Euc 2 => p 0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous
    have h1 : Continuous fun p : Euc 2 => p 1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous
    exact (isClosed_le h0.abs continuous_const).inter
      ((isClosed_eq h1 ((h0.pow 2).sub continuous_const)).union
        (isClosed_eq h1 (continuous_const.sub (h0.pow 2))))
  have hsub : parabLensBdry2D ⊆ parabLens2D := fun p ⟨h0, h1⟩ => by
    have hsq : p 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0)]
    rcases h1 with h1 | h1
    · exact ⟨h0, h1.ge, by rw [h1]; linarith⟩
    · exact ⟨h0, by rw [h1]; linarith, h1.le⟩
  exact (isCompact_parabLens2D.of_isClosed_subset hcl hsub).image_of_continuousOn
    ((v6attack_wCore_continuousOn W).mono hsub)

omit [SecondCountableTopology M] in
/-- **Sequential Multi-Patch Stage-2 Top-Cap Framed Whitney Move (`v6attack_cancel_cap_patch_seq`)**:
Sequentially executes `m` framed Whitney moves on a single Stage-2 top cap `A₀ : SmoothCap4D b_A`
across `W : Fin m → FramedWhitneyDiscOnCollar4D`, maintaining `A'.disc.doublePoints.Finite`,
full half-collar framing, per-patch `K_disj i` & `A_F i` clearance, `swarmTwoRoundOpenCap`
containment away from `L_global`, and single-`chainControlRadius _ 3` diameter control! -/
theorem v6attack_cancel_cap_patch_seq
    (orient : SmoothOrientation4D M)
    {r : M → HalfLine} {η_in η_W η_out : ControlRadius}
    (hη_in : ∀ t, η_in t ≤ chainControlRadius η_out 3 (by omega) t)
    (hη_W : ∀ t, η_W t ≤ chainControlRadius η_out 3 (by omega) t)
    {K_obs K_fill : Set M} {b_A : FramedDiskBoundary M K_obs}
    (m : ℕ)
    (A₀ : SmoothCap4D b_A)
    (hA₀_finDP : A₀.disc.doublePoints.Finite)
    (hA₀_small : HasControlDiameter r η_in (Set.range A₀.disc.framing))
    {δ_W : Fin m → ControlRadius} (hδW_le : ∀ i t, δ_W i t ≤ η_W t)
    {ρ_c δ_s r_F : Fin m → ℝ}
    (hδs0 : ∀ i, 0 < δ_s i) (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (hδs_le : ∀ i, δ_s i ≤ ρ_c i / 8)
    {Φ_col : Fin m → Euc4 → M}
    (hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z))
    (W : ∀ i : Fin m, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
    (hrF0 : ∀ i, 0 < r_F i) (hrF_le : ∀ i, r_F i ≤ min ((W i).r_top / 8) (ρ_c i / 8))
    (φ_A : Fin m → (Euc 2 ≃ₜ Euc 2))
    (hφA_cd : ∀ i, ContDiff ℝ ∞ (φ_A i)) (hφA_inv : ∀ i, ContDiff ℝ ∞ (φ_A i).symm)
    (hφA_ball : ∀ i, φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hStrip_pw : Pairwise fun i j : Fin m =>
      Disjoint (φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i})
        (φ_A j '' {p : Euc 2 | |p 0| ≤ δ_s j ∧ |p 1| ≤ 1 + δ_s j}))
    (hCol_bdry_pw : Pairwise fun i j : Fin m =>
      Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
        (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D))
    (hA₀_match_G : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_s i → |t| ≤ δ_s i →
      Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D A₀.disc (φ_A i (WithLp.toLp 2 ![t, s])))
    (hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_s i → |t| ≤ δ_s i →
      A₀.disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
      u.1 = φ_A i (WithLp.toLp 2 ![t, s]))
    (hAF_clear : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i →
      (W i).wCore p ≠ Φ_col i (parabSheetF q))
    (hAG_arc_clear : ∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_s i →
      (W i).wCore p ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hDisc_int_disj_Gstrip_ne : ∀ i j : Fin m, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ,
      |s| ≤ 1 + δ_s j → |t| ≤ δ_s j → (W i).wCore p ≠ Φ_col j (parabSheetG (WithLp.toLp 2 ![t, s])))
    (hW_fin_A : ∀ i, {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (W i).wCore pu.1 = A₀.disc.core pu.2}.Finite)
    (hW_tr_A : ∀ i, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
      ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D A₀.disc) p u.1)
    (hW_A_no_dp : ∀ i, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
      ∀ u' : ClosedD2, A₀.disc.core u' = (W i).wCore p → u' = u)
    (hW_A_no_cross : ∀ i j : Fin m, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
      (W i).wCore p = A₀.disc.core u → (W i).wCore p ∉ (W j).wCore '' parabLens2D)
    (hW_bdry_disj_A : ∀ i, ∀ p ∈ parabLensBdry2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
      p 1 = 1 - p 0 ^ 2 ∧ u.1 = φ_A i (WithLp.toLp 2 ![0, p 0]))
    (hCross_int : ∀ i j : Fin m, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (W i).wCore p = (W j).wCore q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
    (hCross_tr : ∀ i j : Fin m, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (W i).wCore (W j).wCore p q)
    (hCross_uniq : ∀ i : Fin m, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂, j₁ ≠ i → j₂ ≠ i →
      q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
      (W i).wCore p = (W j₁).wCore q₁ → (W i).wCore p = (W j₂).wCore q₂ → j₁ = j₂ ∧ q₁ = q₂)
    {K_disj : Fin m → Set M} {L_global : Set M}
    (hKdisj_cl : ∀ i, IsClosed (K_disj i)) (hLglob_cl : IsClosed L_global)
    (hW_disj_K : ∀ i, Disjoint ((W i).wCore '' parabLens2D) (K_disj i))
    (hW_disj_L : ∀ i, Disjoint ((W i).wCore '' parabLens2D) L_global)
    (hKobs_sub_L : K_obs ⊆ L_global) (hBdy_sub_L : Set.range b_A.map ⊆ L_global) :
    ∃ (t_0 s_0 : Fin m → ℝ) (A' : SmoothCap4D b_A) (S_all : Set M),
      (∀ i, 0 < t_0 i ∧ t_0 i ≤ δ_s i ∧ 1 < s_0 i ∧ s_0 i ≤ 1 + δ_s i) ∧
      let P_G (i : Fin m) : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 i ∧ |p 1| ≤ s_0 i}
      S_all ⊆ ⋃ i : Fin m, ((W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
      Disjoint S_all L_global ∧
      (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → A'.disc.framing p = A₀.disc.framing p) ∧
      (∀ x : ClosedD2, (∀ i : Fin m, x.1 ∉ φ_A i '' P_G i) → A'.disc.core x = A₀.disc.core x) ∧
      (∀ i : Fin m, ∀ x : ClosedD2, x.1 ∈ φ_A i '' P_G i →
        A'.disc.core x ∉ K_disj i ∧
        (∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i → A'.disc.core x ≠ Φ_col i (parabSheetF q))) ∧
      Set.range A'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S_all ∧
      swarmTwoRoundOpenCap A' ⊆ swarmTwoRoundOpenCap A₀ ∪ S_all ∧
      A'.disc.doublePoints.Finite ∧
      HasControlDiameter r η_out (Set.range A'.disc.framing) := by
  classical
  -- Prove the core induction without diameter bound, then derive `HasControlDiameter` via `v6attack_star_union_hasControlDiameter`!
  suffices hCore : ∀ (n : ℕ) (A₀ : SmoothCap4D b_A)
      (_ : A₀.disc.doublePoints.Finite)
      {δ_W : Fin n → ControlRadius}
      {ρ_c δ_s r_F : Fin n → ℝ}
      (_ : ∀ i, 0 < δ_s i) (_ : ∀ i, 0 < ρ_c i) (_ : ∀ i, ρ_c i < 1 / 4) (_ : ∀ i, δ_s i ≤ ρ_c i / 8)
      {Φ_col : Fin n → Euc4 → M}
      (_ : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
      (_ : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
      (_ : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
        Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z))
      (W : ∀ i : Fin n, FramedWhitneyDiscOnCollar4D r (δ_W i) K_fill (ρ_c i) (Φ_col i))
      (_ : ∀ i, 0 < r_F i) (_ : ∀ i, r_F i ≤ min ((W i).r_top / 8) (ρ_c i / 8))
      (φ_A : Fin n → (Euc 2 ≃ₜ Euc 2))
      (_ : ∀ i, ContDiff ℝ ∞ (φ_A i)) (_ : ∀ i, ContDiff ℝ ∞ (φ_A i).symm)
      (_ : ∀ i, φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
      (_ : Pairwise fun i j : Fin n =>
        Disjoint (φ_A i '' {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i})
          (φ_A j '' {p : Euc 2 | |p 0| ≤ δ_s j ∧ |p 1| ≤ 1 + δ_s j}))
      (_ : Pairwise fun i j : Fin n =>
        Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
          (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D))
      (_ : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_s i → |t| ≤ δ_s i →
        Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D A₀.disc (φ_A i (WithLp.toLp 2 ![t, s])))
      (_ : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_s i → |t| ≤ δ_s i →
        A₀.disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
        u.1 = φ_A i (WithLp.toLp 2 ![t, s]))
      (_ : ∀ i, ∀ p ∈ parabLensInt2D, ∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i →
        (W i).wCore p ≠ Φ_col i (parabSheetF q))
      (_ : ∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ, |s| ≤ 1 + δ_s i →
        (W i).wCore p ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s])))
      (_ : ∀ i j : Fin n, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ,
        |s| ≤ 1 + δ_s j → |t| ≤ δ_s j → (W i).wCore p ≠ Φ_col j (parabSheetG (WithLp.toLp 2 ![t, s])))
      (_ : ∀ i, {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (W i).wCore pu.1 = A₀.disc.core pu.2}.Finite)
      (_ : ∀ i, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (W i).wCore (discCoreMap4D A₀.disc) p u.1)
      (_ : ∀ i, ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
        ∀ u' : ClosedD2, A₀.disc.core u' = (W i).wCore p → u' = u)
      (_ : ∀ i j : Fin n, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ u : ClosedD2,
        (W i).wCore p = A₀.disc.core u → (W i).wCore p ∉ (W j).wCore '' parabLens2D)
      (_ : ∀ i, ∀ p ∈ parabLensBdry2D, ∀ u : ClosedD2, (W i).wCore p = A₀.disc.core u →
        p 1 = 1 - p 0 ^ 2 ∧ u.1 = φ_A i (WithLp.toLp 2 ![0, p 0]))
      (_ : ∀ i j : Fin n, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        (W i).wCore p = (W j).wCore q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
      (_ : ∀ i j : Fin n, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
        IsManifoldTransverseAt 4 (W i).wCore (W j).wCore p q)
      (_ : ∀ i : Fin n, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂, j₁ ≠ i → j₂ ≠ i →
        q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
        (W i).wCore p = (W j₁).wCore q₁ → (W i).wCore p = (W j₂).wCore q₂ → j₁ = j₂ ∧ q₁ = q₂)
      {K_disj : Fin n → Set M}
      (_ : ∀ i, IsClosed (K_disj i))
      (_ : ∀ i, Disjoint ((W i).wCore '' parabLens2D) (K_disj i))
      (_ : ∀ i, Disjoint ((W i).wCore '' parabLens2D) L_global),
      ∃ (t_0 s_0 : Fin n → ℝ) (A' : SmoothCap4D b_A) (S_all : Set M),
        (∀ i, 0 < t_0 i ∧ t_0 i ≤ δ_s i ∧ 1 < s_0 i ∧ s_0 i ≤ 1 + δ_s i) ∧
        let P_G (i : Fin n) : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 i ∧ |p 1| ≤ s_0 i}
        S_all ⊆ ⋃ i : Fin n, ((W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) ∧
        Disjoint S_all L_global ∧
        (∀ p : StandardHandle, 1 / 2 ≤ ‖(p.1 : Euc 2)‖ → A'.disc.framing p = A₀.disc.framing p) ∧
        (∀ x : ClosedD2, (∀ i : Fin n, x.1 ∉ φ_A i '' P_G i) → A'.disc.core x = A₀.disc.core x) ∧
        (∀ i : Fin n, ∀ x : ClosedD2, x.1 ∈ φ_A i '' P_G i →
          A'.disc.core x ∉ K_disj i ∧
          (∀ q : Euc 2, |q 0| ≤ 1 + r_F i → |q 1| ≤ r_F i → A'.disc.core x ≠ Φ_col i (parabSheetF q))) ∧
        Set.range A'.disc.framing ⊆ Set.range A₀.disc.framing ∪ S_all ∧
        swarmTwoRoundOpenCap A' ⊆ swarmTwoRoundOpenCap A₀ ∪ S_all ∧
        A'.disc.doublePoints.Finite by
    obtain ⟨t_0, s_0, A', S_all, hts, hSsub, hSdisj, hhalf, hout, hin, hrng, hopen, hfinDP⟩ :=
      hCore m A₀ hA₀_finDP hδs0 hρc0 hρc1 hδs_le hΦ_sm hΦ_inj hΦ_bij W hrF0 hrF_le
        φ_A hφA_cd hφA_inv hφA_ball hStrip_pw hCol_bdry_pw hA₀_match_G hG_strip_clean
        hAF_clear hAG_arc_clear hDisc_int_disj_Gstrip_ne hW_fin_A hW_tr_A hW_A_no_dp
        hW_A_no_cross hW_bdry_disj_A hCross_int hCross_tr hCross_uniq hKdisj_cl hW_disj_K hW_disj_L
    have hSmall : HasControlDiameter r η_out (Set.range A'.disc.framing) := by
      refine v6attack_star_union_hasControlDiameter hη_in hη_W
        (hrng.trans (union_subset_union_right _ hSsub)) hA₀_small
        (fun i => hasControlDiameter_mono_radius (hδW_le i) (W i).small) (fun i => ?_)
      have h0_mem : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈ {p : Euc 2 | |p 0| ≤ δ_s i ∧ |p 1| ≤ 1 + δ_s i} :=
        ⟨by simp [(hδs0 i).le], by simp; linarith [hδs0 i]⟩
      let u₀ : ClosedD2 := ⟨φ_A i (WithLp.toLp 2 ![(0 : ℝ), 0]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hφA_ball i ⟨_, h0_mem, rfl⟩))⟩
      have hEqG := hA₀_match_G i 0 0 (by simp; linarith [hδs0 i]) (by simp [(hδs0 i).le])
      rw [v6attack_discCoreMap4D_eq_core A₀ u₀] at hEqG
      have htop_mem : (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) ∈ parabLens2D := by
        refine ⟨by simp, by simp, by simp⟩
      have hpar_eq : (W i).wCore (WithLp.toLp 2 ![(0 : ℝ), 1]) = A₀.disc.core u₀ := by
        have h1 : (W i).wCore (WithLp.toLp 2 ![(0 : ℝ), 1]) =
            (W i).Ψ_W (parabSheetG (WithLp.toLp 2 ![(0 : ℝ), 0])) := by
          unfold FramedWhitneyDiscOnCollar4D.wCore parabSheetG
          congr 1; ext k; fin_cases k <;> simp
        rw [h1, (W i).eq_parabSheetG 0 0 (by simp; linarith [(W i).hrtop_pos]) (by simp; exact (W i).hrtop_pos), hEqG]
      exact ⟨A₀.disc.core u₀, A₀.disc.range_core_subset ⟨u₀, rfl⟩,
        hpar_eq ▸ v6attack_wCore_mem_thickening (W i) htop_mem⟩
    exact ⟨t_0, s_0, A', S_all, hts, hSsub, hSdisj, hhalf, hout, hin, hrng, hopen, hfinDP, hSmall⟩
  intro n
  induction n with
  | zero =>
    intro A₀ hA₀_finDP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    exact ⟨Fin.elim0, Fin.elim0, A₀, ∅, fun i => Fin.elim0 i, empty_subset _, empty_disjoint _,
      fun _ _ => rfl, fun _ _ => rfl, fun i => Fin.elim0 i, subset_union_left, subset_union_left, hA₀_finDP⟩
  | succ n ih =>
    intro A₀ hA₀_finDP δ_W ρ_c δ_s r_F hδs0 hρc0 hρc1 hδs_le Φ_col hΦ_sm hΦ_inj hΦ_bij W hrF0 hrF_le
      φ_A hφA_cd hφA_inv hφA_ball hStrip_pw hCol_bdry_pw hA₀_match_G hG_strip_clean hAF_clear hAG_arc_clear
      hDisc_int_disj_Gstrip_ne hW_fin_A hW_tr_A hW_A_no_dp hW_A_no_cross hW_bdry_disj_A
      hCross_int hCross_tr hCross_uniq K_disj hKdisj_cl hW_disj_K hW_disj_L
    let L_fut : Set M := ⋃ j : Fin n,
      ((W j.succ).wCore '' parabLensBdry2D ∪
        Φ_col j.succ '' (parabSheetG '' {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ}))
    have hLfut_cl : IsClosed L_fut :=
      isClosed_iUnion_of_finite fun j =>
        (v6attack_wCore_bdry_isCompact (W j.succ)).isClosed.union
          (v6attack_stripG_isCompact (hδs0 j.succ) (hρc0 j.succ) (hρc1 j.succ) (hδs_le j.succ) (hΦ_sm j.succ)).isClosed
    have hW0_disj_Lfut : Disjoint ((W 0).wCore '' parabLens2D) L_fut := by
      refine disjoint_iUnion_right.mpr fun j => Disjoint.union_right ?_ ?_
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨q, hq, hEq⟩
        have hqint := (hCross_int 0 j.succ (Fin.succ_ne_zero j).symm p hp q
          (by rcases hq with ⟨h0, h1 | h1⟩
              · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
                exact ⟨h0, h1.ge, by rw [h1]; linarith⟩
              · have hsq : q 0 ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (q 0)]
                exact ⟨h0, by rw [h1]; linarith, h1.le⟩) hEq.symm).2
        rcases hq.2 with h1 | h1 <;> linarith [hqint.2.1, hqint.2.2]
      · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩ ⟨_, ⟨q, hq, rfl⟩, hEq⟩
        by_cases hpint : p ∈ parabLensInt2D
        · have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
          rw [hqv] at hEq
          exact hDisc_int_disj_Gstrip_ne 0 j.succ (Fin.succ_ne_zero j).symm p hpint (q 0) (q 1) hq.2 hq.1 hEq.symm
        · have hpb : p ∈ parabLensBdry2D := by
            refine ⟨hp.1, ?_⟩
            by_contra hnb; push Not at hnb
            have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
            have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
            have h0sq : p 0 ^ 2 < 1 := by linarith
            exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
          have hz0 : (W 0).wCore p ∈ Φ_col 0 '' Metric.thickening (ρ_c 0) parabLensBdry4D := by
            have hmem : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈ Metric.thickening (W 0).r_top parabLensBdry4D :=
              Metric.self_subset_thickening (W 0).hrtop_pos _ ⟨rfl, rfl, hpb.1, hpb.2⟩
            have hEq0 : (W 0).wCore p = Φ_col 0 (topTwistDiffeo (W 0).m (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0])) :=
              (W 0).eq_topTwist_near_bdry _ hmem
            have hfix : topTwistDiffeo (W 0).m (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0]) =
                WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] := by
              rcases hpb.2 with hlo | hhi
              · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
                  ext k; fin_cases k <;> simp [parabSheetF, hlo]
                rw [h1, topTwistDiffeo_fixes_parabSheetF]
              · have h1 : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) = parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
                  ext k; fin_cases k <;> simp [parabSheetG, hhi]
                rw [h1, topTwistDiffeo_fixes_parabSheetG]
            rw [hEq0, hfix]
            exact ⟨_, Metric.self_subset_thickening (hρc0 0) _ ⟨rfl, rfl, hpb.1, hpb.2⟩, rfl⟩
          have hzj : Φ_col j.succ (parabSheetG q) ∈ Φ_col j.succ '' Metric.thickening (ρ_c j.succ) parabLensBdry4D := by
            have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext k; fin_cases k <;> rfl
            rw [hqv]
            exact ⟨_, stage3_parabSheetG_mem_bdryThickening (hρc0 j.succ) (by linarith [hρc1 j.succ])
              (q 0) (q 1) (hq.2.trans (by linarith [hδs_le j.succ])) (hq.1.trans (hδs_le j.succ)), rfl⟩
          exact Set.disjoint_left.mp (hCol_bdry_pw (Fin.succ_ne_zero j).symm) hz0 (hEq ▸ hzj)
    obtain ⟨t0, s0, A₁, S_thin0, ht0, ht0_le, hs0, hs0_le, hS0_sub, hS0_disjL, hA1_half, hA1_out, hA1_inS0,
      hA1_rng, hA1_open, hA1_clear, hA1_finDP, hFut_fin1, hFut_tr1, hFut_nodp1, hFut_nocross1⟩ :=
      v6attack_cancel_one_cap_patch_step orient A₀ hA₀_finDP (φ_A 0) (hφA_cd 0) (hφA_inv 0)
        (hδs0 0) (hρc0 0) (hρc1 0) ((hδs_le 0).trans (by linarith [hρc0 0]))
        (hφA_ball 0) (hΦ_sm 0) (hΦ_inj 0) (hΦ_bij 0) (W 0)
        (hA₀_match_G 0) (hG_strip_clean 0) (hrF0 0) (hrF_le 0) (hAF_clear 0) (hAG_arc_clear 0)
        (hW_fin_A 0) (hW_tr_A 0) (hW_A_no_dp 0) (hW_bdry_disj_A 0)
        (hKdisj_cl 0) (hLglob_cl.union hLfut_cl) (hW_disj_K 0) ((hW_disj_L 0).union_right hW0_disj_Lfut)
        (hKobs_sub_L.trans subset_union_left) (hBdy_sub_L.trans subset_union_left)
        (fun j : Fin n => W j.succ)
        (fun j => (subset_union_left.trans
          (Set.subset_iUnion (fun j : Fin n =>
            (W j.succ).wCore '' parabLensBdry2D ∪
              Φ_col j.succ '' (parabSheetG '' {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ})) j)).trans
          subset_union_right)
        (fun j => hCross_int 0 j.succ (Fin.succ_ne_zero j).symm)
        (fun j => hCross_tr 0 j.succ (Fin.succ_ne_zero j).symm)
        (fun p hp j₁ q₁ j₂ q₂ hq₁ hq₂ h1 h2 => by
          have ⟨hj, hq⟩ := hCross_uniq 0 p hp j₁.succ q₁ j₂.succ q₂ (Fin.succ_ne_zero j₁) (Fin.succ_ne_zero j₂) hq₁ hq₂ h1 h2
          exact ⟨Fin.succ_injective _ hj, hq⟩)
        (fun j p hp q hq hEq ⟨u, hu⟩ => by
          have hpint := (hCross_int 0 j.succ (Fin.succ_ne_zero j).symm p hp q hq hEq).1
          exact hW_A_no_cross 0 j.succ (Fin.succ_ne_zero j).symm p hpint u hu.symm ⟨q, hq, hEq.symm⟩)
        (fun j => hW_fin_A j.succ)
        (fun j => hW_tr_A j.succ)
        (fun j => hW_A_no_dp j.succ)
        (fun j₁ j₂ hne => hW_A_no_cross j₁.succ j₂.succ (fun h => hne (Fin.succ_injective _ h)))
    let PG0 : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t0 ∧ |p 1| ≤ s0}
    have hPG0_sub0 : PG0 ⊆ {p : Euc 2 | |p 0| ≤ δ_s 0 ∧ |p 1| ≤ 1 + δ_s 0} :=
      fun _ hp => ⟨hp.1.trans ht0_le, hp.2.trans hs0_le⟩
    have hPG0_disj_succ (j : Fin n) : Disjoint (φ_A 0 '' PG0)
        (φ_A j.succ '' {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ}) :=
      (hStrip_pw (Fin.succ_ne_zero j).symm).mono_left (Set.image_mono hPG0_sub0)
    have hA1_match_succ (j : Fin n) (t s : ℝ) (hs : |s| ≤ 1 + δ_s j.succ) (ht : |t| ≤ δ_s j.succ) :
        Φ_col j.succ (parabSheetG (WithLp.toLp 2 ![t, s])) =
          discCoreMap4D A₁.disc (φ_A j.succ (WithLp.toLp 2 ![t, s])) := by
      let u : ClosedD2 := ⟨φ_A j.succ (WithLp.toLp 2 ![t, s]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
          (hφA_ball j.succ ⟨_, ⟨ht, hs⟩, rfl⟩))⟩
      have hnot0 : u.1 ∉ φ_A 0 '' PG0 :=
        Set.disjoint_right.mp (hPG0_disj_succ j) ⟨WithLp.toLp 2 ![t, s], ⟨ht, hs⟩, rfl⟩
      rw [v6attack_discCoreMap4D_eq_core A₁ u, hA1_out u hnot0, ← v6attack_discCoreMap4D_eq_core A₀ u]
      exact hA₀_match_G j.succ t s hs ht
    have hG_clean_succ (j : Fin n) (u : ClosedD2) (t s : ℝ) (hs : |s| ≤ 1 + δ_s j.succ) (ht : |t| ≤ δ_s j.succ)
        (hEq : A₁.disc.core u = Φ_col j.succ (parabSheetG (WithLp.toLp 2 ![t, s]))) :
        u.1 = φ_A j.succ (WithLp.toLp 2 ![t, s]) := by
      by_cases hu0 : u.1 ∈ φ_A 0 '' PG0
      · exfalso
        have hmemS := hA1_inS0 u hu0
        have hmemL : Φ_col j.succ (parabSheetG (WithLp.toLp 2 ![t, s])) ∈ L_global ∪ L_fut :=
          Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inr ⟨_, ⟨WithLp.toLp 2 ![t, s], ⟨ht, hs⟩, rfl⟩, rfl⟩⟩)
        exact Set.disjoint_left.mp hS0_disjL hmemS (hEq ▸ hmemL)
      · exact hG_strip_clean j.succ u t s hs ht ((hA1_out u hu0).symm.trans hEq)
    have hBdry_disj_succ (j : Fin n) (p : Euc 2) (hp : p ∈ parabLensBdry2D) (u : ClosedD2)
        (hEq : (W j.succ).wCore p = A₁.disc.core u) :
        p 1 = 1 - p 0 ^ 2 ∧ u.1 = φ_A j.succ (WithLp.toLp 2 ![0, p 0]) := by
      by_cases hu0 : u.1 ∈ φ_A 0 '' PG0
      · exfalso
        have hmemS := hA1_inS0 u hu0
        have hmemL : (W j.succ).wCore p ∈ L_global ∪ L_fut :=
          Or.inr (Set.mem_iUnion.mpr ⟨j, Or.inl ⟨p, hp, rfl⟩⟩)
        exact Set.disjoint_left.mp hS0_disjL hmemS (hEq ▸ hmemL)
      · exact hW_bdry_disj_A j.succ p hp u (hEq.trans (hA1_out u hu0))
    obtain ⟨t_tail, s_tail, A', S_tail, hts_t, hSt_sub, hSt_disj, hA'_half, hA'_out, hA'_in,
      hA'_rng, hA'_open, hA'_finDP⟩ :=
      ih A₁ hA1_finDP (fun j => hδs0 j.succ) (fun j => hρc0 j.succ) (fun j => hρc1 j.succ) (fun j => hδs_le j.succ)
        (fun j => hΦ_sm j.succ) (fun j => hΦ_inj j.succ) (fun j => hΦ_bij j.succ)
        (fun j => W j.succ) (fun j => hrF0 j.succ) (fun j => hrF_le j.succ)
        (fun j => φ_A j.succ) (fun j => hφA_cd j.succ) (fun j => hφA_inv j.succ)
        (fun j => hφA_ball j.succ)
        (fun a b hab => hStrip_pw (fun h => hab (Fin.succ_injective _ h)))
        (fun a b hab => hCol_bdry_pw (fun h => hab (Fin.succ_injective _ h)))
        hA1_match_succ hG_clean_succ
        (fun j => hAF_clear j.succ) (fun j => hAG_arc_clear j.succ)
        (fun a b hab => hDisc_int_disj_Gstrip_ne a.succ b.succ (fun h => hab (Fin.succ_injective _ h)))
        hFut_fin1 hFut_tr1 hFut_nodp1 hFut_nocross1 hBdry_disj_succ
        (fun a b hab => hCross_int a.succ b.succ (fun h => hab (Fin.succ_injective _ h)))
        (fun a b hab => hCross_tr a.succ b.succ (fun h => hab (Fin.succ_injective _ h)))
        (fun i p hp j₁ q₁ j₂ q₂ h1 h2 hq₁ hq₂ he1 he2 => by
          have ⟨hj, hq⟩ := hCross_uniq i.succ p hp j₁.succ q₁ j₂.succ q₂
            (fun h => h1 (Fin.succ_injective _ h)) (fun h => h2 (Fin.succ_injective _ h)) hq₁ hq₂ he1 he2
          exact ⟨Fin.succ_injective _ hj, hq⟩)
        (fun j => hKdisj_cl j.succ) (fun j => hW_disj_K j.succ) (fun j => hW_disj_L j.succ)
    refine ⟨Fin.cons t0 t_tail, Fin.cons s0 s_tail, A', S_thin0 ∪ S_tail, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, hA'_finDP⟩
    · exact Fin.cases ⟨ht0, ht0_le, hs0, hs0_le⟩ hts_t
    · refine union_subset (hS0_sub.trans (Set.subset_iUnion (fun i : Fin (n + 1) =>
        (W i).Ψ_W '' Metric.thickening (W i).r_W parabLens4D) 0)) ?_
      exact hSt_sub.trans fun _ hx => by
        rcases Set.mem_iUnion.mp hx with ⟨j, hj⟩
        exact Set.mem_iUnion.mpr ⟨j.succ, hj⟩
    · exact (hS0_disjL.mono_right subset_union_left).union_left hSt_disj
    · exact fun p hp => (hA'_half p hp).trans (hA1_half p hp)
    · intro x hx
      have hnot_tail : ∀ j : Fin n, x.1 ∉ φ_A j.succ '' {p : Euc 2 | |p 0| ≤ t_tail j ∧ |p 1| ≤ s_tail j} :=
        fun j => hx j.succ
      exact (hA'_out x hnot_tail).trans (hA1_out x (hx 0))
    · intro i
      cases i using Fin.cases with
      | zero =>
        intro x hx
        have hnot_tail : ∀ j : Fin n, x.1 ∉ φ_A j.succ '' {p : Euc 2 | |p 0| ≤ t_tail j ∧ |p 1| ≤ s_tail j} := fun j hmem => by
          have hsub : {p : Euc 2 | |p 0| ≤ t_tail j ∧ |p 1| ≤ s_tail j} ⊆
              {p : Euc 2 | |p 0| ≤ δ_s j.succ ∧ |p 1| ≤ 1 + δ_s j.succ} :=
            fun _ hp => ⟨hp.1.trans (hts_t j).2.1, hp.2.trans (hts_t j).2.2.2⟩
          exact Set.disjoint_left.mp (hPG0_disj_succ j) hx (Set.image_mono hsub hmem)
        rw [hA'_out x hnot_tail]
        exact hA1_clear x hx
      | succ j => exact hA'_in j
    · exact hA'_rng.trans (union_subset (hA1_rng.trans (union_subset_union_right _ subset_union_left))
        (subset_union_right.trans subset_union_right))
    · exact hA'_open.trans (union_subset (hA1_open.trans (union_subset_union_right _ subset_union_left))
        (subset_union_right.trans subset_union_right))

end SequentialCapMove

#print axioms v6attack_cancel_cap_patch_seq

end Poincare4DModern.Core
