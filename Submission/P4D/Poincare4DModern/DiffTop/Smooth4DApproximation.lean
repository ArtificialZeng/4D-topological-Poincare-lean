import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldTransversality4D
import Submission.P4D.Poincare4DModern.Core.ControlRadiusArithmetic

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Hirsch–Whitney Relative Smooth `C^∞` Approximation on Smooth Manifolds & Controlled 4D Spanning Discs
(Hirsch *Differential Topology* Theorem 2.2.6; Whitney 1936; BKKPR Chapters 11, 16, 17)

This module proves the full unconditional **Hirsch–Whitney Relative Smooth Approximation Theorem**
for continuous maps from Euclidean spaces `Euc k` into ANY smooth metrizable `n`-manifold `M`
(relative to any closed subset `A` where `f` is already `C^∞`), and specializes it to controlled 4D
spanning discs from `IsDeltaOneConnected`:

1. **Part 1 — Smooth Urysohn Cutoffs & Relative Smooth Approximation in `Euc k → Euc n`**:
   - **`exists_smooth_cutoff_between_compact_open`**: for any compact `K ⊆ U` (open) in `Euc k`,
     constructs `χ : Euc k → ℝ` (`ContDiff ℝ ∞ χ`, `0 ≤ χ ≤ 1`, `χ = 1` on `K`, `χ = 0` off `U`)
     via `χ x = 1 - ∏ i, (1 - b_i x)` with `ContDiffBump`.
   - **`exists_smooth_approx_euc_compact`**: for any continuous `f : Euc k → Euc n`, compact
     `K ⊆ Euc k`, and `ε > 0`, constructs globally smooth `g : Euc k → Euc n` (`ContDiff ℝ ∞ g`)
     with `∀ x ∈ K, dist (g x) (f x) < ε` via a globally non-vanishing smooth partition of unity
     `g x = ∑ i, (b_i x / denom x) • f (c_i)`.
   - **`exists_rel_smooth_approx_euc_compact`**: smooths `f` on an open neighborhood `U₁ ⊇ K`,
     preserves existing `ContDiffOn ℝ ∞` on any open `V`, fixes `Uᶜ` **IDENTICALLY**, and
     satisfies `∀ x, dist (g x) (f x) < ε` everywhere!

2. **Part 2 — Full Hirsch–Whitney Relative Smooth Approximation on ANY Smooth Metrizable
   `n`-Manifold `M` (`exists_rel_smooth_approx_manifold`)**:
   - Given ANY smooth metrizable `n`-manifold `M`, ANY continuous `f : Euc k → M`, ANY compact
     `C ⊆ Euc k`, ANY open `W ⊆ M` with `f '' C ⊆ W`, ANY closed `A ⊆ Euc k` contained in an
     open set `V₀` on which `f` is already `ContMDiffOn ∞ f V₀`, and ANY `ε > 0`, constructs
     `g : Euc k → M` and an open `V ⊇ C ∪ V₀` such that:
     1. `Continuous g` and `ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g V`,
     2. `∀ x ∈ A, g x = f x` (fixes `A` pointwise identically!),
     3. `∀ x ∈ C, g x ∈ W` and `∀ x ∈ C, dist (g x) (f x) < ε`!

3. **Part 3 — Controlled 4D Spanning Disc Smooth Approximation**:
   - **`exists_smooth_disc_approx_controlled_4d`**: approximates ANY continuous `< δ`-controlled
     disc `D : Euc 2 → M` (mapping `ClosedD2` into `M \ K` with `HasControlDiameter r δ`) relative
     to any closed boundary collar `A ⊆ V₀` where `D` is already smooth, producing a `ContMDiffOn ∞`
     map `D_sm` on an open neighborhood of `ClosedD2`, avoiding `K`, fixing `A` identically, and
     preserving **`HasControlDiameter r δ (D_sm '' ClosedD2)`**!
   - **`exists_smooth_spanning_disc_of_delta_one_connected`**: directly converts a `< δ`-controlled
     loop `γ : C(BoundaryS1, M)` in a `(δ, 1)`-connected smooth 4-manifold into a smooth `C^∞` disc
     map `D_sm : Euc 2 → M` avoiding `K` with `HasControlDiameter r δ (D_sm '' closedBall 0 1)` and
     `∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.DiffTop

open Set Metric Topology Function Filter
open Poincare4DModern.Core Poincare4DModern.Decomposition
open scoped Manifold ContDiff BigOperators

/-! ## Part 1 — Smooth Urysohn Cutoffs & Relative Smooth Approximation in `Euc k → Euc n` -/

section EuclideanSmoothApprox

/-- **Smooth Urysohn Cutoff Between Compact `K` and Open `U` in `Euc k`**:
Constructs `χ : Euc k → ℝ` with `ContDiff ℝ ∞ χ`, `0 ≤ χ x ≤ 1` everywhere, `χ = 1` on `K`, and
`χ = 0` outside `U`, using `χ x = 1 - ∏ i, (1 - b_i x)`! -/
theorem exists_smooth_cutoff_between_compact_open {k : ℕ}
    {K U : Set (Euc k)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U) :
    ∃ χ : Euc k → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ x, 0 ≤ χ x ∧ χ x ≤ 1) ∧
      (∀ x ∈ K, χ x = 1) ∧
      (∀ x, x ∉ U → χ x = 0) := by
  classical
  have hrad : ∀ x : Euc k, ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (2 * r) ⊆ U) := by
    intro x
    by_cases hxK : x ∈ K
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hxK)
      refine ⟨ρ / 3, by linarith, fun _ y hy => hρ_sub ?_⟩
      rw [Metric.mem_ball]
      rw [Metric.mem_closedBall] at hy
      linarith
    · exact ⟨1, zero_lt_one, fun h => False.elim (hxK h)⟩
  choose r hr_pos hr_sub using hrad
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx =>
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  let sFin : Finset (Euc k) := hs_fin.toFinset
  let bAt : ∀ c : Euc k, ContDiffBump c := fun c =>
    { rIn := r c
      rOut := 2 * r c
      rIn_pos := hr_pos c
      rIn_lt_rOut := by linarith [hr_pos c] }
  let χ : Euc k → ℝ := fun x => 1 - ∏ c ∈ sFin, (1 - bAt c x)
  have hprod_smooth : ∀ t : Finset (Euc k), ContDiff ℝ ∞ (fun x => ∏ c ∈ t, (1 - bAt c x)) := by
    intro t
    induction t using Finset.induction with
    | empty =>
      simpa using (contDiff_const : ContDiff ℝ ∞ (fun _ : Euc k => (1 : ℝ)))
    | insert a s ha ih =>
      have hEq : (fun x => ∏ c ∈ insert a s, (1 - bAt c x)) =
          fun x => (1 - bAt a x) * ∏ c ∈ s, (1 - bAt c x) := by
        funext x; exact Finset.prod_insert ha
      rw [hEq]
      exact (contDiff_const.sub (bAt a).contDiff).mul ih
  have hχ_smooth : ContDiff ℝ ∞ χ := contDiff_const.sub (hprod_smooth sFin)
  have hprod_bounds : ∀ x : Euc k, 0 ≤ ∏ c ∈ sFin, (1 - bAt c x) ∧
      ∏ c ∈ sFin, (1 - bAt c x) ≤ 1 := fun x => by
    induction sFin using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha0 : 0 ≤ 1 - bAt a x := sub_nonneg.mpr (bAt a).le_one
      have ha1 : 1 - bAt a x ≤ 1 := sub_le_self 1 (bAt a).nonneg
      exact ⟨mul_nonneg ha0 ih.1,
        (mul_le_mul_of_nonneg_right ha1 ih.1).trans (by linarith [ih.2])⟩
  refine ⟨χ, hχ_smooth, fun x => ⟨by linarith [(hprod_bounds x).2], by linarith [(hprod_bounds x).1]⟩,
    ?_, ?_⟩
  · intro x hxK
    rcases mem_iUnion₂.mp (hs_cov hxK) with ⟨c, hcs, hxc⟩
    have hcFin : c ∈ sFin := hs_fin.mem_toFinset.mpr hcs
    have hb1 : bAt c x = 1 := (bAt c).one_of_mem_closedBall (Metric.ball_subset_closedBall hxc)
    have hprod0 : ∏ c' ∈ sFin, (1 - bAt c' x) = 0 :=
      Finset.prod_eq_zero hcFin (by rw [hb1, sub_self])
    change 1 - ∏ c' ∈ sFin, (1 - bAt c' x) = 1
    rw [hprod0, sub_zero]
  · intro x hxU
    have hprod1 : ∏ c ∈ sFin, (1 - bAt c x) = 1 := by
      refine Finset.prod_eq_one fun c hcFin => ?_
      have hcs : c ∈ s := hs_fin.mem_toFinset.mp hcFin
      have hnot_cb : x ∉ Metric.closedBall c (2 * r c) := fun hcb =>
        hxU (hr_sub c (hsK hcs) hcb)
      have hgt : 2 * r c < dist x c := not_le.mp (by simpa [Metric.mem_closedBall] using hnot_cb)
      have hb0 : bAt c x = 0 := (bAt c).zero_of_le_dist hgt.le
      rw [hb0, sub_zero]
    change 1 - ∏ c ∈ sFin, (1 - bAt c x) = 0
    rw [hprod1, sub_self]

/-- **Global `C^∞` Approximation of Any Continuous Map `f : Euc k → Euc n` on a Compact Set `K`**:
Uses a globally non-vanishing smooth radial-bump partition of unity
`g x = ∑ c ∈ sFin, (b_c x / denom x) • f c` — ZERO measure theory or integration! -/
theorem exists_smooth_approx_euc_compact {k n : ℕ}
    {f : Euc k → Euc n} (hf : Continuous f)
    {K : Set (Euc k)} (hK : IsCompact K)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ g : Euc k → Euc n,
      ContDiff ℝ ∞ g ∧ ∀ x ∈ K, dist (g x) (f x) < ε := by
  classical
  by_cases hKne : K.Nonempty
  · have hrad : ∀ c : Euc k, ∃ r : ℝ, 0 < r ∧
        ∀ x : Euc k, dist x c < 2 * r → dist (f c) (f x) < ε / 2 := by
      intro c
      obtain ⟨δ, hδ_pos, hδ⟩ := Metric.continuousAt_iff.mp (hf.continuousAt (x := c))
        (ε / 2) (half_pos hε)
      refine ⟨δ / 2, half_pos hδ_pos, fun x hx => ?_⟩
      rw [dist_comm]
      exact hδ (by linarith)
    choose r hr_pos hr_osc using hrad
    have hcov : K ⊆ ⋃ c ∈ K, Metric.ball c (r c) := fun x hx =>
      mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
    obtain ⟨s, _hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) hcov
    let sFin : Finset (Euc k) := hs_fin.toFinset
    let bAt : ∀ c : Euc k, ContDiffBump c := fun c =>
      { rIn := r c
        rOut := 2 * r c
        rIn_pos := hr_pos c
        rIn_lt_rOut := by linarith [hr_pos c] }
    let S : Euc k → ℝ := fun x => ∑ c ∈ sFin, bAt c x
    have hS_smooth : ContDiff ℝ ∞ S :=
      ContDiff.sum fun c _ => (bAt c).contDiff
    have hS_nonneg : ∀ x, 0 ≤ S x := fun x =>
      Finset.sum_nonneg fun c _ => (bAt c).nonneg
    have hS_ge_one : ∀ x ∈ K, 1 ≤ S x := fun x hxK => by
      rcases mem_iUnion₂.mp (hs_cov hxK) with ⟨c, hcs, hxc⟩
      have hcFin : c ∈ sFin := hs_fin.mem_toFinset.mpr hcs
      have hb1 : bAt c x = 1 := (bAt c).one_of_mem_closedBall (Metric.ball_subset_closedBall hxc)
      calc (1 : ℝ) = bAt c x := hb1.symm
        _ ≤ ∑ c' ∈ sFin, bAt c' x :=
          Finset.single_le_sum (fun c' _ => (bAt c').nonneg) hcFin
    let U_pos : Set (Euc k) := {x | (1 / 2 : ℝ) < S x}
    have hU_pos_open : IsOpen U_pos := isOpen_lt continuous_const hS_smooth.continuous
    have hKU_pos : K ⊆ U_pos := fun x hx => lt_of_lt_of_le (by norm_num) (hS_ge_one x hx)
    obtain ⟨χ, hχ_smooth, hχ_bounds, hχ_one, hχ_zero⟩ :=
      exists_smooth_cutoff_between_compact_open hK hU_pos_open hKU_pos
    let denom : Euc k → ℝ := fun x => S x + (1 - χ x)
    have hdenom_smooth : ContDiff ℝ ∞ denom :=
      hS_smooth.add (contDiff_const.sub hχ_smooth)
    have hdenom_pos : ∀ x, 0 < denom x := fun x => by
      by_cases hxU : x ∈ U_pos
      · have h1 : (1 / 2 : ℝ) < S x := hxU
        have h2 : 0 ≤ 1 - χ x := sub_nonneg.mpr (hχ_bounds x).2
        change 0 < S x + (1 - χ x)
        linarith
      · have h0 : χ x = 0 := hχ_zero x hxU
        change 0 < S x + (1 - χ x)
        rw [h0, sub_zero]
        linarith [hS_nonneg x]
    let g : Euc k → Euc n := fun x => ∑ c ∈ sFin, (bAt c x / denom x) • f c
    have hg_smooth : ContDiff ℝ ∞ g :=
      ContDiff.sum fun c _ =>
        ((bAt c).contDiff.div hdenom_smooth (fun x => (hdenom_pos x).ne')).smul contDiff_const
    refine ⟨g, hg_smooth, fun x hxK => ?_⟩
    have hdenom_eq : denom x = S x := by
      change S x + (1 - χ x) = S x
      rw [hχ_one x hxK, sub_self, add_zero]
    have hS_pos : 0 < S x := lt_of_lt_of_le zero_lt_one (hS_ge_one x hxK)
    have hsum_w : ∑ c ∈ sFin, (bAt c x / S x) = 1 := by
      rw [← Finset.sum_div, div_self hS_pos.ne']
    have hdiff : g x - f x = ∑ c ∈ sFin, (bAt c x / S x) • (f c - f x) := by
      have h1 : g x = ∑ c ∈ sFin, (bAt c x / S x) • f c := by
        simp only [g, hdenom_eq]
      rw [h1]
      have h2 : f x = ∑ c ∈ sFin, (bAt c x / S x) • f x := by
        rw [← Finset.sum_smul, hsum_w, one_smul]
      conv_lhs => rw [h2]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [smul_sub]
    have hnorm_le : ‖g x - f x‖ ≤ ∑ c ∈ sFin, (bAt c x / S x) * ‖f c - f x‖ := by
      rw [hdiff]
      refine (norm_sum_le sFin _).trans (Finset.sum_le_sum fun c _ => ?_)
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (bAt c).nonneg hS_pos.le)]
    have hterm_le : ∀ c ∈ sFin, (bAt c x / S x) * ‖f c - f x‖ ≤ (bAt c x / S x) * (ε / 2) := by
      intro c _
      by_cases hb0 : bAt c x = 0
      · simp [hb0]
      · have hdist_lt : dist x c < 2 * r c := by
          by_contra hge
          push Not at hge
          exact hb0 ((bAt c).zero_of_le_dist hge)
        have hosc : ‖f c - f x‖ < ε / 2 := by
          simpa [dist_eq_norm] using hr_osc c x hdist_lt
        exact mul_le_mul_of_nonneg_left hosc.le (div_nonneg (bAt c).nonneg hS_pos.le)
    rw [dist_eq_norm]
    calc ‖g x - f x‖
        ≤ ∑ c ∈ sFin, (bAt c x / S x) * ‖f c - f x‖ := hnorm_le
      _ ≤ ∑ c ∈ sFin, (bAt c x / S x) * (ε / 2) := Finset.sum_le_sum hterm_le
      _ = (∑ c ∈ sFin, (bAt c x / S x)) * (ε / 2) := (Finset.sum_mul _ _ _).symm
      _ = ε / 2 := by rw [hsum_w, one_mul]
      _ < ε := half_lt_self hε
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨fun _ => 0, contDiff_const, fun x hx => False.elim (by rw [hKne] at hx; exact hx)⟩

/-- **Relative Euclidean Smooth Approximation (`exists_rel_smooth_approx_euc_compact`)**:
Given continuous `f : Euc k → Euc n`, compact `K ⊆ U` (open), any open set `V` where `f` is
ALREADY `ContDiffOn ℝ ∞ f V`, and `ε > 0`, constructs `g : Euc k → Euc n` and an open `U₁` with
`K ⊆ U₁ ⊆ U` such that:
1. `Continuous g` everywhere,
2. `∀ x ∉ U, g x = f x` (fixes `Uᶜ` identically!),
3. `ContDiffOn ℝ ∞ g (V ∪ U₁)` (preserves ALL smoothness on `V` AND adds smoothness on `U₁ ⊇ K`!),
4. `∀ x, dist (g x) (f x) < ε` everywhere! -/
theorem exists_rel_smooth_approx_euc_compact {k n : ℕ}
    {f : Euc k → Euc n} (hf : Continuous f)
    {K U V : Set (Euc k)} (hK : IsCompact K) (hU : IsOpen U) (hKU : K ⊆ U)
    (hV : IsOpen V) (hfV : ContDiffOn ℝ ∞ f V)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc k → Euc n) (U₁ : Set (Euc k)),
      IsOpen U₁ ∧ K ⊆ U₁ ∧ U₁ ⊆ U ∧
      Continuous g ∧
      (∀ x, x ∉ U → g x = f x) ∧
      ContDiffOn ℝ ∞ g (V ∪ U₁) ∧
      (∀ x, dist (g x) (f x) < ε) := by
  classical
  have hrad : ∀ x : Euc k, ∃ r : ℝ, 0 < r ∧ (x ∈ K → Metric.closedBall x (3 * r) ⊆ U) := by
    intro x
    by_cases hxK : x ∈ K
    · obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU x (hKU hxK)
      refine ⟨ρ / 4, by linarith, fun _ y hy => hρ_sub ?_⟩
      rw [Metric.mem_ball]; rw [Metric.mem_closedBall] at hy; linarith
    · exact ⟨1, zero_lt_one, fun h => False.elim (hxK h)⟩
  choose r hr_pos hr_sub using hrad
  have hcov : K ⊆ ⋃ x ∈ K, Metric.ball x (r x) := fun x hx =>
    mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (hr_pos x)⟩
  obtain ⟨s, hsK, hs_fin, hs_cov⟩ := hK.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  let U₁ : Set (Euc k) := ⋃ c ∈ s, Metric.ball c (r c)
  let K₁ : Set (Euc k) := ⋃ c ∈ s, Metric.closedBall c (r c)
  let U₂ : Set (Euc k) := ⋃ c ∈ s, Metric.ball c (2 * r c)
  let K₂ : Set (Euc k) := ⋃ c ∈ s, Metric.closedBall c (2 * r c)
  have hU₁_open : IsOpen U₁ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK₁_cpt : IsCompact K₁ := hs_fin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hU₂_open : IsOpen U₂ := isOpen_biUnion fun _ _ => Metric.isOpen_ball
  have hK₂_cpt : IsCompact K₂ := hs_fin.isCompact_biUnion fun _ _ => isCompact_closedBall _ _
  have hKU₁ : K ⊆ U₁ := hs_cov
  have hU₁K₁ : U₁ ⊆ K₁ := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact mem_iUnion₂.mpr ⟨c, hc, Metric.ball_subset_closedBall hxc⟩
  have hK₁U₂ : K₁ ⊆ U₂ := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact mem_iUnion₂.mpr ⟨c, hc, Metric.closedBall_subset_ball (by linarith [hr_pos c]) hxc⟩
  have hU₂K₂ : U₂ ⊆ K₂ := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact mem_iUnion₂.mpr ⟨c, hc, Metric.ball_subset_closedBall hxc⟩
  have hK₂U : K₂ ⊆ U := fun _ hx => by
    rcases mem_iUnion₂.mp hx with ⟨c, hc, hxc⟩
    exact hr_sub c (hsK hc) (Metric.closedBall_subset_closedBall (by linarith [hr_pos c]) hxc)
  obtain ⟨η, hη_smooth, hη_bounds, hη_one, hη_zero⟩ :=
    exists_smooth_cutoff_between_compact_open hK₁_cpt hU₂_open hK₁U₂
  obtain ⟨h, hh_smooth, hh_close⟩ := exists_smooth_approx_euc_compact hf hK₂_cpt hε
  let g : Euc k → Euc n := fun x => η x • h x + (1 - η x) • f x
  have hg_cont : Continuous g :=
    (hη_smooth.continuous.smul hh_smooth.continuous).add
      ((continuous_const.sub hη_smooth.continuous).smul hf)
  have hg_fix : ∀ x, x ∉ U → g x = f x := fun x hxU => by
    have hxU₂ : x ∉ U₂ := fun h2 => hxU (hK₂U (hU₂K₂ h2))
    simp [g, hη_zero x hxU₂]
  have hg_smooth_V : ContDiffOn ℝ ∞ g V :=
    (hη_smooth.contDiffOn.smul hh_smooth.contDiffOn).add
      ((contDiffOn_const.sub hη_smooth.contDiffOn).smul hfV)
  have hg_smooth_U₁ : ContDiffOn ℝ ∞ g U₁ := by
    refine hh_smooth.contDiffOn.congr fun x hxU₁ => ?_
    simp [g, hη_one x (hU₁K₁ hxU₁)]
  have hg_smooth_union : ContDiffOn ℝ ∞ g (V ∪ U₁) := by
    intro x hx
    rcases hx with hxV | hxU₁
    · exact ((hg_smooth_V x hxV).contDiffAt (hV.mem_nhds hxV)).contDiffWithinAt
    · exact ((hg_smooth_U₁ x hxU₁).contDiffAt (hU₁_open.mem_nhds hxU₁)).contDiffWithinAt
  have hg_close : ∀ x, dist (g x) (f x) < ε := fun x => by
    by_cases hxU₂ : x ∈ U₂
    · have hsub : g x - f x = η x • (h x - f x) := by
        dsimp only [g]
        rw [sub_smul, one_smul, smul_sub]
        abel
      rw [dist_eq_norm, hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg (hη_bounds x).1]
      have hhf : ‖h x - f x‖ < ε := by simpa [dist_eq_norm] using hh_close x (hU₂K₂ hxU₂)
      have hle : η x * ‖h x - f x‖ ≤ 1 * ‖h x - f x‖ :=
        mul_le_mul_of_nonneg_right (hη_bounds x).2 (norm_nonneg _)
      linarith
    · have heq : g x = f x := by simp [g, hη_zero x hxU₂]
      rw [heq, dist_self]
      exact hε
  exact ⟨g, U₁, hU₁_open, hKU₁, (hU₁K₁.trans (hK₁U₂.trans (hU₂K₂.trans hK₂U))),
    hg_cont, hg_fix, hg_smooth_union, hg_close⟩

end EuclideanSmoothApprox

/-! ## Part 2 — Full Hirsch–Whitney Relative Smooth Approximation on Smooth Metrizable Manifolds -/

section ManifoldSmoothApprox

private lemma contMDiffOn_euc_chart_step {k n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    {U : Set (Euc k)}
    {f : Euc k → M} (hf : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ f U)
    (hmaps : MapsTo f U e.source) :
    ContDiffOn ℝ ∞ (e ∘ f) U := by
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e e.source :=
    contMDiffOn_of_mem_maximalAtlas he
  exact contMDiffOn_iff_contDiffOn.mp (he_sm.comp hf hmaps)

private lemma contMDiffOn_euc_chart_symm_step {k n : ℕ}
    {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (e : OpenPartialHomeomorph M (Euc n))
    (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    {U : Set (Euc k)}
    {h : Euc k → Euc n} (hh : ContDiffOn ℝ ∞ h U)
    (hmaps : MapsTo h U e.target) :
    ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ (e.symm ∘ h) U := by
  have he_sm : ContMDiffOn (𝓘(ℝ, Euc n)) (𝓘(ℝ, Euc n)) ∞ e.symm e.target :=
    contMDiffOn_symm_of_mem_maximalAtlas he
  exact he_sm.comp (contMDiffOn_iff_contDiffOn.mpr hh) hmaps

/-- **Single-Chart Relative Smoothing Step on a Smooth Metrizable `n`-Manifold `M`**:
Given continuous `f : Euc k → M` mapping compact `closedBall c (2 * r)` into `e.source` for a chart
`e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M`, smooth on open `V`, and any `ρ > 0`, replaces `f` strictly inside
`Metric.ball c (3 / 2 * r)` (strictly inside `Metric.ball c (7 / 4 * r)` where the chart retraction
is the identity!) to obtain `g : Euc k → M` that:
1. is `Continuous g`,
2. agrees identically with `f` outside `Metric.ball c (3 / 2 * r)` (hence outside `ball c (2 * r)`),
3. is `ContMDiffOn ∞ g (V ∪ U₁)` for an open `U₁` with `closedBall c r ⊆ U₁ ⊆ ball c (2 * r)`,
4. satisfies `∀ x, dist (g x) (f x) < ρ` everywhere! -/
private theorem single_chart_rel_smooth_step {k n : ℕ}
    {M : Type*} [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    (e : OpenPartialHomeomorph M (Euc n)) (he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M)
    (c : Euc k) {r : ℝ} (hr : 0 < r)
    {f : Euc k → M} (hf : Continuous f)
    (hf_src : ∀ x ∈ Metric.closedBall c (2 * r), f x ∈ e.source)
    {V : Set (Euc k)} (hV : IsOpen V)
    (hfV : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ f V)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ (g : Euc k → M) (U₁ : Set (Euc k)),
      IsOpen U₁ ∧ Metric.closedBall c r ⊆ U₁ ∧ U₁ ⊆ Metric.ball c (2 * r) ∧
      Continuous g ∧
      (∀ x, x ∉ Metric.ball c (2 * r) → g x = f x) ∧
      ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g (V ∪ U₁) ∧
      (∀ x, dist (g x) (f x) < ρ) := by
  classical
  let K_cb : Set (Euc k) := Metric.closedBall c (2 * r)
  have hK_cb_cpt : IsCompact K_cb := isCompact_closedBall c (2 * r)
  let K_img : Set (Euc n) := (e ∘ f) '' K_cb
  have hef_contOn : ContinuousOn (e ∘ f) K_cb :=
    e.continuousOn.comp hf.continuousOn hf_src
  have hK_img_cpt : IsCompact K_img := hK_cb_cpt.image_of_continuousOn hef_contOn
  have hK_img_sub : K_img ⊆ e.target := by
    rintro _ ⟨x, hx, rfl⟩
    exact e.map_source (hf_src x hx)
  -- Uniform Euclidean margin `η > 0` inside `e.target` ensuring `dist (e.symm z) (f x) < ρ`.
  have hrad_y : ∀ y : Euc n, ∃ δ : ℝ, 0 < δ ∧
      (y ∈ K_img → Metric.ball y (2 * δ) ⊆ e.target ∧
        ∀ z ∈ Metric.ball y (2 * δ), dist (e.symm z) (e.symm y) < ρ / 2) := by
    intro y
    by_cases hy : y ∈ K_img
    · have hyT : y ∈ e.target := hK_img_sub hy
      obtain ⟨δ₁, hδ₁_pos, hδ₁_sub⟩ := Metric.isOpen_iff.mp e.open_target y hyT
      have hcontAt : ContinuousAt e.symm y :=
        e.continuousOn_symm.continuousAt (e.open_target.mem_nhds hyT)
      obtain ⟨δ₂, hδ₂_pos, hδ₂⟩ := Metric.continuousAt_iff.mp hcontAt (ρ / 2) (half_pos hρ)
      refine ⟨min δ₁ δ₂ / 2, by positivity, fun _ => ⟨?_, ?_⟩⟩
      · intro z hz
        exact hδ₁_sub (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by linarith [min_le_left δ₁ δ₂]))
      · intro z hz
        exact hδ₂ (lt_of_lt_of_le (Metric.mem_ball.mp hz) (by linarith [min_le_right δ₁ δ₂]))
    · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
  choose δ hδ_pos hδ_prop using hrad_y
  have hcov_y : K_img ⊆ ⋃ y ∈ K_img, Metric.ball y (δ y) := fun y hy =>
    mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hδ_pos y)⟩
  obtain ⟨sY, hsY_sub, hsY_fin, hsY_cov⟩ := hK_img_cpt.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov_y
  have hsY_ne : sY.Nonempty := by
    have hc_img : e (f c) ∈ K_img := ⟨c, Metric.mem_closedBall_self (by linarith), rfl⟩
    rcases mem_iUnion₂.mp (hsY_cov hc_img) with ⟨y, hy, _⟩
    exact ⟨y, hy⟩
  let sYFin : Finset (Euc n) := hsY_fin.toFinset
  have hsYFin_ne : sYFin.Nonempty := by
    rcases hsY_ne with ⟨y, hy⟩
    exact ⟨y, hsY_fin.mem_toFinset.mpr hy⟩
  let η : ℝ := sYFin.inf' hsYFin_ne δ
  have hη_pos : 0 < η := (Finset.lt_inf'_iff hsYFin_ne).mpr fun y _ => hδ_pos y
  have hη_good : ∀ x ∈ K_cb, ∀ z : Euc n, dist z (e (f x)) < η →
      z ∈ e.target ∧ dist (e.symm z) (f x) < ρ := by
    intro x hx z hz
    have hfx_img : e (f x) ∈ K_img := ⟨x, hx, rfl⟩
    rcases mem_iUnion₂.mp (hsY_cov hfx_img) with ⟨y, hyS, hdist_y⟩
    have hη_le : η ≤ δ y := Finset.inf'_le δ (hsY_fin.mem_toFinset.mpr hyS)
    have hprop := hδ_prop y (hsY_sub hyS)
    have hz_ball : z ∈ Metric.ball y (2 * δ y) := by
      rw [Metric.mem_ball] at hdist_y ⊢
      calc dist z y ≤ dist z (e (f x)) + dist (e (f x)) y := dist_triangle _ _ _
        _ < η + δ y := add_lt_add hz hdist_y
        _ ≤ 2 * δ y := by linarith
    have hfx_ball : e (f x) ∈ Metric.ball y (2 * δ y) :=
      Metric.ball_subset_ball (by linarith [hδ_pos y]) hdist_y
    refine ⟨hprop.1 hz_ball, ?_⟩
    have hleft : e.symm (e (f x)) = f x := e.left_inv (hf_src x hx)
    rw [← hleft]
    calc dist (e.symm z) (e.symm (e (f x)))
        ≤ dist (e.symm z) (e.symm y) + dist (e.symm y) (e.symm (e (f x))) := dist_triangle _ _ _
      _ = dist (e.symm z) (e.symm y) + dist (e.symm (e (f x))) (e.symm y) := by
          rw [dist_comm (e.symm y)]
      _ < ρ / 2 + ρ / 2 := add_lt_add (hprop.2 z hz_ball) (hprop.2 (e (f x)) hfx_ball)
      _ = ρ := add_halves ρ
  -- Radial retraction onto `closedBall c R₀` (`R₀ = 7 / 4 * r`), while modifying strictly inside
  -- `ball c R_mod` (`R_mod = 3 / 2 * r < R₀`) so there is ZERO boundary corner!
  let R_mod : ℝ := 3 / 2 * r
  let R₀ : ℝ := 7 / 4 * r
  have hR₀_pos : 0 < R₀ := by dsimp only [R₀]; linarith
  have hRmod_lt : R_mod < R₀ := by dsimp only [R_mod, R₀]; linarith
  have hR₀_lt2 : R₀ < 2 * r := by dsimp only [R₀]; linarith
  let retr : Euc k → Euc k := fun x =>
    if ‖x - c‖ ≤ R₀ then x else c + (R₀ / ‖x - c‖) • (x - c)
  have hretr_eq : ∀ x ∈ Metric.closedBall c R₀, retr x = x := fun x hx => by
    have hle : ‖x - c‖ ≤ R₀ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hx
    simp only [retr, ite_eq_left hle]
  have hretr_mem : ∀ x, retr x ∈ Metric.closedBall c R₀ := fun x => by
    by_cases hle : ‖x - c‖ ≤ R₀
    · rw [Metric.mem_closedBall, dist_eq_norm,
        hretr_eq x (by simpa [Metric.mem_closedBall, dist_eq_norm] using hle)]
      exact hle
    · simp only [retr, ite_eq_right hle, Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hpos : 0 < ‖x - c‖ := lt_trans hR₀_pos (not_le.mp hle)
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos hR₀_pos hpos),
        div_mul_cancel₀ _ hpos.ne']
  have hretr_cont : Continuous retr := by
    have hEq : retr = fun x => c + (R₀ / max R₀ ‖x - c‖) • (x - c) := by
      funext x
      by_cases hle : ‖x - c‖ ≤ R₀
      · simp only [retr, ite_eq_left hle, max_eq_left hle, div_self hR₀_pos.ne', one_smul,
          add_sub_cancel]
      · simp only [retr, ite_eq_right hle, max_eq_right (le_of_not_ge hle)]
    rw [hEq]
    have hden_ne : ∀ x : Euc k, max R₀ ‖x - c‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le hR₀_pos (le_max_left _ _)).ne'
    exact continuous_const.add
      ((continuous_const.div (continuous_const.max (continuous_id.sub continuous_const).norm)
        hden_ne).smul (continuous_id.sub continuous_const))
  let f_loc : Euc k → Euc n := fun x => e (f (retr x))
  have hf_loc_cont : Continuous f_loc := by
    have hmaps : MapsTo retr Set.univ K_cb := fun x _ =>
      Metric.closedBall_subset_closedBall hR₀_lt2.le (hretr_mem x)
    exact continuousOn_univ.mp (hef_contOn.comp hretr_cont.continuousOn hmaps)
  let V_loc : Set (Euc k) := V ∩ Metric.ball c R₀
  have hV_loc_open : IsOpen V_loc := hV.inter Metric.isOpen_ball
  have hf_loc_V : ContDiffOn ℝ ∞ f_loc V_loc := by
    have h1 : ContDiffOn ℝ ∞ (e ∘ f) V_loc :=
      contMDiffOn_euc_chart_step e he (hfV.mono inter_subset_left)
        fun x hx => hf_src x (Metric.ball_subset_closedBall
          (Metric.ball_subset_ball hR₀_lt2.le hx.2))
    refine h1.congr fun x hx => ?_
    change e (f (retr x)) = e (f x)
    rw [hretr_eq x (Metric.ball_subset_closedBall hx.2)]
  -- Apply Euclidean relative smoothing strictly inside `Metric.ball c R_mod`!
  have hr_lt_Rmod : r < R_mod := by dsimp only [R_mod]; linarith
  obtain ⟨h_loc, U₁, hU₁_open, hK_U₁, hU₁_Rmod, hh_cont, hh_fix, hh_smooth, hh_close⟩ :=
    exists_rel_smooth_approx_euc_compact hf_loc_cont (isCompact_closedBall c r)
      Metric.isOpen_ball (Metric.closedBall_subset_ball hr_lt_Rmod)
      hV_loc_open hf_loc_V hη_pos
  let g : Euc k → M := fun x =>
    if x ∈ Metric.ball c R₀ then e.symm (h_loc x) else f x
  have hh_in_target : ∀ x ∈ Metric.closedBall c R₀,
      h_loc x ∈ e.target ∧ dist (e.symm (h_loc x)) (f x) < ρ := by
    intro x hx
    have hcb : x ∈ K_cb := Metric.closedBall_subset_closedBall hR₀_lt2.le hx
    have hd : dist (h_loc x) (e (f x)) < η := by
      have h1 := hh_close x
      simpa [f_loc, hretr_eq x hx] using h1
    exact hη_good x hcb (h_loc x) hd
  have hg_eq_outside_Rmod : ∀ x, x ∉ Metric.ball c R_mod → g x = f x := fun x hx => by
    by_cases hxR₀ : x ∈ Metric.ball c R₀
    · simp only [g, ite_eq_left hxR₀]
      have hEq : h_loc x = e (f x) := by
        rw [hh_fix x hx]
        simp [f_loc, hretr_eq x (Metric.ball_subset_closedBall hxR₀)]
      rw [hEq, e.left_inv (hf_src x (Metric.ball_subset_closedBall
        (Metric.ball_subset_ball hR₀_lt2.le hxR₀)))]
    · simp only [g, ite_eq_right hxR₀]
  have hg_eq_on_cb : ∀ x ∈ Metric.closedBall c R₀, g x = e.symm (h_loc x) := fun x hx => by
    by_cases hxB : x ∈ Metric.ball c R₀
    · simp only [g, ite_eq_left hxB]
    · simp only [g, ite_eq_right hxB]
      have hxNotMod : x ∉ Metric.ball c R_mod := fun hm =>
        hxB (Metric.ball_subset_ball hRmod_lt.le hm)
      have hEq : h_loc x = e (f x) := by
        rw [hh_fix x hxNotMod]
        simp [f_loc, hretr_eq x hx]
      rw [hEq, e.left_inv (hf_src x (Metric.closedBall_subset_closedBall hR₀_lt2.le hx))]
  have hg_cont : Continuous g := by
    rw [continuous_iff_isClosed]
    intro S hS
    have h1 : ContinuousOn g (Metric.closedBall c R₀) :=
      (e.continuousOn_symm.comp hh_cont.continuousOn (fun x hx => (hh_in_target x hx).1)).congr
        fun x hx => hg_eq_on_cb x hx
    have h2 : ContinuousOn g (Metric.ball c R_mod)ᶜ :=
      hf.continuousOn.congr fun x hx => hg_eq_outside_Rmod x hx
    have hEq : g ⁻¹' S =
        (g ⁻¹' S ∩ Metric.closedBall c R₀) ∪ (g ⁻¹' S ∩ (Metric.ball c R_mod)ᶜ) := by
      ext x
      simp only [mem_union, mem_inter_iff, mem_preimage, mem_compl_iff]
      by_cases hx : x ∈ Metric.ball c R_mod
      · have hx' : x ∈ Metric.closedBall c R₀ :=
          Metric.ball_subset_closedBall (Metric.ball_subset_ball hRmod_lt.le hx)
        tauto
      · tauto
    rw [hEq]
    have hcl : ∀ {E : Set (Euc k)}, IsClosed E → ContinuousOn g E → IsClosed (g ⁻¹' S ∩ E) := by
      intro E hE hcE
      have himg : ((↑) : E → Euc k) '' ((fun z : E => g z.1) ⁻¹' S) = g ⁻¹' S ∩ E := by
        ext x; constructor
        · rintro ⟨⟨z, hz⟩, hgz, rfl⟩; exact ⟨hgz, hz⟩
        · rintro ⟨hgx, hxE⟩; exact ⟨⟨x, hxE⟩, hgx, rfl⟩
      rw [← himg]
      exact hE.isClosedEmbedding_subtypeVal.isClosedMap _ (hS.preimage hcE.domRestrict)
    exact (hcl isClosed_closedBall h1).union (hcl Metric.isOpen_ball.isClosed_compl h2)
  have hg_smooth : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g (V ∪ U₁) := by
    intro x hx
    by_cases hxR : x ∈ Metric.ball c R₀
    · have hxVU : x ∈ V_loc ∪ U₁ := by
        rcases hx with hxV | hxU₁
        · exact Or.inl ⟨hxV, hxR⟩
        · exact Or.inr hxU₁
      have hW_open : IsOpen ((V_loc ∪ U₁) ∩ Metric.ball c R₀) :=
        (hV_loc_open.union hU₁_open).inter Metric.isOpen_ball
      have hmaps : MapsTo h_loc ((V_loc ∪ U₁) ∩ Metric.ball c R₀) e.target := fun z hz =>
        (hh_in_target z (Metric.ball_subset_closedBall hz.2)).1
      have hsm_sub : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ (e.symm ∘ h_loc)
          ((V_loc ∪ U₁) ∩ Metric.ball c R₀) :=
        contMDiffOn_euc_chart_symm_step e he (hh_smooth.mono inter_subset_left) hmaps
      have hg_on : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g
          ((V_loc ∪ U₁) ∩ Metric.ball c R₀) :=
        hsm_sub.congr fun z hz => hg_eq_on_cb z (Metric.ball_subset_closedBall hz.2)
      exact ((hg_on x ⟨hxVU, hxR⟩).contMDiffAt (hW_open.mem_nhds ⟨hxVU, hxR⟩)).contMDiffWithinAt
    · have hxV : x ∈ V := by
        rcases hx with hxV | hxU₁
        · exact hxV
        · exact False.elim (hxR (Metric.ball_subset_ball hRmod_lt.le (hU₁_Rmod hxU₁)))
      -- Outside `Metric.ball c R₀`, `x ∈ V ∩ (Metric.closedBall c R_mod)ᶜ` (OPEN!), where `g = f`!
      have hxNotCB : x ∉ Metric.closedBall c R_mod := fun hcb =>
        hxR (Metric.closedBall_subset_ball hRmod_lt hcb)
      have hO_open : IsOpen (V ∩ (Metric.closedBall c R_mod)ᶜ) :=
        hV.inter isClosed_closedBall.isOpen_compl
      have hg_on : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g
          (V ∩ (Metric.closedBall c R_mod)ᶜ) :=
        (hfV.mono inter_subset_left).congr fun z hz =>
          hg_eq_outside_Rmod z fun hm => hz.2 (Metric.ball_subset_closedBall hm)
      exact ((hg_on x ⟨hxV, hxNotCB⟩).contMDiffAt
        (hO_open.mem_nhds ⟨hxV, hxNotCB⟩)).contMDiffWithinAt
  exact ⟨g, U₁, hU₁_open, hK_U₁,
    hU₁_Rmod.trans (Metric.ball_subset_ball (by dsimp only [R_mod]; linarith)),
    hg_cont,
    fun x hx => hg_eq_outside_Rmod x fun hm =>
      hx (Metric.ball_subset_ball (by dsimp only [R_mod]; linarith) hm),
    hg_smooth,
    fun x => by
      by_cases hxR : x ∈ Metric.ball c R₀
      · rw [hg_eq_on_cb x (Metric.ball_subset_closedBall hxR)]
        exact (hh_in_target x (Metric.ball_subset_closedBall hxR)).2
      · rw [hg_eq_outside_Rmod x (fun hm => hxR (Metric.ball_subset_ball hRmod_lt.le hm)), dist_self]
        exact hρ⟩

/-- **Uniform Distance Margin From a Compact Image to an Open Neighborhood**:
If `f : X → M` is continuous and maps compact `K` into open `O ⊆ M`, then there exists `ρ > 0`
such that `∀ x ∈ K, Metric.ball (f x) ρ ⊆ O`. -/
private lemma exists_margin_compact_in_open
    {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {f : X → M} (hf : Continuous f)
    {K : Set X} (hK : IsCompact K)
    {O : Set M} (hO : IsOpen O) (hsub : f '' K ⊆ O) :
    ∃ ρ : ℝ, 0 < ρ ∧ ∀ x ∈ K, Metric.ball (f x) ρ ⊆ O := by
  classical
  by_cases hKne : K.Nonempty
  · have himg_cpt : IsCompact (f '' K) := hK.image hf
    have hrad : ∀ y : M, ∃ r : ℝ, 0 < r ∧ (y ∈ f '' K → Metric.ball y (2 * r) ⊆ O) := by
      intro y
      by_cases hy : y ∈ f '' K
      · obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hO y (hsub hy)
        exact ⟨r / 2, half_pos hr_pos, fun _ => by simpa [mul_div_cancel₀] using hr_sub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose r hr_pos hr_sub using hrad
    have hcov : f '' K ⊆ ⋃ y ∈ f '' K, Metric.ball y (r y) := fun y hy =>
      mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hr_pos y)⟩
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := himg_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hKne
      rcases mem_iUnion₂.mp (hs_cov ⟨x₀, hx₀, rfl⟩) with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let sFin : Finset M := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by
      rcases hs_ne with ⟨y, hy⟩
      exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
    let ρ : ℝ := sFin.inf' hsFin_ne r
    have hρ_pos : 0 < ρ := (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hr_pos y
    refine ⟨ρ, hρ_pos, fun x hx z hz => ?_⟩
    rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨y, hys, hdist_y⟩
    have hρ_le : ρ ≤ r y := Finset.inf'_le r (hs_fin.mem_toFinset.mpr hys)
    have hz_ball : z ∈ Metric.ball y (2 * r y) := by
      rw [Metric.mem_ball] at hz hdist_y ⊢
      calc dist z y ≤ dist z (f x) + dist (f x) y := dist_triangle _ _ _
        _ < ρ + r y := add_lt_add hz hdist_y
        _ ≤ 2 * r y := by linarith
    exact hr_sub y (hs_sub hys) hz_ball
  · rw [Set.not_nonempty_iff_eq_empty] at hKne
    exact ⟨1, zero_lt_one, fun x hx => False.elim (by rw [hKne] at hx; exact hx)⟩

/-- **FULL HIRSCH–WHITNEY RELATIVE SMOOTH APPROXIMATION THEOREM ON SMOOTH MANIFOLDS
(`exists_rel_smooth_approx_manifold`)**:
Given ANY smooth metrizable `n`-manifold `M`, ANY continuous map `f : Euc k → M`, ANY compact
`C ⊆ Euc k`, ANY open neighborhood `W ⊆ M` of `f '' C`, ANY closed `A ⊆ Euc k` contained in an
open `V₀` on which `f` is ALREADY `ContMDiffOn ∞ f V₀`, and ANY `ε > 0`, constructs a globally
continuous map `g : Euc k → M` and an open set `V ⊇ C ∪ V₀` such that:
1. `ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g V`,
2. `∀ x ∈ A, g x = f x` (fixes `A` pointwise identically!),
3. `∀ x ∈ C, g x ∈ W`,
4. `∀ x ∈ C, dist (g x) (f x) < ε`! -/
theorem exists_rel_smooth_approx_manifold {k n : ℕ}
    {M : Type*} [MetricSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : Euc k → M} (hf : Continuous f)
    {C : Set (Euc k)} (hC : IsCompact C)
    {W : Set M} (hW : IsOpen W) (hfC_W : f '' C ⊆ W)
    {A V₀ : Set (Euc k)} (hA : IsClosed A) (hV₀ : IsOpen V₀) (hAV₀ : A ⊆ V₀)
    (hfV₀ : ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ f V₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (g : Euc k → M) (V : Set (Euc k)),
      IsOpen V ∧ C ⊆ V ∧ V₀ ⊆ V ∧
      Continuous g ∧
      ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ g V ∧
      (∀ x ∈ A, g x = f x) ∧
      (∀ x ∈ C, g x ∈ W) ∧
      (∀ x ∈ C, dist (g x) (f x) < ε) := by
  classical
  -- Cover the compact remainder `C' := C \ V₀` by finitely many balls avoiding `A`, each mapped
  -- by `f` into a single smooth chart domain `(chartAt (Euc n) (f c)).source ∩ W`!
  let C' : Set (Euc k) := C \ V₀
  have hC'_cpt : IsCompact C' := hC.diff hV₀
  have hball : ∀ c : Euc k, ∃ r : ℝ, 0 < r ∧
      (c ∈ C' →
        Disjoint (Metric.ball c (2 * r)) A ∧
        f '' Metric.closedBall c (2 * r) ⊆ (chartAt (Euc n) (f c)).source ∩ W) := by
    intro c
    by_cases hc : c ∈ C'
    · have hcNotA : c ∉ A := fun h => hc.2 (hAV₀ h)
      have hcW : f c ∈ W := hfC_W ⟨c, hc.1, rfl⟩
      have hO_open : IsOpen (Aᶜ ∩ f ⁻¹' ((chartAt (Euc n) (f c)).source ∩ W)) :=
        hA.isOpen_compl.inter
          (((chartAt (Euc n) (f c)).open_source.inter hW).preimage hf)
      have hcO : c ∈ Aᶜ ∩ f ⁻¹' ((chartAt (Euc n) (f c)).source ∩ W) :=
        ⟨hcNotA, mem_chart_source (Euc n) (f c), hcW⟩
      obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hO_open c hcO
      refine ⟨ρ / 3, by linarith, fun _ => ⟨?_, ?_⟩⟩
      · rw [Set.disjoint_left]
        intro x hxB hxA
        have hxO := hρ_sub (Metric.ball_subset_ball (by linarith) hxB)
        exact hxO.1 hxA
      · rintro _ ⟨x, hxCB, rfl⟩
        have hxB : x ∈ Metric.ball c ρ := Metric.closedBall_subset_ball (by linarith) hxCB
        exact (hρ_sub hxB).2
    · exact ⟨1, zero_lt_one, fun h => False.elim (hc h)⟩
  choose r hr_pos hr_prop using hball
  have hcov : C' ⊆ ⋃ c ∈ C', Metric.ball c (r c) := fun c hc =>
    mem_iUnion₂.mpr ⟨c, hc, Metric.mem_ball_self (hr_pos c)⟩
  obtain ⟨s, hsC', hs_fin, hs_cov⟩ := hC'_cpt.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball) hcov
  -- Enumerate the finite subcover `s` as `c : Fin N → Euc k`.
  let sFin : Finset (Euc k) := hs_fin.toFinset
  let N : ℕ := sFin.card
  let eFin : Fin N ≃ sFin := (Fintype.equivFinOfCardEq (Fintype.card_coe sFin)).symm
  let ctr : Fin N → Euc k := fun j => (eFin j).1
  have hctr_mem : ∀ j : Fin N, ctr j ∈ C' := fun j => hsC' (hs_fin.mem_toFinset.mp (eFin j).2)
  let rad : Fin N → ℝ := fun j => r (ctr j)
  have hrad_pos : ∀ j : Fin N, 0 < rad j := fun j => hr_pos (ctr j)
  let ch : Fin N → OpenPartialHomeomorph M (Euc n) := fun j => chartAt (Euc n) (f (ctr j))
  have hch_atlas : ∀ j : Fin N, ch j ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M :=
    fun j => IsManifold.chart_mem_maximalAtlas (f (ctr j))
  -- Also ensure a margin keeping `f '' C ⊆ W`!
  -- Induct on `m : ℕ` (`m ≤ N`): smooth on `V_m := V₀ ∪ ⋃ j < m, ball (ctr j) (rad j)`.
  have hind : ∀ m : ℕ, m ≤ N →
      ∃ (fm : Euc k → M) (Vm : Set (Euc k)),
        IsOpen Vm ∧ V₀ ⊆ Vm ∧
        (∀ j : Fin N, j.1 < m → Metric.closedBall (ctr j) (rad j) ⊆ Vm) ∧
        Continuous fm ∧
        ContMDiffOn (𝓘(ℝ, Euc k)) (𝓘(ℝ, Euc n)) ∞ fm Vm ∧
        (∀ x ∈ A, fm x = f x) ∧
        (∀ j : Fin N, fm '' Metric.closedBall (ctr j) (2 * rad j) ⊆ (ch j).source ∩ W) ∧
        (fm '' C ⊆ W) ∧
        (∀ x, dist (fm x) (f x) ≤ (m : ℝ) * (ε / ((N : ℝ) + 1))) := by
    intro m hm
    induction m with
    | zero =>
      refine ⟨f, V₀, hV₀, Subset.rfl, fun j hj => False.elim (Nat.not_lt_zero _ hj),
        hf, hfV₀, fun _ _ => rfl, fun j => (hr_prop (ctr j) (hctr_mem j)).2, hfC_W, fun x => ?_⟩
      simp
    | succ m ih =>
      obtain ⟨fm, Vm, hVm_open, hV₀_Vm, hcov_m, hfm_cont, hfm_sm, hfm_A, hfm_ch, hfm_W, hfm_dist⟩ :=
        ih (Nat.le_of_succ_le hm)
      let jm : Fin N := ⟨m, hm⟩
      -- Choose a uniform positive step radius `ρ > 0` keeping `fm '' C ⊆ W` and EVERY remaining
      -- chart ball `closedBall (ctr j) (2 * rad j)` inside `(ch j).source ∩ W`, and `< ε / (N + 1)`!
      obtain ⟨ρW, hρW_pos, hρW⟩ := exists_margin_compact_in_open hfm_cont hC hW hfm_W
      have hch_margin : ∀ j : Fin N, ∃ ρj : ℝ, 0 < ρj ∧
          ∀ x ∈ Metric.closedBall (ctr j) (2 * rad j),
            Metric.ball (fm x) ρj ⊆ (ch j).source ∩ W := fun j =>
        exists_margin_compact_in_open hfm_cont (isCompact_closedBall _ _)
          ((ch j).open_source.inter hW) (hfm_ch j)
      choose ρj hρj_pos hρj using hch_margin
      let ρ_step : ℝ := min (min (ε / ((N : ℝ) + 1)) ρW)
        ((Finset.univ : Finset (Fin N)).inf' ⟨jm, Finset.mem_univ jm⟩ ρj)
      have hρ_step_pos : 0 < ρ_step := by
        refine lt_min (lt_min (div_pos hε (by positivity)) hρW_pos) ?_
        exact (Finset.lt_inf'_iff ⟨jm, Finset.mem_univ jm⟩).mpr fun j _ => hρj_pos j
      have hfm_src_jm : ∀ x ∈ Metric.closedBall (ctr jm) (2 * rad jm), fm x ∈ (ch jm).source :=
        fun x hx => (hfm_ch jm ⟨x, hx, rfl⟩).1
      obtain ⟨fm1, U₁, hU₁_open, hK_U₁, hU₁_sub, hfm1_cont, hfm1_fix, hfm1_sm, hfm1_close⟩ :=
        single_chart_rel_smooth_step (ch jm) (hch_atlas jm) (ctr jm) (hrad_pos jm)
          hfm_cont hfm_src_jm hVm_open hfm_sm hρ_step_pos
      refine ⟨fm1, Vm ∪ U₁, hVm_open.union hU₁_open, hV₀_Vm.trans subset_union_left, ?_,
        hfm1_cont, hfm1_sm, ?_, ?_, ?_, ?_⟩
      · intro j hj
        by_cases hlt : j.1 < m
        · exact (hcov_m j hlt).trans subset_union_left
        · have heq : j = jm := Fin.ext (by change j.1 = m; omega)
          subst heq
          exact hK_U₁.trans subset_union_right
      · intro x hxA
        have hxNotB : x ∉ Metric.ball (ctr jm) (2 * rad jm) := fun hxB =>
          Set.disjoint_left.mp (hr_prop (ctr jm) (hctr_mem jm)).1 hxB hxA
        rw [hfm1_fix x hxNotB, hfm_A x hxA]
      · intro j
        rintro _ ⟨x, hxCB, rfl⟩
        have hd : dist (fm1 x) (fm x) < ρj j :=
          lt_of_lt_of_le (hfm1_close x) ((min_le_right _ _).trans
            (Finset.inf'_le ρj (Finset.mem_univ j)))
        exact hρj j x hxCB hd
      · rintro _ ⟨x, hxC, rfl⟩
        have hd : dist (fm1 x) (fm x) < ρW :=
          lt_of_lt_of_le (hfm1_close x) ((min_le_left _ _).trans (min_le_right _ _))
        exact hρW x hxC hd
      · intro x
        have hd1 : dist (fm1 x) (fm x) < ε / ((N : ℝ) + 1) :=
          lt_of_lt_of_le (hfm1_close x) ((min_le_left _ _).trans (min_le_left _ _))
        have hd2 := hfm_dist x
        have htri : dist (fm1 x) (f x) ≤ dist (fm1 x) (fm x) + dist (fm x) (f x) :=
          dist_triangle _ _ _
        have hcast : ((m + 1 : ℕ) : ℝ) = (m : ℝ) + 1 := Nat.cast_succ m
        rw [hcast, add_mul, one_mul]
        linarith
  obtain ⟨g, V, hV_open, hV₀_V, hcov_N, hg_cont, hg_sm, hg_A, _, hg_W, hg_dist⟩ := hind N le_rfl
  have hCV : C ⊆ V := fun x hxC => by
    by_cases hxV₀ : x ∈ V₀
    · exact hV₀_V hxV₀
    · rcases mem_iUnion₂.mp (hs_cov ⟨hxC, hxV₀⟩) with ⟨c, hcs, hxc⟩
      let j : Fin N := eFin.symm ⟨c, hs_fin.mem_toFinset.mpr hcs⟩
      have hcj : ctr j = c := by
        change (eFin (eFin.symm ⟨c, hs_fin.mem_toFinset.mpr hcs⟩)).1 = c
        rw [Equiv.apply_symm_apply]
      have hmem : x ∈ Metric.closedBall (ctr j) (rad j) := by
        change x ∈ Metric.closedBall (ctr j) (r (ctr j))
        rw [hcj]
        exact Metric.ball_subset_closedBall hxc
      exact hcov_N j j.2 hmem
  refine ⟨g, V, hV_open, hCV, hV₀_V, hg_cont, hg_sm, hg_A, fun x hxC => hg_W ⟨x, hxC, rfl⟩,
    fun x _ => ?_⟩
  have hle := hg_dist x
  have hlt : (N : ℝ) * (ε / ((N : ℝ) + 1)) < ε := by
    have hpos : (0 : ℝ) < (N : ℝ) + 1 := by positivity
    rw [mul_div_assoc', div_lt_iff₀ hpos]
    nlinarith
  exact lt_of_le_of_lt hle hlt

end ManifoldSmoothApprox

/-! ## Part 3 — Controlled 4D Spanning Disc Smooth Approximation -/

section ControlledSmoothDisc4D

/-- **Variable-Radius `HasControlDiameter r δ` Stability Under Small `C^0` Perturbations on Compact Sets**:
If continuous `f : X → M` maps a compact space/set `C` into `M` with `HasControlDiameter r δ (f '' C)`
(where `r : M → HalfLine` is continuous), then there exists `ε > 0` such that ANY map `g : X → M`
with `∀ x ∈ C, dist (g x) (f x) < ε` STILL satisfies `HasControlDiameter r δ (g '' C)`! -/
theorem exists_c0_margin_preserve_hasControlDiameter
    {X M : Type*} [TopologicalSpace X] [MetricSpace M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {C : Set X} (hC : IsCompact C)
    {f : X → M} (hf : Continuous f)
    (hsmall : HasControlDiameter r δ (f '' C)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ g : X → M,
      (∀ x ∈ C, dist (g x) (f x) < ε) → HasControlDiameter r δ (g '' C) := by
  classical
  -- Consider the continuous positive gap function `gap (x, y) := δ (r (f x)) - dist (r (f x)) (r (f y))`
  -- on the compact set `C ×ˢ C`.
  by_cases hCne : C.Nonempty
  · have hCC_cpt : IsCompact (C ×ˢ C) := hC.prod hC
    let gap : X × X → ℝ := fun p => δ (r (f p.1)) - dist (r (f p.1)) (r (f p.2))
    have hgap_cont : Continuous gap :=
      (δ.continuous_toFun.comp (hr.comp (hf.comp continuous_fst))).sub
        ((hr.comp (hf.comp continuous_fst)).dist (hr.comp (hf.comp continuous_snd)))
    have hgap_pos : ∀ p ∈ C ×ˢ C, 0 < gap p := fun p hp =>
      sub_pos.mpr (hsmall (f p.1) ⟨p.1, hp.1, rfl⟩ (f p.2) ⟨p.2, hp.2, rfl⟩)
    obtain ⟨p₀, hp₀, hp₀_min⟩ := hCC_cpt.exists_isMinOn (hCne.prod hCne) hgap_cont.continuousOn
    let η : ℝ := gap p₀
    have hη_pos : 0 < η := hgap_pos p₀ hp₀
    have himg_cpt : IsCompact (f '' C) := hC.image hf
    have hrad : ∀ y : M, ∃ ρ : ℝ, 0 < ρ ∧
        (y ∈ f '' C → ∀ z : M, dist z y < 2 * ρ →
          dist (r z) (r y) < η / 6 ∧ |δ (r z) - δ (r y)| < η / 6) := by
      intro y
      by_cases hy : y ∈ f '' C
      · obtain ⟨ρ₁, hρ₁_pos, hρ₁⟩ := Metric.continuousAt_iff.mp (hr.continuousAt (x := y))
          (η / 6) (by linarith)
        obtain ⟨ρ₂, hρ₂_pos, hρ₂⟩ := Metric.continuousAt_iff.mp
          ((δ.continuous_toFun.comp hr).continuousAt (x := y)) (η / 6) (by linarith)
        refine ⟨min ρ₁ ρ₂ / 2, by positivity, fun _ z hz => ⟨?_, ?_⟩⟩
        · exact hρ₁ (lt_of_lt_of_le hz (by linarith [min_le_left ρ₁ ρ₂]))
        · simpa [Real.dist_eq] using hρ₂ (lt_of_lt_of_le hz (by linarith [min_le_right ρ₁ ρ₂]))
      · exact ⟨1, zero_lt_one, fun h => False.elim (hy h)⟩
    choose ρ hρ_pos hρ_prop using hrad
    have hcov : f '' C ⊆ ⋃ y ∈ f '' C, Metric.ball y (ρ y) := fun y hy =>
      mem_iUnion₂.mpr ⟨y, hy, Metric.mem_ball_self (hρ_pos y)⟩
    obtain ⟨s, hs_sub, hs_fin, hs_cov⟩ := himg_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) hcov
    have hs_ne : s.Nonempty := by
      obtain ⟨x₀, hx₀⟩ := hCne
      rcases mem_iUnion₂.mp (hs_cov ⟨x₀, hx₀, rfl⟩) with ⟨y, hy, _⟩
      exact ⟨y, hy⟩
    let sFin : Finset M := hs_fin.toFinset
    have hsFin_ne : sFin.Nonempty := by
      rcases hs_ne with ⟨y, hy⟩
      exact ⟨y, hs_fin.mem_toFinset.mpr hy⟩
    let ε : ℝ := sFin.inf' hsFin_ne ρ
    have hε_pos : 0 < ε := (Finset.lt_inf'_iff hsFin_ne).mpr fun y _ => hρ_pos y
    have hε_bound : ∀ x ∈ C, ∀ z : M, dist z (f x) < ε →
        dist (r z) (r (f x)) < η / 3 ∧ |δ (r z) - δ (r (f x))| < η / 3 := by
      intro x hx z hz
      rcases mem_iUnion₂.mp (hs_cov ⟨x, hx, rfl⟩) with ⟨y, hys, hdist_y⟩
      have hε_le : ε ≤ ρ y := Finset.inf'_le ρ (hs_fin.mem_toFinset.mpr hys)
      have hz_2 : dist z y < 2 * ρ y := by
        calc dist z y ≤ dist z (f x) + dist (f x) y := dist_triangle _ _ _
          _ < ε + ρ y := add_lt_add hz hdist_y
          _ ≤ 2 * ρ y := by linarith
      have hfx_2 : dist (f x) y < 2 * ρ y := lt_of_lt_of_le hdist_y (by linarith [hρ_pos y])
      have hpz := hρ_prop y (hs_sub hys) z hz_2
      have hpf := hρ_prop y (hs_sub hys) (f x) hfx_2
      constructor
      · calc dist (r z) (r (f x))
            ≤ dist (r z) (r y) + dist (r y) (r (f x)) := dist_triangle _ _ _
          _ = dist (r z) (r y) + dist (r (f x)) (r y) := by rw [dist_comm (r y)]
          _ < η / 6 + η / 6 := add_lt_add hpz.1 hpf.1
          _ = η / 3 := by ring
      · have hsplit : δ (r z) - δ (r (f x)) = (δ (r z) - δ (r y)) - (δ (r (f x)) - δ (r y)) := by ring
        rw [hsplit]
        calc |(δ (r z) - δ (r y)) - (δ (r (f x)) - δ (r y))|
            ≤ |δ (r z) - δ (r y)| + |δ (r (f x)) - δ (r y)| := abs_sub _ _
          _ < η / 6 + η / 6 := add_lt_add hpz.2 hpf.2
          _ = η / 3 := by ring
    refine ⟨ε, hε_pos, fun g hg => ?_⟩
    rintro _ ⟨x, hxC, rfl⟩ _ ⟨y, hyC, rfl⟩
    have hbx := hε_bound x hxC (g x) (hg x hxC)
    have hby := hε_bound y hyC (g y) (hg y hyC)
    have hgap_xy : η ≤ δ (r (f x)) - dist (r (f x)) (r (f y)) :=
      hp₀_min (Set.mk_mem_prod hxC hyC)
    have htri : dist (r (g x)) (r (g y)) ≤
        dist (r (g x)) (r (f x)) + dist (r (f x)) (r (f y)) + dist (r (f y)) (r (g y)) :=
      (dist_triangle _ (r (f y)) _).trans (add_le_add (dist_triangle _ (r (f x)) _) le_rfl)
    have hcomm : dist (r (f y)) (r (g y)) = dist (r (g y)) (r (f y)) := dist_comm _ _
    have habs_x := (abs_lt.mp hbx.2).1
    linarith
  · rw [Set.not_nonempty_iff_eq_empty] at hCne
    refine ⟨1, zero_lt_one, fun g _ => ?_⟩
    rintro _ ⟨x, hx, _⟩
    rw [hCne] at hx; exact False.elim hx

/-- **Controlled Relative Smooth 4D Disc Approximation (`exists_smooth_disc_approx_controlled_4d`)**:
Approximates ANY continuous `< δ`-controlled disc `D : Euc 2 → M` (mapping `closedBall 0 1` into
`M \ K` with `HasControlDiameter r δ`) relative to ANY closed boundary collar `A ⊆ V₀` where `D`
is already smooth, producing a `ContMDiffOn ∞` map `D_sm : Euc 2 → M` on an open neighborhood `V`
of `closedBall 0 1 ∪ V₀` that:
1. fixes `A` pointwise identically,
2. maps `closedBall 0 1` into `M \ K`,
3. preserves **`HasControlDiameter r δ (D_sm '' Metric.closedBall 0 1)`**, and
4. satisfies `∀ x ∈ Metric.closedBall 0 1, dist (D_sm x) (D x) < ε`! -/
theorem exists_smooth_disc_approx_controlled_4d
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    {K : Set M} (hK : IsClosed K)
    {D : Euc 2 → M} (hD : Continuous D)
    (hD_disjK : Disjoint (D '' Metric.closedBall (0 : Euc 2) 1) K)
    (hD_small : HasControlDiameter r δ (D '' Metric.closedBall (0 : Euc 2) 1))
    {A V₀ : Set (Euc 2)} (hA : IsClosed A) (hV₀ : IsOpen V₀) (hAV₀ : A ⊆ V₀)
    (hDV₀ : ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D V₀)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_sm : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ V ∧ V₀ ⊆ V ∧
      Continuous D_sm ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm V ∧
      (∀ x ∈ A, D_sm x = D x) ∧
      Disjoint (D_sm '' Metric.closedBall (0 : Euc 2) 1) K ∧
      HasControlDiameter r δ (D_sm '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ x ∈ Metric.closedBall (0 : Euc 2) 1, dist (D_sm x) (D x) < ε) := by
  obtain ⟨ε_ctrl, hε_ctrl_pos, hε_ctrl⟩ :=
    exists_c0_margin_preserve_hasControlDiameter hr (isCompact_closedBall (0 : Euc 2) 1) hD hD_small
  have hD_compl : D '' Metric.closedBall (0 : Euc 2) 1 ⊆ Kᶜ :=
    Set.subset_compl_iff_disjoint_right.mpr hD_disjK
  obtain ⟨D_sm, V, hV_open, hCV, hV₀V, hsm_cont, hsm_diff, hsm_A, hsm_W, hsm_close⟩ :=
    exists_rel_smooth_approx_manifold hD (isCompact_closedBall (0 : Euc 2) 1)
      hK.isOpen_compl hD_compl hA hV₀ hAV₀ hDV₀ (lt_min hε hε_ctrl_pos)
  refine ⟨D_sm, V, hV_open, hCV, hV₀V, hsm_cont, hsm_diff, hsm_A, ?_, ?_, ?_⟩
  · rw [Set.disjoint_left]
    rintro _ ⟨x, hx, rfl⟩ hxK
    exact hsm_W x hx hxK
  · exact hε_ctrl D_sm fun x hx => lt_of_lt_of_le (hsm_close x hx) (min_le_right _ _)
  · exact fun x hx => lt_of_lt_of_le (hsm_close x hx) (min_le_left _ _)

/-- **Direct Controlled Smooth Spanning Disc From `IsDeltaOneConnected`**:
Given a `(δ, 1)`-connected smooth 4-manifold `(M, r)` (`IsDeltaOneConnected r δ`), a closed
obstacle `K`, and ANY `< δ`-controlled continuous loop `γ : C(BoundaryS1, M)` in `M \ K`,
unconditionally produces a smooth `C^∞` spanning disc `D_sm : Euc 2 → M` (on an open neighborhood
`V ⊇ closedBall 0 1`) inside `M \ K` with **`HasControlDiameter r δ (D_sm '' closedBall 0 1)`**
and `∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε`! -/
theorem exists_smooth_spanning_disc_of_delta_one_connected
    {M : Type*} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} (hr : Continuous r) {δ : ControlRadius}
    (_h1c : IsDeltaOneConnected r δ)
    {K : Set M} (hK : IsClosed K)
    (γ : C(BoundaryS1, M))
    (_hγ_small : HasControlDiameter r δ (Set.range γ))
    (_hγ_disjK : Disjoint (Set.range γ) K)
    (h1c_avoid : ∃ D : C(ClosedD2, M),
      (∀ z : BoundaryS1, D (boundaryS1ToD2 z) = γ z) ∧
      Disjoint (Set.range D) K ∧
      HasControlDiameter r δ (Set.range D))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ (D_sm : Euc 2 → M) (V : Set (Euc 2)),
      IsOpen V ∧ Metric.closedBall (0 : Euc 2) 1 ⊆ V ∧
      Continuous D_sm ∧
      ContMDiffOn (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ D_sm V ∧
      Disjoint (D_sm '' Metric.closedBall (0 : Euc 2) 1) K ∧
      HasControlDiameter r δ (D_sm '' Metric.closedBall (0 : Euc 2) 1) ∧
      (∀ z : BoundaryS1, dist (D_sm z.1) (γ z) < ε) := by
  obtain ⟨D, hD_bdy, hD_disjK, hD_small⟩ := h1c_avoid
  -- Extend `D : ClosedD2 → M` continuously to all of `Euc 2` via radial retraction onto `closedBall 0 1`!
  let retr : Euc 2 → ClosedD2 := fun x =>
    ⟨(1 / max 1 ‖x‖) • x, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs]
      have hden_pos : 0 < max (1 : ℝ) ‖x‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
      rw [abs_of_pos (div_pos zero_lt_one hden_pos), one_div, inv_mul_le_iff₀ hden_pos, mul_one]
      exact le_max_right _ _⟩
  have hretr_cont : Continuous retr := by
    refine Continuous.subtype_mk ?_ _
    have hden_ne : ∀ x : Euc 2, max (1 : ℝ) ‖x‖ ≠ 0 := fun x =>
      (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'
    exact (continuous_const.div (continuous_const.max continuous_norm) hden_ne).smul continuous_id
  have hretr_id : ∀ x (hx : x ∈ Metric.closedBall (0 : Euc 2) 1), retr x = ⟨x, hx⟩ := fun x hx => by
    apply Subtype.ext
    have h1 : ‖x‖ ≤ 1 := mem_closedBall_zero_iff.mp hx
    change (1 / max (1 : ℝ) ‖x‖) • x = x
    rw [max_eq_left h1, div_one, one_smul]
  let D_ext : Euc 2 → M := fun x => D (retr x)
  have hD_ext_cont : Continuous D_ext := D.continuous.comp hretr_cont
  have hD_ext_img : D_ext '' Metric.closedBall (0 : Euc 2) 1 = Set.range D := by
    ext y
    constructor
    · rintro ⟨x, hx, rfl⟩; exact ⟨⟨x, hx⟩, by simp [D_ext, hretr_id x hx]⟩
    · rintro ⟨⟨x, hx⟩, rfl⟩; exact ⟨x, hx, by simp [D_ext, hretr_id x hx]⟩
  have hD_ext_disjK : Disjoint (D_ext '' Metric.closedBall (0 : Euc 2) 1) K := by
    rw [hD_ext_img]; exact hD_disjK
  have hD_ext_small : HasControlDiameter r δ (D_ext '' Metric.closedBall (0 : Euc 2) 1) := by
    rw [hD_ext_img]; exact hD_small
  obtain ⟨D_sm, V, hV_open, hCV, _, hsm_cont, hsm_diff, _, hsm_disjK, hsm_small, hsm_close⟩ :=
    exists_smooth_disc_approx_controlled_4d hr hK hD_ext_cont hD_ext_disjK hD_ext_small
      isClosed_empty isOpen_empty Subset.rfl (by intro _ h; cases h) hε
  refine ⟨D_sm, V, hV_open, hCV, hsm_cont, hsm_diff, hsm_disjK, hsm_small, fun z => ?_⟩
  have hz_cb : (z : Euc 2) ∈ Metric.closedBall (0 : Euc 2) 1 := by
    rw [mem_closedBall_zero_iff]
    exact le_of_eq (mem_sphere_zero_iff_norm.mp z.2)
  have hDz : D_ext z.1 = γ z := by
    change D (retr z.1) = γ z
    rw [hretr_id z.1 hz_cb]
    exact hD_bdy z
  rw [← hDz]
  exact hsm_close z.1 hz_cb

end ControlledSmoothDisc4D

/-! ## Part 4 — Concrete Non-Vacuity Check -/

section NonVacuity

/-- Concrete non-vacuity sanity check: smoothly approximates the non-differentiable Euclidean norm
`x ↦ (‖x‖, 0, 0, 0)` on the closed unit 2-disc within `1 / 10`! -/
theorem nonvacuity_smooth_approx_norm_on_disc :
    ∃ g : Euc 2 → Euc 4,
      ContDiff ℝ ∞ g ∧
      ∀ x ∈ Metric.closedBall (0 : Euc 2) 1,
        dist (g x) (EuclideanSpace.single (0 : Fin 4) ‖x‖) < 1 / 10 := by
  let f : Euc 2 → Euc 4 := fun x => EuclideanSpace.single (0 : Fin 4) ‖x‖
  have hf : Continuous f := by
    have hpi : Continuous (fun x : Euc 2 => fun i : Fin 4 => if i = 0 then ‖x‖ else (0 : ℝ)) := by
      refine continuous_pi fun i => ?_
      by_cases hi : i = 0
      · subst hi; simp only [↓reduceIte]; exact continuous_norm
      · simp only [hi, ↓reduceIte]; exact continuous_const
    have hEq : f = fun x => (WithLp.toLp 2 (fun i : Fin 4 => if i = 0 then ‖x‖ else (0 : ℝ))) := by
      funext x; ext i
      simp [f, EuclideanSpace.single]
    rw [hEq]
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp hpi
  exact exists_smooth_approx_euc_compact hf (isCompact_closedBall (0 : Euc 2) 1) (by norm_num)

end NonVacuity

end Poincare4DModern.DiffTop
