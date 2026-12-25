import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.DiscEmbeddingInterface
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.UrysohnsLemma
import Mathlib.Topology.Order.IntermediateValue

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Proper Control Map for Single-End Simply-Connected 5D h-Cobordisms (FQ Lemma 7.7.1)

This module proves **Node N17** of the modern blueprint: Freedman–Quinn (2013) Lemma 7.7.1
specialized to a single-end simply-connected proper h-cobordism `(W; M₀, M₁)` with `M₁ ≃ₜ ℝ⁴`
(which applies verbatim to the verified smooth proper 5D h-cobordism `W = CappedCylinder U`
with `M₁ = U ≃ₜ ℝ⁴` from Rows 1–3).

Given ANY continuous positive control function `δ : [0, ∞) → (0, ∞)`, we construct a continuous
**proper** control map `r : W → [0, ∞)` such that:
1. **Control-grid deformation bound (δ-h-cobordism)**: every track `H₀({x} × I)` and
   `H₁({x} × I)` of the two proper deformation retractions has `r`-diameter `< δ`.
2. **Controlled 1-connectivity over `[0, ∞)` (FQ §5.7 & Lemma 7.7.1)**: EVERY continuous loop
   `γ : S¹ → W` extends to a continuous disc `F : D² → W` such that for every `x ∈ D²`,
   `∃ z ∈ S¹, dist (r (F x)) (r (γ z)) < δ (r (F x))`.

The proof consumes our zero-`sorry` `sphere3_loop_extends` from `DiscEmbeddingInterface.lean`
and Mathlib's `CompactExhaustion` and Urysohn's Lemma (`exists_continuous_zero_one_of_isClosed`).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Poincare4DModern.Core

/-- **Control Grid Lemma**: For every continuous positive `δ : [0, ∞) → (0, ∞)` and gap `k ≥ 1`,
there exists a strictly increasing sequence `t : ℕ → ℝ` with `t 0 = 0`, `t n → ∞`, such that
for all `n` and all `x : HalfLine` with `t n ≤ x.1 ≤ t (n + k)`, we have
`t (n + k) - t n < δ x`. -/
theorem exists_control_grid (δ : ControlRadius) (k : ℕ) (hk : 1 ≤ k) :
    ∃ t : ℕ → ℝ,
      t 0 = 0 ∧
      StrictMono t ∧
      Filter.Tendsto t Filter.atTop Filter.atTop ∧
      ∀ n (x : HalfLine), t n ≤ x.1 → x.1 ≤ t (n + k) → t (n + k) - t n < δ x := by
  -- For each integer `m : ℕ`, let `d m > 0` be the minimum of `δ` on `[m, m + 2]`.
  have hmin : ∀ m : ℕ, ∃ d : ℝ, 0 < d ∧
      ∀ x : HalfLine, (m : ℝ) ≤ x.1 → x.1 ≤ (m : ℝ) + 2 → d ≤ δ x := by
    intro m
    let I : Set HalfLine := {x : HalfLine | (m : ℝ) ≤ x.1 ∧ x.1 ≤ (m : ℝ) + 2}
    have hI_eq : I = Subtype.val ⁻¹' Set.Icc (m : ℝ) ((m : ℝ) + 2) := rfl
    have hI_cpt : IsCompact I := by
      have hsub : IsCompact (Set.Icc (m : ℝ) ((m : ℝ) + 2)) := isCompact_Icc
      have hcl : IsClosed I := isClosed_Icc.preimage continuous_subtype_val
      have hbd : Bornology.IsBounded I := by
        rw [Metric.isBounded_iff_subset_closedBall ⟨(m : ℝ), Nat.cast_nonneg m⟩]
        refine ⟨2, fun x hx => ?_⟩
        rw [mem_closedBall, Subtype.dist_eq, Real.dist_eq, abs_le]
        exact ⟨by linarith [hx.1], by linarith [hx.2]⟩
      -- Closed bounded subset of `HalfLine ⊆ ℝ` is compact:
      have himg : IsCompact ((Subtype.val : HalfLine → ℝ) '' I) := by
        refine hsub.of_isClosed_subset ?_ (fun y hy => by rcases hy with ⟨x, hx, rfl⟩; exact hx)
        have : (Subtype.val : HalfLine → ℝ) '' I = Set.Icc (m : ℝ) ((m : ℝ) + 2) := by
          ext y; constructor
          · rintro ⟨x, hx, rfl⟩; exact hx
          · intro hy; exact ⟨⟨y, le_trans (Nat.cast_nonneg m) hy.1⟩, hy, rfl⟩
        rw [this]; exact isClosed_Icc
      exact ((Topology.IsInducing.subtypeVal (t := {t : ℝ | 0 ≤ t})).isCompact_iff).mpr himg
    have hI_ne : I.Nonempty := ⟨⟨(m : ℝ), Nat.cast_nonneg m⟩, le_rfl, by linarith⟩
    obtain ⟨x₀, hx₀, hle⟩ := hI_cpt.exists_isMinOn hI_ne δ.continuous_toFun.continuousOn
    exact ⟨δ x₀, δ.pos x₀, fun x h1 h2 => hle ⟨h1, h2⟩⟩
  let d : ℕ → ℝ := fun m => (hmin m).choose
  have hd_pos : ∀ m, 0 < d m := fun m => (hmin m).choose_spec.1
  have hd_le : ∀ (m : ℕ) (x : HalfLine), (m : ℝ) ≤ x.1 → x.1 ≤ (m : ℝ) + 2 → d m ≤ δ x :=
    fun m => (hmin m).choose_spec.2
  -- Monotone non-decreasing subdivision counts `N m ≥ max k 1` with `k / N m < d m`.
  let req : ℕ → ℕ := fun m => max k (Nat.floor ((k : ℝ) / d m) + 1)
  let N : ℕ → ℕ := Nat.rec (req 0) (fun m prev => max prev (req (m + 1)))
  have hN_mono : Monotone N := monotone_nat_of_le_succ fun m => le_max_left _ _
  have hN_req : ∀ m, req m ≤ N m := by
    intro m; cases m with
    | zero => exact le_rfl
    | succ m => exact le_max_right _ _
  have hN_ge_k : ∀ m, k ≤ N m := fun m => le_trans (le_max_left _ _) (hN_req m)
  have hN_pos : ∀ m, 0 < N m := fun m => lt_of_lt_of_le (Nat.pos_of_ne_zero (by omega)) (hN_ge_k m)
  have hN_step : ∀ (m : ℕ), (k : ℝ) / (Nat.cast (N m) : ℝ) < d m := by
    intro m
    have h1 : Nat.floor ((k : ℝ) / d m) + 1 ≤ N m := le_trans (le_max_right _ _) (hN_req m)
    have h2 : (k : ℝ) / d m < (Nat.cast (N m) : ℝ) :=
      lt_of_lt_of_le (Nat.lt_floor_add_one _) (by exact_mod_cast h1)
    have hNm : (0 : ℝ) < (Nat.cast (N m) : ℝ) := Nat.cast_pos.mpr (hN_pos m)
    rw [div_lt_iff₀ hNm]
    have h3 := (div_lt_iff₀ (hd_pos m)).mp h2
    linarith
  -- Define `t : ℕ → ℝ` recursively by `t 0 = 0`, `t (n + 1) = t n + 1 / (Nat.cast (N ⌊t n⌋₊) : ℝ)`.
  let t : ℕ → ℝ := Nat.rec 0 (fun _ prev => prev + 1 / (Nat.cast (N (Nat.floor prev)) : ℝ))
  have ht0 : t 0 = 0 := rfl
  have ht_succ : ∀ n, t (n + 1) = t n + 1 / (Nat.cast (N (Nat.floor (t n))) : ℝ) := fun _ => rfl
  have ht_strict : StrictMono t := strictMono_nat_of_lt_succ fun n => by
    rw [ht_succ]
    have : (0 : ℝ) < 1 / (Nat.cast (N (Nat.floor (t n))) : ℝ) :=
      div_pos zero_lt_one (Nat.cast_pos.mpr (hN_pos _))
    linarith
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by
    rw [← ht0]; exact ht_strict.monotone (Nat.zero_le n)
  have ht_step_le : ∀ n j, t (n + j) ≤ t n + (j : ℝ) / (Nat.cast (N (Nat.floor (t n))) : ℝ) := by
    intro n j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [← Nat.add_assoc, ht_succ]
      have hfl : Nat.floor (t n) ≤ Nat.floor (t (n + j)) :=
        Nat.floor_mono (ht_strict.monotone (Nat.le_add_right n j))
      have hNle : (Nat.cast (N (Nat.floor (t n))) : ℝ) ≤ (Nat.cast (N (Nat.floor (t (n + j)))) : ℝ) :=
        Nat.cast_le.mpr (hN_mono hfl)
      have hpos : (0 : ℝ) < (Nat.cast (N (Nat.floor (t n))) : ℝ) := Nat.cast_pos.mpr (hN_pos _)
      have hdiv : 1 / (Nat.cast (N (Nat.floor (t (n + j)))) : ℝ) ≤ 1 / (Nat.cast (N (Nat.floor (t n))) : ℝ) :=
        one_div_le_one_div_of_le hpos hNle
      push_cast
      rw [add_div]
      linarith
  have ht_tendsto : Filter.Tendsto t Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro B
    -- If `t n < max B 0 + 1` for all `n`, then every step is `≥ 1 / N (⌈max B 0 + 1⌉) > 0`, impossible!
    let M : ℕ := Nat.ceil (max B 0) + 1
    have hM_ge : B ≤ (M : ℝ) := by
      have : max B 0 ≤ (Nat.ceil (max B 0) : ℝ) := Nat.le_ceil _
      have : B ≤ max B 0 := le_max_left B 0
      dsimp only [M]; push_cast; linarith
    -- Prove by contradiction that `∃ n, (M : ℝ) ≤ t n`
    have hex : ∃ n, (M : ℝ) ≤ t n := by
      classical
      refine Classical.byContradiction fun h => ?_
      push Not at h
      have hstep_lb : ∀ (n : ℕ), 1 / (Nat.cast (N M) : ℝ) ≤ t (n + 1) - t n := by
        intro n
        rw [ht_succ, add_sub_cancel_left]
        have hfl : Nat.floor (t n) ≤ M := by
          by_contra hgt
          push Not at hgt
          have h1 : (M : ℝ) + 1 ≤ (Nat.floor (t n) : ℝ) := by exact_mod_cast hgt
          have h2 : (Nat.floor (t n) : ℝ) ≤ t n := Nat.floor_le (ht_nonneg n)
          linarith [h n]
        have hpos : (0 : ℝ) < (Nat.cast (N (Nat.floor (t n))) : ℝ) := Nat.cast_pos.mpr (hN_pos _)
        exact one_div_le_one_div_of_le hpos (Nat.cast_le.mpr (hN_mono hfl))
      have hlin : ∀ (n : ℕ), (n : ℝ) / (Nat.cast (N M) : ℝ) ≤ t n := by
        intro n; induction n with
        | zero => simp [ht0]
        | succ n ih =>
          have h1 := hstep_lb n
          push_cast; rw [add_div]; linarith
      let n₀ : ℕ := M * N M
      have hge := hlin n₀
      have hNMpos : (0 : ℝ) < (Nat.cast (N M) : ℝ) := Nat.cast_pos.mpr (hN_pos M)
      have heq : (n₀ : ℝ) / (Nat.cast (N M) : ℝ) = (M : ℝ) := by
        simp only [n₀, Nat.cast_mul]
        exact mul_div_cancel_right₀ (M : ℝ) hNMpos.ne'
      rw [heq] at hge
      exact not_lt.mpr hge (h n₀)
    obtain ⟨n₀, hn₀⟩ := hex
    refine ⟨n₀, fun n hn => le_trans hM_ge (le_trans hn₀ (ht_strict.monotone hn))⟩
  refine ⟨t, ht0, ht_strict, ht_tendsto, ?_⟩
  intro n x hlo hhi
  set m := Nat.floor (t n)
  have hm_le : (m : ℝ) ≤ t n := Nat.floor_le (ht_nonneg n)
  have hm_lt : t n < (m : ℝ) + 1 := Nat.lt_floor_add_one (t n)
  have hstepk := ht_step_le n k
  have hk_div_le1 : (k : ℝ) / (Nat.cast (N m) : ℝ) ≤ 1 := by
    rw [div_le_one (Nat.cast_pos.mpr (hN_pos m))]
    exact_mod_cast hN_ge_k m
  have hx_lo : (m : ℝ) ≤ x.1 := le_trans hm_le hlo
  have hx_hi : x.1 ≤ (m : ℝ) + 2 := by linarith
  have hdx : d m ≤ δ x := hd_le m x hx_lo hx_hi
  have hgap : t (n + k) - t n ≤ (k : ℝ) / (Nat.cast (N m) : ℝ) := by linarith
  exact lt_of_le_of_lt hgap (lt_of_lt_of_le (hN_step m) hdx)

/-- Helper: fill any continuous loop `γ : S¹ → ℝ⁴` staying inside the closed spherical shell
`{u ∈ ℝ⁴ | R_lo ≤ ‖u‖ ≤ R_hi}` (`0 ≤ R_lo`, `R_lo ≤ R_hi`)! -/
lemma euc4_shell_loop_extends (γ : C(BoundaryS1, Euc4)) {R_lo R_hi : ℝ}
    (hlo : ∀ z : BoundaryS1, R_lo ≤ ‖γ z‖) (hhi : ∀ z : BoundaryS1, ‖γ z‖ ≤ R_hi) :
    ∃ G : C(ClosedD2, Euc4),
      (∀ z : BoundaryS1, G (boundaryS1ToD2 z) = γ z) ∧
      (∀ x : ClosedD2, R_lo ≤ ‖G x‖ ∧ ‖G x‖ ≤ R_hi) := by
  by_cases hzero : ∃ z₀ : BoundaryS1, γ z₀ = 0
  · -- `0 ∈ range γ`, so `R_lo ≤ 0`; straight radial cone to `0` keeps `0 ≤ ‖G x‖ ≤ R_hi`!
    obtain ⟨z₀, hz₀⟩ := hzero
    have hRlo_le0 : R_lo ≤ 0 := by have := hlo z₀; rwa [hz₀, norm_zero] at this
    have hRhi_nonneg : 0 ≤ R_hi := le_trans (norm_nonneg _) (hhi z₀)
    let Gfun : ClosedD2 → Euc4 := fun x =>
      if hx : (x : Euc2) = 0 then 0
      else
        let r := ‖(x : Euc2)‖
        let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        r • γ u
    have hGcont : Continuous Gfun := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : (x : Euc2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        let M : ℝ := R_hi + 1
        have hM : 0 < M := by linarith
        refine ⟨ε / M, div_pos hε hM, ?_⟩
        intro y hy
        have hy_norm : ‖(y : Euc2)‖ < ε / M := by
          simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
        have hGx : Gfun x = 0 := by simp [Gfun, hx]
        rw [hGx, dist_zero_right]
        by_cases hy0 : (y : Euc2) = 0
        · simp [Gfun, hy0, hε]
        · simp only [Gfun, hy0, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _)]
          set u : BoundaryS1 := ⟨‖(y : Euc2)‖⁻¹ • (y : Euc2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (norm_pos_iff.mpr hy0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
          have hgu : ‖γ u‖ ≤ M := le_trans (hhi u) (by linarith)
          calc ‖(y : Euc2)‖ * ‖γ u‖ ≤ ‖(y : Euc2)‖ * M :=
                mul_le_mul_of_nonneg_left hgu (norm_nonneg _)
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hy_norm hM
            _ = ε := div_mul_cancel₀ ε hM.ne'
      · let z₁ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
          rw [mem_sphere_zero_iff_norm]; simp⟩
        let uFun : ClosedD2 → BoundaryS1 := fun y =>
          ⟨if h : (y : Euc2) = 0 then z₁.1 else ‖(y : Euc2)‖⁻¹ • (y : Euc2), by
            by_cases h : (y : Euc2) = 0
            · simp [h]
            · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
        let g : ClosedD2 → Euc4 := fun y => ‖(y : Euc2)‖ • γ (uFun y)
        have hopen : IsOpen {y : ClosedD2 | (y : Euc2) ≠ 0} :=
          isOpen_ne.preimage continuous_subtype_val
        have heq : Gfun =ᶠ[𝓝 x] g := by
          filter_upwards [hopen.mem_nhds hx] with y hy; simp [Gfun, g, uFun, hy]
        rw [continuousAt_congr heq]
        have hunit : ContinuousAt uFun x := by
          rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
          exact (((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)).smul
            continuous_subtype_val.continuousAt).congr (by
              filter_upwards [hopen.mem_nhds hx] with y hy; simp [uFun, hy])
        exact continuous_subtype_val.norm.continuousAt.smul (γ.continuous.continuousAt.comp hunit)
    refine ⟨⟨Gfun, hGcont⟩, ?_, ?_⟩
    · intro z
      have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hz0 : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      simp [Gfun, boundaryS1ToD2, hz0, hz1]
    · intro x
      refine ⟨le_trans hRlo_le0 (norm_nonneg _), ?_⟩
      change ‖Gfun x‖ ≤ R_hi
      by_cases hx : (x : Euc2) = 0
      · simp [Gfun, hx, hRhi_nonneg]
      · simp only [Gfun, hx, ↓reduceDIte, norm_smul, Real.norm_eq_abs,
          abs_of_nonneg (norm_nonneg _)]
        set u : BoundaryS1 := ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        calc ‖(x : Euc2)‖ * ‖γ u‖ ≤ 1 * R_hi :=
              mul_le_mul (norm_le_one_of_closedD2 x) (hhi u) (norm_nonneg _) zero_le_one
          _ = R_hi := one_mul _
  · -- `γ z ≠ 0` everywhere: normalize to `S³`, fill via `sphere3_loop_extends`, scale by convex `rad`!
    push Not at hzero
    let γS3 : C(BoundaryS1, Metric.sphere (0 : Euc4) 1) :=
      ⟨fun z => ⟨‖γ z‖⁻¹ • γ z, by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr (hzero z)),
          inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hzero z))]⟩,
       by
         refine Continuous.subtype_mk ?_ _
         exact (γ.continuous.norm.inv₀ fun z => norm_ne_zero_iff.mpr (hzero z)).smul γ.continuous⟩
    obtain ⟨Sfill, hSfill⟩ := sphere3_loop_extends γS3
    let z₁ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by
      rw [mem_sphere_zero_iff_norm]; simp⟩
    let rad : ClosedD2 → ℝ := fun x =>
      if hx : (x : Euc2) = 0 then ‖γ z₁‖
      else
        let r := ‖(x : Euc2)‖
        let u : BoundaryS1 := ⟨r⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        (1 - r) * ‖γ z₁‖ + r * ‖γ u‖
    have hrad_cont : Continuous rad := by
      rw [continuous_iff_continuousAt]
      intro x
      by_cases hx : (x : Euc2) = 0
      · rw [Metric.continuousAt_iff]
        intro ε hε
        let M : ℝ := R_hi + ‖γ z₁‖ + 1
        have hM : 0 < M := by linarith [hhi z₁, norm_nonneg (γ z₁)]
        refine ⟨ε / M, div_pos hε hM, ?_⟩
        intro y hy
        have hy_norm : ‖(y : Euc2)‖ < ε / M := by
          simpa [Subtype.dist_eq, dist_eq_norm, hx] using hy
        have hrx : rad x = ‖γ z₁‖ := by simp [rad, hx]
        rw [hrx]
        by_cases hy0 : (y : Euc2) = 0
        · simp [rad, hy0, hε]
        · simp only [rad, hy0, ↓reduceDIte, Real.dist_eq]
          set u : BoundaryS1 := ⟨‖(y : Euc2)‖⁻¹ • (y : Euc2), by
            rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos (norm_pos_iff.mpr hy0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hy0)]⟩
          have hdiff : ((1 - ‖(y : Euc2)‖) * ‖γ z₁‖ + ‖(y : Euc2)‖ * ‖γ u‖) - ‖γ z₁‖ =
              ‖(y : Euc2)‖ * (‖γ u‖ - ‖γ z₁‖) := by ring
          rw [hdiff, abs_mul, abs_of_nonneg (norm_nonneg _)]
          have hdu : |‖γ u‖ - ‖γ z₁‖| ≤ M := by
            rw [abs_le]
            exact ⟨by linarith [norm_nonneg (γ u), hhi z₁], by linarith [hhi u, norm_nonneg (γ z₁)]⟩
          calc ‖(y : Euc2)‖ * |‖γ u‖ - ‖γ z₁‖|
              ≤ ‖(y : Euc2)‖ * M := mul_le_mul_of_nonneg_left hdu (norm_nonneg _)
            _ < (ε / M) * M := mul_lt_mul_of_pos_right hy_norm hM
            _ = ε := div_mul_cancel₀ ε hM.ne'
      · let uFun : ClosedD2 → BoundaryS1 := fun y =>
          ⟨if h : (y : Euc2) = 0 then z₁.1 else ‖(y : Euc2)‖⁻¹ • (y : Euc2), by
            by_cases h : (y : Euc2) = 0
            · simp [h]
            · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
                abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
        let g : ClosedD2 → ℝ := fun y =>
          (1 - ‖(y : Euc2)‖) * ‖γ z₁‖ + ‖(y : Euc2)‖ * ‖γ (uFun y)‖
        have hopen : IsOpen {y : ClosedD2 | (y : Euc2) ≠ 0} :=
          isOpen_ne.preimage continuous_subtype_val
        have heq : rad =ᶠ[𝓝 x] g := by
          filter_upwards [hopen.mem_nhds hx] with y hy; simp [rad, g, uFun, hy]
        rw [continuousAt_congr heq]
        have hunit : ContinuousAt uFun x := by
          rw [Topology.IsInducing.subtypeVal'.continuousAt_iff]
          exact (((continuous_subtype_val.norm.continuousAt).inv₀ (norm_ne_zero_iff.mpr hx)).smul
            continuous_subtype_val.continuousAt).congr (by
              filter_upwards [hopen.mem_nhds hx] with y hy; simp [uFun, hy])
        exact ((continuousAt_const.sub continuous_subtype_val.norm.continuousAt).mul continuousAt_const).add
          (continuous_subtype_val.norm.continuousAt.mul (γ.continuous.norm.continuousAt.comp hunit))
    have hrad_nonneg : ∀ x : ClosedD2, 0 ≤ rad x := fun x => by
      by_cases hx : (x : Euc2) = 0
      · simp [rad, hx]
      · simp only [rad, hx, ↓reduceDIte]
        exact add_nonneg (mul_nonneg (sub_nonneg.mpr (norm_le_one_of_closedD2 x)) (norm_nonneg _))
          (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    let G : C(ClosedD2, Euc4) :=
      ⟨fun x => rad x • (Sfill x : Euc4),
       hrad_cont.smul (continuous_subtype_val.comp Sfill.continuous)⟩
    refine ⟨G, ?_, ?_⟩
    · intro z
      have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
      have hz0 : (z : Euc2) ≠ 0 := by intro h; rw [h, norm_zero] at hz1; exact zero_ne_one hz1
      have hrad_z : rad (boundaryS1ToD2 z) = ‖γ z‖ := by simp [rad, boundaryS1ToD2, hz0, hz1]
      change rad (boundaryS1ToD2 z) • (Sfill (boundaryS1ToD2 z) : Euc4) = γ z
      rw [hrad_z, hSfill z]
      change ‖γ z‖ • (‖γ z‖⁻¹ • γ z) = γ z
      rw [smul_smul, mul_inv_cancel₀ (norm_ne_zero_iff.mpr (hzero z)), one_smul]
    · intro x
      have hnormG : ‖G x‖ = rad x := by
        change ‖rad x • (Sfill x : Euc4)‖ = rad x
        have hS1 : ‖(Sfill x : Euc4)‖ = 1 := mem_sphere_zero_iff_norm.mp (Sfill x).2
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (hrad_nonneg x), hS1, mul_one]
      rw [hnormG]
      by_cases hx : (x : Euc2) = 0
      · simp only [rad, hx, ↓reduceDIte]; exact ⟨hlo z₁, hhi z₁⟩
      · simp only [rad, hx, ↓reduceDIte]
        set u : BoundaryS1 := ⟨‖(x : Euc2)‖⁻¹ • (x : Euc2), by
          rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (norm_pos_iff.mpr hx), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hx)]⟩
        have hr0 : 0 ≤ ‖(x : Euc2)‖ := norm_nonneg _
        have hr1 : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
        have h1 := hlo z₁; have h2 := hlo u
        have h3 := hhi z₁; have h4 := hhi u
        constructor <;> nlinarith

/-- Input data of a single-end simply-connected proper h-cobordism `(W; M₀, M₁)` with
`M₁ ≃ₜ ℝ⁴` (matching `W = CappedCylinder U` with `M₁ = U ≃ₜ ℝ⁴` from Rows 1–3). -/
structure SingleEndProperHCobordism (W : Type*) [TopologicalSpace W] where
  M₁ : Set W
  isClosed_M₁ : IsClosed M₁
  endHomeo : M₁ ≃ₜ Euc4
  H₀ : C(W × unitInterval, W)
  H₁ : C(W × unitInterval, W)
  H₀_zero : ∀ x : W, H₀ (x, 0) = x
  H₁_zero : ∀ x : W, H₁ (x, 0) = x
  H₁_one_mem : ∀ x : W, H₁ (x, 1) ∈ M₁
  H₀_proper : ∀ K : Set W, IsCompact K → IsCompact (H₀ ⁻¹' K)
  H₁_proper : ∀ K : Set W, IsCompact K → IsCompact (H₁ ⁻¹' K)

/-- **Node N17 (Freedman–Quinn Lemma 7.7.1, 1-end `π₁ = 1` case)**:
For any locally compact, σ-compact, `T2`, `T4` single-end proper h-cobordism `W` with one end
homeomorphic to `ℝ⁴`, and ANY continuous positive control function `δ : [0, ∞) → (0, ∞)`,
there exists a continuous **proper** control map `r : W → [0, ∞)` such that:
1. Both proper deformation retractions `H₀` and `H₁` have `r`-tracks of diameter `< δ`;
2. Every continuous loop `γ : S¹ → W` extends to a continuous disc `F : D² → W` whose `r`-image
   stays everywhere within `δ` of `r '' range γ` (strictly stronger than FQ §5.7 `(δ, 1)`-connectedness). -/
theorem exists_proper_control_map
    {W : Type*} [TopologicalSpace W] [T2Space W] [LocallyCompactSpace W]
    [SigmaCompactSpace W] [NormalSpace W]
    (P : SingleEndProperHCobordism W) (δ : ControlRadius) :
    ∃ r : W → HalfLine,
      Continuous r ∧
      Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₀ (x, s₁))) (r (P.H₀ (x, s₂))) < δ (r (P.H₀ (x, s₁)))) ∧
      (∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (P.H₁ (x, s₁))) (r (P.H₁ (x, s₂))) < δ (r (P.H₁ (x, s₁)))) ∧
      (∀ γ : C(BoundaryS1, W),
        ∃ F : C(ClosedD2, W),
          (∀ z : BoundaryS1, F (boundaryS1ToD2 z) = γ z) ∧
          ∀ x : ClosedD2, ∃ z : BoundaryS1, dist (r (F x)) (r (γ z)) < δ (r (F x))) := by
  -- Step 1: Control grid `t : ℕ → ℝ` with gap `4` so `t (n + 4) - t n < δ x` on `[t n, t (n + 4)]`.
  classical
  obtain ⟨t, ht0, ht_strict, ht_tendsto, ht_gap⟩ := exists_control_grid δ 4 (by norm_num)
  have ht_nonneg : ∀ n, 0 ≤ t n := fun n => by rw [← ht0]; exact ht_strict.monotone (Nat.zero_le n)
  -- Step 2: Build an exhaustion `K : ℕ → Set W` and radii `R : ℕ → ℝ` controlling `H₀`, `H₁`, and `M₁ ≃ₜ ℝ⁴`.
  let E : CompactExhaustion W := CompactExhaustion.choice W
  -- Helper: every compact set `S ⊆ W` is contained in `interior (E m)` for some `m`.
  have hcover_E : ∀ S : Set W, IsCompact S → ∃ m : ℕ, S ⊆ interior (E m) := by
    intro S hS
    have hopen : ∀ m, IsOpen (interior (E m)) := fun _ => isOpen_interior
    have hcov : S ⊆ ⋃ m, interior (E m) := by
      intro x _
      obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ m, E m)
      exact mem_iUnion.mpr ⟨m + 1, E.subset_interior_succ m hm⟩
    obtain ⟨F, hF⟩ := hS.elim_finite_subcover _ hopen hcov
    let m₀ : ℕ := F.sup id
    refine ⟨m₀, fun x hx => ?_⟩
    rcases mem_iUnion₂.mp (hF hx) with ⟨m, hmF, hxm⟩
    exact interior_mono (E.subset (Finset.le_sup (f := id) hmF)) hxm
  -- Helper: given compact `K ⊆ W`, `Subtype.val '' (eU ⁻¹' closedBall 0 R)` is compact,
  -- and `eU '' (Subtype.val ⁻¹' K)` is bounded inside some `ball 0 R'`.
  have hM1_emb : ∀ R : ℝ, IsCompact ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 R)) := by
    intro R
    have hpre : P.endHomeo ⁻¹' Metric.closedBall 0 R = P.endHomeo.symm '' Metric.closedBall 0 R := by
      ext u
      constructor
      · intro hu; exact ⟨P.endHomeo u, hu, P.endHomeo.symm_apply_apply u⟩
      · rintro ⟨x, hx, rfl⟩; simpa using hx
    rw [hpre]
    exact ((isCompact_closedBall (0 : Euc4) R).image P.endHomeo.symm.continuous).image continuous_subtype_val
  have hM1_rad : ∀ K : Set W, IsCompact K → ∀ R : ℝ, ∃ R' : ℝ, R + 1 ≤ R' ∧
      ∀ u : P.M₁, u.1 ∈ K → ‖P.endHomeo u‖ < R' := by
    intro K hK R
    have hK1 : IsCompact ((Subtype.val : P.M₁ → W) ⁻¹' K) :=
      P.isClosed_M₁.isClosedEmbedding_subtypeVal.isCompact_preimage hK
    have himg : IsCompact (P.endHomeo '' ((Subtype.val : P.M₁ → W) ⁻¹' K)) :=
      hK1.image P.endHomeo.continuous
    obtain ⟨C, hC⟩ := himg.isBounded.subset_closedBall (0 : Euc4)
    refine ⟨max (R + 1) (C + 1), le_max_left _ _, fun u hu => ?_⟩
    have hle : ‖P.endHomeo u‖ ≤ C :=
      mem_closedBall_zero_iff.mp (hC ⟨u, hu, rfl⟩)
    exact lt_of_le_of_lt hle (lt_of_lt_of_le (by linarith) (le_max_right _ _))
  -- Build `(K n, R n)` inductively as a subtype carrying `IsCompact (K n)`.
  let Sfun : ℕ → Set W → ℝ → Set W := fun n Kprev Rprev =>
    E n ∪ Kprev ∪
    (P.H₀ '' (Kprev ×ˢ Set.univ)) ∪
    (P.H₁ '' (Kprev ×ˢ Set.univ)) ∪
    (Prod.fst '' (P.H₀ ⁻¹' Kprev)) ∪
    (Prod.fst '' (P.H₁ ⁻¹' Kprev)) ∪
    ((Subtype.val : P.M₁ → W) '' (P.endHomeo ⁻¹' Metric.closedBall 0 Rprev))
  have hSfun : ∀ n Kprev, IsCompact Kprev → ∀ Rprev, IsCompact (Sfun n Kprev Rprev) := by
    intro n Kprev hKprev Rprev
    exact ((((((E.isCompact n).union hKprev).union
      ((hKprev.prod isCompact_univ).image P.H₀.continuous)).union
      ((hKprev.prod isCompact_univ).image P.H₁.continuous)).union
      ((P.H₀_proper Kprev hKprev).image continuous_fst)).union
      ((P.H₁_proper Kprev hKprev).image continuous_fst)).union
      (hM1_emb Rprev)
  let step : ℕ → {p : Set W × ℝ // IsCompact p.1} → {p : Set W × ℝ // IsCompact p.1} := fun n prev =>
    let m := (hcover_E (Sfun n prev.1.1 prev.1.2) (hSfun n prev.1.1 prev.2 prev.1.2)).choose
    let Knext := E m
    have hKnext : IsCompact Knext := E.isCompact m
    let Rnext := (hM1_rad Knext hKnext prev.1.2).choose
    ⟨(Knext, Rnext), hKnext⟩
  let seq : ℕ → {p : Set W × ℝ // IsCompact p.1} :=
    Nat.rec ⟨(∅, 0), isCompact_empty⟩ step
  let K : ℕ → Set W := fun n => (seq n).1.1
  let R : ℕ → ℝ := fun n => (seq n).1.2
  have hK_cpt : ∀ n, IsCompact (K n) := fun n => (seq n).2
  have hK_closed : ∀ n, IsClosed (K n) := fun n => (hK_cpt n).isClosed
  have hK0 : K 0 = ∅ := rfl
  have hR0 : R 0 = 0 := rfl
  have hstep_sub : ∀ n, Sfun n (K n) (R n) ⊆ interior (K (n + 1)) := fun n =>
    (hcover_E (Sfun n (K n) (R n)) (hSfun n (K n) (hK_cpt n) (R n))).choose_spec
  have hR_succ : ∀ n, R n + 1 ≤ R (n + 1) ∧ ∀ u : P.M₁, u.1 ∈ K (n + 1) → ‖P.endHomeo u‖ < R (n + 1) :=
    fun n => (hM1_rad (K (n + 1)) (hK_cpt (n + 1)) (R n)).choose_spec
  have hK_mono_int : ∀ n, K n ⊆ interior (K (n + 1)) := fun n x hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hx))))))
  have hK_mono : Monotone K := monotone_nat_of_le_succ fun n =>
    (hK_mono_int n).trans interior_subset
  have hK_cover : (⋃ n, K n) = Set.univ := by
    ext x; simp only [mem_iUnion, mem_univ, iff_true]
    obtain ⟨n, hn⟩ := mem_iUnion.mp (by rw [E.iUnion_eq]; trivial : x ∈ ⋃ n, E n)
    exact ⟨n + 1, interior_subset (hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hn)))))))⟩
  have hH0_fwd : ∀ n x s, x ∈ K n → P.H₀ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩)))))
  have hH1_fwd : ∀ n x s, x ∈ K n → P.H₁ (x, s) ∈ interior (K (n + 1)) := fun n x s hx =>
    hstep_sub n (Or.inl (Or.inl (Or.inl (Or.inr ⟨(x, s), ⟨hx, trivial⟩, rfl⟩))))
  have hH0_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₀ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩))))
  have hH1_bwd : ∀ n x s, x ∉ interior (K (n + 1)) → P.H₁ (x, s) ∉ K n := fun n x s hx hmem =>
    hx (hstep_sub n (Or.inl (Or.inr ⟨(x, s), hmem, rfl⟩)))
  have hM1_ball_in : ∀ n (u : P.M₁), ‖P.endHomeo u‖ ≤ R n → u.1 ∈ interior (K (n + 1)) := fun n u hu =>
    hstep_sub n (Or.inr ⟨u, mem_closedBall_zero_iff.mpr hu, rfl⟩)
  have hM1_in_ball : ∀ n (u : P.M₁), u.1 ∈ K n → ‖P.endHomeo u‖ ≤ R n := by
    intro n u hu
    cases n with
    | zero => exact False.elim (by simp [hK0] at hu)
    | succ n => exact ((hR_succ n).2 u hu).le
  -- Step 3: Build Urysohn functions `φ n : C(W, ℝ)` with `φ n = 0` on `K n` and `φ n = 1` on `(interior (K (n + 1)))ᶜ`.
  have hurysohn : ∀ n, ∃ φ : C(W, ℝ),
      (∀ x ∈ K n, φ x = 0) ∧
      (∀ x ∈ (interior (K (n + 1)))ᶜ, φ x = 1) ∧
      (∀ x, φ x ∈ Set.Icc (0 : ℝ) 1) := fun n =>
    exists_continuous_zero_one_of_isClosed (hK_closed n) isOpen_interior.isClosed_compl
      (disjoint_compl_right_iff_subset.mpr (hK_mono_int n))
  let φ : ℕ → C(W, ℝ) := fun n => (hurysohn n).choose
  have hφ0 : ∀ n x, x ∈ K n → φ n x = 0 := fun n => (hurysohn n).choose_spec.1
  have hφ1 : ∀ n x, x ∉ interior (K (n + 1)) → φ n x = 1 := fun n => (hurysohn n).choose_spec.2.1
  have hφI : ∀ n x, φ n x ∈ Set.Icc (0 : ℝ) 1 := fun n => (hurysohn n).choose_spec.2.2
  -- Define `r_val x := ∑_{n < m} (t (n + 1) - t n) * φ n x` where `m` is ANY index with `x ∈ K m`!
  -- Using `tsum` (`∑' n, (t (n + 1) - t n) * φ n x`), every term with `n ≥ m` is `0` on `K m`!
  let term : ℕ → W → ℝ := fun n x => (t (n + 1) - t n) * φ n x
  have hterm_zero : ∀ m x, x ∈ K m → ∀ n, m ≤ n → term n x = 0 := by
    intro m x hx n hmn
    simp only [term, hφ0 n x (hK_mono hmn hx), mul_zero]
  have hterm_nonneg : ∀ n x, 0 ≤ term n x := fun n x =>
    mul_nonneg (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n))) (hφI n x).1
  let rVal : W → ℝ := fun x => ∑' n, term n x
  have hrVal_eq_sum : ∀ m x, x ∈ K m → rVal x = ∑ n ∈ Finset.range m, term n x := by
    intro m x hx
    exact tsum_eq_sum fun n hn => hterm_zero m x hx n (not_lt.mp (Finset.mem_range.not.mp hn))
  have hrVal_nonneg : ∀ x, 0 ≤ rVal x := fun x => by
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    rw [hrVal_eq_sum m x hm]
    exact Finset.sum_nonneg fun n _ => hterm_nonneg n x
  let r : W → HalfLine := fun x => ⟨rVal x, hrVal_nonneg x⟩
  -- Key localization bounds for `rVal`:
  -- (a) If `x ∈ K m`, then `rVal x ≤ t m`.
  have hr_le : ∀ m x, x ∈ K m → (r x).1 ≤ t m := by
    intro m x hx
    change rVal x ≤ t m
    rw [hrVal_eq_sum m x hx]
    calc ∑ n ∈ Finset.range m, (t (n + 1) - t n) * φ n x
        ≤ ∑ n ∈ Finset.range m, (t (n + 1) - t n) * 1 := by
          refine Finset.sum_le_sum fun n _ =>
            mul_le_mul_of_nonneg_left (hφI n x).2 (sub_nonneg.mpr (ht_strict.monotone (Nat.le_succ n)))
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := by simp
      _ = t m - t 0 := Finset.sum_range_sub t m
      _ = t m := by rw [ht0, sub_zero]
  -- (b) If `x ∉ interior (K m)`, then `t m ≤ (r x).1`.
  have hr_ge : ∀ m x, x ∉ interior (K m) → t m ≤ (r x).1 := by
    intro m x hx
    change t m ≤ rVal x
    obtain ⟨M, hM⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have hleM : m ≤ M := by
      by_contra hlt
      push Not at hlt
      have : K M ⊆ interior (K m) := by
        have h1 : M + 1 ≤ m := hlt
        exact (hK_mono_int M).trans (interior_mono (hK_mono h1))
      exact hx (this hM)
    rw [hrVal_eq_sum M x hM]
    have hsub : Finset.range m ⊆ Finset.range M := Finset.range_mono hleM
    calc t m = t m - t 0 := by rw [ht0, sub_zero]
      _ = ∑ n ∈ Finset.range m, (t (n + 1) - t n) := (Finset.sum_range_sub t m).symm
      _ = ∑ n ∈ Finset.range m, term n x := by
          refine Finset.sum_congr rfl fun n hn => ?_
          have hlt : n + 1 ≤ m := Finset.mem_range.mp hn
          have hnot : x ∉ interior (K (n + 1)) := fun hmem =>
            hx (interior_mono (hK_mono hlt) hmem)
          simp only [term, hφ1 n x hnot, mul_one]
      _ ≤ ∑ n ∈ Finset.range M, term n x :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun n _ _ => hterm_nonneg n x
  -- Continuity of `r`: on the open neighborhood `interior (K (m + 1))`, `rVal` equals the finite sum `∑_{n < m + 1} term n`.
  have hr_cont : Continuous r := by
    refine Continuous.subtype_mk ?_ _
    rw [continuous_iff_continuousAt]
    intro x
    obtain ⟨m, hm⟩ := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    have hmem : x ∈ interior (K (m + 1)) := hK_mono_int m hm
    have heq : rVal =ᶠ[𝓝 x] fun y => ∑ n ∈ Finset.range (m + 1), term n y := by
      filter_upwards [isOpen_interior.mem_nhds hmem] with y hy
      exact hrVal_eq_sum (m + 1) y (interior_subset hy)
    rw [continuousAt_congr heq]
    exact (continuous_finsetSum _ fun n _ => continuous_const.mul (φ n).continuous).continuousAt
  -- Properness of `r`: `r ⁻¹' [0, B] ⊆ K m` for any `m` with `B < t m`!
  have hr_proper : Filter.Tendsto r (Filter.cocompact W) (Filter.cocompact HalfLine) := by
    rw [Filter.hasBasis_cocompact.tendsto_right_iff]
    intro C hC
    change r ⁻¹' Cᶜ ∈ Filter.cocompact W
    rw [Filter.mem_cocompact]
    obtain ⟨B, hB⟩ := hC.isBounded.subset_closedBall (⟨0, le_rfl⟩ : HalfLine)
    obtain ⟨m, hm⟩ := (Filter.tendsto_atTop.mp ht_tendsto (B + 1)).exists
    refine ⟨K m, hK_cpt m, fun x hx hmem => ?_⟩
    have hnotint : x ∉ interior (K m) := fun hi => hx (interior_subset hi)
    have hge : t m ≤ (r x).1 := hr_ge m x hnotint
    have hle : (r x).1 ≤ B := by
      have h1 : dist (r x) ⟨0, le_rfl⟩ ≤ B := hB hmem
      rw [Subtype.dist_eq, Real.dist_eq] at h1
      have : |(r x).1 - 0| ≤ B := h1
      simpa [abs_of_nonneg (r x).2] using this
    linarith
  -- Deformation track diameter `< δ` for BOTH `H₀` and `H₁`:
  have htrack : ∀ (H : C(W × unitInterval, W)),
      (∀ n x s, x ∈ K n → H (x, s) ∈ interior (K (n + 1))) →
      (∀ n x s, x ∉ interior (K (n + 1)) → H (x, s) ∉ K n) →
      ∀ (x : W) (s₁ s₂ : unitInterval),
        dist (r (H (x, s₁))) (r (H (x, s₂))) < δ (r (H (x, s₁))) := by
    intro H hfwd hbwd x s₁ s₂
    -- Find the smallest `m : ℕ` with `x ∈ K (m + 1)` (since `K 0 = ∅` and `⋃ K n = univ`).
    have hex : ∃ n, x ∈ K n := mem_iUnion.mp (by rw [hK_cover]; trivial : x ∈ ⋃ n, K n)
    let n₀ := Nat.find hex
    have hn₀_mem : x ∈ K n₀ := Nat.find_spec hex
    have hn₀_pos : 0 < n₀ := by
      by_contra h0
      have : n₀ = 0 := Nat.eq_zero_of_not_pos h0
      rw [this, hK0] at hn₀_mem
      exact hn₀_mem
    -- So `x ∈ K n₀` and `x ∉ K (n₀ - 1)`. Let `lo := n₀ - 2` (clamped at 0).
    -- For ANY `s : unitInterval`:
    --   * `H (x, s) ∈ interior (K (n₀ + 1)) ⊆ K (n₀ + 1)` ⇒ `(r (H (x, s))).1 ≤ t (n₀ + 1)`.
    --   * If `n₀ ≥ 2`, `x ∉ K (n₀ - 1) ⊇ interior (K (n₀ - 1))`, so `H (x, s) ∉ K (n₀ - 2) ⊇ interior (K (n₀ - 2))`
    --     ⇒ `t (n₀ - 2) ≤ (r (H (x, s))).1`.
    --   * If `n₀ = 1`, `lo = 0`, `t 0 = 0 ≤ (r (H (x, s))).1` automatically!
    -- In ALL cases, `t (n₀ - 2) ≤ (r (H (x, s))).1 ≤ t (n₀ + 1) ≤ t ((n₀ - 2) + 4)`!
    let lo : ℕ := n₀ - 2
    have hhi_idx : n₀ + 1 ≤ lo + 4 := by omega
    have hbounds : ∀ s : unitInterval, t lo ≤ (r (H (x, s))).1 ∧ (r (H (x, s))).1 ≤ t (lo + 4) := by
      intro s
      constructor
      · by_cases h2 : 2 ≤ n₀
        · have hnotK : x ∉ K (n₀ - 1) := Nat.find_min hex (by omega)
          have hnotInt : x ∉ interior (K (lo + 1)) := by
            have heq : lo + 1 = n₀ - 1 := by omega
            rw [heq]
            exact fun hi => hnotK (interior_subset hi)
          have hHnotK : H (x, s) ∉ K lo := hbwd lo x s hnotInt
          exact hr_ge lo (H (x, s)) (fun hi => hHnotK (interior_subset hi))
        · have hlo0 : lo = 0 := by omega
          rw [hlo0, ht0]; exact (r _).2
      · exact le_trans (hr_le (n₀ + 1) (H (x, s)) (interior_subset (hfwd n₀ x s hn₀_mem)))
          (ht_strict.monotone hhi_idx)
    have hb1 := hbounds s₁
    have hb2 := hbounds s₂
    have hgap := ht_gap lo (r (H (x, s₁))) hb1.1 hb1.2
    rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
    exact ⟨by linarith, by linarith⟩
  -- Step 4: Controlled loop filling!
  refine ⟨r, hr_cont, hr_proper, htrack P.H₀ hH0_fwd hH0_bwd, htrack P.H₁ hH1_fwd hH1_bwd, ?_⟩
  intro γ
  -- Compactness of `S¹` gives minimum `a = r(γ zm)` and maximum `b = r(γ zM)` of `r ∘ γ`.
  let z₀ : BoundaryS1 := ⟨EuclideanSpace.single 0 (1 : ℝ), by rw [mem_sphere_zero_iff_norm]; simp⟩
  have hcomp_r : IsCompact (Set.range fun z : BoundaryS1 => (r (γ z)).1) :=
    isCompact_range (continuous_subtype_val.comp (hr_cont.comp γ.continuous))
  have hne_r : (Set.range fun z : BoundaryS1 => (r (γ z)).1).Nonempty := ⟨(r (γ z₀)).1, mem_range_self z₀⟩
  obtain ⟨_, ⟨zm, rfl⟩, hmin_γ⟩ := hcomp_r.exists_isMinOn hne_r continuousOn_id
  obtain ⟨_, ⟨zM, rfl⟩, hmax_γ⟩ := hcomp_r.exists_isMaxOn hne_r continuousOn_id
  -- Find `n_lo` (largest `n` with `t n ≤ (r (γ zm)).1`, so `(r (γ zm)).1 < t (n_lo + 1)`)
  -- and `n_hi` (smallest `n` with `(r (γ zM)).1 < t n`, so `n_hi ≥ 1` and `t (n_hi - 1) ≤ (r (γ zM)).1`).
  have hex_hi : ∃ n, (r (γ zM)).1 < t n := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zM)).1 + 1)).exists.imp
    fun n hn => by linarith
  let n_hi := Nat.find hex_hi
  have hnhi_gt : (r (γ zM)).1 < t n_hi := Nat.find_spec hex_hi
  have hnhi_pos : 0 < n_hi := by
    by_contra h0
    have heq : n_hi = 0 := Nat.eq_zero_of_not_pos h0
    rw [heq, ht0] at hnhi_gt
    linarith [(r (γ zM)).2]
  have hnhi_prev : t (n_hi - 1) ≤ (r (γ zM)).1 := not_lt.mp (Nat.find_min hex_hi (by omega))
  -- Every `γ z` has `(r (γ z)).1 < t n_hi`, hence `γ z ∈ interior (K n_hi) ⊆ K n_hi`!
  have hγ_in_hi : ∀ z : BoundaryS1, γ z ∈ K n_hi := by
    intro z
    by_contra hnot
    have hge := hr_ge n_hi (γ z) (fun hi => hnot (interior_subset hi))
    have hle : (r (γ z)).1 ≤ (r (γ zM)).1 := hmax_γ (mem_range_self z)
    linarith
  -- Similarly find `n_lo`: smallest `n` with `(r (γ zm)).1 < t (n + 1)`!
  have hex_lo : ∃ n, (r (γ zm)).1 < t (n + 1) := by
    obtain ⟨n, hn⟩ := (Filter.tendsto_atTop.mp ht_tendsto ((r (γ zm)).1 + 1)).exists
    exact ⟨n, lt_of_lt_of_le (by linarith) (ht_strict.monotone (Nat.le_succ n))⟩
  let n_lo := Nat.find hex_lo
  have hnlo_lt : (r (γ zm)).1 < t (n_lo + 1) := Nat.find_spec hex_lo
  have hnlo_ge : t n_lo ≤ (r (γ zm)).1 := by
    by_cases h0 : n_lo = 0
    · rw [h0, ht0]; exact (r (γ zm)).2
    · have hlt : n_lo - 1 < n_lo := by omega
      have hmin' : ¬ (r (γ zm)).1 < t ((n_lo - 1) + 1) := Nat.find_min hex_lo hlt
      have heq : (n_lo - 1) + 1 = n_lo := by omega
      rw [heq] at hmin'
      exact not_lt.mp hmin'
  -- Note: for EVERY `z : BoundaryS1`, `γ z ∉ K (n_lo - 1)` when `n_lo ≥ 1`!
  -- Because if `γ z ∈ K (n_lo - 1)`, then `(r (γ z)).1 ≤ t (n_lo - 1) < t n_lo ≤ (r (γ zm)).1 ≤ (r (γ z)).1`, contradiction!
  have hγ_out_lo : ∀ z : BoundaryS1, 1 ≤ n_lo → γ z ∉ K (n_lo - 1) := by
    intro z h1 hmem
    have hle1 : (r (γ z)).1 ≤ t (n_lo - 1) := hr_le (n_lo - 1) (γ z) hmem
    have hlt2 : t (n_lo - 1) < t n_lo := ht_strict (by omega)
    have hle3 : (r (γ zm)).1 ≤ (r (γ z)).1 := hmin_γ (mem_range_self z)
    linarith
  -- Push `γ` into `M₁` via `H₁ (γ z, 1)` and pull to `ℝ⁴` via `eU`:
  let γ₁ : C(BoundaryS1, P.M₁) :=
    ⟨fun z => ⟨P.H₁ (γ z, 1), P.H₁_one_mem (γ z)⟩,
     Continuous.subtype_mk (P.H₁.continuous.comp (γ.continuous.prodMk continuous_const)) _⟩
  let γEuc : C(BoundaryS1, Euc4) :=
    ⟨fun z => P.endHomeo (γ₁ z), P.endHomeo.continuous.comp γ₁.continuous⟩
  -- Norm upper bound on `γEuc`: `γ₁ z ∈ K (n_hi + 1)` ⇒ `‖γEuc z‖ ≤ R (n_hi + 1)`.
  have hγEuc_hi : ∀ z : BoundaryS1, ‖γEuc z‖ ≤ R (n_hi + 1) := fun z =>
    hM1_in_ball (n_hi + 1) (γ₁ z) (interior_subset (hH1_fwd n_hi (γ z) 1 (hγ_in_hi z)))
  -- Norm lower bound on `γEuc`: if `3 ≤ n_lo`, `γ z ∉ interior (K (n_lo - 1))`
  -- ⇒ `γ₁ z ∉ K (n_lo - 2)` ⇒ `γ₁ z ∉ interior (K (n_lo - 2))` ⇒ `R (n_lo - 3) ≤ ‖γEuc z‖`!
  let R_lo : ℝ := if 3 ≤ n_lo then R (n_lo - 3) else 0
  have hγEuc_lo : ∀ z : BoundaryS1, R_lo ≤ ‖γEuc z‖ := by
    intro z
    by_cases h3 : 3 ≤ n_lo
    · simp only [R_lo, h3, ↓reduceIte]
      by_contra hlt
      push Not at hlt
      have hin : (γ₁ z).1 ∈ interior (K (n_lo - 2)) := by
        have heq : (n_lo - 3) + 1 = n_lo - 2 := by omega
        rw [← heq]; exact hM1_ball_in (n_lo - 3) (γ₁ z) hlt.le
      have hnotK : γ z ∉ K (n_lo - 1) := hγ_out_lo z (by omega)
      have hnotInt : γ z ∉ interior (K ((n_lo - 2) + 1)) := by
        have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
        rw [heq]; exact fun hi => hnotK (interior_subset hi)
      exact hH1_bwd (n_lo - 2) (γ z) 1 hnotInt (interior_subset hin)
    · simp only [R_lo, h3, ↓reduceIte]; exact norm_nonneg _
  -- Fill `γEuc` inside the shell `[R_lo, R (n_hi + 1)]`!
  obtain ⟨G, hG_bdry, hG_shell⟩ := euc4_shell_loop_extends γEuc hγEuc_lo hγEuc_hi
  -- Pull `G` back to `W` via `P.endHomeo.symm` and glue with the homotopy `H₁(γ z, s)` on `1/2 ≤ ‖x‖ ≤ 1`!
  let Ffun : ClosedD2 → W := fun x =>
    if hle : ‖(x : Euc2)‖ ≤ 1 / 2 then
      (P.endHomeo.symm (G ⟨(2 : ℝ) • (x : Euc2), by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩)).1
    else
      let r0 := ‖(x : Euc2)‖
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hle; linarith
      let u : BoundaryS1 := ⟨r0⁻¹ • (x : Euc2), by
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr hr0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr hr0)]⟩
      let s : unitInterval := ⟨2 - 2 * r0, ⟨by linarith [norm_le_one_of_closedD2 x], by linarith⟩⟩
      P.H₁ (γ u, s)
  -- Continuity of `Ffun` by pasting on `{‖x‖ ≤ 1/2}` and `{1/2 ≤ ‖x‖}`!
  have hFcont : Continuous Ffun := by
    let A : Set ClosedD2 := {x | ‖(x : Euc2)‖ ≤ 1 / 2}
    let B : Set ClosedD2 := {x | 1 / 2 ≤ ‖(x : Euc2)‖}
    have hA : IsClosed A := isClosed_le continuous_subtype_val.norm continuous_const
    have hB : IsClosed B := isClosed_le continuous_const continuous_subtype_val.norm
    have hAB : A ∪ B = Set.univ := by
      ext x; simp only [mem_union, mem_univ, iff_true, A, B, mem_ofPred_eq]; exact le_total _ _
    let fA : ClosedD2 → W := fun x =>
      (P.endHomeo.symm (G ⟨if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0, by
        by_cases h : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [h, ↓reduceDIte, mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs,
            abs_of_pos (by norm_num : (0 : ℝ) < 2)]; linarith
        · simp only [h, ↓reduceDIte]; exact mem_closedBall_self zero_le_one⟩)).1
    have hfA_cont : ContinuousOn fA A := by
      refine (continuous_subtype_val.comp (P.endHomeo.symm.continuous.comp G.continuous)).comp_continuousOn ?_
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      refine (continuous_subtype_val.const_smul (2 : ℝ)).continuousOn.congr ?_
      intro x hx
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      change (if h : ‖(x : Euc2)‖ ≤ 1 / 2 then (2 : ℝ) • (x : Euc2) else 0) = (2 : ℝ) • (x : Euc2)
      simp only [hle, ↓reduceDIte]
    have hfA_eq : Set.EqOn Ffun fA A := fun x hx => by
      have hle : ‖(x : Euc2)‖ ≤ 1 / 2 := hx
      simp only [Ffun, fA, hle, ↓reduceDIte]
    let uB : ClosedD2 → BoundaryS1 := fun x =>
      ⟨if h : (x : Euc2) = 0 then z₀.1 else ‖(x : Euc2)‖⁻¹ • (x : Euc2), by
        by_cases h : (x : Euc2) = 0
        · simp [h]
        · simp only [h, ↓reduceDIte, mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs,
            abs_inv, abs_of_pos (norm_pos_iff.mpr h), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h)]⟩
    let sB : ClosedD2 → unitInterval := fun x =>
      ⟨max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)), ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩⟩
    let fB : ClosedD2 → W := fun x => P.H₁ (γ (uB x), sB x)
    have huB_cont : ContinuousOn uB B := by
      rw [Topology.IsInducing.subtypeVal'.continuousOn_iff]
      have hneB : ∀ x ∈ B, (x : Euc2) ≠ 0 := fun x hx h0 => by
        have : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
        rw [h0, norm_zero] at this; linarith
      exact ((continuous_subtype_val.norm.continuousOn.inv₀
        fun x hx => norm_ne_zero_iff.mpr (hneB x hx)).smul continuous_subtype_val.continuousOn).congr
        fun x hx => by simp [uB, hneB x hx]
    have hsB_cont : Continuous sB := by
      refine Continuous.subtype_mk ?_ _
      exact continuous_const.max (continuous_const.min
        (continuous_const.sub (continuous_const.mul continuous_subtype_val.norm)))
    have hfB_cont : ContinuousOn fB B :=
      P.H₁.continuous.comp_continuousOn ((γ.continuous.comp_continuousOn huB_cont).prodMk hsB_cont.continuousOn)
    have hfB_eq : Set.EqOn Ffun fB B := by
      intro x hx
      have hr_ge : (1 / 2 : ℝ) ≤ ‖(x : Euc2)‖ := hx
      have hr_le : ‖(x : Euc2)‖ ≤ 1 := norm_le_one_of_closedD2 x
      have hr0 : (x : Euc2) ≠ 0 := by intro h0; rw [h0, norm_zero] at hr_ge; linarith
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · -- Seam `‖x‖ = 1/2`: `Ffun x = eU⁻¹(G(2•x)) = eU⁻¹(G(uB x)) = eU⁻¹(γEuc(uB x)) = H₁(γ(uB x), 1) = fB x`!
        have heq12 : ‖(x : Euc2)‖ = 1 / 2 := le_antisymm hle hr_ge
        have h2x : (⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩ : ClosedD2) =
            boundaryS1ToD2 (uB x) := by
          ext1; simp [boundaryS1ToD2, uB, hr0, heq12]
        have hs1 : sB x = 1 := by
          ext1; change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 1
          rw [heq12]; norm_num
        simp only [Ffun, hle, ↓reduceDIte, fB, hs1]
        rw [h2x, hG_bdry (uB x)]
        change (P.endHomeo.symm (P.endHomeo (γ₁ (uB x)))).1 = P.H₁ (γ (uB x), 1)
        rw [Homeomorph.symm_apply_apply]
        rfl
      · have hs_eq : sB x = ⟨2 - 2 * ‖(x : Euc2)‖, ⟨by linarith, by linarith⟩⟩ := by
          ext1
          change max 0 (min 1 (2 - 2 * ‖(x : Euc2)‖)) = 2 - 2 * ‖(x : Euc2)‖
          have h1 : 2 - 2 * ‖(x : Euc2)‖ ≤ 1 := by linarith
          have h0 : 0 ≤ 2 - 2 * ‖(x : Euc2)‖ := by linarith
          rw [min_eq_right h1, max_eq_right h0]
        simp only [Ffun, hle, ↓reduceDIte, fB, hs_eq, uB, hr0]
    rw [← continuousOn_univ, ← hAB]
    exact (hfA_cont.congr hfA_eq).union_of_isClosed (hfB_cont.congr hfB_eq) hA hB
  refine ⟨⟨Ffun, hFcont⟩, ?_, ?_⟩
  · -- Boundary agreement: at `z ∈ S¹`, `‖z‖ = 1 > 1/2`, `s = 0`, `H₁(γ z, 0) = γ z`!
    intro z
    have hz1 : ‖(z : Euc2)‖ = 1 := norm_eq_one_of_boundaryS1 z
    have hnotle : ¬ ‖(boundaryS1ToD2 z : Euc2)‖ ≤ 1 / 2 := by
      change ¬ ‖(z : Euc2)‖ ≤ 1 / 2; linarith
    change Ffun (boundaryS1ToD2 z) = γ z
    simp only [Ffun, hnotle, ↓reduceDIte]
    have hr1 : ‖(boundaryS1ToD2 z : Euc2)‖ = 1 := hz1
    have hu_eq : (⟨‖(boundaryS1ToD2 z : Euc2)‖⁻¹ • (boundaryS1ToD2 z : Euc2), by
        have h0 : (boundaryS1ToD2 z : Euc2) ≠ 0 := by
          intro h; rw [h, norm_zero] at hr1; exact zero_ne_one hr1
        rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos (norm_pos_iff.mpr h0), inv_mul_cancel₀ (norm_ne_zero_iff.mpr h0)]⟩ : BoundaryS1) = z := by
      ext1; change ‖(z : Euc2)‖⁻¹ • (z : Euc2) = (z : Euc2); rw [hz1, inv_one, one_smul]
    have hs0 : (⟨2 - 2 * ‖(boundaryS1ToD2 z : Euc2)‖, by
        constructor <;> linarith [hr1]⟩ : unitInterval) = 0 := by
      ext1; change 2 - 2 * ‖(boundaryS1ToD2 z : Euc2)‖ = 0; linarith
    rw [hu_eq, hs0, P.H₁_zero]
  · -- Control distance bound: EVERY `Ffun x` satisfies:
    --   (i) `(r (Ffun x)).1 ≤ t (n_hi + 2)` (and `t (n_hi - 1) ≤ (r (γ zM)).1`, gap `3 ≤ 4`!)
    --   (ii) `t (n_lo - 3) ≤ (r (Ffun x)).1` (and `(r (γ zm)).1 < t (n_lo + 1)`, gap `4`!)
    intro x
    have hF_hi : (r (Ffun x)).1 ≤ t (n_hi + 2) := by
      by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
      · simp only [Ffun, hle, ↓reduceDIte]
        set y := G ⟨(2 : ℝ) • (x : Euc2), by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
        have hy_le : ‖P.endHomeo (P.endHomeo.symm y)‖ ≤ R (n_hi + 1) := by
          rw [Homeomorph.apply_symm_apply]; exact (hG_shell _).2
        have hin : (P.endHomeo.symm y).1 ∈ K (n_hi + 2) :=
          interior_subset (hM1_ball_in (n_hi + 1) (P.endHomeo.symm y) hy_le)
        exact hr_le (n_hi + 2) _ hin
      · simp only [Ffun, hle, ↓reduceDIte]
        exact le_trans (hr_le (n_hi + 1) _ (interior_subset (hH1_fwd n_hi _ _ (hγ_in_hi _))))
          (ht_strict.monotone (Nat.le_succ _))
    have hF_lo : t (n_lo - 3) ≤ (r (Ffun x)).1 := by
      by_cases h3 : 3 ≤ n_lo
      · by_cases hle : ‖(x : Euc2)‖ ≤ 1 / 2
        · simp only [Ffun, hle, ↓reduceDIte]
          set x2 : ClosedD2 := ⟨(2 : ℝ) • (x : Euc2), by
            rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith⟩
          set y := G x2
          have hy_ge : R (n_lo - 3) ≤ ‖P.endHomeo (P.endHomeo.symm y)‖ := by
            rw [Homeomorph.apply_symm_apply]
            have h1 := (hG_shell x2).1
            simpa [R_lo, h3] using h1
          -- If `(eU⁻¹ y).1 ∈ K (n_lo - 3)` and `n_lo - 3 ≥ 1` then `‖y‖ < R (n_lo - 3)`, contradiction!
          -- Wait: if `n_lo = 3`, `n_lo - 3 = 0`, `t 0 = 0 ≤ (r _).1` directly!
          by_cases h4 : 4 ≤ n_lo
          · have hnotK : (P.endHomeo.symm y).1 ∉ K (n_lo - 3) := by
              intro hmem
              have heq : (n_lo - 4) + 1 = n_lo - 3 := by omega
              rw [← heq] at hmem
              have hlt := (hR_succ (n_lo - 4)).2 (P.endHomeo.symm y) hmem
              rw [heq] at hlt
              linarith
            exact hr_ge (n_lo - 3) _ (fun hi => hnotK (interior_subset hi))
          · have h0 : n_lo - 3 = 0 := by omega
            rw [h0, ht0]; exact (r _).2
        · simp only [Ffun, hle, ↓reduceDIte]
          refine le_trans (ht_strict.monotone (by omega : n_lo - 3 ≤ n_lo - 2)) ?_
          refine hr_ge (n_lo - 2) _ fun hi => ?_
          refine hH1_bwd (n_lo - 2) _ _ ?_ (interior_subset hi)
          intro hInt
          have heq : (n_lo - 2) + 1 = n_lo - 1 := by omega
          rw [heq] at hInt
          exact hγ_out_lo _ (by omega) (interior_subset hInt)
      · have h0 : n_lo - 3 = 0 := by omega
        rw [h0, ht0]; exact (r _).2
    -- Now compare `(r (Ffun x)).1` with `[r(γ zm), r(γ zM)]`!
    by_cases hlt_m : (r (Ffun x)).1 < (r (γ zm)).1
    · -- Below `r(γ zm)`: both lie in `[t (n_lo - 3), t (n_lo + 1)]`, gap `≤ 4`!
      refine ⟨zm, ?_⟩
      change dist (r (Ffun x)) (r (γ zm)) < δ (r (Ffun x))
      have hidx : n_lo + 1 ≤ (n_lo - 3) + 4 := by omega
      have hF_hi' : (r (Ffun x)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans (le_trans hlt_m.le hnlo_lt.le) (ht_strict.monotone hidx)
      have hgap := ht_gap (n_lo - 3) (r (Ffun x)) hF_lo hF_hi'
      have hzm_le : (r (γ zm)).1 ≤ t ((n_lo - 3) + 4) :=
        le_trans hnlo_lt.le (ht_strict.monotone hidx)
      rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
      exact ⟨by linarith, by linarith⟩
    · by_cases hgt_M : (r (γ zM)).1 < (r (Ffun x)).1
      · -- Above `r(γ zM)`: both lie in `[t (n_hi - 1), t (n_hi + 2)] ⊆ [t (n_hi - 1), t ((n_hi - 1) + 4)]`!
        refine ⟨zM, ?_⟩
        change dist (r (Ffun x)) (r (γ zM)) < δ (r (Ffun x))
        have hidx : n_hi + 2 ≤ (n_hi - 1) + 4 := by omega
        have hF_lo' : t (n_hi - 1) ≤ (r (Ffun x)).1 := le_trans hnhi_prev hgt_M.le
        have hF_hi' : (r (Ffun x)).1 ≤ t ((n_hi - 1) + 4) :=
          le_trans hF_hi (ht_strict.monotone hidx)
        have hgap := ht_gap (n_hi - 1) (r (Ffun x)) hF_lo' hF_hi'
        rw [Subtype.dist_eq, Real.dist_eq, abs_lt]
        exact ⟨by linarith, by linarith⟩
      · -- Inside `[r(γ zm), r(γ zM)]`: by IVT on connected `S¹`, `r(Ffun x) = r(γ z)` for some `z`!
        have hmem_Icc : (r (Ffun x)).1 ∈ Set.Icc (r (γ zm)).1 (r (γ zM)).1 :=
          ⟨not_lt.mp hlt_m, not_lt.mp hgt_M⟩
        -- `BoundaryS1` is connected (continuous image of connected `unitInterval` via `(cos 2πt, sin 2πt)`!)
        have hS1_conn : IsPreconnected (Set.univ : Set BoundaryS1) := by
          let cp : unitInterval → BoundaryS1 := fun u =>
            ⟨WithLp.toLp 2 ![Real.cos (2 * Real.pi * u.1), Real.sin (2 * Real.pi * u.1)], by
              rw [mem_sphere_zero_iff_norm, EuclideanSpace.norm_eq]
              simp [Fin.sum_univ_two, Real.cos_sq_add_sin_sq]⟩
          have hcp_cont : Continuous cp := by
            refine Continuous.subtype_mk ?_ _
            refine (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp (continuous_pi fun i => ?_)
            fin_cases i
            · exact Real.continuous_cos.comp (continuous_const.mul continuous_subtype_val)
            · exact Real.continuous_sin.comp (continuous_const.mul continuous_subtype_val)
          have hcp_surj : Set.range cp = Set.univ := by
            ext z; simp only [mem_range, mem_univ, iff_true]
            have hz1 : (z.1 0) ^ 2 + (z.1 1) ^ 2 = 1 := by
              have hsq : ‖z.1‖ ^ 2 = 1 := by rw [norm_eq_one_of_boundaryS1 z, one_pow]
              rw [EuclideanSpace.norm_sq_eq] at hsq
              simpa [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using hsq
            let w : ℂ := ⟨z.1 0, z.1 1⟩
            have hw : ‖w‖ = 1 := by
              rw [Complex.norm_def, Complex.normSq_apply]
              have : w.re * w.re + w.im * w.im = 1 := by simpa [w, sq] using hz1
              rw [this, Real.sqrt_one]
            let θ := Complex.arg w
            have h2pi : 0 < 2 * Real.pi := by positivity
            let t0 : ℝ := if 0 ≤ θ then θ / (2 * Real.pi) else (θ + 2 * Real.pi) / (2 * Real.pi)
            have ht0 : t0 ∈ Set.Icc (0 : ℝ) 1 := by
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg h h2pi.le, (div_le_one h2pi).mpr (by linarith [Complex.arg_le_pi w, Real.pi_pos])⟩
              · simp only [t0, h, ↓reduceIte, mem_Icc]
                exact ⟨div_nonneg (by linarith [Complex.neg_pi_lt_arg w]) h2pi.le,
                  (div_le_one h2pi).mpr (by linarith)⟩
            refine ⟨⟨t0, ht0⟩, ?_⟩
            have hcos : Real.cos (2 * Real.pi * t0) = z.1 0 := by
              have h1 : Real.cos θ = z.1 0 := by
                have := Complex.cos_arg (show w ≠ 0 by intro h; rw [h, norm_zero] at hw; exact zero_ne_one hw)
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.cos_add_two_pi, h1]
            have hsin : Real.sin (2 * Real.pi * t0) = z.1 1 := by
              have h1 : Real.sin θ = z.1 1 := by
                have := Complex.sin_arg w
                simpa [w, hw] using this
              by_cases h : 0 ≤ θ
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', h1]
              · simp only [t0, h, ↓reduceIte]; rw [mul_div_cancel₀ _ h2pi.ne', Real.sin_add_two_pi, h1]
            ext i; fin_cases i
            · simpa [cp] using hcos
            · simpa [cp] using hsin
          rw [← hcp_surj, ← Set.image_univ]
          exact isPreconnected_univ.image cp hcp_cont.continuousOn
        have hIVT := hS1_conn.intermediate_value (mem_univ zm) (mem_univ zM)
          (continuous_subtype_val.comp (hr_cont.comp γ.continuous)).continuousOn hmem_Icc
        rcases hIVT with ⟨z, _, hz⟩
        refine ⟨z, ?_⟩
        change dist (r (Ffun x)) (r (γ z)) < δ (r (Ffun x))
        have hrz : r (γ z) = r (Ffun x) := Subtype.ext hz
        rw [hrz, dist_self]
        exact δ.pos _

end Poincare4DModern.Outer
