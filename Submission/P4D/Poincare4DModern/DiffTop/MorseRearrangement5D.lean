import Submission.P4D.Port436
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.Bases
import Submission.P4D.Poincare4DModern.DiffTop.SardTransversality
import Submission.P4D.Poincare4DModern.DiffTop.SmoothFlow
import Submission.P4D.Poincare4DModern.DiffTop.ManifoldMorse
import Submission.P4D.Poincare4DModern.DiffTop.MorseSurgery

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Milnor Chapter 4 Morse Rearrangement & Controlled Sard Slab Cutting

This module formalizes the smooth Morse rearrangement theorem (Milnor, *Lectures on the
h-Cobordism Theorem*, Chapter 4, Theorems 4.1, 4.6, 4.8) and controlled Sard slab cutting on
smooth proper control maps:

1. **Part 1 — Lower-Dimensional Disjointness in `ℝⁿ` and `ℝ⁴` (Milnor Lemma 4.6)**:
   - `exists_small_translation_disjoint_of_sum_lt`: whenever `m₁ + m₂ < n`, differentiable maps
     `f₁ : Euc m₁ → Euc n` (on `u₁`) and `f₂ : Euc m₂ → Euc n` (on `u₂`) can be made disjoint by
     an arbitrarily small translation `v` (`‖v‖ < ε`).
   - `dim_belt_attaching_sum_lt_four`: covers all 4D belt/attaching pairs `(λ - 1, 4 - μ)` with
     `1 ≤ λ ≤ μ ≤ 4`.
   - `exists_small_ambient_isotopy_disjoint_of_sum_lt` and `exists_small_ambient_isotopy_disjoint_4d`:
     bump-cutoff translation flow realizing the disjointness as a compactly supported
     `AmbientIsotopy 4 (Metric.ball c ρ)` with arbitrarily small displacement `< ε`.

2. **Part 2 — Milnor Theorem 4.1: Modifying Morse Critical Values Along Trajectory Tubes**:
   - `exists_smooth_value_shift_1d_in_Ioo` and `exists_milnor_transition_function`: explicit `C^∞`
     monotone transition `G : ℝ × ℝ → ℝ` with `G(0, t) = t`, `G(u, t) = t` near the bottom and top
     boundaries `a, b`, `∂G/∂t(u, t) > 0` everywhere for `u ∈ [0, 1]`, and `G(1, t) = t + (t₁ - t₀)`
     on a neighborhood of `t₀` (in particular `G(1, t₀) = t₁`).
   - `milnor_flowbox_value_shift` and `milnor_flowbox_value_shift_euc`: flow-box modification
     preserving `∂/∂t` as a gradient-like vector field with zero critical points.
   - `milnor_theorem_4_1_critical_value_shift`: global manifold formulation shifting `f(p)` to any
     `c_new ∈ (a, b)` inside a compact trajectory tube `T_p` disjoint from `T_q`, keeping `f` fixed
     outside `T_p` and near `a, b`, introducing zero new critical points, preserving nondegeneracy,
     and keeping the same gradient-like vector field.

3. **Part 3 — Milnor Theorem 4.8: Iterative Index-Ordering & Self-Indexing**:
   - `exists_index_ordering_swaps`: any finite collection of critical values with indices
     `idx : Fin m → ℕ` can be sorted into strict index-monotone order by a finite chain of
     value-adjacent inversion swaps `(p, q)` with `idx p < idx q` and `val q < val p`.
   - `milnor_self_indexing_values`: given finitely many critical points with indices in `Fin 6`
     and disjoint trajectory tubes between `idx i ≤ idx j` pairs, realizes
     `f_new (p i) ∈ (idx i - 1/4, idx i + 1/4)` with clean regular middle level `5/2` separating
     `{0, 1, 2}`-handles below from `{3, 4, 5}`-handles above.
   - `exists_smooth_strictMono_interp` and `milnor_global_reparam_self_indexing`: global smooth
     reparametrization realizing self-indexing once critical points are index-ordered.

4. **Part 4 — 1D-Target Sard's Theorem & Controlled Sard Slab Cutting**:
   - `volume_image_critical_real_euc`: full Milnor proof of Sard's theorem for `C^∞` maps
     `f : U ⊆ Euc n → ℝ` for all `n : ℕ`.
   - `volume_criticalValues_manifold_eq_zero`, `volume_criticalValues_manifold_eq_zero_of_sigmaCompact`,
     and `exists_regular_value_in_Ioo_manifold`: regular values in any open interval on a
     second-countable or `σ`-compact smooth manifold.
   - `exists_regular_slab_cuts` and `exists_regular_slab_cuts_single`: simultaneous regular cuts
     `t k ∈ Ioo (a k - 1/4) (a k + 1/4)` for a smooth proper control map `r_sm : W → ℝ` and up to
     two boundary maps `r₀ : M₀ → ℝ`, `r₁ : M₁ → ℝ`, yielding compact slabs and compact regular
     level boundaries, together with `regular_level_local_slice`.
-/

set_option autoImplicit false

open Function Metric Set Filter MeasureTheory
open scoped NNReal Topology ContDiff BigOperators Manifold

noncomputable section

namespace Poincare4DModern.DiffTop

/-! ## Part 1: Lower-Dimensional Disjointness in `ℝⁿ` and `ℝ⁴` (Milnor Lemma 4.6) -/

section LowerDimDisjointness

/-- **Lower-dimensional disjointness by small translation**:
Whenever `m₁ + m₂ < n`, for any sets `u₁ ⊆ Euc m₁`, `u₂ ⊆ Euc m₂`, differentiable maps
`f₁ : Euc m₁ → Euc n` on `u₁` and `f₂ : Euc m₂ → Euc n` on `u₂`, and any `ε > 0`, there exists
`v : Euc n` with `‖v‖ < ε` such that `(f₁ + v) '' u₁` and `f₂ '' u₂` are disjoint. -/
theorem exists_small_translation_disjoint_of_sum_lt {m₁ m₂ n : ℕ} (hdim : m₁ + m₂ < n)
    {u₁ : Set (Euc m₁)} {u₂ : Set (Euc m₂)}
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n}
    (hf₁ : DifferentiableOn ℝ f₁ u₁) (hf₂ : DifferentiableOn ℝ f₂ u₂)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ v : Euc n, ‖v‖ < ε ∧ Disjoint ((fun x => f₁ x + v) '' u₁) (f₂ '' u₂) := by
  let e : (Euc m₁ × Euc m₂) ≃L[ℝ] Euc (m₁ + m₂) := prodEucEquiv rfl
  let s : Set (Euc (m₁ + m₂)) := e '' (u₁ ×ˢ u₂)
  let D : Euc (m₁ + m₂) → Euc n :=
    fun z => f₂ (projRight (rfl : m₁ + m₂ = m₁ + m₂) z) -
      f₁ (projLeft (rfl : m₁ + m₂ = m₁ + m₂) z)
  have hD_diff : DifferentiableOn ℝ D s := by
    have h₁ : DifferentiableOn ℝ (fun z => f₁ (projLeft (rfl : m₁ + m₂ = m₁ + m₂) z)) s :=
      hf₁.comp (projLeft (rfl : m₁ + m₂ = m₁ + m₂)).differentiable.differentiableOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨hx₁, _⟩, rfl⟩
        simpa [e] using hx₁)
    have h₂ : DifferentiableOn ℝ (fun z => f₂ (projRight (rfl : m₁ + m₂ = m₁ + m₂) z)) s :=
      hf₂.comp (projRight (rfl : m₁ + m₂ = m₁ + m₂)).differentiable.differentiableOn (by
        rintro _ ⟨⟨x₁, x₂⟩, ⟨_, hx₂⟩, rfl⟩
        simpa [e] using hx₂)
    exact h₂.sub h₁
  obtain ⟨v, hv_norm, hv_not⟩ := exists_small_avoiding_image_of_lt hdim hD_diff hε
  refine ⟨v, hv_norm, Set.disjoint_left.mpr ?_⟩
  rintro y ⟨x₁, hx₁, rfl⟩ ⟨x₂, hx₂, hy₂⟩
  apply hv_not
  refine ⟨e (x₁, x₂), ⟨(x₁, x₂), ⟨hx₁, hx₂⟩, rfl⟩, ?_⟩
  have hsub : f₂ x₂ - f₁ x₁ = v := by
    rw [hy₂, add_sub_cancel_left]
  simpa [D, e] using hsub

/-- All 4D handle-rearrangement belt/attaching sphere dimension pairs `(λ - 1, 4 - μ)` with
`1 ≤ λ ≤ μ ≤ 4` satisfy `(λ - 1) + (4 - μ) < 4`. -/
lemma dim_belt_attaching_sum_lt_four {lam mu : ℕ} (hlam : 1 ≤ lam) (hle : lam ≤ mu)
    (hmu : mu ≤ 4) : (lam - 1) + (4 - mu) < 4 := by
  omega

/-- **Bump-cutoff translation ambient isotopy making lower-dimensional images disjoint**:
Inside any Euclidean ball `Metric.ball c ρ ⊆ Euc n` (`0 < ρ`), given `m₁ + m₂ < n`,
`K₁ ⊆ u₁` with `f₁ '' K₁ ⊆ Metric.ball c (ρ / 2)`, differentiable `f₁, f₂`, and `ε > 0`, there
exists a compactly supported `AmbientIsotopy n (Metric.ball c ρ)` with displacement `< ε` at every
point and every time `t ∈ [0, 1]`, acting as a pure small translation `z ↦ z + v` on
`Metric.closedBall c (ρ / 2)`, such that `(H.homeo 1 ∘ f₁) '' K₁` is disjoint from `f₂ '' u₂`. -/
theorem exists_small_ambient_isotopy_disjoint_of_sum_lt {m₁ m₂ n : ℕ} (hdim : m₁ + m₂ < n)
    {u₁ : Set (Euc m₁)} {u₂ : Set (Euc m₂)} {K₁ : Set (Euc m₁)} (hK₁u : K₁ ⊆ u₁)
    {f₁ : Euc m₁ → Euc n} {f₂ : Euc m₂ → Euc n}
    (hf₁ : DifferentiableOn ℝ f₁ u₁) (hf₂ : DifferentiableOn ℝ f₂ u₂)
    {c : Euc n} {ρ : ℝ} (hρ : 0 < ρ)
    (hf₁K : f₁ '' K₁ ⊆ Metric.ball c (ρ / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : AmbientIsotopy n (Metric.ball c ρ),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Euc n, dist (H.homeo t z) z < ε) ∧
      (∃ v : Euc n, ‖v‖ < ε ∧ ∀ z ∈ Metric.closedBall c (ρ / 2), H.homeo 1 z = z + v) ∧
      Disjoint ((H.homeo 1 ∘ f₁) '' K₁) (f₂ '' u₂) := by
  let δ : ℝ := min ε (ρ / 4)
  have hδ : 0 < δ := lt_min hε (by linarith)
  obtain ⟨v, hv_lt, hdisj⟩ := exists_small_translation_disjoint_of_sum_lt hdim hf₁ hf₂ hδ
  have hv_eps : ‖v‖ < ε := lt_of_lt_of_le hv_lt (min_le_left _ _)
  have hv_rho : ‖v‖ < ρ / 4 := lt_of_lt_of_le hv_lt (min_le_right _ _)
  let b : ContDiffBump c := ⟨(3 / 4) * ρ, (7 / 8) * ρ, by linarith, by linarith⟩
  obtain ⟨Lb, hLb⟩ := contDiffBump_exists_lipschitzWith b
  let VF : CompactVectorField n := {
    V := fun _ z => b z • v
    K := Lb * ‖v‖₊
    M := ‖v‖₊
    supp := Metric.closedBall c ((7 / 8) * ρ)
    isCompact_supp := isCompact_closedBall c ((7 / 8) * ρ)
    continuous_time := fun _ => continuous_const
    lipschitz_space := fun _ => LipschitzWith.of_dist_le_mul fun x y => by
      rw [dist_eq_norm, ← sub_smul, norm_smul, Real.norm_eq_abs, NNReal.coe_mul, coe_nnnorm]
      have h1 : |b x - b y| ≤ Lb * dist x y := by
        simpa [Real.dist_eq] using hLb.dist_le_mul x y
      calc |b x - b y| * ‖v‖ ≤ (Lb * dist x y) * ‖v‖ :=
            mul_le_mul_of_nonneg_right h1 (norm_nonneg v)
        _ = (Lb : ℝ) * ‖v‖ * dist x y := by ring
    norm_le := fun _ z => by
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg b.nonneg, coe_nnnorm]
      calc b z * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right b.le_one (norm_nonneg v)
        _ = ‖v‖ := one_mul _
    vanish_outside := fun _ z hz => by
      have hdist : (7 / 8) * ρ ≤ dist z c := by
        rw [Metric.mem_closedBall] at hz
        exact le_of_not_ge hz
      simp [b.zero_of_le_dist hdist]
  }
  have hsupp : VF.supp ⊆ Metric.ball c ρ := fun z hz => by
    rw [Metric.mem_ball]
    have hle : dist z c ≤ (7 / 8) * ρ := Metric.mem_closedBall.mp hz
    linarith
  let H : AmbientIsotopy n (Metric.ball c ρ) := AmbientIsotopy.ofCompactVectorField VF hsupp
  have hdisp : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Euc n, dist (H.homeo t z) z < ε := by
    intro t ht z
    rw [dist_eq_norm]
    have hle := VF.globalFlow_norm_sub_time_le 0 0 t z
    simp only [VF.globalFlow_self, sub_zero, abs_of_nonneg ht.1] at hle
    have hM : (VF.M : ℝ) = ‖v‖ := coe_nnnorm v
    have ht1 : ‖v‖ * t ≤ ‖v‖ := by nlinarith [ht.2, norm_nonneg v]
    have : ‖H.homeo t z - z‖ ≤ ‖v‖ * t := by simpa [H, AmbientIsotopy.ofCompactVectorField, hM] using hle
    linarith
  have htrans : ∀ z ∈ Metric.closedBall c (ρ / 2), H.homeo 1 z = z + v := by
    intro z hz
    let γ : ℝ → Euc n := fun t => z + t • v
    have hγ_deriv : ∀ t : ℝ, HasDerivAt γ v t := fun t => by
      have h1 : HasDerivAt (fun s : ℝ => s • v) ((1 : ℝ) • v) t :=
        (hasDerivAt_id t).smul_const v
      simpa [γ, one_smul] using h1.const_add z
    have hγ_mem : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ Metric.closedBall c ((3 / 4) * ρ) := by
      intro t ht
      rw [Metric.mem_closedBall]
      have hzc : dist z c ≤ ρ / 2 := Metric.mem_closedBall.mp hz
      have hstep : dist (γ t) z ≤ ρ / 4 := by
        rw [dist_eq_norm]
        have hsub : γ t - z = t • v := by simp [γ]
        rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
        nlinarith [ht.2, norm_nonneg v]
      linarith [dist_triangle (γ t) z c]
    have huniq : EqOn (fun s => VF.globalFlow 0 s z) γ (Icc (0 : ℝ) 1) := by
      refine ODE_solution_unique (v := VF.V) (K := VF.K) VF.lipschitz_space
        (HasDerivAt.continuousOn fun s _ => VF.globalFlow_hasDerivAt 0 s z)
        (fun s _ => (VF.globalFlow_hasDerivAt 0 s z).hasDerivWithinAt)
        (HasDerivAt.continuousOn fun s _ => hγ_deriv s)
        (fun s hs => ?_)
        (by simp [γ])
      have hs_icc : s ∈ Icc (0 : ℝ) 1 := Ico_subset_Icc_self hs
      have hb1 : b (γ s) = 1 := b.one_of_mem_closedBall (hγ_mem s hs_icc)
      have hV_eq : VF.V s (γ s) = v := by simp [VF, hb1]
      rw [hV_eq]
      exact (hγ_deriv s).hasDerivWithinAt
    have h1 := huniq ⟨zero_le_one, le_rfl⟩
    simpa [H, AmbientIsotopy.ofCompactVectorField, γ] using h1
  refine ⟨H, hdisp, ⟨v, hv_eps, htrans⟩, ?_⟩
  refine hdisj.mono_left ?_
  rintro _ ⟨x, hxK, rfl⟩
  have hfx_ball : f₁ x ∈ Metric.ball c (ρ / 2) := hf₁K ⟨x, hxK, rfl⟩
  refine ⟨x, hK₁u hxK, ?_⟩
  exact (htrans (f₁ x) (Metric.ball_subset_closedBall hfx_ball)).symm

/-- **4D Lower-Dimensional Ambient Isotopy Disjointness (Milnor Lemma 4.6)**:
Inside any open ball `Metric.ball c ρ ⊆ Euc 4` (`0 < ρ`), given `m₁ + m₂ < 4` (covering all pairs
`(λ - 1, 4 - μ)` with `1 ≤ λ ≤ μ ≤ 4`), `K₁ ⊆ u₁` with `f₁ '' K₁ ⊆ Metric.ball c (ρ / 2)`,
differentiable `f₁, f₂`, and `ε > 0`, there exists a compactly supported
`AmbientIsotopy 4 (Metric.ball c ρ)` with displacement `< ε` everywhere such that
`Disjoint ((H.homeo 1 ∘ f₁) '' K₁) (f₂ '' u₂)`. -/
theorem exists_small_ambient_isotopy_disjoint_4d {m₁ m₂ : ℕ} (hdim : m₁ + m₂ < 4)
    {u₁ : Set (Euc m₁)} {u₂ : Set (Euc m₂)} {K₁ : Set (Euc m₁)} (hK₁u : K₁ ⊆ u₁)
    {f₁ : Euc m₁ → Euc 4} {f₂ : Euc m₂ → Euc 4}
    (hf₁ : DifferentiableOn ℝ f₁ u₁) (hf₂ : DifferentiableOn ℝ f₂ u₂)
    {c : Euc 4} {ρ : ℝ} (hρ : 0 < ρ)
    (hf₁K : f₁ '' K₁ ⊆ Metric.ball c (ρ / 2))
    {ε : ℝ} (hε : 0 < ε) :
    ∃ H : AmbientIsotopy 4 (Metric.ball c ρ),
      (∀ t ∈ Icc (0 : ℝ) 1, ∀ z : Euc 4, dist (H.homeo t z) z < ε) ∧
      (∃ v : Euc 4, ‖v‖ < ε ∧ ∀ z ∈ Metric.closedBall c (ρ / 2), H.homeo 1 z = z + v) ∧
      Disjoint ((H.homeo 1 ∘ f₁) '' K₁) (f₂ '' u₂) :=
  exists_small_ambient_isotopy_disjoint_of_sum_lt hdim hK₁u hf₁ hf₂ hρ hf₁K hε

end LowerDimDisjointness

/-! ## Part 2: Milnor Theorem 4.1 — Critical-Value Shifting Along Trajectory Tubes -/

section MilnorTheorem41

/-! ### Smooth Positive-Derivative Integral Builder -/

/-- Integral `c ↦ ∫₀¹ exp(c * unitBump u) du`, whose image over `ℝ` is `(0, ∞)`. -/
def expUnitBumpIntegral (c : ℝ) : ℝ :=
  ∫ u in (0 : ℝ)..1, Real.exp (c * unitBump u)

lemma continuous_expUnitBumpIntegral : Continuous expUnitBumpIntegral := by
  rw [continuous_iff_continuousAt]
  intro c₀
  rw [Metric.continuousAt_iff]
  intro ε hε
  let M : ℝ := Real.exp (|c₀| + 1)
  have hM_pos : 0 < M := Real.exp_pos _
  let δ : ℝ := min 1 (ε / (2 * M))
  have hδ_pos : 0 < δ := lt_min zero_lt_one (div_pos hε (by positivity))
  refine ⟨δ, hδ_pos, fun c hc => ?_⟩
  rw [Real.dist_eq] at hc ⊢
  have hc1 : |c - c₀| ≤ 1 := (lt_of_lt_of_le hc (min_le_left _ _)).le
  have hint_c : IntervalIntegrable (fun u => Real.exp (c * unitBump u)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul unitBump_continuous)).intervalIntegrable 0 1
  have hint_c₀ : IntervalIntegrable (fun u => Real.exp (c₀ * unitBump u)) volume 0 1 :=
    (Real.continuous_exp.comp (continuous_const.mul unitBump_continuous)).intervalIntegrable 0 1
  have hpt : ∀ u ∈ Icc (0 : ℝ) 1,
      |Real.exp (c * unitBump u) - Real.exp (c₀ * unitBump u)| ≤ M * |c - c₀| := by
    intro u _
    have hb0 : 0 ≤ unitBump u := unitBump_nonneg u
    have hb1 : unitBump u ≤ 1 := unitBump_le_one u
    have hmem_c : c * unitBump u ∈ Icc (-(|c₀| + 1)) (|c₀| + 1) := by
      have hcab : |c| ≤ |c₀| + 1 := by
        have := abs_sub_abs_le_abs_sub c c₀
        linarith
      have hmul : |c * unitBump u| ≤ |c₀| + 1 := by
        rw [abs_mul, abs_of_nonneg hb0]
        nlinarith [abs_nonneg c]
      exact abs_le.mp hmul
    have hmem_c₀ : c₀ * unitBump u ∈ Icc (-(|c₀| + 1)) (|c₀| + 1) := by
      have hmul : |c₀ * unitBump u| ≤ |c₀| + 1 := by
        rw [abs_mul, abs_of_nonneg hb0]
        nlinarith [abs_nonneg c₀]
      exact abs_le.mp hmul
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := Real.exp) (f' := Real.exp)
      (s := Icc (-(|c₀| + 1)) (|c₀| + 1)) (C := M)
      (fun x _ => (Real.hasDerivAt_exp x).hasDerivWithinAt)
      (fun x hx => by
        rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos x)]
        exact Real.exp_le_exp.mpr hx.2)
      (convex_Icc _ _) hmem_c₀ hmem_c
    rw [Real.norm_eq_abs, Real.norm_eq_abs] at hmvt
    have hdiff : |c * unitBump u - c₀ * unitBump u| ≤ |c - c₀| := by
      rw [← sub_mul, abs_mul, abs_of_nonneg hb0]
      nlinarith [abs_nonneg (c - c₀)]
    calc |Real.exp (c * unitBump u) - Real.exp (c₀ * unitBump u)|
        ≤ M * |c * unitBump u - c₀ * unitBump u| := hmvt
      _ ≤ M * |c - c₀| := mul_le_mul_of_nonneg_left hdiff hM_pos.le
  have hsub_eq : expUnitBumpIntegral c - expUnitBumpIntegral c₀ =
      ∫ u in (0 : ℝ)..1, (Real.exp (c * unitBump u) - Real.exp (c₀ * unitBump u)) := by
    unfold expUnitBumpIntegral
    rw [intervalIntegral.integral_sub hint_c hint_c₀]
  rw [hsub_eq]
  have hbound := intervalIntegral.norm_integral_le_of_norm_le_const (a := (0 : ℝ)) (b := 1)
    (C := M * |c - c₀|)
    (f := fun u => Real.exp (c * unitBump u) - Real.exp (c₀ * unitBump u))
    fun u hu => by
      rw [uIoc_of_le zero_le_one] at hu
      simpa [Real.norm_eq_abs] using hpt u ⟨hu.1.le, hu.2⟩
  rw [Real.norm_eq_abs] at hbound
  have h1 : |1 - (0 : ℝ)| = 1 := by norm_num
  rw [h1, mul_one] at hbound
  have hc_eps : |c - c₀| < ε / (2 * M) := lt_of_lt_of_le hc (min_le_right _ _)
  have hMne : M ≠ 0 := hM_pos.ne'
  calc |∫ u in (0 : ℝ)..1, (Real.exp (c * unitBump u) - Real.exp (c₀ * unitBump u))|
      ≤ M * |c - c₀| := hbound
    _ < M * (ε / (2 * M)) := mul_lt_mul_of_pos_left hc_eps hM_pos
    _ = ε / 2 := by field_simp [hMne]
    _ < ε := half_lt_self hε

lemma expUnitBumpIntegral_zero : expUnitBumpIntegral 0 = 1 := by
  simp [expUnitBumpIntegral]

/-- Every positive real `r > 0` is achieved by `expUnitBumpIntegral c` for some `c : ℝ`. -/
lemma exists_expUnitBumpIntegral_eq {r : ℝ} (hr : 0 < r) :
    ∃ c : ℝ, expUnitBumpIntegral c = r := by
  rcases lt_trichotomy r 1 with hr_lt | rfl | hr_gt
  · -- Case `0 < r < 1`: take `c_lo < 0` sufficiently negative so `expUnitBumpIntegral c_lo < r`
    let δ : ℝ := min (r / 4) (1 / 4)
    have hδ_pos : 0 < δ := lt_min (by linarith) (by norm_num)
    have hδ_le_r : δ ≤ r / 4 := min_le_left _ _
    have hδ_le_q : δ ≤ 1 / 4 := min_le_right _ _
    have hIcc_ne : (Icc δ (1 - δ)).Nonempty := ⟨1 / 2, by linarith, by linarith⟩
    obtain ⟨u₀, hu₀_mem, hu₀_min⟩ :=
      isCompact_Icc.exists_isMinOn hIcc_ne unitBump_continuous.continuousOn
    let m : ℝ := unitBump u₀
    have hm_pos : 0 < m :=
      unitBump_pos_of_mem_Ioo ⟨by linarith [hu₀_mem.1], by linarith [hu₀_mem.2]⟩
    let c_lo : ℝ := min (-1) ((Real.log (r / 4) - 1) / m)
    have hc_lo_neg : c_lo ≤ -1 := min_le_left _ _
    have hc_lo_nonpos : c_lo ≤ 0 := by linarith
    have hexp_m : Real.exp (c_lo * m) < r / 4 := by
      have h1 : c_lo ≤ (Real.log (r / 4) - 1) / m := min_le_right _ _
      have h2 : c_lo * m ≤ Real.log (r / 4) - 1 := (le_div_iff₀ hm_pos).mp h1
      have h3 : c_lo * m < Real.log (r / 4) := by linarith
      calc Real.exp (c_lo * m) < Real.exp (Real.log (r / 4)) := Real.exp_lt_exp.mpr h3
        _ = r / 4 := Real.exp_log (by linarith)
    have hint : ∀ a b : ℝ,
        IntervalIntegrable (fun u => Real.exp (c_lo * unitBump u)) volume a b := fun a b =>
      (Real.continuous_exp.comp (continuous_const.mul unitBump_continuous)).intervalIntegrable a b
    have hsplit : expUnitBumpIntegral c_lo =
        (∫ u in (0 : ℝ)..δ, Real.exp (c_lo * unitBump u)) +
        (∫ u in δ..(1 - δ), Real.exp (c_lo * unitBump u)) +
        (∫ u in (1 - δ)..1, Real.exp (c_lo * unitBump u)) := by
      unfold expUnitBumpIntegral
      rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 δ) (hint δ (1 - δ)),
        intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 - δ)) (hint (1 - δ) 1)]
    have hle1 : ∀ u : ℝ, Real.exp (c_lo * unitBump u) ≤ 1 := fun u =>
      Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg hc_lo_nonpos (unitBump_nonneg u))
    have hI₁ : ∫ u in (0 : ℝ)..δ, Real.exp (c_lo * unitBump u) ≤ δ := by
      have h := intervalIntegral.integral_mono_on hδ_pos.le (hint 0 δ)
        (continuous_const.intervalIntegrable 0 δ) (fun u _ => hle1 u)
      simpa using h
    have hI₃ : ∫ u in (1 - δ)..1, Real.exp (c_lo * unitBump u) ≤ δ := by
      have h := intervalIntegral.integral_mono_on (by linarith : 1 - δ ≤ 1) (hint (1 - δ) 1)
        (continuous_const.intervalIntegrable (1 - δ) 1) (fun u _ => hle1 u)
      simpa using h
    have hI₂ : ∫ u in δ..(1 - δ), Real.exp (c_lo * unitBump u) ≤ (1 - 2 * δ) * (r / 4) := by
      have h := intervalIntegral.integral_mono_on (by linarith : δ ≤ 1 - δ) (hint δ (1 - δ))
        (continuous_const.intervalIntegrable δ (1 - δ)) fun u hu => by
          have hm_le : m ≤ unitBump u := hu₀_min hu
          have hcm : c_lo * unitBump u ≤ c_lo * m :=
            mul_le_mul_of_nonpos_left hm_le hc_lo_nonpos
          exact (Real.exp_le_exp.mpr hcm).trans hexp_m.le
      rw [intervalIntegral.integral_const, smul_eq_mul] at h
      linarith
    have hclo_lt : expUnitBumpIntegral c_lo < r := by
      have h12 : (1 - 2 * δ) * (r / 4) ≤ r / 4 := by nlinarith
      linarith
    have hmem : r ∈ Icc (expUnitBumpIntegral c_lo) (expUnitBumpIntegral 0) :=
      ⟨hclo_lt.le, by rw [expUnitBumpIntegral_zero]; exact hr_lt.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hc_lo_nonpos
      continuous_expUnitBumpIntegral.continuousOn hmem
    exact ⟨c, hc⟩
  · exact ⟨0, expUnitBumpIntegral_zero⟩
  · -- Case `1 < r`: take `c_hi > 0` sufficiently large so `r < expUnitBumpIntegral c_hi`
    let c_hi : ℝ := max 1 (Real.log (2 * r))
    have hc_hi_pos : 0 < c_hi := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    have hexp_ge : 2 * r ≤ Real.exp c_hi := by
      calc 2 * r = Real.exp (Real.log (2 * r)) := (Real.exp_log (by linarith)).symm
        _ ≤ Real.exp c_hi := Real.exp_le_exp.mpr (le_max_right _ _)
    have hint : ∀ a b : ℝ,
        IntervalIntegrable (fun u => Real.exp (c_hi * unitBump u)) volume a b := fun a b =>
      (Real.continuous_exp.comp (continuous_const.mul unitBump_continuous)).intervalIntegrable a b
    have hsplit : expUnitBumpIntegral c_hi =
        (∫ u in (0 : ℝ)..(1 / 8), Real.exp (c_hi * unitBump u)) +
        (∫ u in (1 / 8 : ℝ)..(7 / 8), Real.exp (c_hi * unitBump u)) +
        (∫ u in (7 / 8 : ℝ)..1, Real.exp (c_hi * unitBump u)) := by
      unfold expUnitBumpIntegral
      rw [intervalIntegral.integral_add_adjacent_intervals (hint 0 (1 / 8)) (hint (1 / 8) (7 / 8)),
        intervalIntegral.integral_add_adjacent_intervals (hint 0 (7 / 8)) (hint (7 / 8) 1)]
    have hI₁ : 0 ≤ ∫ u in (0 : ℝ)..(1 / 8), Real.exp (c_hi * unitBump u) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => (Real.exp_pos _).le
    have hI₃ : 0 ≤ ∫ u in (7 / 8 : ℝ)..1, Real.exp (c_hi * unitBump u) :=
      intervalIntegral.integral_nonneg (by norm_num) fun u _ => (Real.exp_pos _).le
    have hI₂ : ∫ u in (1 / 8 : ℝ)..(7 / 8), Real.exp (c_hi * unitBump u) =
        (3 / 4 : ℝ) * Real.exp c_hi := by
      have heq : EqOn (fun u => Real.exp (c_hi * unitBump u))
          (fun _ => Real.exp c_hi) (uIcc (1 / 8 : ℝ) (7 / 8)) := by
        intro u hu
        rw [Set.uIcc_of_le (by norm_num : (1 / 8 : ℝ) ≤ 7 / 8)] at hu
        simp [unitBump_one_of_mem_Icc hu]
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const]
      norm_num
    have hchi_gt : r < expUnitBumpIntegral c_hi := by linarith
    have hmem : r ∈ Icc (expUnitBumpIntegral 0) (expUnitBumpIntegral c_hi) :=
      ⟨by rw [expUnitBumpIntegral_zero]; exact hr_gt.le, hchi_gt.le⟩
    obtain ⟨c, _, hc⟩ := intermediate_value_Icc hc_hi_pos.le
      continuous_expUnitBumpIntegral.continuousOn hmem
    exact ⟨c, hc⟩

/-- Smooth strictly positive density on `(p, q)` equal to `1` outside `(p, q)`. -/
def bumpExp (p q c : ℝ) (s : ℝ) : ℝ :=
  Real.exp (c * unitBump ((s - p) / (q - p)))

lemma bumpExp_contDiff (p q c : ℝ) : ContDiff ℝ ∞ (bumpExp p q c) := by
  unfold bumpExp
  have hlin : ContDiff ℝ ∞ (fun s : ℝ => (s - p) / (q - p)) :=
    (contDiff_id.sub contDiff_const).div_const (q - p)
  exact (contDiff_const.mul (unitBump_contDiff.comp hlin)).exp

lemma bumpExp_pos (p q c s : ℝ) : 0 < bumpExp p q c s :=
  Real.exp_pos _

lemma bumpExp_eq_one_of_le {p q c s : ℝ} (hpq : p < q) (hs : s ≤ p) :
    bumpExp p q c s = 1 := by
  unfold bumpExp
  have hle : (s - p) / (q - p) ≤ 0 := div_nonpos_of_nonpos_of_nonneg (by linarith) (by linarith)
  simp [unitBump_zero_of_nonpos hle]

lemma bumpExp_eq_one_of_ge {p q c s : ℝ} (hpq : p < q) (hs : q ≤ s) :
    bumpExp p q c s = 1 := by
  unfold bumpExp
  have hge : 1 ≤ (s - p) / (q - p) := (one_le_div (by linarith : 0 < q - p)).mpr (by linarith)
  simp [unitBump_zero_of_one_le hge]

lemma bumpExp_integral_eq {p q c : ℝ} (hpq : p < q) :
    ∫ s in p..q, bumpExp p q c s = (q - p) * expUnitBumpIntegral c := by
  unfold bumpExp expUnitBumpIntegral
  have hne : q - p ≠ 0 := (sub_pos.mpr hpq).ne'
  have hsub : ∀ s : ℝ, (s - p) / (q - p) = s / (q - p) - p / (q - p) := fun s => sub_div s p (q - p)
  simp_rw [hsub]
  rw [intervalIntegral.integral_comp_div_sub (fun u => Real.exp (c * unitBump u)) hne (p / (q - p))]
  have ha : p / (q - p) - p / (q - p) = 0 := sub_self _
  have hb : q / (q - p) - p / (q - p) = 1 := by
    rw [← sub_div, div_self hne]
  rw [ha, hb, smul_eq_mul]

/-- **1D Smooth Value-Shift Diffeomorphism on `(a', b')`**:
Given `a' < b'` and `t₀, t₁ ∈ Ioo a' b'`, constructs a `C^∞` strictly increasing function
`φ : ℝ → ℝ` with `deriv φ t > 0` everywhere, `φ t = t` on `(-∞, a''] ∪ [b'', ∞)` (for some
`a' < a''` and `b'' < b'`, hence in particular on `(-∞, a'] ∪ [b', ∞)`), and
`φ t = t + (t₁ - t₀)` on `Icc (t₀ - η) (t₀ + η)` for some `η > 0`. -/
theorem exists_smooth_value_shift_1d_in_Ioo {a' b' t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo a' b') (ht₁ : t₁ ∈ Ioo a' b') :
    ∃ (φ : ℝ → ℝ) (a'' b'' η : ℝ),
      a' < a'' ∧ b'' < b' ∧ 0 < η ∧
      ContDiff ℝ ∞ φ ∧
      (∀ t : ℝ, 0 < deriv φ t) ∧
      (∀ t : ℝ, t ≤ a'' → φ t = t) ∧
      (∀ t : ℝ, b'' ≤ t → φ t = t) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + η), φ t = t + (t₁ - t₀)) ∧
      φ t₀ = t₁ := by
  let m : ℝ := min t₀ t₁
  let M : ℝ := max t₀ t₁
  have ha'_m : a' < m := lt_min ht₀.1 ht₁.1
  have hM_b' : M < b' := max_lt ht₀.2 ht₁.2
  let a'' : ℝ := (a' + m) / 2
  let b'' : ℝ := (M + b') / 2
  have ha'_lt : a' < a'' := by dsimp [a'']; linarith
  have ha''_m : a'' < m := by dsimp [a'']; linarith
  have hM_b'' : M < b'' := by dsimp [b'']; linarith
  have hb''_lt : b'' < b' := by dsimp [b'']; linarith
  let η : ℝ := min (m - a'') (b'' - M) / 3
  have hη : 0 < η := by
    have h1 : 0 < min (m - a'') (b'' - M) := lt_min (by linarith) (by linarith)
    dsimp [η]; linarith
  have hη_left : η < m - a'' := by
    have h1 : min (m - a'') (b'' - M) ≤ m - a'' := min_le_left _ _
    dsimp [η]; linarith
  have hη_right : η < b'' - M := by
    have h1 : min (m - a'') (b'' - M) ≤ b'' - M := min_le_right _ _
    dsimp [η]; linarith
  have hmt₀ : m ≤ t₀ := min_le_left _ _
  have hmt₁ : m ≤ t₁ := min_le_right _ _
  have ht₀M : t₀ ≤ M := le_max_left _ _
  have ht₁M : t₁ ≤ M := le_max_right _ _
  have hL0 : 0 < (t₀ - η) - a'' := by linarith
  have hL1 : 0 < (t₁ - η) - a'' := by linarith
  have hR0 : 0 < b'' - (t₀ + η) := by linarith
  have hR1 : 0 < b'' - (t₁ + η) := by linarith
  obtain ⟨cL, hcL⟩ := exists_expUnitBumpIntegral_eq (div_pos hL1 hL0)
  obtain ⟨cR, hcR⟩ := exists_expUnitBumpIntegral_eq (div_pos hR1 hR0)
  let ψ : ℝ → ℝ := fun s => bumpExp a'' (t₀ - η) cL s * bumpExp (t₀ + η) b'' cR s
  have hψ_sm : ContDiff ℝ ∞ ψ := (bumpExp_contDiff _ _ _).mul (bumpExp_contDiff _ _ _)
  have hψ_cont : Continuous ψ := hψ_sm.continuous
  have hψ_pos : ∀ s : ℝ, 0 < ψ s := fun s => mul_pos (bumpExp_pos _ _ _ _) (bumpExp_pos _ _ _ _)
  have hψ_le_a : ∀ s ≤ a'', ψ s = 1 := fun s hs => by
    dsimp [ψ]
    rw [bumpExp_eq_one_of_le (by linarith) hs,
      bumpExp_eq_one_of_le (by linarith) (by linarith), mul_one]
  have hψ_mid : ∀ s ∈ Icc (t₀ - η) (t₀ + η), ψ s = 1 := fun s hs => by
    dsimp [ψ]
    rw [bumpExp_eq_one_of_ge (by linarith) hs.1,
      bumpExp_eq_one_of_le (by linarith) hs.2, mul_one]
  have hψ_ge_b : ∀ s, b'' ≤ s → ψ s = 1 := fun s hs => by
    dsimp [ψ]
    rw [bumpExp_eq_one_of_ge (by linarith) (by linarith),
      bumpExp_eq_one_of_ge (by linarith) hs, mul_one]
  have hint_L : ∫ s in a''..(t₀ - η), ψ s = (t₁ - η) - a'' := by
    have heq : EqOn ψ (bumpExp a'' (t₀ - η) cL) (uIcc a'' (t₀ - η)) := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp [ψ]
      rw [bumpExp_eq_one_of_le (p := t₀ + η) (q := b'') (by linarith) (by linarith [hs.2]), mul_one]
    rw [intervalIntegral.integral_congr heq, bumpExp_integral_eq (by linarith), hcL]
    exact mul_div_cancel₀ _ hL0.ne'
  have hint_R : ∫ s in (t₀ + η)..b'', ψ s = b'' - (t₁ + η) := by
    have heq : EqOn ψ (bumpExp (t₀ + η) b'' cR) (uIcc (t₀ + η) b'') := by
      intro s hs
      rw [Set.uIcc_of_le (by linarith)] at hs
      dsimp [ψ]
      rw [bumpExp_eq_one_of_ge (by linarith) (by linarith [hs.1]), one_mul]
    rw [intervalIntegral.integral_congr heq, bumpExp_integral_eq (by linarith), hcR]
    exact mul_div_cancel₀ _ hR0.ne'
  let φ : ℝ → ℝ := fun t => a'' + ∫ s in a''..t, ψ s
  have hφ_hasDeriv : ∀ t : ℝ, HasDerivAt φ (ψ t) t := fun t => by
    have h1 := intervalIntegral.integral_hasDerivAt_right
      (hψ_cont.intervalIntegrable a'' t)
      hψ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
      hψ_cont.continuousAt
    simpa [φ] using h1.const_add a''
  have hφ_sm : ContDiff ℝ ∞ φ := contDiff_infty_of_hasDerivAt hφ_hasDeriv hψ_sm
  have hφ_deriv_pos : ∀ t : ℝ, 0 < deriv φ t := fun t => by
    rw [(hφ_hasDeriv t).deriv]
    exact hψ_pos t
  have hφ_le : ∀ t : ℝ, t ≤ a'' → φ t = t := by
    intro t ht
    have heq : EqOn ψ (fun _ => (1 : ℝ)) (uIcc a'' t) := by
      intro s hs
      rw [Set.uIcc_of_ge ht] at hs
      exact hψ_le_a s hs.2
    dsimp [φ]
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hφ_mid : ∀ t ∈ Icc (t₀ - η) (t₀ + η), φ t = t + (t₁ - t₀) := by
    intro t ht
    dsimp [φ]
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hψ_cont.intervalIntegrable a'' (t₀ - η)) (hψ_cont.intervalIntegrable (t₀ - η) t), hint_L]
    have heq : EqOn ψ (fun _ => (1 : ℝ)) (uIcc (t₀ - η) t) := by
      intro s hs
      rw [Set.uIcc_of_le ht.1] at hs
      exact hψ_mid s ⟨hs.1, hs.2.trans ht.2⟩
    rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    ring
  have hφ_ge : ∀ t : ℝ, b'' ≤ t → φ t = t := by
    intro t ht
    dsimp [φ]
    have hmid_int : ∫ s in (t₀ - η)..(t₀ + η), ψ s = 2 * η := by
      have heq : EqOn ψ (fun _ => (1 : ℝ)) (uIcc (t₀ - η) (t₀ + η)) := by
        intro s hs
        rw [Set.uIcc_of_le (by linarith)] at hs
        exact hψ_mid s hs
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      ring
    have htail_int : ∫ s in b''..t, ψ s = t - b'' := by
      have heq : EqOn ψ (fun _ => (1 : ℝ)) (uIcc b'' t) := by
        intro s hs
        rw [Set.uIcc_of_le ht] at hs
        exact hψ_ge_b s hs.1
      rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
    have hsplit : ∫ s in a''..t, ψ s =
        (∫ s in a''..(t₀ - η), ψ s) + (∫ s in (t₀ - η)..(t₀ + η), ψ s) +
        (∫ s in (t₀ + η)..b'', ψ s) + (∫ s in b''..t, ψ s) := by
      rw [intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable a'' (t₀ - η)) (hψ_cont.intervalIntegrable (t₀ - η) (t₀ + η)),
        intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable a'' (t₀ + η)) (hψ_cont.intervalIntegrable (t₀ + η) b''),
        intervalIntegral.integral_add_adjacent_intervals
          (hψ_cont.intervalIntegrable a'' b'') (hψ_cont.intervalIntegrable b'' t)]
    rw [hsplit, hint_L, hmid_int, hint_R, htail_int]
    ring
  refine ⟨φ, a'', b'', η, ha'_lt, hb''_lt, hη, hφ_sm, hφ_deriv_pos, hφ_le, hφ_ge, hφ_mid, ?_⟩
  have := hφ_mid t₀ ⟨by linarith, by linarith⟩
  linarith

/-- **Milnor's Smooth Monotone Value-Shift Function `G : ℝ × ℝ → ℝ` (Milnor Theorem 4.1)**:
Given `a < b` and `t₀, t₁ ∈ Ioo a b`, constructs `G(u, t)` smooth on `ℝ × ℝ` such that:
1. `G(0, t) = t` everywhere,
2. `G(u, t) = t` whenever `t ≤ a'` or `b' ≤ t` (for some `a < a'` and `b' < b`),
3. `∂G/∂t(u, t) > 0` everywhere for `u ∈ [0, 1]`,
4. `G(1, t) = t + (t₁ - t₀)` on `Icc (t₀ - η) (t₀ + η)` (in particular `G(1, t₀) = t₁`). -/
theorem exists_milnor_transition_function {a b t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo a b) (ht₁ : t₁ ∈ Ioo a b) :
    ∃ (G : ℝ × ℝ → ℝ) (a' b' η : ℝ),
      a < a' ∧ b' < b ∧ 0 < η ∧
      ContDiff ℝ ∞ G ∧
      (∀ t : ℝ, G (0, t) = t) ∧
      (∀ u t : ℝ, (t ≤ a' ∨ b' ≤ t) → G (u, t) = t) ∧
      (∀ u ∈ Icc (0 : ℝ) 1, ∀ t : ℝ, 0 < deriv (fun s => G (u, s)) t) ∧
      (∀ t ∈ Icc (t₀ - η) (t₀ + η), G (1, t) = t + (t₁ - t₀)) ∧
      G (1, t₀) = t₁ := by
  obtain ⟨φ, a', b', η, ha', hb', hη, hφ_sm, hφ_pos, hφ_le, hφ_ge, hφ_mid, hφ_t0⟩ :=
    exists_smooth_value_shift_1d_in_Ioo ht₀ ht₁
  let G : ℝ × ℝ → ℝ := fun p => (1 - p.1) * p.2 + p.1 * φ p.2
  have hG_sm : ContDiff ℝ ∞ G :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hφ_sm.comp contDiff_snd))
  have hG_deriv : ∀ u t : ℝ,
      HasDerivAt (fun s => G (u, s)) ((1 - u) + u * deriv φ t) t := fun u t => by
    have h1 : HasDerivAt (fun s : ℝ => (1 - u) * s) ((1 - u) * 1) t :=
      (hasDerivAt_id t).const_mul (1 - u)
    have h2 : HasDerivAt (fun s : ℝ => u * φ s) (u * deriv φ t) t :=
      ((hφ_sm.differentiable (by simp) t).hasDerivAt).const_mul u
    simpa [G, mul_one] using h1.fun_add h2
  refine ⟨G, a', b', η, ha', hb', hη, hG_sm, fun t => by simp [G], ?_, ?_, ?_, ?_⟩
  · intro u t ht
    rcases ht with hle | hge
    · simp [G, hφ_le t hle]; ring
    · simp [G, hφ_ge t hge]; ring
  · intro u hu t
    rw [(hG_deriv u t).deriv]
    have hpos : 0 < deriv φ t := hφ_pos t
    rcases eq_or_lt_of_le hu.1 with rfl | hu_pos
    · norm_num
    · have : 0 ≤ 1 - u := sub_nonneg.mpr hu.2
      have : 0 < u * deriv φ t := mul_pos hu_pos hpos
      linarith
  · intro t ht
    simp [G, hφ_mid t ht]
  · simp [G, hφ_t0]

/-- **Milnor Flow-Box Value Shift on `Euc m × ℝ`**:
Given `a < a' < b' < b`, `t₀, t₁ ∈ Ioo a' b'`, and a smooth cutoff `ρ : Euc m → [0, 1]` supported
in `K` with `ρ = 1` on `K₀`, the modified function `f_mod(x, t) = G(ρ x, t)` is `C^∞`, agrees
with `t` outside `K` and outside `(a', b')`, has strictly positive `∂/∂t`-derivative EVERYWHERE
(hence zero critical points, and `∂/∂t` remains gradient-like), and shifts `t₀ ↦ t₁` on `K₀`. -/
theorem milnor_flowbox_value_shift {m : ℕ} {a' b' t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo a' b') (ht₁ : t₁ ∈ Ioo a' b')
    {K₀ K : Set (Euc m)} {ρ : Euc m → ℝ}
    (hρ_sm : ContDiff ℝ ∞ ρ)
    (hρ_Icc : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hρ_zero : ∀ x ∉ K, ρ x = 0)
    (hρ_one : ∀ x ∈ K₀, ρ x = 1) :
    ∃ (G : ℝ × ℝ → ℝ),
      ContDiff ℝ ∞ G ∧
      let f_mod : Euc m × ℝ → ℝ := fun p => G (ρ p.1, p.2)
      ContDiff ℝ ∞ f_mod ∧
      (∀ x t, x ∉ K → f_mod (x, t) = t) ∧
      (∀ x t, (t ≤ a' ∨ b' ≤ t) → f_mod (x, t) = t) ∧
      (∀ x t, 0 < fderiv ℝ f_mod (x, t) (0, 1)) ∧
      (∀ x t, fderiv ℝ f_mod (x, t) ≠ 0) ∧
      (∀ x ∈ K₀, f_mod (x, t₀) = t₁) := by
  obtain ⟨G, a'', b'', _, ha'', hb'', _, hG_sm, hG0, hGbdy, hGderiv, _, hGt0⟩ :=
    exists_milnor_transition_function ht₀ ht₁
  refine ⟨G, hG_sm, ?_⟩
  let f_mod : Euc m × ℝ → ℝ := fun p => G (ρ p.1, p.2)
  have hf_sm : ContDiff ℝ ∞ f_mod :=
    hG_sm.comp ((hρ_sm.comp contDiff_fst).prodMk contDiff_snd)
  have hdir_pos : ∀ x t, 0 < fderiv ℝ f_mod (x, t) (0, 1) := by
    intro x t
    let γ : ℝ → Euc m × ℝ := fun s => (x, s)
    have hγ : HasDerivAt γ (0, (1 : ℝ)) t := (hasDerivAt_const t x).prodMk (hasDerivAt_id t)
    have hf_at : HasFDerivAt f_mod (fderiv ℝ f_mod (x, t)) (x, t) :=
      (hf_sm.differentiable (by simp) (x, t)).hasFDerivAt
    have hcomp : HasDerivAt (f_mod ∘ γ) (fderiv ℝ f_mod (x, t) (0, 1)) t :=
      hf_at.comp_hasDerivAt t hγ
    have heq : f_mod ∘ γ = fun s => G (ρ x, s) := rfl
    rw [heq] at hcomp
    rw [← hcomp.deriv]
    exact hGderiv (ρ x) (hρ_Icc x) t
  refine ⟨hf_sm, ?_, ?_, hdir_pos, ?_, ?_⟩
  · intro x t hx
    simp [hρ_zero x hx, hG0]
  · intro x t ht
    rcases ht with hle | hge
    · exact hGbdy (ρ x) t (Or.inl (hle.trans ha''.le))
    · exact hGbdy (ρ x) t (Or.inr (hb''.le.trans hge))
  · intro x t h0
    have hpos := hdir_pos x t
    rw [h0] at hpos
    simp at hpos
  · intro x hx
    simp [hρ_one x hx, hGt0]

/-- Euclidean `Euc (m + 1)` inner-product formulation of `milnor_flowbox_value_shift`:
in coordinates `(x, t) ∈ Euc (m + 1)` (`t = z (Fin.last m)`), the modified function satisfies
`inner ℝ (eucGrad f_mod z) (EuclideanSpace.single (Fin.last m) 1) > 0` everywhere. -/
theorem milnor_flowbox_value_shift_euc {m : ℕ} {a' b' t₀ t₁ : ℝ}
    (ht₀ : t₀ ∈ Ioo a' b') (ht₁ : t₁ ∈ Ioo a' b')
    {K₀ K : Set (Euc m)} {ρ : Euc m → ℝ}
    (hρ_sm : ContDiff ℝ ∞ ρ)
    (hρ_Icc : ∀ x, ρ x ∈ Icc (0 : ℝ) 1)
    (hρ_zero : ∀ x ∉ K, ρ x = 0)
    (hρ_one : ∀ x ∈ K₀, ρ x = 1) :
    ∃ f_mod : Euc (m + 1) → ℝ,
      ContDiff ℝ ∞ f_mod ∧
      (∀ z : Euc (m + 1), projEucOfLe (Nat.le_succ m) z ∉ K → f_mod z = z (Fin.last m)) ∧
      (∀ z : Euc (m + 1), (z (Fin.last m) ≤ a' ∨ b' ≤ z (Fin.last m)) → f_mod z = z (Fin.last m)) ∧
      (∀ z : Euc (m + 1),
        0 < inner ℝ (eucGrad f_mod z) (EuclideanSpace.single (Fin.last m) (1 : ℝ))) ∧
      (∀ z : Euc (m + 1), fderiv ℝ f_mod z ≠ 0) ∧
      (∀ z : Euc (m + 1), projEucOfLe (Nat.le_succ m) z ∈ K₀ → z (Fin.last m) = t₀ →
        f_mod z = t₁) := by
  obtain ⟨G, _, hf_sm, hout, hbdy, hdir, _, hK₀⟩ :=
    milnor_flowbox_value_shift ht₀ ht₁ hρ_sm hρ_Icc hρ_zero hρ_one
  let π : Euc (m + 1) →L[ℝ] (Euc m × ℝ) :=
    (projEucOfLe (Nat.le_succ m)).prod (EuclideanSpace.proj (Fin.last m))
  let f_mod : Euc (m + 1) → ℝ := fun z => G (ρ (π z).1, (π z).2)
  have hf_mod_sm : ContDiff ℝ ∞ f_mod := hf_sm.comp π.contDiff
  have hπ_single : π (EuclideanSpace.single (Fin.last m) (1 : ℝ)) = (0, 1) := by
    apply Prod.ext
    · ext i
      have hne : (Fin.castLE (Nat.le_succ m) i : Fin (m + 1)) ≠ Fin.last m := by
        intro h
        have hv : (i : ℕ) = m := congrArg Fin.val h
        exact Nat.ne_of_lt i.2 hv
      simp [π, projEucOfLe_apply, EuclideanSpace.single, hne]
    · simp [π, EuclideanSpace.single]
  have hinner_pos : ∀ z : Euc (m + 1),
      0 < inner ℝ (eucGrad f_mod z) (EuclideanSpace.single (Fin.last m) (1 : ℝ)) := by
    intro z
    rw [inner_eucGrad]
    have hcomp : HasFDerivAt f_mod
        ((fderiv ℝ (fun p : Euc m × ℝ => G (ρ p.1, p.2)) (π z)).comp π) z :=
      (hf_sm.differentiable (by simp) (π z)).hasFDerivAt.comp z π.hasFDerivAt
    rw [hcomp.fderiv, ContinuousLinearMap.comp_apply, hπ_single]
    exact hdir (π z).1 (π z).2
  refine ⟨f_mod, hf_mod_sm, ?_, ?_, hinner_pos, ?_, ?_⟩
  · intro z hz
    exact hout (π z).1 (π z).2 hz
  · intro z hz
    exact hbdy (π z).1 (π z).2 hz
  · intro z h0
    have hpos := hinner_pos z
    rw [inner_eucGrad, h0] at hpos
    simp at hpos
  · intro z hz ht
    have h1 := hK₀ (π z).1 hz
    simpa [f_mod, π, ht] using h1

/-! ### Intrinsic Real Differential & Milnor Theorem 4.1 on Smooth Manifolds -/

/-- The real-valued differential `df_x : TangentSpace (𝓘(ℝ, Euc n)) x →L[ℝ] ℝ` of `f : M → ℝ`. -/
def mfderivReal (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (f : M → ℝ) (x : M) : TangentSpace (𝓘(ℝ, Euc n)) x →L[ℝ] ℝ :=
  (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f x)).toContinuousLinearMap.comp
    (mfderiv (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x)

lemma mfderivReal_eq_zero_iff (n : ℕ) {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (f : M → ℝ) (x : M) :
    mfderivReal n f x = 0 ↔ IsCriticalPt n f x := by
  unfold mfderivReal IsCriticalPt
  constructor
  · intro h0
    ext v
    have hv := congrArg (fun L => (tangentSpaceCastModel 𝓘(ℝ, ℝ) (f x)).symm (L v)) h0
    simpa using hv
  · intro h0
    rw [h0, ContinuousLinearMap.comp_zero]

lemma mfderivReal_eq_localRep {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    {f : M → ℝ} {x : M} (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x)
    (v : TangentSpace (𝓘(ℝ, Euc n)) x) :
    mfderivReal n f x v =
      fderiv ℝ (localRep n f x) (extChartAt (𝓘(ℝ, Euc n)) x x)
        (tangentSpaceCastModel (𝓘(ℝ, Euc n)) x v) := by
  unfold mfderivReal
  rw [mfderiv]
  simp only [hf, ↓reduceIte, writtenInExtChartAt_eq_localRep]
  have hrange : Set.range (𝓘(ℝ, Euc n)) = Set.univ := by simp
  rw [hrange, fderivWithin_univ]
  simp

lemma mfderivReal_congr_of_eventuallyEq {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f g : M → ℝ} {x : M} (hfg : f =ᶠ[𝓝 x] g) :
    mfderivReal n f x = mfderivReal n g x := by
  unfold mfderivReal
  rw [hfg.mfderiv_eq]
  ext v
  rfl

lemma mfderivReal_milnor_mod {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f ρ : M → ℝ} {φ : ℝ → ℝ}
    (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    (hρ : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ)
    (hφ : ContDiff ℝ ∞ φ)
    (x : M) (v : TangentSpace (𝓘(ℝ, Euc n)) x) :
    mfderivReal n (fun y => (1 - ρ y) * f y + ρ y * φ (f y)) x v =
      (φ (f x) - f x) * mfderivReal n ρ x v +
        ((1 - ρ x) + ρ x * deriv φ (f x)) * mfderivReal n f x v := by
  have hmod : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (fun y => (1 - ρ y) * f y + ρ y * φ (f y)) :=
    ((contMDiff_const.sub hρ).mul hf).add (hρ.mul (hφ.contMDiff.comp hf))
  rw [mfderivReal_eq_localRep ((hmod x).mdifferentiableAt (by simp)),
      mfderivReal_eq_localRep ((hρ x).mdifferentiableAt (by simp)),
      mfderivReal_eq_localRep ((hf x).mdifferentiableAt (by simp))]
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ M := IsManifold.chart_mem_maximalAtlas x
  have hx : x ∈ e.source := mem_chart_source (Euc n) x
  have hpt : e.symm (extChartAt (𝓘(ℝ, Euc n)) x x) = x := e.left_inv hx
  have hf_diff : DifferentiableAt ℝ (localRep n f x) (extChartAt (𝓘(ℝ, Euc n)) x x) :=
    (contDiffAt_comp_chart_symm (by norm_num) he hx ((hf x).of_le (by norm_num))).differentiableAt
      one_ne_zero
  have hρ_diff : DifferentiableAt ℝ (localRep n ρ x) (extChartAt (𝓘(ℝ, Euc n)) x x) :=
    (contDiffAt_comp_chart_symm (by norm_num) he hx ((hρ x).of_le (by norm_num))).differentiableAt
      one_ne_zero
  have hφ_deriv : HasDerivAt φ (deriv φ (f x)) (localRep n f x (extChartAt (𝓘(ℝ, Euc n)) x x)) := by
    have heq : localRep n f x (extChartAt (𝓘(ℝ, Euc n)) x x) = f x := congrArg f hpt
    rw [heq]
    exact (hφ.differentiable (by simp) (f x)).hasDerivAt
  have h1 : HasFDerivAt (fun z => (1 : ℝ) - localRep n ρ x z)
      (-(fderiv ℝ (localRep n ρ x) (extChartAt (𝓘(ℝ, Euc n)) x x)))
      (extChartAt (𝓘(ℝ, Euc n)) x x) := by
    simpa using (hasFDerivAt_const (1 : ℝ) _).fun_sub hρ_diff.hasFDerivAt
  have h2 := h1.fun_mul hf_diff.hasFDerivAt
  have h3 := hρ_diff.hasFDerivAt.fun_mul (hφ_deriv.comp_hasFDerivAt _ hf_diff.hasFDerivAt)
  have h4 := h2.fun_add h3
  have hloc : localRep n (fun y => (1 - ρ y) * f y + ρ y * φ (f y)) x =
      fun z => (1 - localRep n ρ x z) * localRep n f x z +
        localRep n ρ x z * (φ ∘ localRep n f x) z := rfl
  rw [hloc, h4.fderiv]
  have hfpt : localRep n f x (extChartAt (𝓘(ℝ, Euc n)) x x) = f x := congrArg f hpt
  have hρpt : localRep n ρ x (extChartAt (𝓘(ℝ, Euc n)) x x) = ρ x := congrArg ρ hpt
  simp only [add_apply, smul_apply, neg_apply, Function.comp_apply, smul_eq_mul, hfpt, hρpt]
  ring

private lemma isCriticalPt_add_const_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (c : ℝ) {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x) :
    IsCriticalPt n (fun y => f y + c) x ↔ IsCriticalPt n f x := by
  have hfc : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) (fun y => f y + c) x :=
    hf.add (mdifferentiableAt_const (c := c))
  rw [isCriticalPt_iff_localRep hfc, isCriticalPt_iff_localRep hf]
  have hloc : localRep n (fun y => f y + c) x = fun z => localRep n f x z + c := rfl
  rw [hloc, fderiv_add_const]

private lemma isNondegenerateCrit_add_const_iff {n : ℕ} {M : Type*} [TopologicalSpace M]
    [ChartedSpace (Euc n) M] {f : M → ℝ} (c : ℝ) {x : M}
    (hf : MDifferentiableAt (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) f x) :
    IsNondegenerateCrit n (fun y => f y + c) x ↔ IsNondegenerateCrit n f x := by
  unfold IsNondegenerateCrit
  rw [isCriticalPt_add_const_iff c hf]
  have hfd : fderiv ℝ (localRep n (fun y => f y + c) x) = fderiv ℝ (localRep n f x) := by
    ext z v
    have hloc : localRep n (fun y => f y + c) x = fun w => localRep n f x w + c := rfl
    rw [hloc, fderiv_add_const]
  rw [hfd]

/-- **Milnor Theorem 4.1 (Modifying a Morse Critical Value Along a Trajectory Tube)**:
On a Hausdorff smooth `n`-manifold `M`, given `f : M → ℝ` smooth, levels `a < b`, disjoint compact
trajectory tubes `T_p, T_q` containing critical points `p, q` (with `p` the only critical point of
`f` in `T_p`, `f p ∈ Ioo a b`, target `c_new ∈ Ioo a b`), and a smooth trajectory-invariant bump
`ρ_p : M → [0, 1]` supported in `T_p`, identically `1` near `p`, and constant along a gradient-like
direction at every regular point of `T_p`, there exists `f_mod : M → ℝ` such that:
1. `ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_mod`,
2. `f_mod p = c_new`,
3. `f_mod = f` on `T_q` (keeping `f(q)` fixed) and outside `T_p`,
4. `f_mod = f` for all `x` with `f x ≤ a'` or `b' ≤ f x` (for some `a < a'`, `b' < b`),
5. `{x : M | IsCriticalPt n f_mod x} = {x : M | IsCriticalPt n f x}` (ZERO new critical points!),
6. `∀ x, IsNondegenerateCrit n f_mod x ↔ IsNondegenerateCrit n f x` (preserves Morse property!),
7. Every gradient-like vector `v` with `mfderivReal f x v > 0` and `mfderivReal ρ_p x v = 0`
   remains strictly gradient-like for `f_mod` (`mfderivReal f_mod x v > 0`). -/
theorem milnor_theorem_4_1_critical_value_shift {n : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {a b c_new : ℝ} {p q : M}
    (hfp : f p ∈ Ioo a b) (hc : c_new ∈ Ioo a b)
    {T_p T_q : Set M} (hTp_comp : IsCompact T_p) (hdisj : Disjoint T_p T_q)
    (hq_mem : q ∈ T_q) (hTp_crit : ∀ x ∈ T_p, IsCriticalPt n f x → x = p)
    {ρ_p : M → ℝ} (hρ_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ ρ_p)
    (hρ_Icc : ∀ x, ρ_p x ∈ Icc (0 : ℝ) 1)
    (hρ_zero : ∀ x ∉ T_p, ρ_p x = 0)
    (hρ_one_p : ρ_p =ᶠ[𝓝 p] fun _ => (1 : ℝ))
    (hgrad_like : ∀ x ∈ T_p, ¬ IsCriticalPt n f x →
      ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x, 0 < mfderivReal n f x v ∧ mfderivReal n ρ_p x v = 0) :
    ∃ f_mod : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_mod ∧
      f_mod p = c_new ∧
      f_mod q = f q ∧
      (∀ x ∈ T_q, f_mod x = f x) ∧
      (∀ x ∉ T_p, f_mod x = f x) ∧
      (∃ a' b', a < a' ∧ b' < b ∧ ∀ x : M, (f x ≤ a' ∨ b' ≤ f x) → f_mod x = f x) ∧
      {x : M | IsCriticalPt n f_mod x} = {x : M | IsCriticalPt n f x} ∧
      (∀ x : M, IsNondegenerateCrit n f_mod x ↔ IsNondegenerateCrit n f x) ∧
      (∀ x : M, ∀ v : TangentSpace (𝓘(ℝ, Euc n)) x,
        0 < mfderivReal n f x v → mfderivReal n ρ_p x v = 0 → 0 < mfderivReal n f_mod x v) := by
  obtain ⟨φ, a', b', η, ha', hb', hη, hφ_sm, hφ_pos, hφ_le, hφ_ge, hφ_mid, hφ_p⟩ :=
    exists_smooth_value_shift_1d_in_Ioo hfp hc
  let f_mod : M → ℝ := fun x => (1 - ρ_p x) * f x + ρ_p x * φ (f x)
  have hf_mod_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_mod :=
    ((contMDiff_const.sub hρ_sm).mul hf).add (hρ_sm.mul (hφ_sm.contMDiff.comp hf))
  have hf_mod_out : ∀ x ∉ T_p, f_mod x = f x := fun x hx => by
    simp [f_mod, hρ_zero x hx]
  have hf_mod_Tq : ∀ x ∈ T_q, f_mod x = f x := fun x hx =>
    hf_mod_out x (Set.disjoint_right.mp hdisj hx)
  have hf_mod_ev_out : ∀ x ∉ T_p, f_mod =ᶠ[𝓝 x] f := fun x hx => by
    filter_upwards [hTp_comp.isClosed.isOpen_compl.mem_nhds hx] with y hy
    exact hf_mod_out y hy
  have hf_mod_ev_p : f_mod =ᶠ[𝓝 p] fun x => f x + (c_new - f p) := by
    have hf_nhds : ∀ᶠ x in 𝓝 p, f x ∈ Ioo (f p - η) (f p + η) :=
      hf.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
    filter_upwards [hρ_one_p, hf_nhds] with x hρx hfx
    simp only [f_mod, hρx, sub_self, zero_mul, zero_add, one_mul]
    exact hφ_mid (f x) ⟨hfx.1.le, hfx.2.le⟩
  have hfp_eq : f_mod p = c_new := by
    have h1 := hf_mod_ev_p.eq_of_nhds
    linarith
  have hgrad_pres : ∀ x : M, ∀ v : TangentSpace (𝓘(ℝ, Euc n)) x,
      0 < mfderivReal n f x v → mfderivReal n ρ_p x v = 0 → 0 < mfderivReal n f_mod x v := by
    intro x v hfv hρv
    rw [mfderivReal_milnor_mod hf hρ_sm hφ_sm x v, hρv, mul_zero, zero_add]
    have hcoeff : 0 < (1 - ρ_p x) + ρ_p x * deriv φ (f x) := by
      have hρ_mem := hρ_Icc x
      have hpos := hφ_pos (f x)
      rcases eq_or_lt_of_le hρ_mem.1 with h0 | hpos_ρ
      · rw [← h0]; norm_num
      · have h1 : 0 ≤ 1 - ρ_p x := sub_nonneg.mpr hρ_mem.2
        have h2 : 0 < ρ_p x * deriv φ (f x) := mul_pos hpos_ρ hpos
        linarith
    exact mul_pos hcoeff hfv
  have hcrit_eq : {x : M | IsCriticalPt n f_mod x} = {x : M | IsCriticalPt n f x} := by
    ext x
    simp only [Set.mem_ofPred_eq]
    by_cases hxTp : x ∈ T_p
    · by_cases hxp : x = p
      · subst hxp
        rw [isCriticalPt_congr_of_eventuallyEq hf_mod_ev_p,
          isCriticalPt_add_const_iff (c_new - f x) ((hf x).mdifferentiableAt (by simp))]
      · have hnot_f : ¬ IsCriticalPt n f x := fun hc_f => hxp (hTp_crit x hxTp hc_f)
        obtain ⟨v, hfv, hρv⟩ := hgrad_like x hxTp hnot_f
        have hmod_v : 0 < mfderivReal n f_mod x v := hgrad_pres x v hfv hρv
        have hnot_mod : ¬ IsCriticalPt n f_mod x := by
          intro hcm
          rw [← mfderivReal_eq_zero_iff n] at hcm
          rw [hcm] at hmod_v
          simp at hmod_v
        exact iff_of_false hnot_mod hnot_f
    · exact isCriticalPt_congr_of_eventuallyEq (hf_mod_ev_out x hxTp)
  have hnd_iff : ∀ x : M, IsNondegenerateCrit n f_mod x ↔ IsNondegenerateCrit n f x := by
    intro x
    by_cases hxTp : x ∈ T_p
    · by_cases hxp : x = p
      · subst hxp
        rw [isNondegenerateCrit_congr_of_eventuallyEq hf_mod_ev_p,
          isNondegenerateCrit_add_const_iff (c_new - f x) ((hf x).mdifferentiableAt (by simp))]
      · have hnot_f : ¬ IsCriticalPt n f x := fun hc_f => hxp (hTp_crit x hxTp hc_f)
        have hnot_mod : ¬ IsCriticalPt n f_mod x := by
          intro hcm
          have hmem : x ∈ {y : M | IsCriticalPt n f_mod y} := hcm
          rw [hcrit_eq] at hmem
          exact hnot_f hmem
        exact iff_of_false (fun h => hnot_mod h.1) (fun h => hnot_f h.1)
    · exact isNondegenerateCrit_congr_of_eventuallyEq (hf_mod_ev_out x hxTp)
  refine ⟨f_mod, hf_mod_sm, hfp_eq, hf_mod_Tq q hq_mem, hf_mod_Tq, hf_mod_out,
    ⟨a', b', ha', hb', fun x hx => ?_⟩, hcrit_eq, hnd_iff, hgrad_pres⟩
  rcases hx with hle | hge
  · simp [f_mod, hφ_le (f x) hle]; ring
  · simp [f_mod, hφ_ge (f x) hge]; ring

end MilnorTheorem41

/-! ## Part 3: Milnor Theorem 4.8 — Iterative Index-Ordering & Self-Indexing -/

section MilnorTheorem48

/-- One elementary Milnor adjacent index-inversion swap on a finite set of `m` critical values:
there exists a pair `(p, q)` with `idx p < idx q`, `val q < val p`, and NO other critical value
strictly between `val q` and `val p`, and `val'` swaps `val p` and `val q` while fixing all others. -/
def IsAdjacentInversionSwap {m : ℕ} (idx : Fin m → ℕ) (val val' : Fin m → ℝ) : Prop :=
  ∃ p q : Fin m,
    idx p < idx q ∧
    val q < val p ∧
    (∀ r : Fin m, ¬ (val q < val r ∧ val r < val p)) ∧
    val' p = val q ∧ val' q = val p ∧
    ∀ r : Fin m, r ≠ p → r ≠ q → val' r = val r

/-- Number of index-inversions `(p, q)` with `idx p < idx q` and `val q < val p`. -/
def indexInversionSet {m : ℕ} (idx : Fin m → ℕ) (val : Fin m → ℝ) : Finset (Fin m × Fin m) :=
  (Finset.univ ×ˢ Finset.univ).filter fun pq => idx pq.1 < idx pq.2 ∧ val pq.2 < val pq.1

/-- **Milnor Combinatorial Rearrangement (`exists_index_ordering_swaps`)**:
Any finite list of `m` critical points with indices `idx : Fin m → ℕ` and pairwise distinct values
`val : Fin m → ℝ` can be sorted into strict index-monotone order (`idx i < idx j → val' i < val' j`)
by a finite chain of value-adjacent inversion swaps `(p, q)` with `idx p < idx q` and `val q < val p`
(each realized geometrically by Part 1 disjointness + Part 2 Milnor Theorem 4.1). -/
theorem exists_index_ordering_swaps {m : ℕ} (idx : Fin m → ℕ) (val : Fin m → ℝ)
    (hinj : Function.Injective val) :
    ∃ (N : ℕ) (chain : Fin (N + 1) → Fin m → ℝ),
      chain 0 = val ∧
      (∀ k : Fin N, IsAdjacentInversionSwap idx (chain k.castSucc) (chain k.succ)) ∧
      Function.Injective (chain (Fin.last N)) ∧
      Set.range (chain (Fin.last N)) = Set.range val ∧
      ∀ i j : Fin m, idx i < idx j → chain (Fin.last N) i < chain (Fin.last N) j := by
  have hmain : ∀ (c : ℕ) (v : Fin m → ℝ),
      Function.Injective v →
      (indexInversionSet idx v).card = c →
      ∃ (N : ℕ) (chain : Fin (N + 1) → Fin m → ℝ),
        chain 0 = v ∧
        (∀ k : Fin N, IsAdjacentInversionSwap idx (chain k.castSucc) (chain k.succ)) ∧
        Function.Injective (chain (Fin.last N)) ∧
        Set.range (chain (Fin.last N)) = Set.range v ∧
        ∀ i j : Fin m, idx i < idx j → chain (Fin.last N) i < chain (Fin.last N) j := by
    intro c
    induction c using Nat.strong_induction_on with
    | _ c ih =>
      intro v hv_inj hcard
      by_cases hne : (indexInversionSet idx v).Nonempty
      · -- Choose an inversion `(p, q)` minimizing the number of values strictly between `v q` and `v p`
        let between : Fin m × Fin m → ℕ := fun pq =>
          (Finset.univ.filter fun r : Fin m => v pq.2 < v r ∧ v r < v pq.1).card
        obtain ⟨⟨p, q⟩, hpq_mem, hpq_min⟩ := (indexInversionSet idx v).exists_min_image between hne
        have hpq_spec := (Finset.mem_filter.mp hpq_mem).2
        have hidx_lt : idx p < idx q := hpq_spec.1
        have hv_lt : v q < v p := hpq_spec.2
        have hpq_ne : p ≠ q := fun h => (lt_irrefl (idx p)) (h ▸ hidx_lt)
        have hadj : ∀ r : Fin m, ¬ (v q < v r ∧ v r < v p) := by
          intro r ⟨hqr, hrp⟩
          by_cases hidx_r : idx r < idx q
          · have hrq_mem : (r, q) ∈ indexInversionSet idx v :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hidx_r, hqr⟩
            have hsub : (Finset.univ.filter fun s : Fin m => v q < v s ∧ v s < v r) ⊂
                (Finset.univ.filter fun s : Fin m => v q < v s ∧ v s < v p) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun s hs => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hs with ⟨_, hs1, hs2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs1, hs2.trans hrp⟩
              · have hr_in : r ∈ Finset.univ.filter fun s : Fin m => v q < v s ∧ v s < v p :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, hrp⟩
                rw [← heq] at hr_in
                exact lt_irrefl (v r) (Finset.mem_filter.mp hr_in).2.2
            have hcard_lt : between (r, q) < between (p, q) := Finset.card_lt_card hsub
            exact not_lt_of_ge (hpq_min (r, q) hrq_mem) hcard_lt
          · have hpr_idx : idx p < idx r := lt_of_lt_of_le hidx_lt (not_lt.mp hidx_r)
            have hpr_mem : (p, r) ∈ indexInversionSet idx v :=
              Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩,
                hpr_idx, hrp⟩
            have hsub : (Finset.univ.filter fun s : Fin m => v r < v s ∧ v s < v p) ⊂
                (Finset.univ.filter fun s : Fin m => v q < v s ∧ v s < v p) := by
              rw [Finset.ssubset_iff_subset_ne]
              refine ⟨fun s hs => ?_, fun heq => ?_⟩
              · rcases Finset.mem_filter.mp hs with ⟨_, hs1, hs2⟩
                exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr.trans hs1, hs2⟩
              · have hr_in : r ∈ Finset.univ.filter fun s : Fin m => v q < v s ∧ v s < v p :=
                  Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqr, hrp⟩
                rw [← heq] at hr_in
                exact lt_irrefl (v r) (Finset.mem_filter.mp hr_in).2.1
            have hcard_lt : between (p, r) < between (p, q) := Finset.card_lt_card hsub
            exact not_lt_of_ge (hpq_min (p, r) hpr_mem) hcard_lt
        let v' : Fin m → ℝ := v ∘ Equiv.swap p q
        have hv'_inj : Function.Injective v' := hv_inj.comp (Equiv.swap p q).injective
        have hv'_range : Set.range v' = Set.range v :=
          (Equiv.swap p q).surjective.range_comp v
        have hv'_p : v' p = v q := by simp [v']
        have hv'_q : v' q = v p := by simp [v']
        have hv'_other : ∀ r : Fin m, r ≠ p → r ≠ q → v' r = v r := fun r hrp hrq => by
          simp [v', Equiv.swap_apply_of_ne_of_ne hrp hrq]
        have hswap : IsAdjacentInversionSwap idx v v' :=
          ⟨p, q, hidx_lt, hv_lt, hadj, hv'_p, hv'_q, hv'_other⟩
        -- Because `(p, q)` are adjacent in `v`, `indexInversionSet idx v' ⊆ (indexInversionSet idx v).erase (p, q)`
        have hsub_inv : indexInversionSet idx v' ⊆ (indexInversionSet idx v).erase (p, q) := by
          intro ab hab
          rcases ab with ⟨a, b⟩
          have hab_spec := (Finset.mem_filter.mp hab).2
          have hab_ne : (a, b) ≠ (p, q) := by
            rintro ⟨rfl, rfl⟩
            rw [hv'_p, hv'_q] at hab_spec
            linarith
          refine Finset.mem_erase.mpr ⟨hab_ne, Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hab_spec.1, ?_⟩⟩
          -- Show `v b < v a` from `v' b < v' a` using adjacency of `(p, q)`
          have hord : v' b < v' a := hab_spec.2
          by_cases hap : a = p
          · subst a
            rw [hv'_p] at hord
            by_cases hbq : b = q
            · subst b; exact (hab_ne rfl).elim
            · by_cases hbp : b = p
              · subst b; exact (lt_irrefl _ hab_spec.1).elim
              · rw [hv'_other b hbp hbq] at hord
                exact hord.trans hv_lt
          · by_cases haq : a = q
            · subst a
              rw [hv'_q] at hord
              by_cases hbp : b = p
              · subst b
                exact (not_lt_of_gt hidx_lt hab_spec.1).elim
              · by_cases hbq : b = q
                · subst b; exact (lt_irrefl _ hab_spec.1).elim
                · rw [hv'_other b hbp hbq] at hord
                  have hne_vq : v b ≠ v q := fun h => hbq (hv_inj h)
                  rcases lt_or_gt_of_ne hne_vq with hlt | hgt
                  · exact hlt
                  · exact (hadj b ⟨hgt, hord⟩).elim
            · rw [hv'_other a hap haq] at hord
              by_cases hbp : b = p
              · subst b
                rw [hv'_p] at hord
                have hne_vp : v a ≠ v p := fun h => hap (hv_inj h)
                rcases lt_or_gt_of_ne hne_vp with hlt | hgt
                · exact (hadj a ⟨hord, hlt⟩).elim
                · exact hgt
              · by_cases hbq : b = q
                · subst b
                  rw [hv'_q] at hord
                  exact hv_lt.trans hord
                · rw [hv'_other b hbp hbq] at hord
                  exact hord
        have hcard_lt : (indexInversionSet idx v').card < c := by
          have h1 : (indexInversionSet idx v').card ≤ ((indexInversionSet idx v).erase (p, q)).card :=
            Finset.card_le_card hsub_inv
          have h2 : ((indexInversionSet idx v).erase (p, q)).card < (indexInversionSet idx v).card :=
            Finset.card_erase_lt_of_mem hpq_mem
          omega
        obtain ⟨N', chain', h0', hsteps', hinj', hrange', hmono'⟩ :=
          ih (indexInversionSet idx v').card hcard_lt v' hv'_inj rfl
        let chain : Fin (N' + 1 + 1) → Fin m → ℝ := Fin.cons v chain'
        have hlast_eq : chain (Fin.last (N' + 1)) = chain' (Fin.last N') := by
          rw [← Fin.succ_last]
          rfl
        refine ⟨N' + 1, chain, rfl, ?_, ?_, ?_, ?_⟩
        · intro k
          refine Fin.cases ?_ ?_ k
          · simpa [chain, h0'] using hswap
          · intro j
            simpa [chain] using hsteps' j
        · rw [hlast_eq]; exact hinj'
        · rw [hlast_eq, hrange', hv'_range]
        · intro i j hij
          rw [hlast_eq]
          exact hmono' i j hij
      · -- Base case: zero inversions already!
        refine ⟨0, fun _ => v, rfl, fun k => k.elim0, hv_inj, rfl, fun i j hij => ?_⟩
        have hnot : (i, j) ∉ indexInversionSet idx v := fun hm => hne ⟨(i, j), hm⟩
        simp only [indexInversionSet, Finset.mem_filter, Finset.mem_product, Finset.mem_univ,
          true_and, not_and, not_lt] at hnot
        have hle : v i ≤ v j := hnot hij
        have hne_val : v i ≠ v j := fun h => (lt_irrefl (idx i)) (hv_inj h ▸ hij)
        exact lt_of_le_of_ne hle hne_val
  exact hmain (indexInversionSet idx val).card val hinj rfl

/-- **Milnor Theorem 4.8 (Self-Indexing Morse Values in Dimension ≤ 5)**:
Given finitely many critical points `p : Fin m → M` with indices `idx : Fin m → Fin 6` and compact
trajectory tubes `T : Fin m → Set M` disjoint between every `i ≠ j` with `idx i ≤ idx j`,
iteratively applying Milnor Theorem 4.1 (`milnor_theorem_4_1_critical_value_shift`) produces a
smooth function `f_new : M → ℝ` with:
- the exact same critical points and nondegeneracy (zero new critical points),
- unchanged outside `⋃ i, T i`,
- pairwise distinct self-indexed critical values `f_new (p i) ∈ ((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)`,
- all index-`k` critical points strictly below all index-`(k + 1)` critical points, and
- a clean regular middle level `5 / 2` strictly separating `{0, 1, 2}`-handles below from
  `{3, 4, 5}`-handles above! -/
theorem milnor_self_indexing_values {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [T2Space M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {a b : ℝ} (ha : a < -(1 / 4 : ℝ)) (hb : (21 / 4 : ℝ) < b)
    {p : Fin m → M}
    (hcrit_set : {x : M | IsCriticalPt n f x} = Set.range p)
    (hfp_Ioo : ∀ i : Fin m, f (p i) ∈ Ioo a b)
    (idx : Fin m → Fin 6)
    {T : Fin m → Set M} (hT_comp : ∀ i, IsCompact (T i)) (hT_mem : ∀ i, p i ∈ T i)
    (hT_disj_le : ∀ i j : Fin m, i ≠ j → idx i ≤ idx j → Disjoint (T i) (T j))
    {ρ : Fin m → M → ℝ}
    (hρ_sm : ∀ i, ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ (ρ i))
    (hρ_Icc : ∀ i x, ρ i x ∈ Icc (0 : ℝ) 1)
    (hρ_zero : ∀ i x, x ∉ T i → ρ i x = 0)
    (hρ_one : ∀ i, ρ i =ᶠ[𝓝 (p i)] fun _ => (1 : ℝ))
    (hgrad : ∀ i, ∀ x ∈ T i, ¬ IsCriticalPt n f x →
      ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x, 0 < mfderivReal n f x v ∧ mfderivReal n (ρ i) x v = 0) :
    ∃ f_new : M → ℝ,
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_new ∧
      {x : M | IsCriticalPt n f_new x} = {x : M | IsCriticalPt n f x} ∧
      (∀ x : M, IsNondegenerateCrit n f_new x ↔ IsNondegenerateCrit n f x) ∧
      (∀ x : M, (∀ i : Fin m, x ∉ T i) → f_new x = f x) ∧
      (∀ i : Fin m, f_new (p i) ∈ Ioo ((idx i : ℝ) - 1 / 4) ((idx i : ℝ) + 1 / 4)) ∧
      Function.Injective (fun i : Fin m => f_new (p i)) ∧
      (∀ i j : Fin m, idx i < idx j → f_new (p i) < f_new (p j)) ∧
      (∀ x : M, f_new x = 5 / 2 → ¬ IsCriticalPt n f_new x) ∧
      (∀ i : Fin m, (idx i : ℕ) ≤ 2 → f_new (p i) < 5 / 2) ∧
      (∀ i : Fin m, 3 ≤ (idx i : ℕ) → 5 / 2 < f_new (p i)) := by
  have hT_disj : ∀ i j : Fin m, i ≠ j → Disjoint (T i) (T j) := by
    intro i j hij
    rcases le_total (idx i) (idx j) with hle | hle
    · exact hT_disj_le i j hij hle
    · exact (hT_disj_le j i hij.symm hle).symm
  -- Explicit pairwise-distinct target critical values inside `((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)`
  let target : Fin m → ℝ := fun i =>
    ((idx i : ℕ) : ℝ) - 1 / 8 + ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1))
  have htarget_Ioo : ∀ i : Fin m, target i ∈ Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4) := by
    intro i
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hi_nonneg : (0 : ℝ) ≤ (i : ℕ) := Nat.cast_nonneg i.1
    have hi_lt : ((i : ℕ) : ℝ) < (m : ℝ) + 1 := by
      have : (i : ℕ) < m := i.2
      have : ((i : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr this
      linarith
    have hfrac_nonneg : 0 ≤ ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) := by positivity
    have hfrac_lt : ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity : (0 : ℝ) < 4 * ((m : ℝ) + 1)) (by norm_num : (0 : ℝ) < 4)]
      linarith
    exact ⟨by dsimp [target]; linarith, by dsimp [target]; linarith⟩
  have htarget_ab : ∀ i : Fin m, target i ∈ Ioo a b := by
    intro i
    have hi_le : ((idx i : ℕ) : ℝ) ≤ 5 := by
      have : (idx i : ℕ) ≤ 5 := Nat.lt_succ_iff.mp (idx i).2
      exact_mod_cast this
    have hi_nn : (0 : ℝ) ≤ ((idx i : ℕ) : ℝ) := Nat.cast_nonneg _
    have hmem := htarget_Ioo i
    exact ⟨by linarith [hmem.1], by linarith [hmem.2]⟩
  have htarget_inj : Function.Injective target := by
    intro i j hij
    have hm_pos : (0 : ℝ) < (m : ℝ) + 1 := by positivity
    have hfi : 0 ≤ ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) ∧
        ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : ((i : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr i.2
      linarith
    have hfj : 0 ≤ ((j : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) ∧
        ((j : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
      refine ⟨by positivity, ?_⟩
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : ((j : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr j.2
      linarith
    have hidx_eq : (idx i : ℕ) = (idx j : ℕ) := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hle : ((idx i : ℕ) : ℝ) + 1 ≤ ((idx j : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hlt
        dsimp [target] at hij
        linarith
      · have hle : ((idx j : ℕ) : ℝ) + 1 ≤ ((idx i : ℕ) : ℝ) := by
          exact_mod_cast Nat.succ_le_of_lt hgt
        dsimp [target] at hij
        linarith
    have hfrac_eq : ((i : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) = ((j : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) := by
      dsimp [target] at hij
      rw [hidx_eq] at hij
      linarith
    have hnat_eq : ((i : ℕ) : ℝ) = ((j : ℕ) : ℝ) := by
      have hne : (4 * ((m : ℝ) + 1)) ≠ 0 := by positivity
      exact (div_left_inj' hne).mp hfrac_eq
    exact Fin.ext (Nat.cast_injective hnat_eq)
  -- Induction on `k ≤ m`: shift critical points `0, 1, ..., k - 1` inside their disjoint tubes
  have hind : ∀ (k : ℕ), k ≤ m →
      ∃ g : M → ℝ,
        ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g ∧
        {x : M | IsCriticalPt n g x} = {x : M | IsCriticalPt n f x} ∧
        (∀ x : M, IsNondegenerateCrit n g x ↔ IsNondegenerateCrit n f x) ∧
        (∀ x : M, (∀ i : Fin m, i.1 < k → x ∉ T i) → g x = f x) ∧
        (∀ i : Fin m, i.1 < k → g (p i) = target i) := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨f, hf, rfl, fun _ => Iff.rfl, fun _ _ => rfl, fun _ hi => (Nat.not_lt_zero _ hi).elim⟩
    | succ k ih =>
      intro hkm
      obtain ⟨g, hg_sm, hg_crit, hg_nd, hg_out, hg_val⟩ := ih (Nat.le_of_succ_le hkm)
      let ik : Fin m := ⟨k, hkm⟩
      -- On `T ik`, `g =ᶠ[𝓝 x] f` because `T ik` is disjoint from all previous closed tubes `T j` (`j < k`)
      let prevUnion : Set M := ⋃ (j : Fin m) (_ : j.1 < k), T j
      have hprev_closed : IsClosed prevUnion := by
        refine isClosed_iUnion_of_finite fun j => ?_
        by_cases hj : j.1 < k
        · simp only [hj, Set.iUnion_true]
          exact (hT_comp j).isClosed
        · simp only [hj, Set.iUnion_of_empty]
          exact isClosed_empty
      have hg_ev_Tik : ∀ x ∈ T ik, g =ᶠ[𝓝 x] f := by
        intro x hx
        have hx_not_prev : x ∉ prevUnion := by
          simp only [prevUnion, Set.mem_iUnion, exists_prop, not_exists, not_and]
          intro j hjk hxTj
          have hne : ik ≠ j := fun h => by
            have : k = j.1 := congrArg Fin.val h
            omega
          exact Set.disjoint_left.mp (hT_disj ik j hne) hx hxTj
        filter_upwards [hprev_closed.isOpen_compl.mem_nhds hx_not_prev] with y hy
        apply hg_out y
        intro j hjk hyTj
        exact hy (Set.mem_iUnion.mpr ⟨j, Set.mem_iUnion.mpr ⟨hjk, hyTj⟩⟩)
      have hg_pik : g (p ik) = f (p ik) := (hg_ev_Tik (p ik) (hT_mem ik)).eq_of_nhds
      have hTik_crit : ∀ x ∈ T ik, IsCriticalPt n g x → x = p ik := by
        intro x hxT hcg
        have hcf : IsCriticalPt n f x := by
          have : x ∈ {y : M | IsCriticalPt n g y} := hcg
          rwa [hg_crit] at this
        have hmem : x ∈ Set.range p := by
          rw [← hcrit_set]
          exact hcf
        rcases hmem with ⟨j, rfl⟩
        by_contra hne
        have hij : ik ≠ j := fun h => hne (congrArg p h.symm)
        exact Set.disjoint_left.mp (hT_disj ik j hij) hxT (hT_mem j)
      have hgrad_g : ∀ x ∈ T ik, ¬ IsCriticalPt n g x →
          ∃ v : TangentSpace (𝓘(ℝ, Euc n)) x, 0 < mfderivReal n g x v ∧ mfderivReal n (ρ ik) x v = 0 := by
        intro x hxT hnot_g
        have hnot_f : ¬ IsCriticalPt n f x := by
          intro hcf
          have : x ∈ {y : M | IsCriticalPt n g y} := by rw [hg_crit]; exact hcf
          exact hnot_g this
        obtain ⟨v, hfv, hρv⟩ := hgrad ik x hxT hnot_f
        refine ⟨v, ?_, hρv⟩
        rwa [mfderivReal_congr_of_eventuallyEq (hg_ev_Tik x hxT)]
      obtain ⟨φ, _, _, η, _, _, hη, hφ_sm, hφ_pos, _, _, hφ_mid, _⟩ :=
        exists_smooth_value_shift_1d_in_Ioo (hg_pik.symm ▸ hfp_Ioo ik) (htarget_ab ik)
      let g' : M → ℝ := fun x => (1 - ρ ik x) * g x + ρ ik x * φ (g x)
      have hg'_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g' :=
        ((contMDiff_const.sub (hρ_sm ik)).mul hg_sm).add
          ((hρ_sm ik).mul (hφ_sm.contMDiff.comp hg_sm))
      have hg'_out_Tik : ∀ x ∉ T ik, g' x = g x := fun x hx => by
        simp [g', hρ_zero ik x hx]
      have hg'_ev_out : ∀ x ∉ T ik, g' =ᶠ[𝓝 x] g := fun x hx => by
        filter_upwards [(hT_comp ik).isClosed.isOpen_compl.mem_nhds hx] with y hy
        exact hg'_out_Tik y hy
      have hg'_ev_pik : g' =ᶠ[𝓝 (p ik)] fun x => g x + (target ik - g (p ik)) := by
        have hg_nhds : ∀ᶠ x in 𝓝 (p ik), g x ∈ Ioo (g (p ik) - η) (g (p ik) + η) :=
          hg_sm.continuous.continuousAt.eventually (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hρ_one ik, hg_nhds] with x hρx hgx
        simp only [g', hρx, sub_self, zero_mul, zero_add, one_mul]
        exact hφ_mid (g x) ⟨hgx.1.le, hgx.2.le⟩
      have hg'_crit : {x : M | IsCriticalPt n g' x} = {x : M | IsCriticalPt n f x} := by
        rw [← hg_crit]
        ext x
        simp only [Set.mem_ofPred_eq]
        by_cases hxT : x ∈ T ik
        · by_cases hxp : x = p ik
          · rw [hxp, isCriticalPt_congr_of_eventuallyEq hg'_ev_pik,
              isCriticalPt_add_const_iff (target ik - g (p ik))
                ((hg_sm (p ik)).mdifferentiableAt (by simp))]
          · have hnot_g : ¬ IsCriticalPt n g x := fun hcg => hxp (hTik_crit x hxT hcg)
            obtain ⟨v, hgv, hρv⟩ := hgrad_g x hxT hnot_g
            have hpos_g' : 0 < mfderivReal n g' x v := by
              rw [mfderivReal_milnor_mod hg_sm (hρ_sm ik) hφ_sm x v, hρv, mul_zero, zero_add]
              have hcoeff : 0 < (1 - ρ ik x) + ρ ik x * deriv φ (g x) := by
                have hmem := hρ_Icc ik x
                have hpos := hφ_pos (g x)
                rcases eq_or_lt_of_le hmem.1 with h0 | hpos_ρ
                · rw [← h0]; norm_num
                · have h1 : 0 ≤ 1 - ρ ik x := sub_nonneg.mpr hmem.2
                  have h2 : 0 < ρ ik x * deriv φ (g x) := mul_pos hpos_ρ hpos
                  linarith
              exact mul_pos hcoeff hgv
            have hnot_g' : ¬ IsCriticalPt n g' x := by
              intro hcg'
              rw [← mfderivReal_eq_zero_iff n] at hcg'
              rw [hcg'] at hpos_g'
              simp at hpos_g'
            exact iff_of_false hnot_g' hnot_g
        · exact isCriticalPt_congr_of_eventuallyEq (hg'_ev_out x hxT)
      have hg'_nd : ∀ x : M, IsNondegenerateCrit n g' x ↔ IsNondegenerateCrit n f x := by
        intro x
        rw [← hg_nd x]
        by_cases hxT : x ∈ T ik
        · by_cases hxp : x = p ik
          · rw [hxp, isNondegenerateCrit_congr_of_eventuallyEq hg'_ev_pik,
              isNondegenerateCrit_add_const_iff (target ik - g (p ik))
                ((hg_sm (p ik)).mdifferentiableAt (by simp))]
          · have hnot_g : ¬ IsCriticalPt n g x := fun hcg => hxp (hTik_crit x hxT hcg)
            have hnot_g' : ¬ IsCriticalPt n g' x := by
              intro hcg'
              have hmem : x ∈ {y : M | IsCriticalPt n g' y} := hcg'
              rw [hg'_crit, ← hg_crit] at hmem
              exact hnot_g hmem
            exact iff_of_false (fun h => hnot_g' h.1) (fun h => hnot_g h.1)
        · exact isNondegenerateCrit_congr_of_eventuallyEq (hg'_ev_out x hxT)
      refine ⟨g', hg'_sm, hg'_crit, hg'_nd, ?_, ?_⟩
      · intro x hx
        have hx_not_ik : x ∉ T ik := hx ik (Nat.lt_succ_self k)
        rw [hg'_out_Tik x hx_not_ik]
        exact hg_out x fun i hi => hx i (Nat.lt_succ_of_lt hi)
      · intro i hi
        rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | heq
        · have hne : ik ≠ i := fun h => by
            have : k = i.1 := congrArg Fin.val h
            omega
          have hnot : p i ∉ T ik := Set.disjoint_right.mp (hT_disj ik i hne) (hT_mem i)
          rw [hg'_out_Tik (p i) hnot]
          exact hg_val i hlt
        · have hieq : i = ik := Fin.ext heq
          subst hieq
          have h1 := hg'_ev_pik.eq_of_nhds
          linarith
  obtain ⟨f_new, hf_sm, hcrit_eq, hnd_iff, hout, hvals⟩ := hind m le_rfl
  have hval_all : ∀ i : Fin m, f_new (p i) = target i := fun i => hvals i i.2
  have hval_Ioo : ∀ i : Fin m,
      f_new (p i) ∈ Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4) := fun i => by
    rw [hval_all i]
    exact htarget_Ioo i
  have hinj_vals : Function.Injective (fun i : Fin m => f_new (p i)) := by
    have heq : (fun i : Fin m => f_new (p i)) = target := funext hval_all
    rw [heq]
    exact htarget_inj
  have hmono : ∀ i j : Fin m, idx i < idx j → f_new (p i) < f_new (p j) := by
    intro i j hij
    have hi := hval_Ioo i
    have hj := hval_Ioo j
    have hstep : ((idx i : ℕ) : ℝ) + 1 ≤ ((idx j : ℕ) : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt hij
    linarith [hi.2, hj.1]
  have hlow : ∀ i : Fin m, (idx i : ℕ) ≤ 2 → f_new (p i) < 5 / 2 := by
    intro i hi
    have hmem := hval_Ioo i
    have h2 : ((idx i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hi
    linarith [hmem.2]
  have hhigh : ∀ i : Fin m, 3 ≤ (idx i : ℕ) → 5 / 2 < f_new (p i) := by
    intro i hi
    have hmem := hval_Ioo i
    have h3 : (3 : ℝ) ≤ ((idx i : ℕ) : ℝ) := by exact_mod_cast hi
    linarith [hmem.1]
  have hreg_mid : ∀ x : M, f_new x = 5 / 2 → ¬ IsCriticalPt n f_new x := by
    intro x hx hcrit_x
    have hmem : x ∈ {y : M | IsCriticalPt n f_new y} := hcrit_x
    rw [hcrit_eq, hcrit_set] at hmem
    rcases hmem with ⟨i, rfl⟩
    by_cases hle : (idx i : ℕ) ≤ 2
    · linarith [hlow i hle]
    · have hge : 3 ≤ (idx i : ℕ) := by omega
      linarith [hhigh i hge]
  refine ⟨f_new, hf_sm, hcrit_eq, hnd_iff, fun x hx => hout x fun i _ => hx i,
    hval_Ioo, hinj_vals, hmono, hreg_mid, hlow, hhigh⟩

/-- **Smooth Strictly Increasing Interpolation on `ℝ`**:
Given any strictly increasing finite sequences `x, y : Fin k → ℝ`, there exists a `C^∞`
diffeomorphism `ψ : ℝ → ℝ` with `deriv ψ t > 0` everywhere such that `ψ (x i) = y i` for all `i`
and `ψ` has slope `1` on a neighborhood of every `x i`. -/
theorem exists_smooth_strictMono_interp {k : ℕ} {x y : Fin k → ℝ}
    (hx : StrictMono x) (hy : StrictMono y) :
    ∃ ψ : ℝ → ℝ,
      ContDiff ℝ ∞ ψ ∧
      (∀ t : ℝ, 0 < deriv ψ t) ∧
      (∀ i : Fin k, ψ (x i) = y i) ∧
      (∀ i : Fin k, ∃ η > 0, ∀ t ∈ Icc (x i - η) (x i + η), ψ t = t + (y i - x i)) := by
  cases k with
  | zero =>
    exact ⟨id, contDiff_id, fun t => by simp, fun i => i.elim0, fun i => i.elim0⟩
  | succ k =>
    -- If `k = 0` (single point), a pure translation suffices!
    cases k with
    | zero =>
      let c : ℝ := y 0 - x 0
      refine ⟨fun t => t + c, contDiff_id.add contDiff_const, fun t => by simp, ?_, ?_⟩
      · intro i
        fin_cases i
        dsimp [c]; ring
      · intro i
        fin_cases i
        exact ⟨1, zero_lt_one, fun _ _ => rfl⟩
    | succ k =>
      -- General case `k + 2 ≥ 2` points: place a `bumpExp` density on each gap `(x_j + δ, x_{j+1} - δ)`
      let m := k + 1
      let gap : Fin m → ℝ := fun j =>
        min (x j.succ - x j.castSucc) (y j.succ - y j.castSucc)
      have hgap_pos : ∀ j : Fin m, 0 < gap j := fun j =>
        lt_min (sub_pos.mpr (hx Fin.castSucc_lt_succ))
          (sub_pos.mpr (hy Fin.castSucc_lt_succ))
      let δ : ℝ := (Finset.univ.inf' Finset.univ_nonempty gap) / 4
      have hδ_pos : 0 < δ := by
        have hinf : 0 < Finset.univ.inf' Finset.univ_nonempty gap :=
          (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun j _ => hgap_pos j
        dsimp [δ]; linarith
      have hδ_x : ∀ j : Fin m, 4 * δ ≤ x j.succ - x j.castSucc := fun j => by
        have h1 : Finset.univ.inf' Finset.univ_nonempty gap ≤ gap j :=
          Finset.inf'_le gap (Finset.mem_univ j)
        have h2 : gap j ≤ x j.succ - x j.castSucc := min_le_left _ _
        dsimp [δ]; linarith
      have hδ_y : ∀ j : Fin m, 4 * δ ≤ y j.succ - y j.castSucc := fun j => by
        have h1 : Finset.univ.inf' Finset.univ_nonempty gap ≤ gap j :=
          Finset.inf'_le gap (Finset.mem_univ j)
        have h2 : gap j ≤ y j.succ - y j.castSucc := min_le_right _ _
        dsimp [δ]; linarith
      have hcx_exists : ∀ j : Fin m, ∃ c : ℝ,
          expUnitBumpIntegral c =
            ((y j.succ - δ) - (y j.castSucc + δ)) / ((x j.succ - δ) - (x j.castSucc + δ)) := by
        intro j
        have hnum : 0 < (y j.succ - δ) - (y j.castSucc + δ) := by linarith [hδ_y j]
        have hden : 0 < (x j.succ - δ) - (x j.castSucc + δ) := by linarith [hδ_x j]
        exact exists_expUnitBumpIntegral_eq (div_pos hnum hden)
      choose c hc using hcx_exists
      let factor : Fin m → ℝ → ℝ := fun j s =>
        bumpExp (x j.castSucc + δ) (x j.succ - δ) (c j) s
      let ρ : ℝ → ℝ := fun s => ∏ j : Fin m, factor j s
      have hρ_sm : ContDiff ℝ ∞ ρ := by
        have hprod : ∀ S : Finset (Fin m), ContDiff ℝ ∞ (fun s => ∏ j ∈ S, factor j s) := by
          intro S
          induction S using Finset.induction_on with
          | empty => simpa using (contDiff_const (c := (1 : ℝ)))
          | @insert a S ha ih =>
            have heq : (fun s => ∏ j ∈ insert a S, factor j s) =
                fun s => factor a s * ∏ j ∈ S, factor j s := by
              ext s; exact Finset.prod_insert ha
            rw [heq]
            exact (bumpExp_contDiff _ _ _).mul ih
        exact hprod Finset.univ
      have hρ_cont : Continuous ρ := hρ_sm.continuous
      have hρ_pos : ∀ s : ℝ, 0 < ρ s := fun s =>
        Finset.prod_pos fun j _ => bumpExp_pos _ _ _ _
      -- On each neighborhood `[x i - δ, x i + δ]`, EVERY factor equals `1`
      have hρ_near_x : ∀ (i : Fin (m + 1)) (s : ℝ),
          s ∈ Icc (x i - δ) (x i + δ) → ρ s = 1 := by
        intro i s hs
        refine Finset.prod_eq_one fun j _ => ?_
        have hlt_j : x j.castSucc + δ < x j.succ - δ := by linarith [hδ_x j]
        by_cases hij : i.1 ≤ j.1
        · have hxi : x i ≤ x j.castSucc := hx.monotone (Fin.mk_le_mk.mpr hij)
          exact bumpExp_eq_one_of_le hlt_j (by linarith [hs.2])
        · have hji : j.succ ≤ i := Fin.mk_le_mk.mpr (by omega)
          have hxj : x j.succ ≤ x i := hx.monotone hji
          exact bumpExp_eq_one_of_ge hlt_j (by linarith [hs.1])
      -- On the interior of gap `j`, all other factors equal `1`
      have hρ_gap : ∀ (j : Fin m) (s : ℝ),
          s ∈ Icc (x j.castSucc + δ) (x j.succ - δ) → ρ s = factor j s := by
        intro j s hs
        rw [show ρ s = ∏ l : Fin m, factor l s from rfl,
          Finset.prod_eq_single j]
        · intro l _ hlj
          have hlt_l : x l.castSucc + δ < x l.succ - δ := by linarith [hδ_x l]
          rcases lt_or_gt_of_ne hlj with hlt | hgt
          · have hle : x l.succ ≤ x j.castSucc := hx.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hlt))
            exact bumpExp_eq_one_of_ge hlt_l (by linarith [hs.1])
          · have hle : x j.succ ≤ x l.castSucc := hx.monotone (Fin.mk_le_mk.mpr (Nat.succ_le_of_lt hgt))
            exact bumpExp_eq_one_of_le hlt_l (by linarith [hs.2])
        · intro h; exact (h (Finset.mem_univ j)).elim
      -- Exact integral of `ρ` from `x j.castSucc` to `x j.succ` equals `y j.succ - y j.castSucc`
      have hint_step : ∀ j : Fin m,
          ∫ s in (x j.castSucc)..(x j.succ), ρ s = y j.succ - y j.castSucc := by
        intro j
        have hlt_j : x j.castSucc + δ < x j.succ - δ := by linarith [hδ_x j]
        have hsplit : ∫ s in (x j.castSucc)..(x j.succ), ρ s =
            (∫ s in (x j.castSucc)..(x j.castSucc + δ), ρ s) +
            (∫ s in (x j.castSucc + δ)..(x j.succ - δ), ρ s) +
            (∫ s in (x j.succ - δ)..(x j.succ), ρ s) := by
          rw [intervalIntegral.integral_add_adjacent_intervals
              (hρ_cont.intervalIntegrable _ _) (hρ_cont.intervalIntegrable _ _),
            intervalIntegral.integral_add_adjacent_intervals
              (hρ_cont.intervalIntegrable _ _) (hρ_cont.intervalIntegrable _ _)]
        have hI₁ : ∫ s in (x j.castSucc)..(x j.castSucc + δ), ρ s = δ := by
          have heq : EqOn ρ (fun _ => (1 : ℝ)) (uIcc (x j.castSucc) (x j.castSucc + δ)) := by
            intro s hs
            rw [Set.uIcc_of_le (by linarith)] at hs
            exact hρ_near_x j.castSucc s ⟨by linarith [hs.1], hs.2⟩
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        have hI₃ : ∫ s in (x j.succ - δ)..(x j.succ), ρ s = δ := by
          have heq : EqOn ρ (fun _ => (1 : ℝ)) (uIcc (x j.succ - δ) (x j.succ)) := by
            intro s hs
            rw [Set.uIcc_of_le (by linarith)] at hs
            exact hρ_near_x j.succ s ⟨hs.1, by linarith [hs.2]⟩
          rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
          ring
        have hI₂ : ∫ s in (x j.castSucc + δ)..(x j.succ - δ), ρ s =
            (y j.succ - δ) - (y j.castSucc + δ) := by
          have heq : EqOn ρ (factor j) (uIcc (x j.castSucc + δ) (x j.succ - δ)) := by
            intro s hs
            rw [Set.uIcc_of_le hlt_j.le] at hs
            exact hρ_gap j s hs
          rw [intervalIntegral.integral_congr heq, bumpExp_integral_eq hlt_j, hc j]
          exact mul_div_cancel₀ _ (sub_pos.mpr hlt_j).ne'
        rw [hsplit, hI₁, hI₂, hI₃]
        ring
      let ψ : ℝ → ℝ := fun t => y 0 + ∫ s in (x 0)..t, ρ s
      have hψ_deriv : ∀ t : ℝ, HasDerivAt ψ (ρ t) t := fun t => by
        have h1 := intervalIntegral.integral_hasDerivAt_right
          (hρ_cont.intervalIntegrable (x 0) t)
          hρ_cont.stronglyMeasurable.stronglyMeasurableAtFilter
          hρ_cont.continuousAt
        simpa [ψ] using h1.const_add (y 0)
      have hψ_sm : ContDiff ℝ ∞ ψ := contDiff_infty_of_hasDerivAt hψ_deriv hρ_sm
      have hψ_vals : ∀ i : Fin (m + 1), ψ (x i) = y i := by
        intro i
        induction i using Fin.induction with
        | zero => simp [ψ]
        | succ j ih =>
          dsimp [ψ] at ih ⊢
          rw [← intervalIntegral.integral_add_adjacent_intervals
            (hρ_cont.intervalIntegrable (x 0) (x j.castSucc))
            (hρ_cont.intervalIntegrable (x j.castSucc) (x j.succ)),
            hint_step j]
          linarith
      refine ⟨ψ, hψ_sm, fun t => by rw [(hψ_deriv t).deriv]; exact hρ_pos t, hψ_vals, ?_⟩
      intro i
      refine ⟨δ, hδ_pos, fun t ht => ?_⟩
      have hdiff : ψ t - ψ (x i) = t - x i := by
        dsimp [ψ]
        have h1 : (y 0 + ∫ s in (x 0)..t, ρ s) - (y 0 + ∫ s in (x 0)..(x i), ρ s) =
            ∫ s in (x i)..t, ρ s := by
          have := intervalIntegral.integral_add_adjacent_intervals (μ := volume)
            (hρ_cont.intervalIntegrable (x 0) (x i)) (hρ_cont.intervalIntegrable (x i) t)
          linarith
        rw [h1]
        have heq : EqOn ρ (fun _ => (1 : ℝ)) (uIcc (x i) t) := by
          intro s hs
          rcases le_total (x i) t with hle | hge
          · rw [Set.uIcc_of_le hle] at hs
            exact hρ_near_x i s ⟨by linarith [hs.1], hs.2.trans ht.2⟩
          · rw [Set.uIcc_of_ge hge] at hs
            exact hρ_near_x i s ⟨ht.1.trans hs.1, by linarith [hs.2]⟩
        rw [intervalIntegral.integral_congr heq, intervalIntegral.integral_const, smul_eq_mul, mul_one]
      rw [hψ_vals i] at hdiff
      linarith

/-- **Global Reparametrization Self-Indexing**:
Once finitely many critical points `p : Fin m → M` have pairwise distinct, index-monotone values
(`idx i < idx j → f (p i) < f (p j)`), a single global `C^∞` strictly increasing reparametrization
`f_new := ψ ∘ f` places every `f_new (p i)` in `((idx i : ℝ) - 1/4, (idx i : ℝ) + 1/4)` with
exact preservation of critical points, nondegeneracy, and clean regular middle level `5 / 2`. -/
theorem milnor_global_reparam_self_indexing {n m : ℕ} {M : Type*}
    [TopologicalSpace M] [ChartedSpace (Euc n) M] [IsManifold (𝓘(ℝ, Euc n)) ∞ M]
    {f : M → ℝ} (hf : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f)
    {p : Fin m → M} (hcrit_set : {x : M | IsCriticalPt n f x} = Set.range p)
    (idx : Fin m → Fin 6)
    (hval_inj : Function.Injective (fun i => f (p i)))
    (hidx_mono : ∀ i j : Fin m, idx i < idx j → f (p i) < f (p j)) :
    ∃ (ψ : ℝ → ℝ),
      ContDiff ℝ ∞ ψ ∧
      (∀ t : ℝ, 0 < deriv ψ t) ∧
      let f_new : M → ℝ := ψ ∘ f
      ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_new ∧
      {x : M | IsCriticalPt n f_new x} = {x : M | IsCriticalPt n f x} ∧
      (∀ x : M, IsNondegenerateCrit n f_new x ↔ IsNondegenerateCrit n f x) ∧
      (∀ i : Fin m, f_new (p i) ∈ Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4)) ∧
      (∀ x : M, f_new x = 5 / 2 → ¬ IsCriticalPt n f_new x) ∧
      (∀ i : Fin m, (idx i : ℕ) ≤ 2 → f_new (p i) < 5 / 2) ∧
      (∀ i : Fin m, 3 ≤ (idx i : ℕ) → 5 / 2 < f_new (p i)) := by
  -- Sort `Fin m` in strictly increasing order of `f (p i)` via `Finset.orderIsoOfFin`
  let S : Finset ℝ := Finset.univ.image (fun i : Fin m => f (p i))
  have hS_card : S.card = m := by
    rw [Finset.card_image_of_injective _ hval_inj, Finset.card_fin]
  let ord := S.orderIsoOfFin hS_card
  let x : Fin m → ℝ := fun k => (ord k : ℝ)
  have hx_mono : StrictMono x := fun a b hab => ord.strictMono hab
  have hmem_img : ∀ k : Fin m, ∃ i : Fin m, f (p i) = x k := fun k => by
    have hk : x k ∈ S := (ord k).2
    rcases Finset.mem_image.mp hk with ⟨i, _, hi⟩
    exact ⟨i, hi⟩
  choose inv_i hinv_i using hmem_img
  -- Target values strictly increasing in `k` and lying inside `(idx (inv_i k) - 1/4, + 1/4)`
  let y : Fin m → ℝ := fun k =>
    ((idx (inv_i k) : ℕ) : ℝ) - 1 / 8 + ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1))
  have hidx_nondec : ∀ a b : Fin m, a < b → idx (inv_i a) ≤ idx (inv_i b) := by
    intro a b hab
    by_contra hlt
    push Not at hlt
    have hfp : f (p (inv_i b)) < f (p (inv_i a)) := hidx_mono _ _ hlt
    rw [hinv_i a, hinv_i b] at hfp
    exact not_lt_of_gt (hx_mono hab) hfp
  have hy_mono : StrictMono y := by
    intro a b hab
    have hle : ((idx (inv_i a) : ℕ) : ℝ) ≤ ((idx (inv_i b) : ℕ) : ℝ) := by
      exact_mod_cast hidx_nondec a b hab
    have hfrac : ((a : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < ((b : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) :=
      div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) (by positivity)
    dsimp [y]
    linarith
  obtain ⟨ψ, hψ_sm, hψ_pos, hψ_xy, hψ_lin⟩ := exists_smooth_strictMono_interp hx_mono hy_mono
  refine ⟨ψ, hψ_sm, hψ_pos, ?_⟩
  let f_new : M → ℝ := ψ ∘ f
  have hf_new_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ f_new := hψ_sm.contMDiff.comp hf
  have hcrit_eq : {x : M | IsCriticalPt n f_new x} = {x : M | IsCriticalPt n f x} := by
    ext z
    simp only [Set.mem_ofPred_eq]
    have hmod_eq : f_new = fun w => (1 - (1 : ℝ)) * f w + (1 : ℝ) * ψ (f w) := by
      ext w; simp [f_new]
    rw [← mfderivReal_eq_zero_iff n, ← mfderivReal_eq_zero_iff n]
    constructor
    · intro h0
      ext v
      have hv := congrArg (fun L => L v) h0
      rw [hmod_eq, mfderivReal_milnor_mod hf contMDiff_const hψ_sm z v] at hv
      have hconst0 : mfderivReal n (fun _ : M => (1 : ℝ)) z v = 0 := by
        have : mfderivReal n (fun _ : M => (1 : ℝ)) z = 0 :=
          (mfderivReal_eq_zero_iff n _ z).mpr (by unfold IsCriticalPt; exact mfderiv_const)
        rw [this]; rfl
      simp only [hconst0, mul_zero, zero_add, sub_self, one_mul, zero_apply] at hv
      exact (mul_eq_zero.mp hv).resolve_left (hψ_pos (f z)).ne'
    · intro h0
      ext v
      rw [hmod_eq, mfderivReal_milnor_mod hf contMDiff_const hψ_sm z v]
      have hconst0 : mfderivReal n (fun _ : M => (1 : ℝ)) z v = 0 := by
        have : mfderivReal n (fun _ : M => (1 : ℝ)) z = 0 :=
          (mfderivReal_eq_zero_iff n _ z).mpr (by unfold IsCriticalPt; exact mfderiv_const)
        rw [this]; rfl
      have hfv : mfderivReal n f z v = 0 := by rw [h0]; rfl
      simp [hconst0, hfv]
  have hinv_surj : ∀ i : Fin m, ∃ k : Fin m, inv_i k = i := by
    intro i
    have hmem : f (p i) ∈ S := Finset.mem_image.mpr ⟨i, Finset.mem_univ _, rfl⟩
    refine ⟨ord.symm ⟨f (p i), hmem⟩, ?_⟩
    apply hval_inj
    dsimp only
    rw [hinv_i]
    change (ord (ord.symm ⟨f (p i), hmem⟩) : ℝ) = f (p i)
    simp
  have hnd_iff : ∀ z : M, IsNondegenerateCrit n f_new z ↔ IsNondegenerateCrit n f z := by
    intro z
    by_cases hcz : IsCriticalPt n f z
    · have hmem : z ∈ Set.range p := by rw [← hcrit_set]; exact hcz
      rcases hmem with ⟨i, rfl⟩
      obtain ⟨k, rfl⟩ := hinv_surj i
      obtain ⟨η, hη, hlin⟩ := hψ_lin k
      have hev : f_new =ᶠ[𝓝 (p (inv_i k))] fun w => f w + (y k - x k) := by
        have hnhds : ∀ᶠ w in 𝓝 (p (inv_i k)), f w ∈ Ioo (x k - η) (x k + η) := by
          have hf_eq : f (p (inv_i k)) = x k := hinv_i k
          exact hf.continuous.continuousAt.eventually
            (Ioo_mem_nhds (by linarith) (by linarith))
        filter_upwards [hnhds] with w hw
        exact hlin (f w) ⟨hw.1.le, hw.2.le⟩
      rw [isNondegenerateCrit_congr_of_eventuallyEq hev,
        isNondegenerateCrit_add_const_iff (y k - x k) ((hf _).mdifferentiableAt (by simp))]
    · have hnot' : ¬ IsCriticalPt n f_new z := by
        intro h; have : z ∈ {w : M | IsCriticalPt n f_new w} := h
        rw [hcrit_eq] at this; exact hcz this
      exact iff_of_false (fun h => hnot' h.1) (fun h => hcz h.1)
  have hval_Ioo : ∀ i : Fin m,
      f_new (p i) ∈ Ioo (((idx i : ℕ) : ℝ) - 1 / 4) (((idx i : ℕ) : ℝ) + 1 / 4) := by
    intro i
    obtain ⟨k, rfl⟩ := hinv_surj i
    have hfnew_eq : f_new (p (inv_i k)) = y k := by
      change ψ (f (p (inv_i k))) = y k
      rw [hinv_i k, hψ_xy k]
    rw [hfnew_eq]
    have hfrac_nn : 0 ≤ ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) := by positivity
    have hfrac_lt : ((k : ℕ) : ℝ) / (4 * ((m : ℝ) + 1)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
      have : ((k : ℕ) : ℝ) < (m : ℝ) := Nat.cast_lt.mpr k.2
      linarith
    exact ⟨by dsimp [y]; linarith, by dsimp [y]; linarith⟩
  have hlow : ∀ i : Fin m, (idx i : ℕ) ≤ 2 → f_new (p i) < 5 / 2 := by
    intro i hi
    have h2 : ((idx i : ℕ) : ℝ) ≤ 2 := by exact_mod_cast hi
    linarith [(hval_Ioo i).2]
  have hhigh : ∀ i : Fin m, 3 ≤ (idx i : ℕ) → 5 / 2 < f_new (p i) := by
    intro i hi
    have h3 : (3 : ℝ) ≤ ((idx i : ℕ) : ℝ) := by exact_mod_cast hi
    linarith [(hval_Ioo i).1]
  have hreg_mid : ∀ z : M, f_new z = 5 / 2 → ¬ IsCriticalPt n f_new z := by
    intro z hz hcz
    have hmem : z ∈ {w : M | IsCriticalPt n f_new w} := hcz
    rw [hcrit_eq, hcrit_set] at hmem
    rcases hmem with ⟨i, rfl⟩
    by_cases hle : (idx i : ℕ) ≤ 2
    · linarith [hlow i hle]
    · linarith [hhigh i (by omega)]
  exact ⟨hf_new_sm, hcrit_eq, hnd_iff, hval_Ioo, hreg_mid, hlow, hhigh⟩

end MilnorTheorem48

/-! ## Part 4: 1D-Target Sard's Theorem & Controlled Sard Slab Cutting -/

section SardRealAndSlabCutting

/-! ### Step 4A: Iterated Partial Derivatives, Coordinate-Replacement Diffeomorphisms, & Taylor Bound -/

/-- Iterated partial derivative `D_{e_{α 0}} ⋯ D_{e_{α (k-1)}} f` of a scalar function
`f : Euc m → ℝ`. -/
def partDeriv {m : ℕ} (f : Euc m → ℝ) : ∀ {k : ℕ}, (Fin k → Fin m) → Euc m → ℝ
  | 0, _, x => f x
  | k + 1, α, x =>
      fderiv ℝ (partDeriv f (fun i : Fin k => α i.succ)) x (EuclideanSpace.single (α 0) 1)

lemma contDiffOn_partDeriv {m : ℕ} {U : Set (Euc m)} {f : Euc m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    ∀ {k : ℕ} (α : Fin k → Fin m), ContDiffOn ℝ ∞ (partDeriv f α) U
  | 0, _ => hf
  | k + 1, α => by
    have ih := contDiffOn_partDeriv hU hf (fun i : Fin k => α i.succ)
    have hfd : ContDiffOn ℝ ∞ (fderiv ℝ (partDeriv f (fun i : Fin k => α i.succ))) U :=
      ih.fderiv_of_isOpen hU (by simp)
    exact (ContinuousLinearMap.apply ℝ ℝ (EuclideanSpace.single (α 0) (1 : ℝ))).contDiff.comp_contDiffOn
      hfd

/-- Milnor's `k`-th critical subset `C_k ⊆ U`: points where all partial derivatives of orders
`1 ≤ j ≤ k` vanish. -/
def critSet {m : ℕ} (f : Euc m → ℝ) (U : Set (Euc m)) (k : ℕ) : Set (Euc m) :=
  {x ∈ U | ∀ j : ℕ, 1 ≤ j → j ≤ k → ∀ α : Fin j → Fin m, partDeriv f α x = 0}

private lemma euc_eq_sum_single {m : ℕ} (v : Euc m) :
    v = ∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  change v j = EuclideanSpace.proj (𝕜 := ℝ) j (∑ i : Fin m, v i • EuclideanSpace.single i (1 : ℝ))
  rw [map_sum, Finset.sum_eq_single j]
  · simp [EuclideanSpace.single]
  · intro i _ hij
    simp [EuclideanSpace.single, hij.symm]
  · intro h; exact (h (Finset.mem_univ j)).elim

lemma critSet_one_eq {m : ℕ} (f : Euc m → ℝ) (U : Set (Euc m)) :
    critSet f U 1 = {x ∈ U | fderiv ℝ f x = 0} := by
  ext x
  simp only [critSet, Set.mem_ofPred_eq]
  refine and_congr_right fun _ => ?_
  constructor
  · intro h
    ext v
    rw [euc_eq_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul]
    have h0 : partDeriv f (fun _ : Fin 1 => i) x = 0 := h 1 le_rfl le_rfl (fun _ => i)
    have h1 : fderiv ℝ f x (EuclideanSpace.single i (1 : ℝ)) = 0 := h0
    rw [h1, mul_zero]
  · intro h0 j hj1 hj2 α
    have hj : j = 1 := le_antisymm hj2 hj1
    subst hj
    change fderiv ℝ f x (EuclideanSpace.single (α 0) (1 : ℝ)) = 0
    rw [h0]
    rfl

lemma critSet_antitone {m : ℕ} (f : Euc m → ℝ) (U : Set (Euc m)) {k₁ k₂ : ℕ} (hk : k₁ ≤ k₂) :
    critSet f U k₂ ⊆ critSet f U k₁ := fun _ hx =>
  ⟨hx.1, fun j hj1 hj2 => hx.2 j hj1 (hj2.trans hk)⟩

/-- **Coordinate-replacement smooth local diffeomorphism**:
Given `w : Euc m → ℝ` smooth on open `U ⊆ Euc m` and `x₀ ∈ U` with `∂w/∂x_r (x₀) ≠ 0`, the map
`h x := x + (w x - x r) • e_r` (which replaces coordinate `r` by `w x`) restricts to a `C^∞`
diffeomorphism `φ : V ≃ W'` between open neighborhoods `x₀ ∈ V ⊆ U` and `h x₀ ∈ W'`. -/
theorem exists_coord_replace_diffeo {m : ℕ} {U : Set (Euc m)} {w : Euc m → ℝ}
    {x₀ : Euc m} {r : Fin m}
    (hU : IsOpen U) (hw : ContDiffOn ℝ ∞ w U) (hx₀ : x₀ ∈ U)
    (hwr : fderiv ℝ w x₀ (EuclideanSpace.single r (1 : ℝ)) ≠ 0) :
    ∃ (φ : OpenPartialHomeomorph (Euc m) (Euc m)) (V W' : Set (Euc m)),
      IsOpen V ∧ IsOpen W' ∧ x₀ ∈ V ∧ V ⊆ U ∧ V ⊆ φ.source ∧ W' ⊆ φ.target ∧
      (∀ x ∈ V, φ x = x + (w x - x r) • EuclideanSpace.single r (1 : ℝ)) ∧
      (∀ x ∈ V, φ x ∈ W') ∧
      (∀ y ∈ W', φ.symm y ∈ V) ∧
      ContDiffOn ℝ ∞ φ.symm W' := by
  let er : Euc m := EuclideanSpace.single r (1 : ℝ)
  let h : Euc m → Euc m := fun x => x + (w x - x r) • er
  have hh_sm : ContDiffOn ℝ ∞ h U :=
    contDiffOn_id.add
      ((hw.sub (EuclideanSpace.proj r).contDiff.contDiffOn).smul contDiffOn_const)
  have hh_fderiv : ∀ x ∈ U, HasFDerivAt h
      (ContinuousLinearMap.id ℝ (Euc m) +
        (fderiv ℝ w x - EuclideanSpace.proj r).smulRight er) x := by
    intro x hx
    have hw_at : HasFDerivAt w (fderiv ℝ w x) x :=
      ((hw.contDiffAt (hU.mem_nhds hx)).differentiableAt (by simp)).hasFDerivAt
    have hpr_at : HasFDerivAt (fun z : Euc m => z r) (EuclideanSpace.proj (𝕜 := ℝ) r) x :=
      (EuclideanSpace.proj (𝕜 := ℝ) r).hasFDerivAt
    have hsub := hw_at.sub hpr_at
    have hsm := hsub.smul_const er
    exact (hasFDerivAt_id x).add hsm
  have hbij_at : ∀ x ∈ U, fderiv ℝ w x er ≠ 0 → Function.Bijective (fderiv ℝ h x) := by
    intro x hx hne
    rw [(hh_fderiv x hx).fderiv]
    let L := ContinuousLinearMap.id ℝ (Euc m) +
      (fderiv ℝ w x - EuclideanSpace.proj r).smulRight er
    have hinj : Function.Injective L := by
      intro u v huv
      have h0 : L (u - v) = 0 := by rw [map_sub, huv, sub_self]
      have hcoord : ∀ i : Fin m, (u - v) i + (fderiv ℝ w x (u - v) - (u - v) r) * er i = 0 := by
        intro i
        have := congrArg (fun z : Euc m => z i) h0
        simpa [L, er] using this
      have hother : ∀ i : Fin m, i ≠ r → (u - v) i = 0 := by
        intro i hir
        have hi := hcoord i
        have her0 : er i = 0 := by simp [er, EuclideanSpace.single, hir]
        rw [her0, mul_zero, add_zero] at hi
        exact hi
      have huv_eq : u - v = (u - v) r • er := by
        ext i
        by_cases hir : i = r
        · subst hir; simp [er, EuclideanSpace.single]
        · simp [hother i hir, er, EuclideanSpace.single, hir]
      have hr0 := hcoord r
      have herr : er r = 1 := by simp [er, EuclideanSpace.single]
      rw [herr, mul_one, huv_eq, map_smul, smul_eq_mul] at hr0
      have hprod : (u - v) r * fderiv ℝ w x er = 0 := by
        have hr_er : ((u - v) r • er) r = (u - v) r := by simp [er, EuclideanSpace.single]
        rw [hr_er] at hr0
        linarith
      have huvr : (u - v) r = 0 := (mul_eq_zero.mp hprod).resolve_right hne
      have huv0 : u - v = 0 := by rw [huv_eq, huvr, zero_smul]
      exact sub_eq_zero.mp huv0
    exact ⟨hinj, LinearMap.injective_iff_surjective.mp hinj⟩
  let e₀ : Euc m ≃L[ℝ] Euc m :=
    (LinearEquiv.ofBijective (fderiv ℝ h x₀).toLinearMap (hbij_at x₀ hx₀ hwr)).toContinuousLinearEquiv
  have hh_at₀ : ContDiffAt ℝ ∞ h x₀ := hh_sm.contDiffAt (hU.mem_nhds hx₀)
  have he₀_eq : (e₀ : Euc m →L[ℝ] Euc m) = fderiv ℝ h x₀ := by ext v; rfl
  have hfd₀ : HasFDerivAt h (e₀ : Euc m →L[ℝ] Euc m) x₀ := by
    rw [he₀_eq]
    exact (hh_at₀.differentiableAt (by simp)).hasFDerivAt
  have hstrict₀ : HasStrictFDerivAt h (e₀ : Euc m →L[ℝ] Euc m) x₀ :=
    hh_at₀.hasStrictFDerivAt' hfd₀ (by simp)
  let φ := hstrict₀.toOpenPartialHomeomorph h
  have hdw_cont : ContinuousOn (fun x => fderiv ℝ w x er) U :=
    ((ContinuousLinearMap.apply ℝ ℝ er).contDiff.comp_contDiffOn
      (hw.fderiv_of_isOpen hU (m := ∞) (by simp))).continuousOn
  let U_nz : Set (Euc m) := U ∩ {x : Euc m | fderiv ℝ w x er ≠ 0}
  have hUnz_open : IsOpen U_nz := by
    have h1 : IsOpen (U ∩ (fun x => fderiv ℝ w x er) ⁻¹' {y : ℝ | y ≠ 0}) :=
      hdw_cont.isOpen_inter_preimage hU isOpen_ne
    exact h1
  let V : Set (Euc m) := U_nz ∩ φ.source
  have hV_open : IsOpen V := hUnz_open.inter φ.open_source
  have hx₀V : x₀ ∈ V := ⟨⟨hx₀, hwr⟩, hstrict₀.mem_toOpenPartialHomeomorph_source⟩
  have hV_sub_U : V ⊆ U := fun _ hx => hx.1.1
  have hV_sub_src : V ⊆ φ.source := fun _ hx => hx.2
  let W' : Set (Euc m) := φ.target ∩ φ.symm ⁻¹' V
  have hW'_open : IsOpen W' := φ.continuousOn_symm.isOpen_inter_preimage φ.open_target hV_open
  have hφ_symm_sm : ContDiffOn ℝ ∞ φ.symm W' := by
    intro y hy
    have hy_tgt : y ∈ φ.target := hy.1
    have hxV : φ.symm y ∈ V := hy.2
    let x := φ.symm y
    have hxU : x ∈ U := hV_sub_U hxV
    have hx_nz : fderiv ℝ w x er ≠ 0 := hxV.1.2
    have hh_at : ContDiffAt ℝ ∞ h x := hh_sm.contDiffAt (hU.mem_nhds hxU)
    let ex : Euc m ≃L[ℝ] Euc m :=
      (LinearEquiv.ofBijective (fderiv ℝ h x).toLinearMap (hbij_at x hxU hx_nz)).toContinuousLinearEquiv
    have hex_eq : (ex : Euc m →L[ℝ] Euc m) = fderiv ℝ h x := by ext v; rfl
    have hfd_x : HasFDerivAt h (ex : Euc m →L[ℝ] Euc m) x := by
      rw [hex_eq]
      exact (hh_at.differentiableAt (by simp)).hasFDerivAt
    have hstrict_x : HasStrictFDerivAt h (ex : Euc m →L[ℝ] Euc m) x :=
      hh_at.hasStrictFDerivAt' hfd_x (by simp)
    have hloc_sm : ContDiffAt ℝ ∞ (hh_at.localInverse hfd_x (by simp)) (h x) :=
      hh_at.to_localInverse hfd_x (by simp)
    have hhx_eq : h x = y := by
      change φ (φ.symm y) = y
      exact φ.right_inv hy_tgt
    rw [hhx_eq] at hloc_sm
    have hev_left : ∀ᶠ z in 𝓝 x, hh_at.localInverse hfd_x (by simp) (h z) = z :=
      hstrict_x.eventually_left_inverse
    have hcont_symm : ContinuousAt φ.symm y := φ.continuousOn_symm.continuousAt (φ.open_target.mem_nhds hy_tgt)
    have hev_eq : φ.symm =ᶠ[𝓝 y] hh_at.localInverse hfd_x (by simp) := by
      filter_upwards [hcont_symm.eventually hev_left, φ.open_target.mem_nhds hy_tgt] with y' hy'1 hy'2
      have hhy' : h (φ.symm y') = y' := by
        change φ (φ.symm y') = y'
        exact φ.right_inv hy'2
      rw [hhy'] at hy'1
      exact hy'1.symm
    exact (hloc_sm.congr_of_eventuallyEq hev_eq).contDiffWithinAt
  refine ⟨φ, V, W', hV_open, hW'_open, hx₀V, hV_sub_U, hV_sub_src, Set.inter_subset_left,
    fun _ _ => rfl, ?_, fun _ hy => hy.2, hφ_symm_sm⟩
  intro x hxV
  refine ⟨φ.map_source (hV_sub_src hxV), ?_⟩
  change φ.symm (φ x) ∈ V
  rwa [φ.left_inv (hV_sub_src hxV)]

/-- Repeated-MVT bound on `[0, 1]`: if `g : ℝ → ℝ` is `C^∞` at every `t ∈ [0, 1]`, has
`iteratedDeriv j g 0 = 0` for all `j < k`, and `|iteratedDeriv k g t| ≤ B` on `[0, 1]`, then
`|g t| ≤ B` for all `t ∈ [0, 1]`. -/
private lemma abs_le_of_iteratedDeriv_zero_and_bound :
    ∀ (k : ℕ) {g : ℝ → ℝ} {B : ℝ}, 0 ≤ B →
      (∀ t ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g t) →
      (∀ j < k, iteratedDeriv j g 0 = 0) →
      (∀ t ∈ Icc (0 : ℝ) 1, |iteratedDeriv k g t| ≤ B) →
      ∀ t ∈ Icc (0 : ℝ) 1, |g t| ≤ B
  | 0, _, _, _, _, _, hbound, t, ht => by simpa using hbound t ht
  | k + 1, g, B, hB, hg_sm, hzero, hbound, t, ht => by
    have hg'_sm : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ (deriv g) s := fun s hs => by
      have h1 : ContDiffAt ℝ ∞ (fderiv ℝ g) s := (hg_sm s hs).fderiv_right (by simp)
      exact (ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).contDiff.contDiffAt.comp s h1
    have hzero' : ∀ j < k, iteratedDeriv j (deriv g) 0 = 0 := fun j hj => by
      rw [← iteratedDeriv_succ']
      exact hzero (j + 1) (Nat.succ_lt_succ hj)
    have hbound' : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv k (deriv g) s| ≤ B := fun s hs => by
      rw [← iteratedDeriv_succ']
      exact hbound s hs
    have hderiv_le : ∀ s ∈ Icc (0 : ℝ) 1, |deriv g s| ≤ B :=
      abs_le_of_iteratedDeriv_zero_and_bound k hB hg'_sm hzero' hbound'
    have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
      (f := g) (f' := deriv g) (s := Icc (0 : ℝ) 1) (C := B)
      (fun s hs => ((hg_sm s hs).differentiableAt (by simp)).hasDerivAt.hasDerivWithinAt)
      (fun s hs => by simpa [Real.norm_eq_abs] using hderiv_le s hs)
      (convex_Icc 0 1) ⟨le_rfl, zero_le_one⟩ ht
    rw [Real.norm_eq_abs, Real.norm_eq_abs, sub_zero, abs_of_nonneg ht.1] at hmvt
    have hg0 : g 0 = 0 := by simpa using hzero 0 (Nat.zero_lt_succ k)
    rw [hg0, sub_zero] at hmvt
    calc |g t| ≤ B * t := hmvt
      _ ≤ B * 1 := mul_le_mul_of_nonneg_left ht.2 hB
      _ = B := mul_one B

/-- Exact formula for `iteratedDeriv k (f ∘ γ) t` along an affine line `γ s = x + s • v` in terms
of `partDeriv f α`. -/
private lemma iteratedDeriv_comp_line {m : ℕ} {U : Set (Euc m)} {f : Euc m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) (x v : Euc m) :
    ∀ (k : ℕ) (t : ℝ), x + t • v ∈ U →
      iteratedDeriv k (fun s => f (x + s • v)) t =
        ∑ α : Fin k → Fin m, (∏ j : Fin k, v (α j)) * partDeriv f α (x + t • v)
  | 0, t, _ => by
    simp [partDeriv]
  | k + 1, t, ht => by
    let γ : ℝ → Euc m := fun s => x + s • v
    have hγ_cont : Continuous γ := continuous_const.add (continuous_id.smul continuous_const)
    have hγ_deriv : ∀ s : ℝ, HasDerivAt γ v s := fun s => by
      simpa [γ, one_smul] using ((hasDerivAt_id s).smul_const v).const_add x
    have hev : iteratedDeriv k (fun s => f (γ s)) =ᶠ[𝓝 t]
        fun s => ∑ β : Fin k → Fin m, (∏ j : Fin k, v (β j)) * partDeriv f β (γ s) := by
      filter_upwards [(hU.preimage hγ_cont).mem_nhds ht] with s hs
      exact iteratedDeriv_comp_line hU hf x v k s hs
    rw [iteratedDeriv_succ, hev.deriv_eq]
    have hterm : ∀ β : Fin k → Fin m,
        HasDerivAt (fun s => (∏ j : Fin k, v (β j)) * partDeriv f β (γ s))
          ((∏ j : Fin k, v (β j)) *
            ∑ r : Fin m, v r * partDeriv f (Fin.cons r β) (γ t)) t := by
      intro β
      have hβ_sm : ContDiffOn ℝ ∞ (partDeriv f β) U := contDiffOn_partDeriv hU hf β
      have hβ_diff : HasFDerivAt (partDeriv f β) (fderiv ℝ (partDeriv f β) (γ t)) (γ t) :=
        ((hβ_sm.contDiffAt (hU.mem_nhds ht)).differentiableAt (by simp)).hasFDerivAt
      have hcomp : HasDerivAt (fun s => partDeriv f β (γ s))
          (fderiv ℝ (partDeriv f β) (γ t) v) t := hβ_diff.comp_hasDerivAt t (hγ_deriv t)
      have hfd_sum : fderiv ℝ (partDeriv f β) (γ t) v =
          ∑ r : Fin m, v r * partDeriv f (Fin.cons r β) (γ t) := by
        conv_lhs => rw [euc_eq_sum_single v]
        rw [map_sum]
        refine Finset.sum_congr rfl fun r _ => ?_
        rw [map_smul, smul_eq_mul]
        change v r * fderiv ℝ (partDeriv f β) (γ t) (EuclideanSpace.single r 1) =
          v r * fderiv ℝ (partDeriv f (fun i : Fin k => Fin.cons (α := fun _ => Fin m) r β i.succ))
            (γ t) (EuclideanSpace.single (Fin.cons (α := fun _ => Fin m) r β 0) 1)
        simp
      rw [hfd_sum] at hcomp
      exact hcomp.const_mul (∏ j : Fin k, v (β j))
    have hsum_deriv : HasDerivAt
        (fun s => ∑ β : Fin k → Fin m, (∏ j : Fin k, v (β j)) * partDeriv f β (γ s))
        (∑ β : Fin k → Fin m, (∏ j : Fin k, v (β j)) *
          ∑ r : Fin m, v r * partDeriv f (Fin.cons r β) (γ t)) t :=
      HasDerivAt.fun_sum fun β _ => hterm β
    rw [hsum_deriv.deriv]
    let e : (Fin m × (Fin k → Fin m)) ≃ (Fin (k + 1) → Fin m) :=
      Fin.consEquiv (fun _ : Fin (k + 1) => Fin m)
    rw [← Equiv.sum_comp e]
    rw [Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun β _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    have hprod : (∏ j : Fin (k + 1), v (e (r, β) j)) = v r * ∏ j : Fin k, v (β j) := by
      rw [Fin.prod_univ_succ]
      rfl
    rw [hprod]
    change (∏ j : Fin k, v (β j)) * (v r * partDeriv f (Fin.cons r β) (γ t)) =
      (v r * ∏ j : Fin k, v (β j)) * partDeriv f (Fin.cons r β) (γ t)
    ring

/-! ### Step 4B: Cubes, Subdivisions, and Measure-Zero of `f '' C_m` -/

/-- Axis-aligned closed cube `[a_0, a_0 + δ] × ⋯ × [a_{m-1}, a_{m-1} + δ]` in `Euc m`. -/
def eucCube {m : ℕ} (a : Euc m) (δ : ℝ) : Set (Euc m) :=
  {x : Euc m | ∀ i : Fin m, x i ∈ Icc (a i) (a i + δ)}

lemma isCompact_eucCube {m : ℕ} (a : Euc m) (δ : ℝ) : IsCompact (eucCube a δ) := by
  let e : Euc m ≃ₜ (Fin m → ℝ) := (EuclideanSpace.equiv (Fin m) ℝ).toHomeomorph
  have hpre : eucCube a δ = e ⁻¹' Set.pi Set.univ fun i : Fin m => Icc (a i) (a i + δ) := by
    ext x
    simp only [eucCube, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_const]
    rfl
  rw [hpre]
  exact e.isCompact_preimage.mpr (isCompact_univ_pi fun _ => isCompact_Icc)

lemma convex_eucCube {m : ℕ} (a : Euc m) (δ : ℝ) : Convex ℝ (eucCube a δ) := by
  intro x hx y hy s t hs ht hst i
  rcases hx i with ⟨hx1, hx2⟩
  rcases hy i with ⟨hy1, hy2⟩
  change s * x i + t * y i ∈ Icc (a i) (a i + δ)
  have h1 : s * a i + t * a i = a i := by rw [← add_mul, hst, one_mul]
  have h2 : s * (a i + δ) + t * (a i + δ) = a i + δ := by rw [← add_mul, hst, one_mul]
  constructor <;> nlinarith

lemma norm_sub_le_of_mem_eucCube {m : ℕ} {a : Euc m} {δ : ℝ} (hδ : 0 ≤ δ)
    {x y : Euc m} (hx : x ∈ eucCube a δ) (hy : y ∈ eucCube a δ) :
    ‖y - x‖ ≤ Real.sqrt m * δ := by
  have hsq : ‖y - x‖ ^ 2 ≤ (Real.sqrt m * δ) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg m)]
    have hsum : ∑ i : Fin m, ‖(y - x) i‖ ^ 2 ≤ ∑ _i : Fin m, δ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => ?_
      have hxi := hx i
      have hyi := hy i
      have habs : |y i - x i| ≤ δ := abs_le.mpr ⟨by linarith [hxi.2, hyi.1], by linarith [hxi.1, hyi.2]⟩
      rw [Real.norm_eq_abs, PiLp.sub_apply]
      nlinarith [abs_nonneg (y i - x i)]
    simpa [Finset.sum_const, nsmul_eq_mul] using hsum
  have hnonneg : 0 ≤ Real.sqrt m * δ := by positivity
  nlinarith [norm_nonneg (y - x)]

/-- On any compact cube `Q = eucCube a δ ⊆ U`, `f '' (critSet f U m ∩ Q)` has Lebesgue measure 0. -/
private lemma volume_image_critSet_cube_eq_zero {m : ℕ} {U : Set (Euc m)} {f : Euc m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) {a : Euc m} {δ : ℝ} (hδ : 0 < δ)
    (hQU : eucCube a δ ⊆ U) :
    volume (f '' (critSet f U m ∩ eucCube a δ)) = 0 := by
  let Q := eucCube a δ
  have hQ_comp : IsCompact Q := isCompact_eucCube a δ
  have hQ_conv : Convex ℝ Q := convex_eucCube a δ
  -- Uniform bound `M` on all `(m + 1)`-th partial derivatives on `Q`
  have hbound_alpha : ∀ α : Fin (m + 1) → Fin m, ∃ C : ℝ, 0 ≤ C ∧
      ∀ z ∈ Q, |partDeriv f α z| ≤ C := by
    intro α
    have hcont : ContinuousOn (partDeriv f α) Q :=
      ((contDiffOn_partDeriv hU hf α).continuousOn).mono hQU
    obtain ⟨C, hC⟩ := hQ_comp.exists_bound_of_continuousOn hcont
    exact ⟨max C 0, le_max_right C 0, fun z hz => by
      simpa [Real.norm_eq_abs] using (hC z hz).trans (le_max_left C 0)⟩
  choose Cα hCα_nn hCα using hbound_alpha
  let M : ℝ := ∑ α : Fin (m + 1) → Fin m, Cα α
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun α _ => hCα_nn α
  -- Taylor bound on `Q`: for `x ∈ critSet f U m ∩ Q` and `y ∈ Q`, `|f y - f x| ≤ M * ‖y - x‖ ^ (m + 1)`
  have htaylor : ∀ x ∈ critSet f U m ∩ Q, ∀ y ∈ Q, |f y - f x| ≤ M * ‖y - x‖ ^ (m + 1) := by
    intro x hx y hy
    let v : Euc m := y - x
    let g : ℝ → ℝ := fun s => f (x + s • v) - f x
    have hline_U : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ U := fun s hs => by
      have hmemQ : x + s • v ∈ Q := by
        have hconv := hQ_conv hx.2 hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
        have heq : (1 - s) • x + s • y = x + s • v := by
          dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel
        rwa [heq] at hconv
      exact hQU hmemQ
    have hline_Q : ∀ s ∈ Icc (0 : ℝ) 1, x + s • v ∈ Q := fun s hs => by
      have hconv := hQ_conv hx.2 hy (sub_nonneg.mpr hs.2) hs.1 (sub_add_cancel 1 s)
      have heq : (1 - s) • x + s • y = x + s • v := by
        dsimp [v]; rw [sub_smul, one_smul, smul_sub]; abel
      rwa [heq] at hconv
    have hg_sm : ∀ s ∈ Icc (0 : ℝ) 1, ContDiffAt ℝ ∞ g s := fun s hs =>
      ((hf.contDiffAt (hU.mem_nhds (hline_U s hs))).comp s
        (contDiffAt_const.add (contDiffAt_id.smul contDiffAt_const))).sub contDiffAt_const
    have hzero : ∀ j < m + 1, iteratedDeriv j g 0 = 0 := by
      intro j hj
      cases j with
      | zero => simp [g]
      | succ j =>
        have hsub_const : g = fun s => (-f x) + f (x + s • v) := by ext s; dsimp [g]; ring
        rw [hsub_const, iteratedDeriv_const_add (Nat.succ_pos j),
          iteratedDeriv_comp_line hU hf x v (j + 1) 0 (by simpa using hQU hx.2)]
        refine Finset.sum_eq_zero fun α _ => ?_
        have h0 := hx.1.2 (j + 1) (Nat.succ_le_succ (Nat.zero_le j)) (Nat.lt_succ_iff.mp hj) α
        simp [h0]
    have hbound_top : ∀ s ∈ Icc (0 : ℝ) 1, |iteratedDeriv (m + 1) g s| ≤ M * ‖v‖ ^ (m + 1) := by
      intro s hs
      have hsub_const : g = fun t => (-f x) + f (x + t • v) := by ext t; dsimp [g]; ring
      rw [hsub_const, iteratedDeriv_const_add (Nat.succ_pos m),
        iteratedDeriv_comp_line hU hf x v (m + 1) s (hline_U s hs)]
      calc |∑ α : Fin (m + 1) → Fin m, (∏ j : Fin (m + 1), v (α j)) * partDeriv f α (x + s • v)|
          ≤ ∑ α : Fin (m + 1) → Fin m,
              |(∏ j : Fin (m + 1), v (α j)) * partDeriv f α (x + s • v)| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ α : Fin (m + 1) → Fin m, ‖v‖ ^ (m + 1) * Cα α := by
            refine Finset.sum_le_sum fun α _ => ?_
            rw [abs_mul]
            have hprod_le : |∏ j : Fin (m + 1), v (α j)| ≤ ‖v‖ ^ (m + 1) := by
              rw [Finset.abs_prod]
              have hle : ∀ S : Finset (Fin (m + 1)),
                  ∏ j ∈ S, |v (α j)| ≤ ‖v‖ ^ S.card := by
                intro S
                induction S using Finset.induction_on with
                | empty => simp
                | @insert j S hj ih =>
                  rw [Finset.prod_insert hj, Finset.card_insert_of_notMem hj, pow_succ']
                  have hj_le : |v (α j)| ≤ ‖v‖ := by
                    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (α j)
                  exact mul_le_mul hj_le ih (Finset.prod_nonneg fun _ _ => abs_nonneg _)
                    (norm_nonneg v)
              simpa using hle Finset.univ
            exact mul_le_mul hprod_le (hCα α _ (hline_Q s hs)) (abs_nonneg _) (by positivity)
        _ = M * ‖v‖ ^ (m + 1) := by rw [← Finset.mul_sum]; ring
    have h1 := abs_le_of_iteratedDeriv_zero_and_bound (m + 1) (by positivity) hg_sm hzero hbound_top
      1 ⟨zero_le_one, le_rfl⟩
    simpa [g, v] using h1
  -- Subdivide `Q` into `N ^ m` subcubes of side `δ / N` for any `N ≥ 1`
  let Kconst : ℝ := 2 * M * (Real.sqrt m * δ) ^ (m + 1)
  have hKconst_nn : 0 ≤ Kconst := by positivity
  have hvol_le : ∀ N : ℕ, 0 < N →
      volume (f '' (critSet f U m ∩ Q)) ≤ ENNReal.ofReal (Kconst / (N : ℝ)) := by
    intro N hN
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
    let sub : (Fin m → Fin N) → Set (Euc m) := fun q =>
      eucCube (WithLp.toLp 2 (fun i : Fin m => a i + ((q i : ℕ) : ℝ) / (N : ℝ) * δ)) (δ / (N : ℝ))
    have hcov : Q ⊆ ⋃ q : Fin m → Fin N, sub q := by
      intro z hz
      have hcoord : ∀ i : Fin m, ∃ q : Fin N,
          z i ∈ Icc (a i + ((q : ℕ) : ℝ) / (N : ℝ) * δ)
            (a i + ((q : ℕ) : ℝ) / (N : ℝ) * δ + δ / (N : ℝ)) := by
        intro i
        have hzi := hz i
        let t : ℝ := (z i - a i) / δ
        have ht0 : 0 ≤ t := div_nonneg (by linarith [hzi.1]) hδ.le
        have ht1 : t ≤ 1 := (div_le_one hδ).mpr (by linarith [hzi.2])
        let k : ℕ := min (N - 1) ⌊t * (N : ℝ)⌋₊
        have hk_lt : k < N := by
          have : k ≤ N - 1 := Nat.min_le_left _ _
          omega
        refine ⟨⟨k, hk_lt⟩, ?_, ?_⟩
        · have hk_le : (k : ℝ) ≤ t * (N : ℝ) := by
            have h1 : k ≤ ⌊t * (N : ℝ)⌋₊ := Nat.min_le_right _ _
            have h2 : (k : ℝ) ≤ (⌊t * (N : ℝ)⌋₊ : ℝ) := Nat.cast_le.mpr h1
            exact h2.trans (Nat.floor_le (by positivity))
          have hdiv : (k : ℝ) / (N : ℝ) ≤ t := (div_le_iff₀ hN_pos).mpr hk_le
          have hmul : (k : ℝ) / (N : ℝ) * δ ≤ z i - a i := by
            have := mul_le_mul_of_nonneg_right hdiv hδ.le
            rwa [div_mul_cancel₀ _ hδ.ne'] at this
          linarith
        · have hle_succ : t * (N : ℝ) ≤ ((k : ℝ) + 1) := by
            by_cases hfl : ⌊t * (N : ℝ)⌋₊ ≤ N - 1
            · have hk_eq : k = ⌊t * (N : ℝ)⌋₊ := Nat.min_eq_right hfl
              rw [hk_eq]
              exact (Nat.lt_floor_add_one (t * (N : ℝ))).le
            · have hk_eq : k = N - 1 := Nat.min_eq_left (by omega)
              have hk1 : (k : ℝ) + 1 = (N : ℝ) := by
                rw [hk_eq]
                exact_mod_cast Nat.sub_add_cancel hN
              rw [hk1]
              nlinarith
          have hdiv : t ≤ ((k : ℝ) + 1) / (N : ℝ) := (le_div_iff₀ hN_pos).mpr hle_succ
          have hmul : z i - a i ≤ ((k : ℝ) + 1) / (N : ℝ) * δ := by
            have := mul_le_mul_of_nonneg_right hdiv hδ.le
            rwa [div_mul_cancel₀ _ hδ.ne'] at this
          have hring : ((k : ℝ) + 1) / (N : ℝ) * δ = (k : ℝ) / (N : ℝ) * δ + δ / (N : ℝ) := by ring
          linarith
      choose q hq using hcoord
      exact Set.mem_iUnion.mpr ⟨q, fun i => hq i⟩
    have himg_sub : f '' (critSet f U m ∩ Q) ⊆
        ⋃ q : Fin m → Fin N, f '' (critSet f U m ∩ Q ∩ sub q) := by
      rintro _ ⟨x, ⟨hxc, hxQ⟩, rfl⟩
      rcases Set.mem_iUnion.mp (hcov hxQ) with ⟨q, hxq⟩
      exact Set.mem_iUnion.mpr ⟨q, ⟨x, ⟨⟨hxc, hxQ⟩, hxq⟩, rfl⟩⟩
    have hsub_vol : ∀ q : Fin m → Fin N,
        volume (f '' (critSet f U m ∩ Q ∩ sub q)) ≤
          ENNReal.ofReal (Kconst / (N : ℝ) ^ (m + 1)) := by
      intro q
      by_cases hne : (critSet f U m ∩ Q ∩ sub q).Nonempty
      · rcases hne with ⟨x₀, ⟨hx₀c, hx₀Q⟩, hx₀sub⟩
        let rad : ℝ := M * (Real.sqrt m * (δ / (N : ℝ))) ^ (m + 1)
        have hsub_Icc : f '' (critSet f U m ∩ Q ∩ sub q) ⊆ Icc (f x₀ - rad) (f x₀ + rad) := by
          rintro _ ⟨y, ⟨⟨_, hyQ⟩, hysub⟩, rfl⟩
          have hnorm : ‖y - x₀‖ ≤ Real.sqrt m * (δ / (N : ℝ)) :=
            norm_sub_le_of_mem_eucCube (by positivity) hx₀sub hysub
          have hdiff : |f y - f x₀| ≤ rad := by
            calc |f y - f x₀| ≤ M * ‖y - x₀‖ ^ (m + 1) := htaylor x₀ ⟨hx₀c, hx₀Q⟩ y hyQ
              _ ≤ M * (Real.sqrt m * (δ / (N : ℝ))) ^ (m + 1) := by
                  gcongr
          exact ⟨by linarith [(abs_le.mp hdiff).1], by linarith [(abs_le.mp hdiff).2]⟩
        calc volume (f '' (critSet f U m ∩ Q ∩ sub q))
            ≤ volume (Icc (f x₀ - rad) (f x₀ + rad)) := measure_mono hsub_Icc
          _ = ENNReal.ofReal ((f x₀ + rad) - (f x₀ - rad)) := Real.volume_Icc
          _ = ENNReal.ofReal (Kconst / (N : ℝ) ^ (m + 1)) := by
              congr 1
              dsimp [rad, Kconst]
              rw [← mul_div_assoc (Real.sqrt m) δ (N : ℝ), div_pow]
              ring
      · rw [Set.not_nonempty_iff_eq_empty.mp hne, Set.image_empty, measure_empty]
        exact zero_le
    calc volume (f '' (critSet f U m ∩ Q))
        ≤ volume (⋃ q : Fin m → Fin N, f '' (critSet f U m ∩ Q ∩ sub q)) :=
          measure_mono himg_sub
      _ ≤ ∑ q : Fin m → Fin N, volume (f '' (critSet f U m ∩ Q ∩ sub q)) :=
          measure_iUnion_fintype_le _ _
      _ ≤ ∑ _q : Fin m → Fin N, ENNReal.ofReal (Kconst / (N : ℝ) ^ (m + 1)) :=
          Finset.sum_le_sum fun q _ => hsub_vol q
      _ = ((N ^ m : ℕ) : ENNReal) * ENNReal.ofReal (Kconst / (N : ℝ) ^ (m + 1)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ = ENNReal.ofReal (Kconst / (N : ℝ)) := by
          rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
          congr 1
          push_cast
          have hNne : (N : ℝ) ≠ 0 := hN_pos.ne'
          rw [pow_succ]
          field_simp [hNne]
  -- Let `N → ∞` to conclude `volume = 0`
  have hle_zero : volume (f '' (critSet f U m ∩ Q)) ≤ 0 := by
    refine le_of_forall_pos_le_add fun ε hε => ?_
    rw [zero_add]
    by_cases hεtop : ε = ⊤
    · simp [hεtop]
    · have hreal_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' hεtop
      obtain ⟨N, hN⟩ := exists_nat_gt (Kconst / ε.toReal)
      have hN_pos : 0 < N := by
        by_contra h0
        have hNeq : N = 0 := by omega
        rw [hNeq, Nat.cast_zero] at hN
        have : 0 ≤ Kconst / ε.toReal := div_nonneg hKconst_nn hreal_pos.le
        linarith
      calc volume (f '' (critSet f U m ∩ Q))
          ≤ ENNReal.ofReal (Kconst / (N : ℝ)) := hvol_le N hN_pos
        _ ≤ ENNReal.ofReal ε.toReal := by
            refine ENNReal.ofReal_le_ofReal ?_
            rw [div_le_iff₀ (Nat.cast_pos.mpr hN_pos)]
            have h1 := (div_lt_iff₀ hreal_pos).mp hN
            linarith
        _ = ε := ENNReal.ofReal_toReal hεtop
  exact le_antisymm hle_zero zero_le

/-- Every open set `U ⊆ Euc m` is covered by countably many compact cubes `eucCube a δ ⊆ U` with
`0 < δ`, hence `volume (f '' critSet f U m) = 0`. -/
private lemma volume_image_critSet_top_eq_zero {m : ℕ} {U : Set (Euc m)} {f : Euc m → ℝ}
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ f U) :
    volume (f '' critSet f U m) = 0 := by
  have hcube_at : ∀ x : U, ∃ (a : Euc m) (δ : ℝ),
      0 < δ ∧ eucCube a δ ⊆ U ∧ x.1 ∈ interior (eucCube a δ) := by
    intro ⟨x, hxU⟩
    obtain ⟨r, hr_pos, hball⟩ := Metric.isOpen_iff.mp hU x hxU
    let δ : ℝ := r / (2 * ((m : ℝ) + 1))
    have hδ_pos : 0 < δ := div_pos hr_pos (by positivity)
    let a : Euc m := WithLp.toLp 2 (fun i : Fin m => x i - δ / 2)
    refine ⟨a, δ, hδ_pos, ?_, ?_⟩
    · intro z hz
      apply hball
      rw [Metric.mem_ball, dist_eq_norm]
      have hx_cube : x ∈ eucCube a δ := fun i => by
        change x i ∈ Icc (x i - δ / 2) (x i - δ / 2 + δ)
        exact ⟨by linarith, by linarith⟩
      have hnorm : ‖z - x‖ ≤ Real.sqrt m * δ := norm_sub_le_of_mem_eucCube hδ_pos.le hx_cube hz
      have hsqrt_le : Real.sqrt m ≤ (m : ℝ) + 1 := by
        have h1 : (m : ℝ) ≤ ((m : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) m]
        calc Real.sqrt m ≤ Real.sqrt (((m : ℝ) + 1) ^ 2) := Real.sqrt_le_sqrt h1
          _ = (m : ℝ) + 1 := Real.sqrt_sq (by positivity)
      have hlt : Real.sqrt m * δ < r := by
        calc Real.sqrt m * δ ≤ ((m : ℝ) + 1) * (r / (2 * ((m : ℝ) + 1))) :=
              mul_le_mul_of_nonneg_right hsqrt_le hδ_pos.le
          _ = r / 2 := by
              have hne : (m : ℝ) + 1 ≠ 0 := by positivity
              field_simp [hne]
          _ < r := half_lt_self hr_pos
      exact lt_of_le_of_lt hnorm hlt
    · let openBox : Set (Euc m) := {z : Euc m | ∀ i : Fin m, z i ∈ Ioo (a i) (a i + δ)}
      have hbox_open : IsOpen openBox := by
        have heq : openBox = ⋂ i : Fin m, (fun z : Euc m => z i) ⁻¹' Ioo (a i) (a i + δ) := by
          ext z; simp [openBox]
        rw [heq]
        exact isOpen_iInter_of_finite fun i => isOpen_Ioo.preimage (EuclideanSpace.proj i).continuous
      have hbox_sub : openBox ⊆ eucCube a δ := fun z hz i => Ioo_subset_Icc_self (hz i)
      have hx_box : x ∈ openBox := fun i => by
        change x i ∈ Ioo (x i - δ / 2) (x i - δ / 2 + δ)
        exact ⟨by linarith, by linarith⟩
      exact mem_interior.mpr ⟨openBox, hbox_sub, hbox_open, hx_box⟩
  choose a δ hδ_pos hcube_sub hx_int using hcube_at
  obtain ⟨T, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable (fun x : U => interior (eucCube (a x) (δ x)))
      (fun _ => isOpen_interior)
  have hU_sub : U ⊆ ⋃ x ∈ T, eucCube (a x) (δ x) := by
    intro y hyU
    have hy1 : y ∈ ⋃ x : U, interior (eucCube (a x) (δ x)) :=
      Set.mem_iUnion.mpr ⟨⟨y, hyU⟩, hx_int ⟨y, hyU⟩⟩
    rw [← hT_eq] at hy1
    rcases Set.mem_iUnion₂.mp hy1 with ⟨x, hxT, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxT, interior_subset hyx⟩
  have himg_sub : f '' critSet f U m ⊆ ⋃ x ∈ T, f '' (critSet f U m ∩ eucCube (a x) (δ x)) := by
    rintro _ ⟨y, hyc, rfl⟩
    rcases Set.mem_iUnion₂.mp (hU_sub hyc.1) with ⟨x, hxT, hyx⟩
    exact Set.mem_iUnion₂.mpr ⟨x, hxT, ⟨y, ⟨hyc, hyx⟩, rfl⟩⟩
  refine measure_mono_null himg_sub ?_
  rw [measure_biUnion_null_iff hT_cnt]
  intro x _
  exact volume_image_critSet_cube_eq_zero hU hf (hδ_pos x) (hcube_sub x)

/-! ### Step 4C: Full 1D-Target Sard's Theorem (`Euc n → ℝ`) by Induction on `n` -/

/-- **1D-Target Sard's Theorem on `Euc n` (Milnor's Proof)**:
For EVERY dimension `n : ℕ`, every open set `U ⊆ Euc n`, and every `C^∞` map `f : Euc n → ℝ` on
`U`, the set of critical values `f '' {x ∈ U | fderiv ℝ f x = 0}` has Lebesgue measure zero in `ℝ`. -/
theorem volume_image_critical_real_euc :
    ∀ (n : ℕ) {U : Set (Euc n)} {f : Euc n → ℝ},
      IsOpen U → ContDiffOn ℝ ∞ f U →
      volume (f '' {x ∈ U | fderiv ℝ f x = 0}) = 0
  | 0, U, f, _, _ => by
    have hsub : f '' {x ∈ U | fderiv ℝ f x = 0} ⊆ {f 0} := by
      rintro _ ⟨x, _, rfl⟩
      have hx : x = 0 := Subsingleton.elim x 0
      simp [hx]
    exact measure_mono_null hsub (measure_singleton (f 0))
  | n + 1, U, f, hU, hf => by
    rw [← critSet_one_eq f U]
    -- Step 1: For every `k ≥ 1`, `volume (f '' (critSet f U k \ critSet f U (k + 1))) = 0`
    have hstep_diff : ∀ k : ℕ, 1 ≤ k →
        volume (f '' (critSet f U k \ critSet f U (k + 1))) = 0 := by
      intro k hk
      let S := critSet f U k \ critSet f U (k + 1)
      have hloc : ∀ x₀ : S, ∃ V : Set (Euc (n + 1)),
          IsOpen V ∧ x₀.1 ∈ V ∧ volume (f '' (critSet f U k ∩ V)) = 0 := by
        intro ⟨x₀, hx₀k, hx₀not⟩
        -- Since `x₀ ∈ critSet f U k \ critSet f U (k + 1)`, some `(k + 1)`-th partial derivative is nonzero
        have hex : ∃ α : Fin (k + 1) → Fin (n + 1), partDeriv f α x₀ ≠ 0 := by
          by_contra hall
          push Not at hall
          apply hx₀not
          refine ⟨hx₀k.1, fun j hj1 hj2 β => ?_⟩
          rcases Nat.lt_succ_iff_lt_or_eq.mp (Nat.lt_succ_of_le hj2) with hlt | rfl
          · exact hx₀k.2 j hj1 (Nat.lt_succ_iff.mp hlt) β
          · exact hall β
        rcases hex with ⟨α, hα_ne⟩
        let r : Fin (n + 1) := α 0
        let β : Fin k → Fin (n + 1) := fun i => α i.succ
        let w : Euc (n + 1) → ℝ := partDeriv f β
        have hw_sm : ContDiffOn ℝ ∞ w U := contDiffOn_partDeriv hU hf β
        have hw_zero : ∀ x ∈ critSet f U k, w x = 0 := fun x hx => hx.2 k hk le_rfl β
        have hwr : fderiv ℝ w x₀ (EuclideanSpace.single r (1 : ℝ)) ≠ 0 := hα_ne
        obtain ⟨φ, V, W', hV_open, hW'_open, hx₀V, hVU, hV_src, _, hφ_eq, hφ_maps, hφ_symm_maps,
          hφ_symm_sm⟩ :=
          exists_coord_replace_diffeo hU hw_sm hx₀k.1 hwr
        -- Hyperplane inclusion `ι : Euc n →L[ℝ] Euc (n + 1)` omitting coordinate `r`
        let ι : Euc n →L[ℝ] Euc (n + 1) :=
          LinearMap.toContinuousLinearMap
            { toFun := fun u => ∑ j : Fin n, u j • EuclideanSpace.single (r.succAbove j) (1 : ℝ)
              map_add' := fun u₁ u₂ => by
                simp only [PiLp.add_apply, add_smul, Finset.sum_add_distrib]
              map_smul' := fun c u => by
                simp only [PiLp.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
        let π : Euc (n + 1) → Euc n := fun y => WithLp.toLp 2 (fun j : Fin n => y (r.succAbove j))
        have hι_π : ∀ y : Euc (n + 1), y r = 0 → ι (π y) = y := by
          intro y hyr
          ext i
          by_cases hir : i = r
          · subst i
            change EuclideanSpace.proj (𝕜 := ℝ) r
              (∑ j : Fin n, y (r.succAbove j) • EuclideanSpace.single (r.succAbove j) (1 : ℝ)) = y r
            rw [hyr, map_sum]
            refine Finset.sum_eq_zero fun j _ => ?_
            simp [EuclideanSpace.single]
          · obtain ⟨j₀, rfl⟩ := Fin.exists_succAbove_eq hir
            change EuclideanSpace.proj (𝕜 := ℝ) (r.succAbove j₀)
              (∑ j : Fin n, y (r.succAbove j) • EuclideanSpace.single (r.succAbove j) (1 : ℝ)) =
                y (r.succAbove j₀)
            rw [map_sum, Finset.sum_eq_single j₀]
            · simp [EuclideanSpace.single]
            · intro j _ hj
              simp [EuclideanSpace.single, hj.symm]
            · intro h; exact (h (Finset.mem_univ j₀)).elim
        let V₀ : Set (Euc n) := ι ⁻¹' W'
        have hV₀_open : IsOpen V₀ := hW'_open.preimage ι.continuous
        let g : Euc n → ℝ := fun u => f (φ.symm (ι u))
        have hg_sm : ContDiffOn ℝ ∞ g V₀ :=
          hf.comp (hφ_symm_sm.comp ι.contDiff.contDiffOn (fun _ hu => hu))
            (fun _ hu => hVU (hφ_symm_maps _ hu))
        have hsub_img : f '' (critSet f U k ∩ V) ⊆ g '' {u ∈ V₀ | fderiv ℝ g u = 0} := by
          rintro _ ⟨x, ⟨hxk, hxV⟩, rfl⟩
          have hφr : (φ x) r = 0 := by
            rw [hφ_eq x hxV]
            simp [EuclideanSpace.single, hw_zero x hxk]
          let u : Euc n := π (φ x)
          have hιu : ι u = φ x := hι_π (φ x) hφr
          have huV₀ : u ∈ V₀ := by
            change ι u ∈ W'
            rw [hιu]
            exact hφ_maps x hxV
          have hsymm_u : φ.symm (ι u) = x := by
            rw [hιu]
            exact φ.left_inv (hV_src hxV)
          have hgu : g u = f x := congrArg f hsymm_u
          have hcrit_x : fderiv ℝ f x = 0 := by
            have hx1 : x ∈ critSet f U 1 := critSet_antitone f U hk hxk
            rw [critSet_one_eq] at hx1
            exact hx1.2
          have hcrit_u : fderiv ℝ g u = 0 := by
            have hf_at : HasFDerivAt f (fderiv ℝ f x) (φ.symm (ι u)) := by
              rw [hsymm_u]
              exact ((hf.contDiffAt (hU.mem_nhds hxk.1)).differentiableAt (by simp)).hasFDerivAt
            have hψ_at : DifferentiableAt ℝ (fun z => φ.symm (ι z)) u :=
              ((hφ_symm_sm.comp ι.contDiff.contDiffOn (fun _ hv => hv)).contDiffAt
                (hV₀_open.mem_nhds huV₀)).differentiableAt (by simp)
            have hcomp := hf_at.comp u hψ_at.hasFDerivAt
            change fderiv ℝ (f ∘ fun z => φ.symm (ι z)) u = 0
            rw [hcomp.fderiv, hcrit_x, ContinuousLinearMap.zero_comp]
          exact ⟨u, ⟨huV₀, hcrit_u⟩, hgu⟩
        have hvol_g : volume (g '' {u ∈ V₀ | fderiv ℝ g u = 0}) = 0 :=
          volume_image_critical_real_euc n hV₀_open hg_sm
        exact ⟨V, hV_open, hx₀V, measure_mono_null hsub_img hvol_g⟩
      choose V hV_open hxV hV_vol using hloc
      obtain ⟨T, hT_cnt, hT_eq⟩ :=
        TopologicalSpace.isOpen_iUnion_countable (fun x : S => V x) hV_open
      have hS_sub : S ⊆ ⋃ x ∈ T, critSet f U k ∩ V x := by
        intro y hyS
        have hy1 : y ∈ ⋃ x : S, V x := Set.mem_iUnion.mpr ⟨⟨y, hyS⟩, hxV ⟨y, hyS⟩⟩
        rw [← hT_eq] at hy1
        rcases Set.mem_iUnion₂.mp hy1 with ⟨x, hxT, hyV⟩
        exact Set.mem_iUnion₂.mpr ⟨x, hxT, hyS.1, hyV⟩
      have himg_sub : f '' S ⊆ ⋃ x ∈ T, f '' (critSet f U k ∩ V x) := by
        rintro _ ⟨y, hyS, rfl⟩
        rcases Set.mem_iUnion₂.mp (hS_sub hyS) with ⟨x, hxT, hy⟩
        exact Set.mem_iUnion₂.mpr ⟨x, hxT, ⟨y, hy, rfl⟩⟩
      refine measure_mono_null himg_sub ?_
      rw [measure_biUnion_null_iff hT_cnt]
      exact fun x _ => hV_vol x
    -- Step 2: Combine `C_1 \ C_2`, ..., `C_n \ C_{n+1}`, and `C_{n+1}`!
    have hdecomp : critSet f U 1 ⊆
        (⋃ k ∈ (Finset.Icc 1 n : Set ℕ), (critSet f U k \ critSet f U (k + 1))) ∪ critSet f U (n + 1) := by
      intro x hx1
      by_cases htop : x ∈ critSet f U (n + 1)
      · exact Or.inr htop
      · left
        have hex : ∃ j : ℕ, 1 ≤ j ∧ j ≤ n ∧ x ∈ critSet f U j ∧ x ∉ critSet f U (j + 1) := by
          have hind_gap : ∀ t : ℕ, 1 ≤ t → t ≤ n + 1 → x ∉ critSet f U t →
              ∃ j : ℕ, 1 ≤ j ∧ j < t ∧ x ∈ critSet f U j ∧ x ∉ critSet f U (j + 1) := by
            intro t
            induction t with
            | zero => intro h; omega
            | succ t ih =>
              intro ht1 htn hnot
              rcases Nat.eq_or_lt_of_le ht1 with h1 | ht_gt
              · have ht0 : t = 0 := by omega
                subst ht0
                exact (hnot hx1).elim
              · by_cases hmem : x ∈ critSet f U t
                · exact ⟨t, by omega, Nat.lt_succ_self t, hmem, hnot⟩
                · obtain ⟨j, hj1, hjt, hjmem, hjnot⟩ := ih (by omega) (by omega) hmem
                  exact ⟨j, hj1, Nat.lt_succ_of_lt hjt, hjmem, hjnot⟩
          obtain ⟨j, hj1, hjt, hjmem, hjnot⟩ :=
            hind_gap (n + 1) (Nat.succ_le_succ (Nat.zero_le n)) le_rfl htop
          exact ⟨j, hj1, Nat.lt_succ_iff.mp hjt, hjmem, hjnot⟩
        rcases hex with ⟨j, hj1, hjn, hjmem, hjnot⟩
        exact Set.mem_iUnion₂.mpr ⟨j, Finset.mem_Icc.mpr ⟨hj1, hjn⟩, hjmem, hjnot⟩
    have himg_sub : f '' critSet f U 1 ⊆
        (⋃ k ∈ (Finset.Icc 1 n : Set ℕ), f '' (critSet f U k \ critSet f U (k + 1))) ∪
          f '' critSet f U (n + 1) := by
      rintro _ ⟨x, hx1, rfl⟩
      rcases hdecomp hx1 with hgap | htop
      · rcases Set.mem_iUnion₂.mp hgap with ⟨k, hk, hxk⟩
        exact Or.inl (Set.mem_iUnion₂.mpr ⟨k, hk, ⟨x, hxk, rfl⟩⟩)
      · exact Or.inr ⟨x, htop, rfl⟩
    refine measure_mono_null himg_sub (measure_union_null ?_ (volume_image_critSet_top_eq_zero hU hf))
    rw [measure_biUnion_null_iff (Finset.Icc 1 n).countable_toSet]
    intro k hk
    exact hstep_diff k (Finset.mem_Icc.mp hk).1

/-! ### Step 4D: Manifold Sard & Controlled Regular Slab Cutting -/

/-- **Manifold 1D-Target Sard's Theorem (Second-Countable Manifolds)**:
For any `C^∞` map `g : W → ℝ` on a second-countable smooth `n`-manifold `W`, the set of critical
values `g '' {x : W | IsCriticalPt n g x}` has Lebesgue measure zero in `ℝ`. -/
theorem volume_criticalValues_manifold_eq_zero {n : ℕ} {W : Type*}
    [TopologicalSpace W] [SecondCountableTopology W]
    [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    {g : W → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g) :
    volume (g '' {x : W | IsCriticalPt n g x}) = 0 := by
  obtain ⟨T, hT_cnt, hT_eq⟩ :=
    TopologicalSpace.isOpen_iUnion_countable
      (fun x : W => (chartAt (Euc n) x).source) (fun x => (chartAt (Euc n) x).open_source)
  have huniv : (⋃ x ∈ T, (chartAt (Euc n) x).source) = Set.univ := by
    rw [hT_eq]
    ext y
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true]
    exact ⟨y, mem_chart_source (Euc n) y⟩
  have hsub : g '' {z : W | IsCriticalPt n g z} ⊆
      ⋃ x ∈ T, (g ∘ (chartAt (Euc n) x).symm) ''
        {y ∈ (chartAt (Euc n) x).target | fderiv ℝ (g ∘ (chartAt (Euc n) x).symm) y = 0} := by
    rintro _ ⟨z, hz_crit, rfl⟩
    have hz_cov : z ∈ ⋃ x ∈ T, (chartAt (Euc n) x).source := by rw [huniv]; trivial
    rcases Set.mem_iUnion₂.mp hz_cov with ⟨x, hxT, hz_src⟩
    let e := chartAt (Euc n) x
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ W := IsManifold.chart_mem_maximalAtlas x
    have hfd0 : fderiv ℝ (g ∘ e.symm) (e z) = 0 :=
      (isCriticalPt_iff_chart he hz_src ((hg z).of_le (by norm_num))).mp hz_crit
    refine Set.mem_iUnion₂.mpr ⟨x, hxT, ⟨e z, ⟨e.map_source hz_src, hfd0⟩, ?_⟩⟩
    change g (e.symm (e z)) = g z
    rw [e.left_inv hz_src]
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff hT_cnt]
  intro x _
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ W := IsManifold.chart_mem_maximalAtlas x
  exact volume_image_critical_real_euc n e.open_target
    (contDiffOn_comp_chart_symm le_rfl he hg)

/-- **Manifold 1D-Target Sard's Theorem (`σ`-Compact Manifolds)**:
For any `C^∞` map `g : W → ℝ` on a `σ`-compact smooth `n`-manifold `W`, the set of critical values
`g '' {x : W | IsCriticalPt n g x}` has Lebesgue measure zero in `ℝ`. -/
theorem volume_criticalValues_manifold_eq_zero_of_sigmaCompact {n : ℕ} {W : Type*}
    [TopologicalSpace W] [SigmaCompactSpace W]
    [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    {g : W → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g) :
    volume (g '' {x : W | IsCriticalPt n g x}) = 0 := by
  have hcov_k : ∀ k : ℕ, ∃ F : Finset W,
      compactCovering W k ⊆ ⋃ x ∈ F, (chartAt (Euc n) x).source := fun k =>
    (isCompact_compactCovering W k).elim_finite_subcover
      (fun x : W => (chartAt (Euc n) x).source)
      (fun x => (chartAt (Euc n) x).open_source)
      (fun y _ => Set.mem_iUnion.mpr ⟨y, mem_chart_source (Euc n) y⟩)
  choose F hF using hcov_k
  let T : Set W := ⋃ k : ℕ, (F k : Set W)
  have hT_cnt : T.Countable := Set.countable_iUnion fun k => (F k).countable_toSet
  have huniv : ∀ z : W, ∃ x ∈ T, z ∈ (chartAt (Euc n) x).source := by
    intro z
    have hz : z ∈ ⋃ k : ℕ, compactCovering W k := by rw [iUnion_compactCovering]; trivial
    rcases Set.mem_iUnion.mp hz with ⟨k, hzk⟩
    rcases Set.mem_iUnion₂.mp (hF k hzk) with ⟨x, hxF, hzx⟩
    exact ⟨x, Set.mem_iUnion.mpr ⟨k, hxF⟩, hzx⟩
  have hsub : g '' {z : W | IsCriticalPt n g z} ⊆
      ⋃ x ∈ T, (g ∘ (chartAt (Euc n) x).symm) ''
        {y ∈ (chartAt (Euc n) x).target | fderiv ℝ (g ∘ (chartAt (Euc n) x).symm) y = 0} := by
    rintro _ ⟨z, hz_crit, rfl⟩
    obtain ⟨x, hxT, hz_src⟩ := huniv z
    let e := chartAt (Euc n) x
    have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ W := IsManifold.chart_mem_maximalAtlas x
    have hfd0 : fderiv ℝ (g ∘ e.symm) (e z) = 0 :=
      (isCriticalPt_iff_chart he hz_src ((hg z).of_le (by norm_num))).mp hz_crit
    refine Set.mem_iUnion₂.mpr ⟨x, hxT, ⟨e z, ⟨e.map_source hz_src, hfd0⟩, ?_⟩⟩
    change g (e.symm (e z)) = g z
    rw [e.left_inv hz_src]
  refine measure_mono_null hsub ?_
  rw [measure_biUnion_null_iff hT_cnt]
  intro x _
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ W := IsManifold.chart_mem_maximalAtlas x
  exact volume_image_critical_real_euc n e.open_target
    (contDiffOn_comp_chart_symm le_rfl he hg)

/-- **Regular Value in Any Nonempty Open Interval on a Smooth Manifold**:
For ANY `C^∞` map `g : W → ℝ` on a second-countable smooth `n`-manifold `W` and ANY nonempty open
interval `Set.Ioo u v` (`u < v`), there exists a regular value `t ∈ Set.Ioo u v`. -/
theorem exists_regular_value_in_Ioo_manifold {n : ℕ} {W : Type*}
    [TopologicalSpace W] [SecondCountableTopology W]
    [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    {g : W → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g)
    {u v : ℝ} (huv : u < v) :
    ∃ t ∈ Ioo u v, ∀ x : W, g x = t → ¬ IsCriticalPt n g x := by
  let critVal : Set ℝ := g '' {x : W | IsCriticalPt n g x}
  have hzero : volume critVal = 0 := volume_criticalValues_manifold_eq_zero hg
  have hIoo_ne : volume (Ioo u v) ≠ 0 :=
    isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr huv)
  have hnot_sub : ¬ Ioo u v ⊆ critVal := fun hsub => hIoo_ne (measure_mono_null hsub hzero)
  obtain ⟨t, ht_Ioo, ht_not⟩ := Set.not_subset.mp hnot_sub
  refine ⟨t, ht_Ioo, fun x hgx hcrit => ht_not ⟨x, hcrit, hgx⟩⟩

/-- Compactness of closed bounded preimages under any continuous proper map `r : W → ℝ`. -/
lemma isCompact_preimage_Icc_of_proper {W : Type*} [TopologicalSpace W]
    {r : W → ℝ} (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact W) atTop)
    (c d : ℝ) : IsCompact (r ⁻¹' Icc c d) := by
  have hmem : r ⁻¹' Ioi d ∈ cocompact W := hr_prop (Ioi_mem_atTop d)
  obtain ⟨K, hK_comp, hK_sub⟩ := Filter.mem_cocompact.mp hmem
  have hsubK : r ⁻¹' Icc c d ⊆ K := by
    intro x hx
    by_contra hxK
    have hgt : d < r x := hK_sub hxK
    linarith [hx.2]
  exact hK_comp.of_isClosed_subset (isClosed_Icc.preimage hr_cont) hsubK

/-- Compactness of fibers under any continuous proper map `r : W → ℝ`. -/
lemma isCompact_preimage_singleton_of_proper {W : Type*} [TopologicalSpace W]
    {r : W → ℝ} (hr_cont : Continuous r) (hr_prop : Tendsto r (cocompact W) atTop)
    (t : ℝ) : IsCompact (r ⁻¹' {t}) := by
  have heq : r ⁻¹' {t} = r ⁻¹' Icc t t := by ext x; simp [le_antisymm_iff]
  rw [heq]
  exact isCompact_preimage_Icc_of_proper hr_cont hr_prop t t

/-- **Controlled Sard Slab Cutting (`exists_regular_slab_cuts`)**:
Given a smooth proper control map `r_sm : W → ℝ` on a `σ`-compact smooth `n`-manifold `W`, up to
two boundary smooth maps `r₀ : M₀ → ℝ` and `r₁ : M₁ → ℝ` on `σ`-compact smooth manifolds `M₀, M₁`,
and ANY sequence `a : ℕ → ℝ` with spacing `a k + 1 / 2 ≤ a (k + 1)`, there exists a strictly
increasing sequence `t : ℕ → ℝ` with `t k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)` such that EVERY
`t k` is simultaneously a regular value of `r_sm`, `r₀`, and `r₁`, cutting `W` into compact
controlled slabs `r_sm ⁻¹' Icc (t k) (t (k + 1))` with compact regular level boundaries
`r_sm ⁻¹' {t k}`! -/
theorem exists_regular_slab_cuts {n n₀ n₁ : ℕ} {W M₀ M₁ : Type*}
    [TopologicalSpace W] [SigmaCompactSpace W]
    [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    [TopologicalSpace M₀] [SigmaCompactSpace M₀]
    [ChartedSpace (Euc n₀) M₀] [IsManifold (𝓘(ℝ, Euc n₀)) ∞ M₀]
    [TopologicalSpace M₁] [SigmaCompactSpace M₁]
    [ChartedSpace (Euc n₁) M₁] [IsManifold (𝓘(ℝ, Euc n₁)) ∞ M₁]
    {r_sm : W → ℝ} (hr_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ r_sm)
    (hr_prop : Tendsto r_sm (cocompact W) atTop)
    {r₀ : M₀ → ℝ} (hr₀ : ContMDiff (𝓘(ℝ, Euc n₀)) 𝓘(ℝ, ℝ) ∞ r₀)
    {r₁ : M₁ → ℝ} (hr₁ : ContMDiff (𝓘(ℝ, Euc n₁)) 𝓘(ℝ, ℝ) ∞ r₁)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    ∃ t : ℕ → ℝ,
      StrictMono t ∧
      (∀ k : ℕ, t k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ k : ℕ, ∀ x : W, r_sm x = t k → ¬ IsCriticalPt n r_sm x) ∧
      (∀ k : ℕ, ∀ x : M₀, r₀ x = t k → ¬ IsCriticalPt n₀ r₀ x) ∧
      (∀ k : ℕ, ∀ x : M₁, r₁ x = t k → ¬ IsCriticalPt n₁ r₁ x) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Icc (t k) (t (k + 1)))) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' {t k})) := by
  let bad : Set ℝ :=
    (r_sm '' {x : W | IsCriticalPt n r_sm x}) ∪
    (r₀ '' {x : M₀ | IsCriticalPt n₀ r₀ x}) ∪
    (r₁ '' {x : M₁ | IsCriticalPt n₁ r₁ x})
  have hbad_zero : volume bad = 0 :=
    measure_union_null
      (measure_union_null
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr_sm)
        (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₀))
      (volume_criticalValues_manifold_eq_zero_of_sigmaCompact hr₁)
  have hpick : ∀ k : ℕ, ∃ tk ∈ Ioo (a k - 1 / 4) (a k + 1 / 4), tk ∉ bad := by
    intro k
    have hIoo_ne : volume (Ioo (a k - 1 / 4) (a k + 1 / 4)) ≠ 0 :=
      isOpen_Ioo.measure_ne_zero volume (Set.nonempty_Ioo.mpr (by linarith))
    have hnot : ¬ Ioo (a k - 1 / 4) (a k + 1 / 4) ⊆ bad :=
      fun hsub => hIoo_ne (measure_mono_null hsub hbad_zero)
    exact Set.not_subset.mp hnot
  choose t ht_Ioo ht_not using hpick
  have ht_mono : StrictMono t := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have hk := ht_Ioo k
    have hk1 := ht_Ioo (k + 1)
    have hstep := ha_step k
    linarith [hk.2, hk1.1]
  refine ⟨t, ht_mono, ht_Ioo, ?_, ?_, ?_, ?_, ?_⟩
  · intro k x hx hcrit
    exact ht_not k (Or.inl (Or.inl ⟨x, hcrit, hx⟩))
  · intro k x hx hcrit
    exact ht_not k (Or.inl (Or.inr ⟨x, hcrit, hx⟩))
  · intro k x hx hcrit
    exact ht_not k (Or.inr ⟨x, hcrit, hx⟩)
  · intro k
    exact isCompact_preimage_Icc_of_proper hr_sm.continuous hr_prop (t k) (t (k + 1))
  · intro k
    exact isCompact_preimage_singleton_of_proper hr_sm.continuous hr_prop (t k)

/-- Single-manifold convenience specialization of `exists_regular_slab_cuts`. -/
theorem exists_regular_slab_cuts_single {n : ℕ} {W : Type*}
    [TopologicalSpace W] [SigmaCompactSpace W]
    [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    {r_sm : W → ℝ} (hr_sm : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ r_sm)
    (hr_prop : Tendsto r_sm (cocompact W) atTop)
    {a : ℕ → ℝ} (ha_step : ∀ k : ℕ, a k + 1 / 2 ≤ a (k + 1)) :
    ∃ t : ℕ → ℝ,
      StrictMono t ∧
      (∀ k : ℕ, t k ∈ Ioo (a k - 1 / 4) (a k + 1 / 4)) ∧
      (∀ k : ℕ, ∀ x : W, r_sm x = t k → ¬ IsCriticalPt n r_sm x) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' Icc (t k) (t (k + 1)))) ∧
      (∀ k : ℕ, IsCompact (r_sm ⁻¹' {t k})) := by
  obtain ⟨t, hmono, hIoo, hreg, _, _, hslab, hlevel⟩ :=
    exists_regular_slab_cuts hr_sm hr_prop hr_sm hr_sm ha_step
  exact ⟨t, hmono, hIoo, hreg, hslab, hlevel⟩

/-- **Smooth Local Slice Characterization of Regular Level Sets**:
At any regular point `x` of a `C^∞` function `g : W → ℝ` on a smooth `n`-manifold `W`
(`¬ IsCriticalPt n g x`), in the chart `e = chartAt (Euc n) x` there exist a coordinate `r : Fin n`
and a local `C^∞` diffeomorphism `φ : V ≃ W'` around `e x` straightening `g ∘ e.symm` to the
`r`-th coordinate (`(g ∘ e.symm) (φ.symm y) = y r` on `W'`). In particular, locally the regular
level set `{g = g x}` is a smooth `(n - 1)`-dimensional coordinate hyperplane! -/
theorem regular_level_local_slice {n : ℕ} {W : Type*}
    [TopologicalSpace W] [ChartedSpace (Euc n) W] [IsManifold (𝓘(ℝ, Euc n)) ∞ W]
    {g : W → ℝ} (hg : ContMDiff (𝓘(ℝ, Euc n)) 𝓘(ℝ, ℝ) ∞ g)
    {x : W} (hreg : ¬ IsCriticalPt n g x) :
    let e := chartAt (Euc n) x
    ∃ (r : Fin n) (φ : OpenPartialHomeomorph (Euc n) (Euc n)) (V W' : Set (Euc n)),
      IsOpen V ∧ IsOpen W' ∧ e x ∈ V ∧ V ⊆ e.target ∧
      (∀ z ∈ V, φ z ∈ W') ∧
      (∀ y ∈ W', φ.symm y ∈ V) ∧
      ContDiffOn ℝ ∞ φ.symm W' ∧
      ∀ y ∈ W', (g ∘ e.symm) (φ.symm y) = y r := by
  let e := chartAt (Euc n) x
  have he : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc n)) ∞ W := IsManifold.chart_mem_maximalAtlas x
  have hx_src : x ∈ e.source := mem_chart_source (Euc n) x
  have hne0 : fderiv ℝ (g ∘ e.symm) (e x) ≠ 0 := by
    intro h0
    exact hreg ((isCriticalPt_iff_chart he hx_src ((hg x).of_le (by norm_num))).mpr h0)
  have hex_r : ∃ r : Fin n, fderiv ℝ (g ∘ e.symm) (e x) (EuclideanSpace.single r (1 : ℝ)) ≠ 0 := by
    by_contra hall
    push Not at hall
    apply hne0
    ext v
    rw [euc_eq_sum_single v, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [map_smul, smul_eq_mul, hall i, mul_zero]
  obtain ⟨r, hr⟩ := hex_r
  have hw_sm : ContDiffOn ℝ ∞ (g ∘ e.symm) e.target := contDiffOn_comp_chart_symm le_rfl he hg
  obtain ⟨φ, V, W', hV_open, hW'_open, hexV, hV_tgt, _, hW'_tgt, hφ_eq, hφ_maps, hφ_symm_maps,
    hφ_symm_sm⟩ :=
    exists_coord_replace_diffeo e.open_target hw_sm (e.map_source hx_src) hr
  refine ⟨r, φ, V, W', hV_open, hW'_open, hexV, hV_tgt, hφ_maps, hφ_symm_maps, hφ_symm_sm, ?_⟩
  intro y hyW'
  have hzV : φ.symm y ∈ V := hφ_symm_maps y hyW'
  have h1 := congrArg (fun u : Euc n => u r) (hφ_eq (φ.symm y) hzV)
  rw [φ.right_inv (hW'_tgt hyW')] at h1
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, EuclideanSpace.single,
    PiLp.single_eq_same, mul_one, add_sub_cancel] at h1
  exact h1.symm

end SardRealAndSlabCutting

end Poincare4DModern.DiffTop
