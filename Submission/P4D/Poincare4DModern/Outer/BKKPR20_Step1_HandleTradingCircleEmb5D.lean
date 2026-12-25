import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleLift5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleIsotopy4D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCollarIso5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Controlled 5D Handle Trading — Simultaneous 4D Circle Isotopy & 5D Collar-Twist Lifting (`CircleEmb5D`)

Completes Step 2.3 and Part 3 of the circle-isotopy pipeline on top of the already-built modules
`HandleTradingCircleLift5D`, `HandleTradingCircleIsotopy4D`, and `HandleTradingCollarIso5D`:

1. **`exists_small_avoiding_countable_images_of_lt`**: `m < n` Sard avoidance of any countable
   union of differentiable images `Euc m → Euc n` inside any `ball 0 ε`.
2. **Step 2.3 (`exists_smooth_circle_isotopy_avoid_family_4d` &
   `exists_simultaneous_smooth_circle_isotopies_4d`)**:
   Upgrades smooth `2π`-periodic immersion homotopies `H₀ : ℝ → ℝ → M4` inside open `U ⊆ M4`
   (with embedded disjoint endpoints `γ₀, γ₁`) to **embedded** circle isotopies `H t` avoiding
   both self-intersections and any finite (hence locally finite countable!) family of other
   embedded circle isotopies at every equal time `t ∈ [0, 1]`, using `dim([0, 1] × S¹ × S¹) = 3 < 4`
   Sard perturbations on boxes of angular width `< δ_diag / 4` (so off-diagonal points stay fixed!).
3. **Part 3 (`exists_simultaneous_collar_twist_of_circle_isotopies_5d`)**:
   Lifts any locally finite family of pairwise-disjoint embedded circle isotopies `H i` on a
   regular 4-manifold level `M_c = {F = c}` into ONE globally `C^∞` 5D vector field `X_tw`
   supported on pairwise-disjoint compact space-time tubes inside `F⁻¹(Ioo c (c + ε))`, preserving
   `X_tw.lieDeriv F = X.lieDeriv F` IDENTICALLY EVERYWHERE and transporting every `H i 0 θ` at
   `F = c` cleanly to `H i 1 θ` at `F = c + ε`!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators

private abbrev Euc5 := Poincare4DModern.DiffTop.Euc 5

/-! ## Part 1 — Countable `m < n` Sard Avoidance & Step 2.3 Embedded Circle Isotopy (`3 < 4`) -/

section Step23EmbeddedCircleIsotopy4D

/-- `m < n` Sard avoidance of ANY countable family of differentiable images `f j '' s j ⊆ Euc n`! -/
theorem exists_small_avoiding_countable_images_of_lt {m n : ℕ} (hmn : m < n)
    {ι : Type*} [Countable ι] {s : ι → Set (Euc m)} {f : ι → Euc m → Euc n}
    (hf : ∀ j, DifferentiableOn ℝ (f j) (s j)) {ε : ℝ} (hε : 0 < ε) :
    ∃ y : Euc n, ‖y‖ < ε ∧ ∀ j, y ∉ f j '' s j := by
  have hzero : volume (⋃ j : ι, f j '' s j) = 0 :=
    measure_iUnion_null fun j => volume_image_eq_zero_of_lt hmn (hf j)
  have hball_ne : volume (Metric.ball (0 : Euc n) ε) ≠ 0 :=
    Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hε)
  have hnot_sub : ¬ Metric.ball (0 : Euc n) ε ⊆ ⋃ j : ι, f j '' s j := fun hsub =>
    hball_ne (measure_mono_null hsub hzero)
  obtain ⟨y, hy_ball, hy_not⟩ := Set.not_subset.1 hnot_sub
  refine ⟨y, by simpa [Metric.mem_ball, dist_zero_right] using hy_ball, fun j hj => ?_⟩
  exact hy_not (Set.mem_iUnion.mpr ⟨j, hj⟩)

/-- Circular angular distance predicate on `ℝ`: `θ₁` and `θ₂` are separated by at least `δ` mod `2π`. -/
def CircleSep (δ θ₁ θ₂ : ℝ) : Prop :=
  ∀ k : ℤ, δ ≤ |θ₁ - θ₂ - (k : ℝ) * (2 * Real.pi)|

lemma circleSep_symm {δ θ₁ θ₂ : ℝ} (h : CircleSep δ θ₁ θ₂) : CircleSep δ θ₂ θ₁ := fun k => by
  have h1 := h (-k)
  have h2 : θ₁ - θ₂ - ((-k : ℤ) : ℝ) * (2 * Real.pi) = -(θ₂ - θ₁ - (k : ℝ) * (2 * Real.pi)) := by
    push_cast; ring
  rw [h2, abs_neg] at h1; exact h1

lemma circleSep_of_Ico_dist_ge {δ θ₁ θ₂ : ℝ} (hδ_le : δ ≤ Real.pi)
    (h1 : θ₁ ∈ Set.Ico (0 : ℝ) (2 * Real.pi)) (h2 : θ₂ ∈ Set.Ico (0 : ℝ) (2 * Real.pi))
    (hdiff : δ ≤ |θ₁ - θ₂| ∧ |θ₁ - θ₂| ≤ 2 * Real.pi - δ) :
    CircleSep δ θ₁ θ₂ := by
  intro k
  by_cases hk0 : k = 0
  · subst hk0; simp [hdiff.1]
  · by_cases hk1 : k = 1
    · subst hk1; push_cast; rw [one_mul]
      have hneg : θ₁ - θ₂ - 2 * Real.pi < 0 := by linarith [h1.2, h2.1]
      rw [abs_of_neg hneg]
      have hle : θ₁ - θ₂ ≤ 2 * Real.pi - δ := (abs_le.mp hdiff.2).2
      linarith
    · by_cases hkm1 : k = -1
      · subst hkm1; push_cast
        have hpos : 0 < θ₁ - θ₂ - -1 * (2 * Real.pi) := by linarith [h1.1, h2.2]
        rw [abs_of_pos hpos]
        have hge : -(2 * Real.pi - δ) ≤ θ₁ - θ₂ := (abs_le.mp hdiff.2).1
        linarith
      · have hpi : 0 < Real.pi := Real.pi_pos
        by_cases hpos : 2 ≤ k
        · have hkR : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hpos
          have hneg : θ₁ - θ₂ - (k : ℝ) * (2 * Real.pi) ≤ -2 * Real.pi := by nlinarith [h1.2, h2.1]
          rw [abs_of_nonpos (by linarith)]; linarith
        · have hkle : k ≤ -2 := by omega
          have hkR : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hkle
          have hge : 2 * Real.pi ≤ θ₁ - θ₂ - (k : ℝ) * (2 * Real.pi) := by nlinarith [h1.1, h2.2]
          rw [abs_of_nonneg (by linarith)]; linarith

/-- Every immersion `H` on `[0, 1] × ℝ` (`2π`-periodic) has a uniform diagonal separation `δ_diag > 0`
which is **open under small `C¹` perturbations**! -/
lemma exists_uniform_local_inj_of_immersion_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {H : ℝ → ℝ → M4}
    (hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H))
    (hH_per : ∀ t θ, H t (θ + 2 * Real.pi) = H t θ)
    (hH_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      H t θ ∈ e.source → deriv (fun s => e (H t s)) θ ≠ 0) :
    ∃ δ_diag : ℝ, 0 < δ_diag ∧ δ_diag < Real.pi / 4 ∧
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂ : ℝ,
        0 < |θ₁ - θ₂| → |θ₁ - θ₂| < 2 * δ_diag → H t θ₁ ≠ H t θ₂ := by
  classical
  -- At each `(t, θ) ∈ [0, 1] × [0, 2π]`, `∂_θ (e ∘ H) (t, θ) ≠ 0`, so by continuity of `∂_θ (e ∘ H)`
  -- there is a box `|t' - t| < r, |s - θ| < r` where `inner (∂_θ (e ∘ H) (t, θ)) (∂_θ (e ∘ H) (t', s)) > 0`,
  -- hence `s ↦ inner v₀ (e (H t' s))` is strictly increasing on `(θ - r, θ + r)`!
  let K : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hK_cpt : IsCompact K := isCompact_Icc.prod isCompact_Icc
  have hloc : ∀ q ∈ K, ∃ r > 0, r < Real.pi / 4 ∧
      ∀ t' : ℝ, |t' - q.1| < r → ∀ θ₁ θ₂ : ℝ,
        |θ₁ - q.2| < r → |θ₂ - q.2| < r → θ₁ ≠ θ₂ → H t' θ₁ ≠ H t' θ₂ := by
    intro q hq
    let e := chartAt Euc4 (H q.1 q.2)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hsrc : H q.1 q.2 ∈ e.source := mem_chart_source Euc4 _
    let v₀ : Euc4 := deriv (fun s => e (H q.1 s)) q.2
    have hv₀_ne : v₀ ≠ 0 := hH_imm q.1 hq.1 q.2 e he_ma hsrc
    have hv₀_pos : 0 < inner ℝ v₀ v₀ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    let F_e : ℝ × ℝ → Euc4 := fun p => e (H p.1 p.2)
    have hFe_cd : ContDiffAt ℝ ∞ F_e q := by
      have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ id q :=
        contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).comp q
          ((hH_sm q).comp q hid))
    have hFe_c2 : ContDiffAt ℝ (2 : ℕ) F_e q := hFe_cd.of_le (by simp)
    have hfd_cont : ContinuousAt (fun p : ℝ × ℝ => inner ℝ v₀ (fderiv ℝ F_e p (0, 1))) q :=
      continuousAt_const.inner ((hFe_c2.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)
    have hfd_q : inner ℝ v₀ (fderiv ℝ F_e q (0, 1)) = inner ℝ v₀ v₀ := by
      have hline : HasDerivAt (fun s : ℝ => (q.1, s)) ((0 : ℝ), (1 : ℝ)) q.2 :=
        (hasDerivAt_const q.2 q.1).prodMk (hasDerivAt_id q.2)
      have hd := ((hFe_c2.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt q.2 hline).deriv
      change inner ℝ v₀ (fderiv ℝ F_e q (0, 1)) = inner ℝ v₀ (deriv (F_e ∘ fun s => (q.1, s)) q.2)
      rw [hd]
    have hev_all : ∀ᶠ p in 𝓝 q, H p.1 p.2 ∈ e.source ∧ DifferentiableAt ℝ F_e p ∧ 0 < inner ℝ v₀ (fderiv ℝ F_e p (0, 1)) := by
      refine (hH_sm.continuous.continuousAt.eventually (e.open_source.mem_nhds hsrc)).and
        ((hFe_c2.eventually (by norm_num)).mono (fun p hp => hp.differentiableAt (by norm_num)) |>.and
          (hfd_cont.eventually (Ioi_mem_nhds (by change 0 < inner ℝ v₀ (fderiv ℝ F_e q (0, 1)); rw [hfd_q]; exact hv₀_pos))))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hev_all
    let r : ℝ := min (r₀ / 2) (Real.pi / 8)
    have hr_pos : 0 < r := lt_min (half_pos hr₀_pos) (by positivity)
    refine ⟨r, hr_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]), ?_⟩
    intro t' ht' θ₁ θ₂ hθ₁ hθ₂ hne hEq
    -- On `s ∈ Ioo (q.2 - r) (q.2 + r)`, `s ↦ inner ℝ v₀ (e (H t' s))` has derivative `> 0`, hence is strictly increasing!
    have hmem_ball : ∀ s ∈ Set.Ioo (q.2 - r) (q.2 + r), (t', s) ∈ Metric.ball q r₀ := fun s hs => by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have h1 : |t' - q.1| < r₀ / 2 := lt_of_lt_of_le ht' (min_le_left _ _)
      have h2 : |s - q.2| < r₀ / 2 := lt_of_lt_of_le (abs_lt.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩) (min_le_left _ _)
      exact ⟨by linarith, by linarith⟩
    have hderiv_pos : ∀ s ∈ Set.Ioo (q.2 - r) (q.2 + r),
        0 < deriv (fun u => inner ℝ v₀ (e (H t' u))) s := by
      intro s hs
      have hp := hr₀_sub (hmem_ball s hs)
      have hline : HasDerivAt (fun u : ℝ => (t', u)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s t').prodMk (hasDerivAt_id s)
      have hd1 : HasDerivAt (fun u => F_e (t', u)) (fderiv ℝ F_e (t', s) (0, 1)) s :=
        hp.2.1.hasFDerivAt.comp_hasDerivAt s hline
      have hd2 : HasDerivAt (fun u => inner ℝ v₀ (e (H t' u))) (inner ℝ v₀ (fderiv ℝ F_e (t', s) (0, 1))) s :=
        (innerSL ℝ v₀).hasFDerivAt.comp_hasDerivAt s hd1
      rw [hd2.deriv]; exact hp.2.2
    have hcont : ContinuousOn (fun u => inner ℝ v₀ (e (H t' u))) (Set.Ioo (q.2 - r) (q.2 + r)) := by
      intro s hs
      have hp := hr₀_sub (hmem_ball s hs)
      have hline : HasDerivAt (fun u : ℝ => (t', u)) ((0 : ℝ), (1 : ℝ)) s :=
        (hasDerivAt_const s t').prodMk (hasDerivAt_id s)
      exact ((innerSL ℝ v₀).hasFDerivAt.comp_hasDerivAt s (hp.2.1.hasFDerivAt.comp_hasDerivAt s hline)).continuousAt.continuousWithinAt
    have hsmono : StrictMonoOn (fun u => inner ℝ v₀ (e (H t' u))) (Set.Ioo (q.2 - r) (q.2 + r)) :=
      strictMonoOn_of_deriv_pos (convex_Ioo _ _) hcont fun s hs => hderiv_pos s (interior_subset hs)
    have h1_in : θ₁ ∈ Set.Ioo (q.2 - r) (q.2 + r) := ⟨by linarith [(abs_lt.mp hθ₁).1], by linarith [(abs_lt.mp hθ₁).2]⟩
    have h2_in : θ₂ ∈ Set.Ioo (q.2 - r) (q.2 + r) := ⟨by linarith [(abs_lt.mp hθ₂).1], by linarith [(abs_lt.mp hθ₂).2]⟩
    exact hne (hsmono.injOn h1_in h2_in (congrArg (fun x => inner ℝ v₀ (e x)) hEq))
  choose r_q hrq_pos hrq_lt hrq_inj using fun q : K => hloc q.1 q.2
  have hcov : K ⊆ ⋃ q : K, Metric.ball q.1 (r_q q / 2) := fun q hq =>
    Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hrq_pos ⟨q, hq⟩))⟩
  obtain ⟨F_fin, hF_cov⟩ := hK_cpt.elim_finite_subcover (fun q : K => Metric.ball q.1 (r_q q / 2))
    (fun _ => Metric.isOpen_ball) hcov
  have hFne : F_fin.Nonempty := by
    by_contra h
    rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ K := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩
    have := hF_cov h0; simp [h] at this
  let δ_diag : ℝ := min (Real.pi / 8) ((F_fin.inf' hFne fun q => r_q q) / 4)
  have hδ_pos : 0 < δ_diag := lt_min (by positivity)
    (by have := (Finset.lt_inf'_iff hFne).mpr fun q _ => hrq_pos q; positivity)
  have hδ_lt : δ_diag < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  refine ⟨δ_diag, hδ_pos, hδ_lt, ?_⟩
  intro t ht θ₁ θ₂ hne_abs hlt_abs
  -- Shift `θ₁` into `[0, 2π]` by `k * 2π` (shifting `θ₂` by the same `k * 2π`)!
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let m : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
  let θ₁' : ℝ := θ₁ - (m : ℝ) * (2 * Real.pi)
  let θ₂' : ℝ := θ₂ - (m : ℝ) * (2 * Real.pi)
  have hθ₁'_mem : θ₁' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
    have h1 := Int.floor_le (θ₁ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
    exact ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩
  have hshift : ∀ s : ℝ, H t (s - (m : ℝ) * (2 * Real.pi)) = H t s := fun s =>
    periodic_eq_of_cos_sin_eq (hH_per t)
      (by rw [show s - (m : ℝ) * (2 * Real.pi) = s + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi])
      (by rw [show s - (m : ℝ) * (2 * Real.pi) = s + ((-m : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi])
  obtain ⟨q, hqF, hq_ball⟩ := Set.mem_iUnion₂.mp (hF_cov (show (t, θ₁') ∈ K from ⟨ht, hθ₁'_mem⟩))
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq_ball
  have hδ_le_rq : δ_diag ≤ r_q q / 4 :=
    (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le (f := r_q) hqF) (by norm_num))
  have h1_lt : |θ₁' - q.1.2| < r_q q := by linarith [hq_ball.2, hrq_pos q]
  have h2_lt : |θ₂' - q.1.2| < r_q q := by
    have hdiff : θ₂' - θ₁' = θ₂ - θ₁ := by dsimp [θ₁', θ₂']; ring
    calc |θ₂' - q.1.2| = |(θ₂' - θ₁') + (θ₁' - q.1.2)| := by ring_nf
      _ ≤ |θ₂' - θ₁'| + |θ₁' - q.1.2| := abs_add_le _ _
      _ = |θ₁ - θ₂| + |θ₁' - q.1.2| := by rw [hdiff, abs_sub_comm]
      _ < 2 * δ_diag + r_q q / 2 := by linarith [hq_ball.2]
      _ ≤ r_q q := by linarith
  have hne' : θ₁' ≠ θ₂' := fun h => hne_abs.ne' (by
    have : θ₁ - θ₂ = 0 := by dsimp [θ₁', θ₂'] at h; linarith
    rw [this, abs_zero])
  rw [← hshift θ₁, ← hshift θ₂]
  exact hrq_inj q t (by linarith [hq_ball.1, hrq_pos q]) θ₁' θ₂' h1_lt h2_lt hne'

/-- **Step 2.3 — Embedded Circle Isotopy Avoiding a Finite Family (`3 < 4` Sard)**:
Given a smooth `2π`-periodic immersion homotopy `H₀ : ℝ → ℝ → M4` inside open `U ⊆ M4`
(`H₀ t = γ₀` for `t ≤ 1/8`, `H₀ t = γ₁` for `t ≥ 7/8`) with embedded endpoints `γ₀, γ₁`
disjoint from a finite family of smooth `2π`-periodic homotopies `G : Fin m → ℝ → ℝ → M4` at
`t = 0` and `t = 1`:
perturbs `H₀` inside `U` (strictly for `t ∈ (1/8, 7/8)`) to a smooth `2π`-periodic **embedded**
circle isotopy `H` in `U` disjoint from EVERY `G j` at EVERY equal time `t ∈ [0, 1]`! -/
theorem exists_smooth_circle_isotopy_avoid_family_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {U : Set M4} (hU_open : IsOpen U)
    {γ₀ γ₁ : ℝ → M4}
    (hγ₀_inj : Set.InjOn γ₀ (Set.Ico 0 (2 * Real.pi)))
    (hγ₁_inj : Set.InjOn γ₁ (Set.Ico 0 (2 * Real.pi)))
    {H₀ : ℝ → ℝ → M4}
    (hH₀_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H₀))
    (hH₀_per : ∀ t θ, H₀ t (θ + 2 * Real.pi) = H₀ t θ)
    (hH₀_0 : ∀ t ≤ 1 / 8, ∀ θ, H₀ t θ = γ₀ θ)
    (hH₀_1 : ∀ t, 7 / 8 ≤ t → ∀ θ, H₀ t θ = γ₁ θ)
    (hH₀_U : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ t θ ∈ U)
    (hH₀_imm : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      H₀ t θ ∈ e.source → deriv (fun s => e (H₀ t s)) θ ≠ 0)
    {m : ℕ} (G : Fin m → ℝ → ℝ → M4)
    (hG_sm : ∀ j, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (G j)))
    (hG_per : ∀ j t θ, G j t (θ + 2 * Real.pi) = G j t θ)
    (hG_disj0 : ∀ j θ₁ θ₂, γ₀ θ₁ ≠ G j 0 θ₂)
    (hG_disj1 : ∀ j θ₁ θ₂, γ₁ θ₁ ≠ G j 1 θ₂)
    (hG_const0 : ∀ j, ∀ t ≤ 1 / 8, ∀ θ, G j t θ = G j 0 θ)
    (hG_const1 : ∀ j, ∀ t, 7 / 8 ≤ t → ∀ θ, G j t θ = G j 1 θ) :
    ∃ H : ℝ → ℝ → M4,
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
      (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
      (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H t θ ∈ U) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        H t θ ∈ e.source → deriv (fun s => e (H t s)) θ ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H t) (Set.Ico 0 (2 * Real.pi))) ∧
      (∀ j : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, H t θ₁ ≠ G j t θ₂) := by
  classical
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Helper: periodicity shift `H t (θ + k * 2π) = H t θ`!
  have hper_shift : ∀ {F : ℝ → ℝ → M4}, (∀ t θ, F t (θ + 2 * Real.pi) = F t θ) →
      ∀ t θ (k : ℤ), F t (θ - (k : ℝ) * (2 * Real.pi)) = F t θ := fun hper t θ k =>
    periodic_eq_of_cos_sin_eq (hper t)
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.cos_add_int_mul_two_pi])
      (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
            Real.sin_add_int_mul_two_pi])
  -- Step 1: Get uniform local injectivity radius `δ_diag > 0` for `H₀`, and a FINITE open-box cover `L_fin`
  -- of `[0, 1] × [0, 2π]` certifying BOTH immersion AND uniform local injectivity (`|θ₁ - θ₂| < 2δ_diag`),
  -- using `inner v₀ (deriv (e ∘ H t) θ) > 0` (which is OPEN under small `C¹` perturbations!!)!
  let K_full : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKfull_cpt : IsCompact K_full := isCompact_Icc.prod isCompact_Icc
  have hloc_imm : ∀ q ∈ K_full,
      ∃ (e : OpenPartialHomeomorph M4 Euc4) (_ : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
        (v₀ : Euc4) (r : ℝ), 0 < r ∧ r < Real.pi / 4 ∧
        (∀ p ∈ Metric.closedBall q r, H₀ p.1 p.2 ∈ e.source ∧
          0 < inner ℝ v₀ (deriv (fun s => e (H₀ p.1 s)) p.2)) := by
    intro q hq
    let e := chartAt Euc4 (H₀ q.1 q.2)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hsrc : H₀ q.1 q.2 ∈ e.source := mem_chart_source Euc4 _
    let v₀ : Euc4 := deriv (fun s => e (H₀ q.1 s)) q.2
    have hv₀_ne : v₀ ≠ 0 := hH₀_imm q.1 hq.1 q.2 e he_ma hsrc
    have hv₀_pos : 0 < inner ℝ v₀ v₀ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hv₀_ne)
    let F_e : ℝ × ℝ → Euc4 := fun p => e (H₀ p.1 p.2)
    have hFe_cd : ContDiffAt ℝ ∞ F_e q := by
      have hid : ContMDiffAt (𝓘(ℝ, ℝ × ℝ)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ id q :=
        contDiffAt_fst.contMDiffAt.prodMk contDiffAt_snd.contMDiffAt
      exact contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).comp q
          ((hH₀_sm q).comp q hid))
    have hFe_c2 : ContDiffAt ℝ (2 : ℕ) F_e q := hFe_cd.of_le (by simp)
    have hev_d : (fun p : ℝ × ℝ => deriv (fun s => e (H₀ p.1 s)) p.2) =ᶠ[𝓝 q]
        fun p => fderiv ℝ F_e p (0, 1) := by
      filter_upwards [hFe_c2.eventually (by norm_num)] with p hp
      have hline : HasDerivAt (fun s : ℝ => (p.1, s)) ((0 : ℝ), (1 : ℝ)) p.2 :=
        (hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2)
      exact ((hp.differentiableAt (by norm_num)).hasFDerivAt.comp_hasDerivAt p.2 hline).deriv
    have hcont_fd : ContinuousAt (fun p : ℝ × ℝ => inner ℝ v₀ (fderiv ℝ F_e p (0, 1))) q :=
      continuousAt_const.inner ((hFe_c2.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const)
    have hcont_in : ContinuousAt (fun p : ℝ × ℝ => inner ℝ v₀ (deriv (fun s => e (H₀ p.1 s)) p.2)) q :=
      hcont_fd.congr (hev_d.symm.mono fun p hp => congrArg (inner ℝ v₀) hp)
    have hev_all : ∀ᶠ p in 𝓝 q, H₀ p.1 p.2 ∈ e.source ∧ 0 < inner ℝ v₀ (deriv (fun s => e (H₀ p.1 s)) p.2) :=
      (hH₀_sm.continuous.continuousAt.eventually (e.open_source.mem_nhds hsrc)).and
        (hcont_in.eventually (Ioi_mem_nhds hv₀_pos))
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp hev_all
    let r : ℝ := min (r₀ / 2) (Real.pi / 8)
    refine ⟨e, he_ma, v₀, r, lt_min (half_pos hr₀_pos) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith [Real.pi_pos]),
      fun p hp => hr₀_sub (Metric.closedBall_subset_ball (by
        have := min_le_left (r₀ / 2) (Real.pi / 8); linarith) hp)⟩
  choose e_L heL_ma v_L r_L hrL_pos hrL_lt hL_init using fun q : K_full => hloc_imm q.1 q.2
  obtain ⟨L_fin, hL_cov⟩ := hKfull_cpt.elim_finite_subcover (fun q : K_full => Metric.ball q.1 (r_L q / 2))
    (fun _ => Metric.isOpen_ball) (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, Metric.mem_ball_self (half_pos (hrL_pos ⟨q, hq⟩))⟩)
  have hLne : L_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ K_full := ⟨⟨le_rfl, zero_le_one⟩, ⟨le_rfl, by positivity⟩⟩
    have := hL_cov h0; simp [h] at this
  let δ_diag : ℝ := min (Real.pi / 8) ((L_fin.inf' hLne r_L) / 4)
  have hδdiag_pos : 0 < δ_diag := lt_min (by positivity)
    (by have := (Finset.lt_inf'_iff hLne).mpr fun q _ => hrL_pos q; positivity)
  have hδdiag_lt : δ_diag < Real.pi / 4 := lt_of_le_of_lt (min_le_left _ _) (by linarith [Real.pi_pos])
  -- Helper: ANY smooth periodic `H` satisfying the `L_fin` directional positivity condition is BOTH an immersion
  -- AND locally injective at distance `< 2 * δ_diag`!
  have hL_implies : ∀ {H : ℝ → ℝ → M4},
      ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) →
      (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) →
      (∀ q ∈ L_fin, ∀ p ∈ Metric.closedBall q.1 (r_L q),
        H p.1 p.2 ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv (fun s => (e_L q) (H p.1 s)) p.2)) →
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ : ℝ, ∀ ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        H t θ ∈ ch.source → deriv (fun s => ch (H t s)) θ ≠ 0) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂ : ℝ, 0 < |θ₁ - θ₂| → |θ₁ - θ₂| < 2 * δ_diag → H t θ₁ ≠ H t θ₂) := by
    intro H hH_sm hH_per hL_H
    constructor
    · intro t ht θ ch hch_ma hch_src
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
      obtain ⟨q, hqL, hq_ball⟩ := Set.mem_iUnion₂.mp (hL_cov (show (t, θ') ∈ K_full from ⟨ht, hθ'_mem⟩))
      have hq_cb : (t, θ') ∈ Metric.closedBall q.1 (r_L q) :=
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hrL_pos q]) hq_ball)
      have hpair := hL_H q hqL (t, θ') hq_cb
      have hne0 : deriv (fun s => (e_L q) (H t s)) θ' ≠ 0 := fun h0 => by
        rw [h0, inner_zero_right] at hpair; exact lt_irrefl 0 hpair.2
      have hsrc' : H t θ' ∈ ch.source := by dsimp [θ']; rwa [hper_shift hH_per t θ k]
      have hderiv_eq : deriv (fun s => ch (H t s)) θ = deriv (fun s => ch (H t s)) θ' := by
        have hcomp : (fun s => ch (H t s)) = (fun s => ch (H t (s - (k : ℝ) * (2 * Real.pi)))) :=
          funext fun s => by rw [hper_shift hH_per t s k]
        conv_lhs => rw [hcomp]
        exact deriv_comp_sub_const (f := fun s => ch (H t s)) ((k : ℝ) * (2 * Real.pi)) θ
      rw [hderiv_eq]
      exact (deriv_chart_ne_zero_iff (hH_sm.comp (contMDiff_const.prodMk contMDiff_id))
        (heL_ma q) hch_ma hpair.1 hsrc').mp hne0
    · intro t ht θ₁ θ₂ hne_abs hlt_abs hEq
      let k : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
      let θ₁' : ℝ := θ₁ - (k : ℝ) * (2 * Real.pi)
      let θ₂' : ℝ := θ₂ - (k : ℝ) * (2 * Real.pi)
      have hθ₁'_mem : θ₁' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (θ₁ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩
      obtain ⟨q, hqL, hq_ball⟩ := Set.mem_iUnion₂.mp (hL_cov (show (t, θ₁') ∈ K_full from ⟨ht, hθ₁'_mem⟩))
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hq_ball
      have hδ_le_rq : δ_diag ≤ r_L q / 4 :=
        (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le (f := r_L) hqL) (by norm_num))
      have h1_lt : |θ₁' - q.1.2| < r_L q := by linarith [hq_ball.2, hrL_pos q]
      have h2_lt : |θ₂' - q.1.2| < r_L q := by
        have hdiff : θ₂' - θ₁' = θ₂ - θ₁ := by dsimp [θ₁', θ₂']; ring
        calc |θ₂' - q.1.2| = |(θ₂' - θ₁') + (θ₁' - q.1.2)| := by ring_nf
          _ ≤ |θ₂' - θ₁'| + |θ₁' - q.1.2| := abs_add_le _ _
          _ = |θ₁ - θ₂| + |θ₁' - q.1.2| := by rw [hdiff, abs_sub_comm]
          _ < 2 * δ_diag + r_L q / 2 := by linarith [hq_ball.2]
          _ ≤ r_L q := by linarith
      have hIoo_sub : ∀ s ∈ Set.Ioo (q.1.2 - r_L q) (q.1.2 + r_L q), (t, s) ∈ Metric.closedBall q.1 (r_L q) := fun s hs => by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff, Real.dist_eq, Real.dist_eq]
        exact ⟨by linarith [hq_ball.1, hrL_pos q], abs_le.mpr ⟨by linarith [hs.1], by linarith [hs.2]⟩⟩
      have hsm_s : ∀ s ∈ Set.Ioo (q.1.2 - r_L q) (q.1.2 + r_L q),
          DifferentiableAt ℝ (fun u => (e_L q) (H t u)) s := fun s hs => by
        have hsrc := (hL_H q hqL (t, s) (hIoo_sub s hs)).1
        exact (contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas (heL_ma q)).contMDiffAt ((e_L q).open_source.mem_nhds hsrc)).comp s
            ((hH_sm (t, s)).comp s (contMDiffAt_const.prodMk contMDiffAt_id)))).differentiableAt (by simp)
      have hsmono : StrictMonoOn (fun u => inner ℝ (v_L q) ((e_L q) (H t u))) (Set.Ioo (q.1.2 - r_L q) (q.1.2 + r_L q)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
          (fun s hs => ((innerSL ℝ (v_L q)).continuous.continuousAt.comp (hsm_s s hs).continuousAt).continuousWithinAt)
          (fun s hs => ?_)
        have hs' := interior_subset hs
        have hd : HasDerivAt (fun u => inner ℝ (v_L q) ((e_L q) (H t u)))
            (inner ℝ (v_L q) (deriv (fun u => (e_L q) (H t u)) s)) s :=
          (innerSL ℝ (v_L q)).hasFDerivAt.comp_hasDerivAt s (hsm_s s hs').hasDerivAt
        rw [hd.deriv]; exact (hL_H q hqL (t, s) (hIoo_sub s hs')).2
      have h1_in : θ₁' ∈ Set.Ioo (q.1.2 - r_L q) (q.1.2 + r_L q) := ⟨by linarith [(abs_lt.mp h1_lt).1], by linarith [(abs_lt.mp h1_lt).2]⟩
      have h2_in : θ₂' ∈ Set.Ioo (q.1.2 - r_L q) (q.1.2 + r_L q) := ⟨by linarith [(abs_lt.mp h2_lt).1], by linarith [(abs_lt.mp h2_lt).2]⟩
      have hEq' : H t θ₁' = H t θ₂' := by rw [hper_shift hH_per t θ₁ k, hper_shift hH_per t θ₂ k]; exact hEq
      have hθeq : θ₁' = θ₂' := hsmono.injOn h1_in h2_in (congrArg (fun x => inner ℝ (v_L q) ((e_L q) x)) hEq')
      exact hne_abs.ne' (by have h0 : θ₁ - θ₂ = 0 := by dsimp [θ₁', θ₂'] at hθeq; linarith
                            rw [h0, abs_zero])
  -- Step 2: Finite cover of `K_mid := [1/8, 7/8] × [0, 2π]` by tiny chart boxes `Box q` of angular half-width
  -- `δθ_q < δ_diag / 8` so that `perBump θ_q (2 * δθ_q) θ₂ = 0` WHENEVER `CircleSep δ_diag θ₁ θ₂` with `|θ₁ - θ_q| ≤ δθ_q`!!
  let K_mid : Set (ℝ × ℝ) := Set.Icc (1 / 8 : ℝ) (7 / 8 : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKmid_cpt : IsCompact K_mid := isCompact_Icc.prod isCompact_Icc
  -- Note: at `t = 1/8` and `t = 7/8`, `H₀` is ALREADY globally embedded & disjoint from `G` on `[0, 1/8]` and `[7/8, 1]`!
  -- By compactness of off-diagonal `{θ₁, θ₂ ∈ [0, 2π] | CircleSep δ_diag θ₁ θ₂}`, there is `η ∈ (0, 1/16)` where
  -- `H₀` is ALREADY off-diagonally injective AND disjoint from `G` on `[0, 1/8 + η] ∪ [7/8 - η, 1]`!
  let OffDiag : Set (ℝ × ℝ) :=
    {p : ℝ × ℝ | p.1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
      CircleSep δ_diag p.1 p.2}
  have hOff_closed : IsClosed OffDiag := by
    have h1 : IsClosed (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) :=
      isClosed_Icc.prod isClosed_Icc
    have h2 : IsClosed {p : ℝ × ℝ | CircleSep δ_diag p.1 p.2} := by
      have hEq : {p : ℝ × ℝ | CircleSep δ_diag p.1 p.2} =
          ⋂ k : ℤ, {p : ℝ × ℝ | δ_diag ≤ |p.1 - p.2 - (k : ℝ) * (2 * Real.pi)|} := by
        ext p; simp [CircleSep]
      rw [hEq]
      exact isClosed_iInter fun k => isClosed_le continuous_const
        (continuous_abs.comp ((continuous_fst.sub continuous_snd).sub continuous_const))
    have hEq : OffDiag = (Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∩
        {p : ℝ × ℝ | CircleSep δ_diag p.1 p.2} := by
      ext ⟨a, b⟩; simp only [OffDiag, Set.mem_inter_iff, Set.mem_prod, mem_ofPred_eq, and_assoc]
    rw [hEq]; exact h1.inter h2
  have hOff_cpt : IsCompact OffDiag :=
    (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hOff_closed (fun _ hp => ⟨hp.1, hp.2.1⟩)
  -- Check `H₀ t θ₁ ≠ H₀ t θ₂` on `OffDiag` at `t = 1/8` and `t = 7/8`!
  have hOff_ne_end : ∀ (t : ℝ), (t ≤ 1 / 8 ∨ 7 / 8 ≤ t) → ∀ p ∈ OffDiag, H₀ t p.1 ≠ H₀ t p.2 := by
    intro t ht p hp hEq
    -- Map `p.1, p.2 ∈ [0, 2π]` to `[0, 2π)` (if `= 2π`, replace by `0`)!
    let a : ℝ := if p.1 = 2 * Real.pi then 0 else p.1
    let b : ℝ := if p.2 = 2 * Real.pi then 0 else p.2
    have ha_Ico : a ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp only [a]; split_ifs with h
      · exact ⟨le_rfl, h2pi_pos⟩
      · exact ⟨hp.1.1, lt_of_le_of_ne hp.1.2 h⟩
    have hb_Ico : b ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := by
      dsimp only [b]; split_ifs with h
      · exact ⟨le_rfl, h2pi_pos⟩
      · exact ⟨hp.2.1.1, lt_of_le_of_ne hp.2.1.2 h⟩
    have hHa : H₀ t a = H₀ t p.1 := by
      dsimp only [a]; split_ifs with h
      · rw [h, ← zero_add (2 * Real.pi), hH₀_per]
      · rfl
    have hHb : H₀ t b = H₀ t p.2 := by
      dsimp only [b]; split_ifs with h
      · rw [h, ← zero_add (2 * Real.pi), hH₀_per]
      · rfl
    have hab : a = b := by
      rcases ht with hle | hge
      · have h1 : γ₀ a = γ₀ b := by rw [← hH₀_0 t hle a, ← hH₀_0 t hle b, hHa, hHb, hEq]
        exact hγ₀_inj ha_Ico hb_Ico h1
      · have h1 : γ₁ a = γ₁ b := by rw [← hH₀_1 t hge a, ← hH₀_1 t hge b, hHa, hHb, hEq]
        exact hγ₁_inj ha_Ico hb_Ico h1
    -- `a = b` implies `p.1 - p.2 ∈ {0, 2π, -2π}`, contradicting `CircleSep δ_diag p.1 p.2`!
    dsimp only [a, b] at hab
    by_cases h1 : p.1 = 2 * Real.pi <;> by_cases h2 : p.2 = 2 * Real.pi <;>
      simp only [h1, h2, ↓reduceIte] at hab
    · have := hp.2.2 0; rw [h1, h2] at this; simp at this; linarith
    · have := hp.2.2 1; rw [h1, ← hab] at this; simp at this; linarith
    · have := hp.2.2 (-1); rw [h2, hab] at this; simp at this; linarith
    · have := hp.2.2 0; rw [hab] at this; simp at this; linarith
  -- Choose `η ∈ (0, 1/16)` so `H₀` is off-diagonally injective & `G`-disjoint on `T_ends := [0, 1/8 + η] ∪ [7/8 - η, 1]`!
  have hη_ex : ∃ η : ℝ, 0 < η ∧ η < 1 / 16 ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (1 / 8 + η) ∪ Set.Icc (7 / 8 - η) 1, ∀ p ∈ OffDiag, H₀ t p.1 ≠ H₀ t p.2) ∧
      (∀ j : Fin m, ∀ t ∈ Set.Icc (0 : ℝ) (1 / 8 + η) ∪ Set.Icc (7 / 8 - η) 1,
        ∀ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), H₀ t θ₁ ≠ G j t θ₂) := by
    -- By tube lemma at `t = 1/8` and `t = 7/8` on compact `OffDiag` and `[0, 2π]²`!
    have hO_self : IsOpen {q : ℝ × ℝ × ℝ | H₀ q.1 q.2.1 ≠ H₀ q.1 q.2.2} :=
      isOpen_ne_fun (hH₀_sm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
        (hH₀_sm.continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
    have hself_at : ∀ t₀ : ℝ, (t₀ ≤ 1 / 8 ∨ 7 / 8 ≤ t₀) →
        ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ p ∈ OffDiag, H₀ t p.1 ≠ H₀ t p.2 := by
      intro t₀ ht₀
      obtain ⟨Ut, _, hUt_open, _, ht₀_Ut, hK_sub, hprod⟩ :=
        generalized_tube_lemma (isCompact_singleton (x := t₀)) hOff_cpt hO_self
          (by
            rintro ⟨t, p⟩ ⟨ht, hp⟩
            have ht' : t = t₀ := Set.mem_singleton_iff.mp ht
            subst ht'; exact hOff_ne_end t ht₀ p hp)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUt_open t₀ (ht₀_Ut rfl)
      exact ⟨δ, hδ_pos, fun t ht p hp =>
        hprod (Set.mk_mem_prod (hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using ht))) (hK_sub hp))⟩
    obtain ⟨δ₁, hδ₁, hself₁⟩ := hself_at (1 / 8) (Or.inl le_rfl)
    obtain ⟨δ₂, hδ₂, hself₂⟩ := hself_at (7 / 8) (Or.inr le_rfl)
    have hG_at : ∀ (j : Fin m) (t₀ : ℝ), (t₀ ≤ 1 / 8 ∨ 7 / 8 ≤ t₀) →
        ∃ δ > 0, ∀ t, |t - t₀| < δ → ∀ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), H₀ t θ₁ ≠ G j t θ₂ := by
      intro j t₀ ht₀
      have hOG : IsOpen {q : ℝ × ℝ × ℝ | H₀ q.1 q.2.1 ≠ G j q.1 q.2.2} :=
        isOpen_ne_fun (hH₀_sm.continuous.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)))
          ((hG_sm j).continuous.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)))
      obtain ⟨Ut, _, hUt_open, _, ht₀_Ut, hK_sub, hprod⟩ :=
        generalized_tube_lemma (isCompact_singleton (x := t₀))
          ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))) hOG
          (by
            rintro ⟨t, θ₁, θ₂⟩ ⟨ht, _⟩
            have ht' : t = t₀ := Set.mem_singleton_iff.mp ht
            subst ht'
            rcases ht₀ with hle | hge
            · change H₀ t θ₁ ≠ G j t θ₂; rw [hH₀_0 t hle θ₁, hG_const0 j t hle θ₂]; exact hG_disj0 j θ₁ θ₂
            · change H₀ t θ₁ ≠ G j t θ₂; rw [hH₀_1 t hge θ₁, hG_const1 j t hge θ₂]; exact hG_disj1 j θ₁ θ₂)
      obtain ⟨δ, hδ_pos, hδ_sub⟩ := Metric.isOpen_iff.mp hUt_open t₀ (ht₀_Ut rfl)
      exact ⟨δ, hδ_pos, fun t ht θ₁ h₁ θ₂ h₂ =>
        hprod (Set.mk_mem_prod (hδ_sub (Metric.mem_ball.mpr (by simpa [Real.dist_eq] using ht)))
          (hK_sub (Set.mk_mem_prod h₁ h₂)))⟩
    choose δG1 hδG1_pos hG1 using fun j : Fin m => hG_at j (1 / 8) (Or.inl le_rfl)
    choose δG2 hδG2_pos hG2 using fun j : Fin m => hG_at j (7 / 8) (Or.inr le_rfl)
    let δG_min : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) (fun j : Fin (m + 1) =>
      if h : j.1 < m then min (δG1 ⟨j.1, h⟩) (δG2 ⟨j.1, h⟩) else 1)
    have hδG_pos : 0 < δG_min := (Finset.lt_inf'_iff _).mpr fun j _ => by
      split_ifs with h
      · exact lt_min (hδG1_pos ⟨j.1, h⟩) (hδG2_pos ⟨j.1, h⟩)
      · exact zero_lt_one
    let η : ℝ := min (1 / 32 : ℝ) (min (min δ₁ δ₂) δG_min / 2)
    have hη_pos : 0 < η := lt_min (by norm_num) (by positivity)
    have hη_le1 : η < δ₁ := by
      have h1 : η ≤ min (min δ₁ δ₂) δG_min / 2 := min_le_right _ _
      have h2 := min_le_left (min δ₁ δ₂) δG_min
      have h3 := min_le_left δ₁ δ₂; linarith
    have hη_le2 : η < δ₂ := by
      have h1 : η ≤ min (min δ₁ δ₂) δG_min / 2 := min_le_right _ _
      have h2 := min_le_left (min δ₁ δ₂) δG_min
      have h3 := min_le_right δ₁ δ₂; linarith
    have hη_leG : ∀ j : Fin m, η < δG1 j ∧ η < δG2 j := fun j => by
      have h1 : η ≤ min (min δ₁ δ₂) δG_min / 2 := min_le_right _ _
      have h2 : min (min δ₁ δ₂) δG_min ≤ δG_min := min_le_right _ _
      have h3 : δG_min ≤ min (δG1 j) (δG2 j) := by
        have hmem : (⟨j.1, by omega⟩ : Fin (m + 1)) ∈ Finset.univ := Finset.mem_univ _
        have hle := Finset.inf'_le (f := fun i : Fin (m + 1) => if h : i.1 < m then min (δG1 ⟨i.1, h⟩) (δG2 ⟨i.1, h⟩) else 1) hmem
        simpa [j.2] using hle
      exact ⟨by linarith [min_le_left (δG1 j) (δG2 j)], by linarith [min_le_right (δG1 j) (δG2 j)]⟩
    refine ⟨η, hη_pos, lt_of_le_of_lt (min_le_left _ _) (by norm_num), ?_, ?_⟩
    · intro t ht p hp
      rcases ht with ht1 | ht2
      · by_cases hle : t ≤ 1 / 8
        · exact hOff_ne_end t (Or.inl hle) p hp
        · exact hself₁ t (by rw [abs_lt]; constructor <;> linarith [ht1.2, not_le.mp hle]) p hp
      · by_cases hge : 7 / 8 ≤ t
        · exact hOff_ne_end t (Or.inr hge) p hp
        · exact hself₂ t (by rw [abs_lt]; constructor <;> linarith [ht2.1, not_le.mp hge]) p hp
    · intro j t ht θ₁ h₁ θ₂ h₂
      rcases ht with ht1 | ht2
      · by_cases hle : t ≤ 1 / 8
        · rw [hH₀_0 t hle θ₁, hG_const0 j t hle θ₂]; exact hG_disj0 j θ₁ θ₂
        · exact hG1 j t (by rw [abs_lt]; constructor <;> linarith [ht1.2, not_le.mp hle, (hη_leG j).1]) θ₁ h₁ θ₂ h₂
      · by_cases hge : 7 / 8 ≤ t
        · rw [hH₀_1 t hge θ₁, hG_const1 j t hge θ₂]; exact hG_disj1 j θ₁ θ₂
        · exact hG2 j t (by rw [abs_lt]; constructor <;> linarith [ht2.1, not_le.mp hge, (hη_leG j).2]) θ₁ h₁ θ₂ h₂
  obtain ⟨η, hη_pos, hη_lt, hEnds_self, hEnds_G⟩ := hη_ex
  -- Step 3: Cover `K_cov := [1/8 + η/4, 7/8 - η/4] × [0, 2π]` by finitely many boxes `Box q` with
  -- `δθ_q < δ_diag / 8` and `rt_q < η / 16`!
  let K_cov : Set (ℝ × ℝ) := Set.Icc (1 / 8 + η / 4) (7 / 8 - η / 4) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKcov_cpt : IsCompact K_cov := isCompact_Icc.prod isCompact_Icc
  have hbox_loc : ∀ q ∈ K_cov,
      ∃ (e : OpenPartialHomeomorph M4 Euc4) (_ : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
        (rt δθ : ℝ), 0 < rt ∧ rt < η / 16 ∧ 0 < δθ ∧ δθ < δ_diag / 8 ∧
        (∀ t ∈ Set.Icc (q.1 - 2 * rt) (q.1 + 2 * rt),
          ∀ θ ∈ Set.Icc (q.2 - 2 * δθ) (q.2 + 2 * δθ), H₀ t θ ∈ e.source) := by
    intro q _
    let e := chartAt Euc4 (H₀ q.1 q.2)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hsrc : H₀ q.1 q.2 ∈ e.source := mem_chart_source Euc4 _
    obtain ⟨r₀, hr₀_pos, hr₀_sub⟩ := Metric.mem_nhds_iff.mp
      (hH₀_sm.continuous.continuousAt.preimage_mem_nhds (e.open_source.mem_nhds hsrc))
    let rt : ℝ := min (r₀ / 4) (η / 32)
    let δθ : ℝ := min (r₀ / 4) (δ_diag / 16)
    refine ⟨e, he_ma, rt, δθ, lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith),
      lt_min (by positivity) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), ?_⟩
    intro t ht θ hθ
    exact hr₀_sub (show (t, θ) ∈ Metric.ball q r₀ by
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
      have hrt_le : rt ≤ r₀ / 4 := min_le_left _ _
      have hδθ_le : δθ ≤ r₀ / 4 := min_le_left _ _
      exact ⟨by rw [abs_lt]; constructor <;> linarith [ht.1, ht.2],
             by rw [abs_lt]; constructor <;> linarith [hθ.1, hθ.2]⟩)
  choose e_q heq_ma rt_q δθ_q hrtq_pos hrtq_lt hδθq_pos hδθq_lt hPBox_init using fun q : K_cov => hbox_loc q.1 q.2
  let Box : K_cov → Set (ℝ × ℝ) := fun q =>
    Set.Icc (q.1.1 - rt_q q) (q.1.1 + rt_q q) ×ˢ Set.Icc (q.1.2 - δθ_q q) (q.1.2 + δθ_q q)
  let PBox : K_cov → Set (ℝ × ℝ) := fun q =>
    Set.Icc (q.1.1 - 2 * rt_q q) (q.1.1 + 2 * rt_q q) ×ˢ Set.Icc (q.1.2 - 2 * δθ_q q) (q.1.2 + 2 * δθ_q q)
  obtain ⟨F_all, hFall_cov⟩ := hKcov_cpt.elim_finite_subcover
    (fun q : K_cov => Set.Ioo (q.1.1 - rt_q q) (q.1.1 + rt_q q) ×ˢ Set.Ioo (q.1.2 - δθ_q q) (q.1.2 + δθ_q q))
    (fun _ => isOpen_Ioo.prod isOpen_Ioo)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩,
      ⟨⟨by linarith [hrtq_pos ⟨q, hq⟩], by linarith [hrtq_pos ⟨q, hq⟩]⟩,
       ⟨by linarith [hδθq_pos ⟨q, hq⟩], by linarith [hδθq_pos ⟨q, hq⟩]⟩⟩⟩)
  -- Step 4: Finite induction over `S ⊆ F_all`, clearing BOTH off-diagonal self-intersections AND all `G j` on `Box q`!
  let T_ends : Set ℝ := Set.Icc (0 : ℝ) (1 / 8 + η / 2) ∪ Set.Icc (7 / 8 - η / 2) 1
  have hTends_cpt : IsCompact T_ends := isCompact_Icc.union isCompact_Icc
  have hInd : ∀ S : Finset K_cov, S ⊆ F_all →
      ∃ H : ℝ → ℝ → M4,
        ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) ∧
        (∀ t θ, H t (θ + 2 * Real.pi) = H t θ) ∧
        (∀ t ≤ 1 / 8, ∀ θ, H t θ = γ₀ θ) ∧
        (∀ t, 7 / 8 ≤ t → ∀ θ, H t θ = γ₁ θ) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H t θ ∈ U) ∧
        (∀ q ∈ L_fin, ∀ p ∈ Metric.closedBall q.1 (r_L q),
          H p.1 p.2 ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv (fun s => (e_L q) (H p.1 s)) p.2)) ∧
        (∀ q ∈ F_all, ∀ z ∈ PBox q, H z.1 z.2 ∈ (e_q q).source) ∧
        (∀ t ∈ T_ends, ∀ p ∈ OffDiag, H t p.1 ≠ H t p.2) ∧
        (∀ j : Fin m, ∀ t ∈ T_ends, ∀ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), H t θ₁ ≠ G j t θ₂) ∧
        (∀ q ∈ S, ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          CircleSep δ_diag z.2 θ₂ → H z.1 z.2 ≠ H z.1 θ₂) ∧
        (∀ q ∈ S, ∀ j : Fin m, ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
          H z.1 z.2 ≠ G j z.1 θ₂) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨H₀, hH₀_sm, hH₀_per, hH₀_0, hH₀_1, hH₀_U, fun q _ => hL_init q,
        fun q _ z hz => hPBox_init q z.1 hz.1 z.2 hz.2,
        fun t ht => hEnds_self t (by rcases ht with h | h; exact Or.inl ⟨h.1, by linarith [h.2]⟩; exact Or.inr ⟨by linarith [h.1], h.2⟩),
        fun j t ht => hEnds_G j t (by rcases ht with h | h; exact Or.inl ⟨h.1, by linarith [h.2]⟩; exact Or.inr ⟨by linarith [h.1], h.2⟩),
        fun _ h => by simp at h, fun _ h => by simp at h⟩
    | @insert q₀ S hq₀S ih =>
      intro hsub_Fall
      have hq₀_Fall : q₀ ∈ F_all := hsub_Fall (Finset.mem_insert_self q₀ S)
      obtain ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_L, hH_PBox, hH_endsS, hH_endsG, hH_S_self, hH_S_G⟩ :=
        ih (Finset.Subset.trans (Finset.subset_insert q₀ S) hsub_Fall)
      -- Perturbation bump `φ(t, θ) := bump1D (q₀.t - rt) (q₀.t + rt) rt t * perBump q₀.θ (2 * δθ) θ`!
      -- Notice: `φ = 1` on `Box q₀` AND `φ(t, θ₂) = 0` whenever `CircleSep δ_diag θ₁ θ₂` for `(t, θ₁) ∈ Box q₀`!!
      let φ : ℝ → ℝ → ℝ := fun t θ =>
        bump1D (q₀.1.1 - rt_q q₀) (q₀.1.1 + rt_q q₀) (rt_q q₀) t *
          perBump q₀.1.2 (2 * δθ_q q₀) θ
      have hφ_sm : ContDiff ℝ ∞ (Function.uncurry φ) :=
        ((contDiff_bump1D _ _ _).comp contDiff_fst).mul ((contDiff_perBump _ _).comp contDiff_snd)
      have hφ_per : ∀ t θ, φ t (θ + 2 * Real.pi) = φ t θ := fun t θ => by
        dsimp only [φ]; rw [perBump_periodic]
      have h2δθ_pos : 0 < 2 * δθ_q q₀ := by linarith [hδθq_pos q₀]
      have h2δθ_lt : 2 * δθ_q q₀ < Real.pi := by linarith [hδθq_lt q₀, hδdiag_lt]
      have hφ_supp : ∀ t θ, (t ∉ Set.Ioo (q₀.1.1 - 2 * rt_q q₀) (q₀.1.1 + 2 * rt_q q₀) ∨
          ∀ k : ℤ, 2 * δθ_q q₀ ≤ |θ - q₀.1.2 - (k : ℝ) * (2 * Real.pi)|) → φ t θ = 0 := by
        intro t θ h; dsimp only [φ]
        rcases h with ht | hθ
        · have h1 : q₀.1.1 - rt_q q₀ - rt_q q₀ = q₀.1.1 - 2 * rt_q q₀ := by ring
          have h2 : q₀.1.1 + rt_q q₀ + rt_q q₀ = q₀.1.1 + 2 * rt_q q₀ := by ring
          rw [bump1D_zero (hrtq_pos q₀) (by rw [h1, h2]; exact ht), zero_mul]
        · rw [perBump_zero_of_dist_ge h2δθ_pos h2δθ_lt hθ, mul_zero]
      have hφ_one_Box : ∀ z ∈ Box q₀, φ z.1 z.2 = 1 := fun z hz => by
        dsimp only [φ]
        rw [bump1D_one (hrtq_pos q₀) hz.1,
          perBump_one_of_abs_le h2δθ_pos h2δθ_lt (by rw [abs_le]; constructor <;> linarith [hz.2.1, hz.2.2]),
          one_mul]
      have hφ_zero_sep : ∀ z ∈ Box q₀, ∀ θ₂ : ℝ, CircleSep δ_diag z.2 θ₂ → φ z.1 θ₂ = 0 := by
        intro z hz θ₂ hsep
        apply hφ_supp z.1 θ₂; right; intro k
        have h1 := hsep (-k)
        have htri : |z.2 - θ₂ - ((-k : ℤ) : ℝ) * (2 * Real.pi)| ≤ |z.2 - q₀.1.2| + |θ₂ - q₀.1.2 - (k : ℝ) * (2 * Real.pi)| := by
          have hEq : z.2 - θ₂ - ((-k : ℤ) : ℝ) * (2 * Real.pi) = (z.2 - q₀.1.2) - (θ₂ - q₀.1.2 - (k : ℝ) * (2 * Real.pi)) := by
            push_cast; ring
          rw [hEq]; exact abs_sub _ _
        have hz_le : |z.2 - q₀.1.2| ≤ δθ_q q₀ := abs_le.mpr ⟨by linarith [hz.2.1], by linarith [hz.2.2]⟩
        linarith [hδθq_lt q₀]
      obtain ⟨ε_v, Hv, hεv_pos, hHv0, hHv_sm, hHv_per, hHv_zero, hHv_chart, hHv_cont, hHv_c1⟩ :=
        exists_periodic_chart_perturb_family_4d hH_sm hH_per (heq_ma q₀)
          (by linarith [hrtq_pos q₀]) h2δθ_pos h2δθ_lt
          (fun t ht θ hθ => hH_PBox q₀ hq₀_Fall (t, θ) ⟨ht, hθ⟩)
          hφ_sm hφ_per hφ_supp
      -- Shrink `ε_good ≤ ε_v` to preserve ALL open conditions (U, L_fin, PBox, T_ends, S)!
      -- Helper: for any compact `K_dom` and open predicate `P : Euc4 × X → Prop` holding at `{0} × K_dom`, tube lemma gives `ε > 0`!
      have htube : ∀ {α : Type} [TopologicalSpace α] {K_a : Set α}, IsCompact K_a →
          ∀ {O : Set (Euc4 × α)}, IsOpen O → (∀ a ∈ K_a, ((0 : Euc4), a) ∈ O) →
          ∃ ε > 0, ε ≤ ε_v ∧ ∀ v, ‖v‖ < ε → ∀ a ∈ K_a, (v, a) ∈ O := by
        intro α _ K_a hKa O hO h0
        obtain ⟨Uv, _, hUv_open, _, h0_Uv, hK_sub, hprod⟩ :=
          generalized_tube_lemma (isCompact_singleton (x := (0 : Euc4))) hKa hO
            (by
              rintro ⟨v, a⟩ ⟨hv, ha⟩
              have hv' : v = 0 := Set.mem_singleton_iff.mp hv
              subst hv'; exact h0 a ha)
        obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.isOpen_iff.mp hUv_open 0 (h0_Uv rfl)
        exact ⟨min ε ε_v, lt_min hε_pos hεv_pos, min_le_right _ _,
          fun v hv a ha => hprod (Set.mk_mem_prod
            (hε_sub (Metric.mem_ball.mpr (by simpa [dist_zero_right] using lt_of_lt_of_le hv (min_le_left _ _))))
            (hK_sub ha))⟩
      -- (1) Preserve `U`!
      have hε₁_ex : ∃ ε₁ > 0, ε₁ ≤ ε_v ∧ ∀ v, ‖v‖ < ε₁ → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, Hv v t θ ∈ U := by
        have hO : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ × ℝ => Hv p.1 p.2.1 p.2.2) ⁻¹' U) :=
          hHv_cont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) hU_open
        obtain ⟨ε, hε, hle, hsub⟩ := htube hKfull_cpt hO (fun p hp =>
          ⟨⟨Metric.mem_ball_self hεv_pos, Set.mem_univ _⟩, by change Hv 0 p.1 p.2 ∈ U; rw [hHv0]; exact hH_U p.1 hp.1 p.2⟩)
        refine ⟨ε, hε, hle, fun v hv t ht θ => ?_⟩
        let k : ℤ := ⌊θ / (2 * Real.pi)⌋
        let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
        have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
          rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
          exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
        rw [← hper_shift (hHv_per v) t θ k]
        exact (hsub v hv (t, θ') ⟨ht, hθ'_mem⟩).2
      obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_U⟩ := hε₁_ex
      -- (2) Preserve `L_fin` directional derivative positivity!
      have hεL_ex : ∃ ε₂ > 0, ε₂ ≤ ε₁ ∧ ∀ v, ‖v‖ < ε₂ → ∀ q ∈ L_fin, ∀ p ∈ Metric.closedBall q.1 (r_L q),
          Hv v p.1 p.2 ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv (fun s => (e_L q) (Hv v p.1 s)) p.2) := by
        have h1 : ∀ q : K_full, q ∈ L_fin → ∃ εq > 0, εq ≤ ε₁ ∧ ∀ v, ‖v‖ < εq →
            ∀ p ∈ Metric.closedBall q.1 (r_L q),
              Hv v p.1 p.2 ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv (fun s => (e_L q) (Hv v p.1 s)) p.2) := by
          intro q hq
          obtain ⟨εc, hεc_pos, _, hεc_src, hεc_cont⟩ := hHv_c1 (e_L q) (heL_ma q) (Metric.closedBall q.1 (r_L q))
            (isCompact_closedBall _ _) (fun p hp => (hH_L q hq p hp).1)
          obtain ⟨εd, hεd_pos, hεd_le, hεd_val⟩ := exists_ball_pos_of_compact_pos (isCompact_closedBall q.1 (r_L q))
            hεc_pos ((innerSL ℝ (v_L q)).continuous.comp_continuousOn hεc_cont)
            (fun p hp => by
              dsimp only [Function.comp_apply, innerSL_apply_apply]
              rw [show (fun s => (e_L q) (Hv 0 p.1 s)) = fun s => (e_L q) (H p.1 s) from funext fun s => by rw [hHv0]]
              exact (hH_L q hq p hp).2)
          exact ⟨min εd ε₁, lt_min hεd_pos hε₁_pos, min_le_right _ _, fun v hv p hp =>
            ⟨hεc_src v (lt_of_lt_of_le (lt_of_lt_of_le hv (min_le_left _ _)) hεd_le) p hp,
             hεd_val v (lt_of_lt_of_le hv (min_le_left _ _)) p hp⟩⟩
        choose εq hεq_pos hεq_le hεq_ok using fun q : {q // q ∈ L_fin} => h1 q.1 q.2
        have hne : L_fin.attach.Nonempty := by
          obtain ⟨q, hq⟩ := hLne; exact ⟨⟨q, hq⟩, Finset.mem_attach _ _⟩
        refine ⟨min ε₁ (L_fin.attach.inf' hne εq),
          lt_min hε₁_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
          fun v hv q hq => hεq_ok ⟨q, hq⟩ v (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ _))))⟩
      obtain ⟨ε₂, hε₂_pos, hε₂_le, hε₂_L⟩ := hεL_ex
      -- (3) Preserve `PBox` chart membership for all `q ∈ F_all`!
      have hεP_ex : ∃ ε₃ > 0, ε₃ ≤ ε₂ ∧ ∀ v, ‖v‖ < ε₃ → ∀ q ∈ F_all, ∀ z ∈ PBox q, Hv v z.1 z.2 ∈ (e_q q).source := by
        have h1 : ∀ q : K_cov, q ∈ F_all → ∃ εq > 0, εq ≤ ε₂ ∧ ∀ v, ‖v‖ < εq → ∀ z ∈ PBox q, Hv v z.1 z.2 ∈ (e_q q).source := by
          intro q hq
          obtain ⟨εq, hεq_pos, _, hεq_src, _⟩ := hHv_c1 (e_q q) (heq_ma q) (PBox q) (isCompact_Icc.prod isCompact_Icc) (hH_PBox q hq)
          exact ⟨min εq ε₂, lt_min hεq_pos hε₂_pos, min_le_right _ _, fun v hv => hεq_src v (lt_of_lt_of_le hv (min_le_left _ _))⟩
        choose εq hεq_pos hεq_le hεq_ok using fun q : {q // q ∈ F_all} => h1 q.1 q.2
        by_cases hne : F_all.attach.Nonempty
        · refine ⟨min ε₂ (F_all.attach.inf' hne εq),
            lt_min hε₂_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
            fun v hv q hq => hεq_ok ⟨q, hq⟩ v (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₂, hε₂_pos, le_rfl, fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ F_all}) ∈ F_all.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₃, hε₃_pos, hε₃_le, hε₃_PBox⟩ := hεP_ex
      -- (4) Preserve `T_ends` off-diagonal self-disjointness & `G`-disjointness!
      have hεEnds_ex : ∃ ε₄ > 0, ε₄ ≤ ε₃ ∧
          (∀ v, ‖v‖ < ε₄ → ∀ t ∈ T_ends, ∀ p ∈ OffDiag, Hv v t p.1 ≠ Hv v t p.2) ∧
          (∀ v, ‖v‖ < ε₄ → ∀ j : Fin m, ∀ t ∈ T_ends, ∀ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Hv v t θ₁ ≠ G j t θ₂) := by
        have hO1 : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) ∩
            {w : Euc4 × ℝ × ℝ × ℝ | Hv w.1 w.2.1 w.2.2.1 ≠ Hv w.1 w.2.1 w.2.2.2}) := by
          have hc1 : ContinuousOn (fun w : Euc4 × ℝ × ℝ × ℝ => Hv w.1 w.2.1 w.2.2.1) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
            hHv_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.comp (continuous_snd.comp continuous_snd)))).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
          have hc2 : ContinuousOn (fun w : Euc4 × ℝ × ℝ × ℝ => Hv w.1 w.2.1 w.2.2.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
            hHv_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
              (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
          exact (hc1.prodMk hc2).isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isClosed_diagonal.isOpen_compl
        obtain ⟨εa, hεa_pos, _, hεa_ok⟩ := htube (hTends_cpt.prod hOff_cpt) hO1 (fun ⟨t, p⟩ ⟨ht, hp⟩ =>
          ⟨⟨Metric.mem_ball_self hεv_pos, trivial⟩, by change Hv 0 t p.1 ≠ Hv 0 t p.2; rw [hHv0, hHv0]; exact hH_endsS t ht p hp⟩)
        have hG1 : ∀ j : Fin m, ∃ εj > 0, εj ≤ ε₃ ∧ ∀ v, ‖v‖ < εj → ∀ t ∈ T_ends,
            ∀ θ₁ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Hv v t θ₁ ≠ G j t θ₂ := by
          intro j
          have hOj : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ (Set.univ : Set (ℝ × ℝ × ℝ))) ∩
              {w : Euc4 × ℝ × ℝ × ℝ | Hv w.1 w.2.1 w.2.2.1 ≠ G j w.2.1 w.2.2.2}) := by
            have hc1 : ContinuousOn (fun w : Euc4 × ℝ × ℝ × ℝ => Hv w.1 w.2.1 w.2.2.1) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
              hHv_cont.comp (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
                (continuous_fst.comp (continuous_snd.comp continuous_snd)))).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
            have hc2 : ContinuousOn (fun w : Euc4 × ℝ × ℝ × ℝ => G j w.2.1 w.2.2.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
              ((hG_sm j).continuous.comp ((continuous_fst.comp continuous_snd).prodMk
                (continuous_snd.comp (continuous_snd.comp continuous_snd)))).continuousOn
            exact (hc1.prodMk hc2).isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isClosed_diagonal.isOpen_compl
          obtain ⟨εj, hεj_pos, _, hεj_ok⟩ := htube
            (hTends_cpt.prod ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).prod (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)))) hOj
            (fun ⟨t, θ₁, θ₂⟩ ⟨ht, h₁, h₂⟩ => ⟨⟨Metric.mem_ball_self hεv_pos, trivial⟩, by
              change Hv 0 t θ₁ ≠ G j t θ₂; rw [hHv0]; exact hH_endsG j t ht θ₁ h₁ θ₂ h₂⟩)
          exact ⟨min εj ε₃, lt_min hεj_pos hε₃_pos, min_le_right _ _, fun v hv t ht θ₁ h₁ θ₂ h₂ =>
            (hεj_ok v (lt_of_lt_of_le hv (min_le_left _ _)) (t, θ₁, θ₂) ⟨ht, h₁, h₂⟩).2⟩
        choose εj hεj_pos _ hεj_ok using hG1
        let εG : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) fun j : Fin (m + 1) =>
          if h : j.1 < m then εj ⟨j.1, h⟩ else ε₃
        have hεG_pos : 0 < εG := (Finset.lt_inf'_iff _).mpr fun j _ => by
          split_ifs with h; exact hεj_pos ⟨j.1, h⟩; exact hε₃_pos
        refine ⟨min (min εa ε₃) εG, lt_min (lt_min hεa_pos hε₃_pos) hεG_pos, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
        · intro v hv t ht p hp
          exact (hεa_ok v (lt_of_lt_of_le hv ((min_le_left _ _).trans (min_le_left _ _))) (t, p) ⟨ht, hp⟩).2
        · intro v hv j t ht θ₁ h₁ θ₂ h₂
          have hle : εG ≤ εj j := by
            have := Finset.inf'_le (f := fun i : Fin (m + 1) => if h : i.1 < m then εj ⟨i.1, h⟩ else ε₃)
              (Finset.mem_univ (⟨j.1, by omega⟩ : Fin (m + 1)))
            simpa [j.2] using this
          exact hεj_ok j v (lt_of_lt_of_le hv ((min_le_right _ _).trans hle)) t ht θ₁ h₁ θ₂ h₂
      obtain ⟨ε₄, hε₄_pos, hε₄_le, hε₄_endsS, hε₄_endsG⟩ := hεEnds_ex
      -- (5) Preserve all already-cleared boxes `q ∈ S`!
      have hεS_ex : ∃ ε₅ > 0, ε₅ ≤ ε₄ ∧
          (∀ v, ‖v‖ < ε₅ → ∀ q ∈ S, ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            CircleSep δ_diag z.2 θ₂ → Hv v z.1 z.2 ≠ Hv v z.1 θ₂) ∧
          (∀ v, ‖v‖ < ε₅ → ∀ q ∈ S, ∀ j : Fin m, ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
            Hv v z.1 z.2 ≠ G j z.1 θ₂) := by
        have h1 : ∀ q : K_cov, q ∈ S → ∃ εq > 0, εq ≤ ε₄ ∧
            (∀ v, ‖v‖ < εq → ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              CircleSep δ_diag z.2 θ₂ → Hv v z.1 z.2 ≠ Hv v z.1 θ₂) ∧
            (∀ v, ‖v‖ < εq → ∀ j : Fin m, ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi),
              Hv v z.1 z.2 ≠ G j z.1 θ₂) := by
          intro q hq
          let K_q_self : Set ((ℝ × ℝ) × ℝ) := {p | p.1 ∈ Box q ∧ p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ CircleSep δ_diag p.1.2 p.2}
          have hKqs_cpt : IsCompact K_q_self := by
            have hcl : IsClosed {p : (ℝ × ℝ) × ℝ | CircleSep δ_diag p.1.2 p.2} := by
              have hEq : {p : (ℝ × ℝ) × ℝ | CircleSep δ_diag p.1.2 p.2} =
                  ⋂ k : ℤ, {p : (ℝ × ℝ) × ℝ | δ_diag ≤ |p.1.2 - p.2 - (k : ℝ) * (2 * Real.pi)|} := by
                ext p; simp [CircleSep]
              rw [hEq]
              exact isClosed_iInter fun k => isClosed_le continuous_const
                (continuous_abs.comp (((continuous_snd.comp continuous_fst).sub continuous_snd).sub continuous_const))
            have hEq : K_q_self = (Box q ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)) ∩ {p : (ℝ × ℝ) × ℝ | CircleSep δ_diag p.1.2 p.2} := by
              ext ⟨z, θ₂⟩; simp [K_q_self, and_assoc]
            rw [hEq]
            exact ((isCompact_Icc.prod isCompact_Icc).prod isCompact_Icc).of_isClosed_subset
              (((isClosed_Icc.prod isClosed_Icc).prod isClosed_Icc).inter hcl) (fun _ h => h.1)
          have hOs : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ (Set.univ : Set ((ℝ × ℝ) × ℝ))) ∩
              {w : Euc4 × (ℝ × ℝ) × ℝ | Hv w.1 w.2.1.1 w.2.1.2 ≠ Hv w.1 w.2.1.1 w.2.2}) := by
            have hc1 : ContinuousOn (fun w : Euc4 × (ℝ × ℝ) × ℝ => Hv w.1 w.2.1.1 w.2.1.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
              hHv_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
            have hc2 : ContinuousOn (fun w : Euc4 × (ℝ × ℝ) × ℝ => Hv w.1 w.2.1.1 w.2.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
              hHv_cont.comp (continuous_fst.prodMk ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
                (continuous_snd.comp continuous_snd))).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
            exact (hc1.prodMk hc2).isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isClosed_diagonal.isOpen_compl
          obtain ⟨εa, hεa_pos, _, hεa_ok⟩ := htube hKqs_cpt hOs (fun ⟨z, θ₂⟩ ⟨hz, hθ₂, hsep⟩ =>
            ⟨⟨Metric.mem_ball_self hεv_pos, trivial⟩, by change Hv 0 z.1 z.2 ≠ Hv 0 z.1 θ₂; rw [hHv0, hHv0]; exact hH_S_self q hq z hz θ₂ hθ₂ hsep⟩)
          have hGq : ∀ j : Fin m, ∃ εj > 0, ∀ v, ‖v‖ < εj → ∀ z ∈ Box q, ∀ θ₂ ∈ Set.Icc (0 : ℝ) (2 * Real.pi), Hv v z.1 z.2 ≠ G j z.1 θ₂ := by
            intro j
            have hOj : IsOpen ((Metric.ball (0 : Euc4) ε_v ×ˢ (Set.univ : Set ((ℝ × ℝ) × ℝ))) ∩
                {w : Euc4 × (ℝ × ℝ) × ℝ | Hv w.1 w.2.1.1 w.2.1.2 ≠ G j w.2.1.1 w.2.2}) := by
              have hc1 : ContinuousOn (fun w : Euc4 × (ℝ × ℝ) × ℝ => Hv w.1 w.2.1.1 w.2.1.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
                hHv_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn (fun w hw => ⟨hw.1, trivial⟩)
              have hc2 : ContinuousOn (fun w : Euc4 × (ℝ × ℝ) × ℝ => G j w.2.1.1 w.2.2) (Metric.ball 0 ε_v ×ˢ Set.univ) :=
                ((hG_sm j).continuous.comp ((continuous_fst.comp (continuous_fst.comp continuous_snd)).prodMk
                  (continuous_snd.comp continuous_snd))).continuousOn
              exact (hc1.prodMk hc2).isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) isClosed_diagonal.isOpen_compl
            obtain ⟨εj, hεj_pos, _, hεj_ok⟩ := htube
              (((isCompact_Icc (a := q.1.1 - rt_q q) (b := q.1.1 + rt_q q)).prod
                (isCompact_Icc (a := q.1.2 - δθ_q q) (b := q.1.2 + δθ_q q))).prod
                (isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi))) hOj
              (fun ⟨z, θ₂⟩ ⟨hz, hθ₂⟩ => ⟨⟨Metric.mem_ball_self hεv_pos, trivial⟩, by change Hv 0 z.1 z.2 ≠ G j z.1 θ₂; rw [hHv0]; exact hH_S_G q hq j z hz θ₂ hθ₂⟩)
            exact ⟨εj, hεj_pos, fun v hv z hz θ₂ hθ₂ => (hεj_ok v hv (z, θ₂) ⟨hz, hθ₂⟩).2⟩
          choose εj hεj_pos hεj_ok using hGq
          let εG : ℝ := Finset.univ.inf' (Finset.univ_nonempty_iff.mpr ⟨0⟩) fun j : Fin (m + 1) =>
            if h : j.1 < m then εj ⟨j.1, h⟩ else ε₄
          have hεG_pos : 0 < εG := (Finset.lt_inf'_iff _).mpr fun j _ => by
            split_ifs with h; exact hεj_pos ⟨j.1, h⟩; exact hε₄_pos
          refine ⟨min (min εa ε₄) εG, lt_min (lt_min hεa_pos hε₄_pos) hεG_pos, (min_le_left _ _).trans (min_le_right _ _), ?_, ?_⟩
          · intro v hv z hz θ₂ hθ₂ hsep
            exact (hεa_ok v (lt_of_lt_of_le hv ((min_le_left _ _).trans (min_le_left _ _))) (z, θ₂) ⟨hz, hθ₂, hsep⟩).2
          · intro v hv j z hz θ₂ hθ₂
            have hle : εG ≤ εj j := by
              have := Finset.inf'_le (f := fun i : Fin (m + 1) => if h : i.1 < m then εj ⟨i.1, h⟩ else ε₄)
                (Finset.mem_univ (⟨j.1, by omega⟩ : Fin (m + 1)))
              simpa [j.2] using this
            exact hεj_ok j v (lt_of_lt_of_le hv ((min_le_right _ _).trans hle)) z hz θ₂ hθ₂
        choose εq hεq_pos hεq_le hεq_s hεq_g using fun q : {q // q ∈ S} => h1 q.1 q.2
        by_cases hne : S.attach.Nonempty
        · refine ⟨min ε₄ (S.attach.inf' hne εq),
            lt_min hε₄_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => hεq_pos q), min_le_left _ _,
            fun v hv q hq => hεq_s ⟨q, hq⟩ v (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ _)))),
            fun v hv q hq => hεq_g ⟨q, hq⟩ v (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le _ (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₄, hε₄_pos, le_rfl,
            fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _; simp [hne] at this,
            fun _ _ q hq => by have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₅, hε₅_pos, hε₅_le, hε₅_S_self, hε₅_S_G⟩ := hεS_ex
      -- Step 5: `3 < 4` Sard avoidance on `Box q₀` for BOTH self-intersections AND all `G j` (`j : Fin m`)!
      -- On `Box q₀`, `e_{q₀} (Hv v z.1 z.2) = e_{q₀} (H z.1 z.2) + v`, while `Hv v z.1 θ₂ = H z.1 θ₂` (when `CircleSep δ_diag z.2 θ₂`)!
      -- Define `Fin (m + 1)` bad sets in `Euc 3 → Euc 4`:
      --   index `0`: `S_0 := {u : Euc 3 | (u 0, u 1) ∈ Box q₀ ∧ u 2 ∈ [0, 2π] ∧ H (u 0) (u 2) ∈ (e_q q₀).source}`,
      --              `f_0 u := (e_q q₀) (H (u 0) (u 2)) - (e_q q₀) (H (u 0) (u 1))`
      --   index `j + 1`: `S_{j+1} := {u : Euc 3 | (u 0, u 1) ∈ Box q₀ ∧ u 2 ∈ [0, 2π] ∧ G j (u 0) (u 2) ∈ (e_q q₀).source}`,
      --              `f_{j+1} u := (e_q q₀) (G j (u 0) (u 2)) - (e_q q₀) (H (u 0) (u 1))`!
      let s_bad : Fin (m + 1) → Set (Euc 3) := fun idx =>
        if h : idx.1 < m then
          {u : Euc 3 | (u 0, u 1) ∈ Box q₀ ∧ u 2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ G ⟨idx.1, h⟩ (u 0) (u 2) ∈ (e_q q₀).source}
        else
          {u : Euc 3 | (u 0, u 1) ∈ Box q₀ ∧ u 2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ H (u 0) (u 2) ∈ (e_q q₀).source}
      let f_bad : Fin (m + 1) → Euc 3 → Euc4 := fun idx u =>
        if h : idx.1 < m then
          (e_q q₀) (G ⟨idx.1, h⟩ (u 0) (u 2)) - (e_q q₀) (H (u 0) (u 1))
        else
          (e_q q₀) (H (u 0) (u 2)) - (e_q q₀) (H (u 0) (u 1))
      have hfbad_diff : ∀ idx : Fin (m + 1), DifferentiableOn ℝ (f_bad idx) (s_bad idx) := by
        intro idx u hu
        have hproj01 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ (fun w : Euc 3 => (w 0, w 1)) u :=
          (EuclideanSpace.proj (0 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.prodMk
            (EuclideanSpace.proj (1 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt
        have hproj02 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) ∞ (fun w : Euc 3 => (w 0, w 2)) u :=
          (EuclideanSpace.proj (0 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt.prodMk
            (EuclideanSpace.proj (2 : Fin 3) : Euc 3 →L[ℝ] ℝ).contDiff.contMDiff.contMDiffAt
        have heq_sm : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e_q q₀) (e_q q₀).source :=
          contMDiffOn_of_mem_maximalAtlas (heq_ma q₀)
        dsimp only [s_bad] at hu
        by_cases hlt : idx.1 < m
        · simp only [hlt, ↓reduceDIte] at hu
          have hsrc1 : H (u 0) (u 1) ∈ (e_q q₀).source :=
            hH_PBox q₀ hq₀_Fall (u 0, u 1)
              ⟨⟨by linarith [hu.1.1.1, hrtq_pos q₀], by linarith [hu.1.1.2, hrtq_pos q₀]⟩,
               ⟨by linarith [hu.1.2.1, hδθq_pos q₀], by linarith [hu.1.2.2, hδθq_pos q₀]⟩⟩
          have hc1 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 1))) u :=
            (heq_sm.contMDiffAt ((e_q q₀).open_source.mem_nhds hsrc1)).comp u ((hH_sm (u 0, u 1)).comp u hproj01)
          have hc2 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 3 => (e_q q₀) (G ⟨idx.1, hlt⟩ (w 0) (w 2))) u :=
            (heq_sm.contMDiffAt ((e_q q₀).open_source.mem_nhds hu.2.2)).comp u (((hG_sm ⟨idx.1, hlt⟩) (u 0, u 2)).comp u hproj02)
          have hd1 : DifferentiableAt ℝ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 1))) u :=
            (contMDiffAt_iff_contDiffAt.mp hc1).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (fun w : Euc 3 => (e_q q₀) (G ⟨idx.1, hlt⟩ (w 0) (w 2))) u :=
            (contMDiffAt_iff_contDiffAt.mp hc2).differentiableAt (by simp)
          have hfun : f_bad idx = fun w : Euc 3 => (e_q q₀) (G ⟨idx.1, hlt⟩ (w 0) (w 2)) - (e_q q₀) (H (w 0) (w 1)) :=
            funext fun w => by dsimp only [f_bad]; simp only [hlt, ↓reduceDIte]
          rw [hfun]; exact (hd2.sub hd1).differentiableWithinAt
        · simp only [hlt, ↓reduceDIte] at hu
          have hsrc1 : H (u 0) (u 1) ∈ (e_q q₀).source :=
            hH_PBox q₀ hq₀_Fall (u 0, u 1)
              ⟨⟨by linarith [hu.1.1.1, hrtq_pos q₀], by linarith [hu.1.1.2, hrtq_pos q₀]⟩,
               ⟨by linarith [hu.1.2.1, hδθq_pos q₀], by linarith [hu.1.2.2, hδθq_pos q₀]⟩⟩
          have hc1 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 1))) u :=
            (heq_sm.contMDiffAt ((e_q q₀).open_source.mem_nhds hsrc1)).comp u ((hH_sm (u 0, u 1)).comp u hproj01)
          have hc2 : ContMDiffAt (𝓘(ℝ, Euc 3)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 2))) u :=
            (heq_sm.contMDiffAt ((e_q q₀).open_source.mem_nhds hu.2.2)).comp u ((hH_sm (u 0, u 2)).comp u hproj02)
          have hd1 : DifferentiableAt ℝ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 1))) u :=
            (contMDiffAt_iff_contDiffAt.mp hc1).differentiableAt (by simp)
          have hd2 : DifferentiableAt ℝ (fun w : Euc 3 => (e_q q₀) (H (w 0) (w 2))) u :=
            (contMDiffAt_iff_contDiffAt.mp hc2).differentiableAt (by simp)
          have hfun : f_bad idx = fun w : Euc 3 => (e_q q₀) (H (w 0) (w 2)) - (e_q q₀) (H (w 0) (w 1)) :=
            funext fun w => by dsimp only [f_bad]; simp only [hlt, ↓reduceDIte]
          rw [hfun]; exact (hd2.sub hd1).differentiableWithinAt
      obtain ⟨v, hv_norm, hv_not⟩ :=
        exists_small_avoiding_countable_images_of_lt (m := 3) (n := 4) (by norm_num) hfbad_diff hε₅_pos
      have hv_e4 : ‖v‖ < ε₄ := lt_of_lt_of_le hv_norm hε₅_le
      have hv_e3 : ‖v‖ < ε₃ := lt_of_lt_of_le hv_e4 hε₄_le
      have hv_e2 : ‖v‖ < ε₂ := lt_of_lt_of_le hv_e3 hε₃_le
      have hv_e1 : ‖v‖ < ε₁ := lt_of_lt_of_le hv_e2 hε₂_le
      have hv_ev : ‖v‖ < ε_v := lt_of_lt_of_le hv_e1 hε₁_le
      have hq₀_lo : 1 / 8 < q₀.1.1 - 2 * rt_q q₀ := by linarith [q₀.2.1.1, hrtq_lt q₀]
      have hq₀_hi : q₀.1.1 + 2 * rt_q q₀ < 7 / 8 := by linarith [q₀.2.1.2, hrtq_lt q₀]
      refine ⟨Hv v, hHv_sm v hv_ev, hHv_per v, ?_, ?_, hε₁_U v hv_e1, hε₂_L v hv_e2, hε₃_PBox v hv_e3,
        hε₄_endsS v hv_e4, hε₄_endsG v hv_e4, ?_, ?_⟩
      · intro t ht θ
        rw [hHv_zero v t θ (hφ_supp t θ (Or.inl fun h => by linarith [h.1]))]; exact hH_0 t ht θ
      · intro t ht θ
        rw [hHv_zero v t θ (hφ_supp t θ (Or.inl fun h => by linarith [h.2]))]; exact hH_1 t ht θ
      · intro q hq z hz θ₂ hθ₂ hsep
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · intro hEq
          have hP : z ∈ PBox q := ⟨⟨by linarith [hz.1.1, hrtq_pos q], by linarith [hz.1.2, hrtq_pos q]⟩,
            ⟨by linarith [hz.2.1, hδθq_pos q], by linarith [hz.2.2, hδθq_pos q]⟩⟩
          have hch := hHv_chart v hv_ev z.1 hP.1 z.2 hP.2
          have hfix2 : Hv v z.1 θ₂ = H z.1 θ₂ := hHv_zero v z.1 θ₂ (hφ_zero_sep z hz θ₂ hsep)
          rw [hfix2] at hEq
          have hsrc2 : H z.1 θ₂ ∈ (e_q q).source := by rw [← hEq]; exact hch.1
          have hv_eq : v = (e_q q) (H z.1 θ₂) - (e_q q) (H z.1 z.2) := by
            have h1 := congrArg (e_q q) hEq
            rw [hch.2, hφ_one_Box z hz, one_smul] at h1
            exact eq_sub_of_add_eq' h1
          apply hv_not ⟨m, Nat.lt_succ_self m⟩
          refine ⟨WithLp.toLp 2 ![z.1, z.2, θ₂], ?_, ?_⟩
          · dsimp only [s_bad]; simp only [lt_irrefl m, ↓reduceDIte]; exact ⟨hz, hθ₂, hsrc2⟩
          · dsimp only [f_bad]; simp only [lt_irrefl m, ↓reduceDIte]; exact hv_eq.symm
        · exact hε₅_S_self v hv_norm q hqS z hz θ₂ hθ₂ hsep
      · intro q hq j z hz θ₂ hθ₂
        rcases Finset.mem_insert.mp hq with rfl | hqS
        · intro hEq
          have hP : z ∈ PBox q := ⟨⟨by linarith [hz.1.1, hrtq_pos q], by linarith [hz.1.2, hrtq_pos q]⟩,
            ⟨by linarith [hz.2.1, hδθq_pos q], by linarith [hz.2.2, hδθq_pos q]⟩⟩
          have hch := hHv_chart v hv_ev z.1 hP.1 z.2 hP.2
          have hsrc2 : G j z.1 θ₂ ∈ (e_q q).source := by rw [← hEq]; exact hch.1
          have hv_eq : v = (e_q q) (G j z.1 θ₂) - (e_q q) (H z.1 z.2) := by
            have h1 := congrArg (e_q q) hEq
            rw [hch.2, hφ_one_Box z hz, one_smul] at h1
            exact eq_sub_of_add_eq' h1
          apply hv_not ⟨j.1, by omega⟩
          refine ⟨WithLp.toLp 2 ![z.1, z.2, θ₂], ?_, ?_⟩
          · dsimp only [s_bad]; simp only [j.2, ↓reduceDIte]; exact ⟨hz, hθ₂, hsrc2⟩
          · dsimp only [f_bad]; simp only [j.2, ↓reduceDIte]; exact hv_eq.symm
        · exact hε₅_S_G v hv_norm q hqS j z hz θ₂ hθ₂
  obtain ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_L, _, hH_endsS, hH_endsG, hH_Fall_self, hH_Fall_G⟩ :=
    hInd F_all Subset.rfl
  obtain ⟨hH_imm, hH_loc_inj⟩ := hL_implies hH_sm hH_per hH_L
  refine ⟨H, hH_sm, hH_per, hH_0, hH_1, hH_U, hH_imm, ?_, ?_⟩
  · -- Global `InjOn (H t) (Ico 0 (2π))` for ALL `t ∈ [0, 1]`!
    intro t ht θ₁ hθ₁ θ₂ hθ₂ hEq
    by_contra hne
    by_cases hclose : |θ₁ - θ₂| < 2 * δ_diag
    · exact hH_loc_inj t ht θ₁ θ₂ (abs_pos.mpr (sub_ne_zero.mpr hne)) hclose hEq
    · push Not at hclose
      by_cases hwrap : 2 * Real.pi - δ_diag < |θ₁ - θ₂|
      · -- Wrapped-around close pair: `θ₁ - θ₂ ± 2π` has `0 < |·| < δ_diag < 2δ_diag`!
        by_cases hlt : θ₁ < θ₂
        · have hdist : |θ₁ + 2 * Real.pi - θ₂| < 2 * δ_diag := by
            rw [abs_of_neg (by linarith)] at hwrap
            rw [abs_of_pos (by linarith [hθ₁.1, hθ₂.2])]; linarith
          have hne_w : 0 < |θ₁ + 2 * Real.pi - θ₂| := abs_pos.mpr (by linarith [hθ₁.1, hθ₂.2])
          exact hH_loc_inj t ht (θ₁ + 2 * Real.pi) θ₂ hne_w hdist (by rw [hH_per]; exact hEq)
        · have hgt : θ₂ < θ₁ := lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hne)
          have hdist : |θ₁ - (θ₂ + 2 * Real.pi)| < 2 * δ_diag := by
            rw [abs_of_pos (by linarith)] at hwrap
            rw [abs_of_neg (by linarith [hθ₁.2, hθ₂.1])]; linarith
          have hne_w : 0 < |θ₁ - (θ₂ + 2 * Real.pi)| := abs_pos.mpr (by linarith [hθ₁.2, hθ₂.1])
          exact hH_loc_inj t ht θ₁ (θ₂ + 2 * Real.pi) hne_w hdist (by rw [hH_per]; exact hEq)
      · push Not at hwrap
        have hsep : CircleSep δ_diag θ₁ θ₂ :=
          circleSep_of_Ico_dist_ge (by linarith [hδdiag_lt]) hθ₁ hθ₂ ⟨by linarith, hwrap⟩
        by_cases hmid : t ∈ Set.Icc (1 / 8 + η / 4) (7 / 8 - η / 4)
        · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFall_cov (show (t, θ₁) ∈ K_cov from ⟨hmid, ⟨hθ₁.1, hθ₁.2.le⟩⟩))
          exact hH_Fall_self q hqF (t, θ₁) ⟨⟨hq_in.1.1.le, hq_in.1.2.le⟩, ⟨hq_in.2.1.le, hq_in.2.2.le⟩⟩
            θ₂ ⟨hθ₂.1, hθ₂.2.le⟩ hsep hEq
        · have ht_end : t ∈ T_ends := by
            by_cases h1 : t ≤ 1 / 8 + η / 4
            · exact Or.inl ⟨ht.1, by linarith⟩
            · exact Or.inr ⟨by by_contra hlt; push Not at hlt; exact hmid ⟨(not_le.mp h1).le, by linarith⟩, ht.2⟩
          exact hH_endsS t ht_end (θ₁, θ₂) ⟨⟨hθ₁.1, hθ₁.2.le⟩, ⟨hθ₂.1, hθ₂.2.le⟩, hsep⟩ hEq
  · -- Global `G`-disjointness for ALL `j : Fin m`, ALL `t ∈ [0, 1]`, ALL `θ₁ θ₂ : ℝ`!
    intro j t ht θ₁ θ₂
    let k₁ : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
    let k₂ : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
    let θ₁' : ℝ := θ₁ - (k₁ : ℝ) * (2 * Real.pi)
    let θ₂' : ℝ := θ₂ - (k₂ : ℝ) * (2 * Real.pi)
    have hθ₁'_mem : θ₁' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (θ₁ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩
    have hθ₂'_mem : θ₂' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
      have h1 := Int.floor_le (θ₂ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp [θ₂']; linarith, by dsimp [θ₂']; linarith⟩
    rw [← hper_shift hH_per t θ₁ k₁, ← hper_shift (hG_per j) t θ₂ k₂]
    by_cases hmid : t ∈ Set.Icc (1 / 8 + η / 4) (7 / 8 - η / 4)
    · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFall_cov (show (t, θ₁') ∈ K_cov from ⟨hmid, hθ₁'_mem⟩))
      exact hH_Fall_G q hqF j (t, θ₁') ⟨⟨hq_in.1.1.le, hq_in.1.2.le⟩, ⟨hq_in.2.1.le, hq_in.2.2.le⟩⟩ θ₂' hθ₂'_mem
    · have ht_end : t ∈ T_ends := by
        by_cases h1 : t ≤ 1 / 8 + η / 4
        · exact Or.inl ⟨ht.1, by linarith⟩
        · exact Or.inr ⟨by by_contra hlt; push Not at hlt; exact hmid ⟨(not_le.mp h1).le, by linarith⟩, ht.2⟩
      exact hH_endsG j t ht_end θ₁' hθ₁'_mem θ₂' hθ₂'_mem

end Step23EmbeddedCircleIsotopy4D

/-! ## Part 2 — Countable Simultaneous Embedded Circle Isotopies (`exists_simultaneous_smooth_circle_isotopies_4d`) -/

section Step24SimultaneousCircleIsotopies4D

/-- **Step 2.4 — Simultaneous Countable Embedded Circle Isotopies in a 4-Manifold**:
Given a countable family of smooth periodic homotopies `H₀ i` inside open sets `U i ⊆ M4`
between pairwise-disjoint smooth embedded circles `γ₀ i` and `γ₁ i`, recursively upgrades every
`H₀ i` via `exists_smooth_circle_immersion_homotopy_4d` (`2 < 4` Sard) and
`exists_smooth_circle_isotopy_avoid_family_4d` (`3 < 4` Sard) to a family of smooth embedded circle
isotopies `H i` staying inside `U i` and remaining **pairwise disjoint at every equal time `t ∈ [0, 1]`**! -/
theorem exists_simultaneous_smooth_circle_isotopies_4d
    {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    {ι : Type} [Countable ι]
    {U : ι → Set M4} (hU_open : ∀ i, IsOpen (U i))
    {γ₀ γ₁ : ι → ℝ → M4}
    (hγ₀_inj : ∀ i, Set.InjOn (γ₀ i) (Set.Ico 0 (2 * Real.pi)))
    (hγ₁_inj : ∀ i, Set.InjOn (γ₁ i) (Set.Ico 0 (2 * Real.pi)))
    (hγ₀_imm : ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₀ i θ ∈ e.source → deriv (e ∘ γ₀ i) θ ≠ 0)
    (hγ₁_imm : ∀ i θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₁ i θ ∈ e.source → deriv (e ∘ γ₁ i) θ ≠ 0)
    (hγ₀_disj : ∀ i j, i ≠ j → ∀ θ₁ θ₂, γ₀ i θ₁ ≠ γ₀ j θ₂)
    (hγ₁_disj : ∀ i j, i ≠ j → ∀ θ₁ θ₂, γ₁ i θ₁ ≠ γ₁ j θ₂)
    {H₀ : ι → ℝ → ℝ → M4}
    (hH₀_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (H₀ i)))
    (hH₀_per : ∀ i t θ, H₀ i t (θ + 2 * Real.pi) = H₀ i t θ)
    (hH₀_0 : ∀ i, ∀ t ≤ 1 / 8, ∀ θ, H₀ i t θ = γ₀ i θ)
    (hH₀_1 : ∀ i, ∀ t, 7 / 8 ≤ t → ∀ θ, H₀ i t θ = γ₁ i θ)
    (hH₀_U : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H₀ i t θ ∈ U i) :
    ∃ H : ι → ℝ → ℝ → M4,
      (∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (H i))) ∧
      (∀ i t θ, H i t (θ + 2 * Real.pi) = H i t θ) ∧
      (∀ i, ∀ t ≤ 1 / 8, ∀ θ, H i t θ = γ₀ i θ) ∧
      (∀ i, ∀ t, 7 / 8 ≤ t → ∀ θ, H i t θ = γ₁ i θ) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H i t θ ∈ U i) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        H i t θ ∈ e.source → deriv (fun s => e (H i t s)) θ ≠ 0) ∧
      (∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H i t) (Set.Ico 0 (2 * Real.pi))) ∧
      (∀ i j, i ≠ j → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, H i t θ₁ ≠ H j t θ₂) := by
  classical
  obtain ⟨enc, henc⟩ := Countable.exists_injective_nat ι
  let GoodH (i : ι) (h : ℝ → ℝ → M4) : Prop :=
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry h) ∧
    (∀ t θ, h t (θ + 2 * Real.pi) = h t θ) ∧
    (∀ t ≤ 1 / 8, ∀ θ, h t θ = γ₀ i θ) ∧
    (∀ t, 7 / 8 ≤ t → ∀ θ, h t θ = γ₁ i θ) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, h t θ ∈ U i) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      h t θ ∈ e.source → deriv (fun s => e (h t s)) θ ≠ 0) ∧
    (∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (h t) (Set.Ico 0 (2 * Real.pi)))
  -- Partial family on `{i : ι | enc i < n}`:
  let State (n : ℕ) :=
    { f : ∀ i : ι, enc i < n → (ℝ → ℝ → M4) //
      (∀ i (hi : enc i < n), GoodH i (f i hi)) ∧
      (∀ i (hi : enc i < n) j (hj : enc j < n), i ≠ j →
        ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, f i hi t θ₁ ≠ f j hj t θ₂) }
  -- Step function `step n : State n → State (n + 1)` extending by index `i₀` with `enc i₀ = n` (if any):
  let step : ∀ n : ℕ, State n → State (n + 1) := fun n st =>
    if hex : ∃ i₀ : ι, enc i₀ = n then
      let i₀ : ι := hex.choose
      have hi₀ : enc i₀ = n := hex.choose_spec
      let S_n : Finset ℕ := (Finset.range n).filter (fun m => ∃ j : ι, enc j = m)
      let eS : Fin S_n.card ≃ {m // m ∈ S_n} := (Fintype.equivFinOfCardEq (by simp)).symm
      let idxOf : Fin S_n.card → ι := fun a =>
        ((Finset.mem_filter.mp (eS a).2).2).choose
      have hidx_enc : ∀ a, enc (idxOf a) = (eS a).1 := fun a =>
        ((Finset.mem_filter.mp (eS a).2).2).choose_spec
      have hidx_lt : ∀ a, enc (idxOf a) < n := fun a => by
        rw [hidx_enc a]; exact Finset.mem_range.mp (Finset.mem_filter.mp (eS a).2).1
      have hidx_ne : ∀ a, idxOf a ≠ i₀ := fun a hEq => by
        have := hidx_lt a; rw [hEq, hi₀] at this; exact lt_irrefl _ this
      let G : Fin S_n.card → ℝ → ℝ → M4 := fun a => st.1 (idxOf a) (hidx_lt a)
      have hImm_ex := exists_smooth_circle_immersion_homotopy_4d (hU_open i₀) (hγ₀_imm i₀) (hγ₁_imm i₀)
        (hH₀_sm i₀) (hH₀_per i₀) (hH₀_0 i₀) (hH₀_1 i₀) (hH₀_U i₀)
      let H_imm := hImm_ex.choose
      have hHimm := hImm_ex.choose_spec
      have hEmb_ex := exists_smooth_circle_isotopy_avoid_family_4d (hU_open i₀) (hγ₀_inj i₀) (hγ₁_inj i₀)
        hHimm.1 hHimm.2.1 hHimm.2.2.1 hHimm.2.2.2.1 hHimm.2.2.2.2.1 hHimm.2.2.2.2.2
        (G := G)
        (fun a => (st.2.1 (idxOf a) (hidx_lt a)).1)
        (fun a => (st.2.1 (idxOf a) (hidx_lt a)).2.1)
        (fun a θ₁ θ₂ => by
          have h0 := (st.2.1 (idxOf a) (hidx_lt a)).2.2.1 0 (by norm_num) θ₂
          dsimp only [G]; rw [h0]; exact hγ₀_disj i₀ (idxOf a) (hidx_ne a).symm θ₁ θ₂)
        (fun a θ₁ θ₂ => by
          have h1 := (st.2.1 (idxOf a) (hidx_lt a)).2.2.2.1 1 (by norm_num) θ₂
          dsimp only [G]; rw [h1]; exact hγ₁_disj i₀ (idxOf a) (hidx_ne a).symm θ₁ θ₂)
        (fun a t ht θ => by
          have h0 := (st.2.1 (idxOf a) (hidx_lt a)).2.2.1 t ht θ
          have h0' := (st.2.1 (idxOf a) (hidx_lt a)).2.2.1 0 (by norm_num) θ
          dsimp only [G]; rw [h0, h0'])
        (fun a t ht θ => by
          have h1 := (st.2.1 (idxOf a) (hidx_lt a)).2.2.2.1 t ht θ
          have h1' := (st.2.1 (idxOf a) (hidx_lt a)).2.2.2.1 1 (by norm_num) θ
          dsimp only [G]; rw [h1, h1'])
      let H_new := hEmb_ex.choose
      have hHnew := hEmb_ex.choose_spec
      ⟨fun i hi => if h : i = i₀ then H_new else st.1 i (by
          have hne : enc i ≠ n := fun hEq => h (henc (hEq.trans hi₀.symm))
          omega),
       ⟨fun i hi => by
          dsimp only; split_ifs with h
          · subst h
            exact ⟨hHnew.1, hHnew.2.1, hHnew.2.2.1, hHnew.2.2.2.1, hHnew.2.2.2.2.1,
              hHnew.2.2.2.2.2.1, hHnew.2.2.2.2.2.2.1⟩
          · exact st.2.1 i _,
        fun i hi j hj hij t ht θ₁ θ₂ => by
          dsimp only
          by_cases hi_eq : i = i₀ <;> by_cases hj_eq : j = i₀
          · exact absurd (hi_eq.trans hj_eq.symm) hij
          · simp only [hi_eq, hj_eq, ↓reduceDIte]
            have hj_lt : enc j < n := by
              have hne : enc j ≠ n := fun hEq => hj_eq (henc (hEq.trans hi₀.symm))
              omega
            have hj_mem : enc j ∈ S_n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hj_lt, ⟨j, rfl⟩⟩
            let a : Fin S_n.card := eS.symm ⟨enc j, hj_mem⟩
            have ha_eq : idxOf a = j := henc (by rw [hidx_enc a]; exact congrArg Subtype.val (eS.apply_symm_apply _))
            have hdisj := hHnew.2.2.2.2.2.2.2 a t ht θ₁ θ₂
            dsimp only [G] at hdisj
            convert hdisj using 2; exact ha_eq.symm
          · simp only [hi_eq, hj_eq, ↓reduceDIte]
            have hi_lt : enc i < n := by
              have hne : enc i ≠ n := fun hEq => hi_eq (henc (hEq.trans hi₀.symm))
              omega
            have hi_mem : enc i ∈ S_n := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi_lt, ⟨i, rfl⟩⟩
            let a : Fin S_n.card := eS.symm ⟨enc i, hi_mem⟩
            have ha_eq : idxOf a = i := henc (by rw [hidx_enc a]; exact congrArg Subtype.val (eS.apply_symm_apply _))
            have hdisj := (hHnew.2.2.2.2.2.2.2 a t ht θ₂ θ₁).symm
            dsimp only [G] at hdisj
            convert hdisj using 2; exact ha_eq.symm
          · simp only [hi_eq, hj_eq, ↓reduceDIte]
            exact st.2.2 i _ j _ hij t ht θ₁ θ₂⟩⟩
    else
      ⟨fun i hi => st.1 i (by
          have hne : enc i ≠ n := fun hEq => hex ⟨i, hEq⟩
          omega),
       ⟨fun i hi => st.2.1 i _, fun i hi j hj hij => st.2.2 i _ j _ hij⟩⟩
  let seq : ∀ n : ℕ, State n := Nat.rec
    ⟨fun i hi => absurd hi (Nat.not_lt_zero _),
     ⟨fun i hi => absurd hi (Nat.not_lt_zero _), fun i hi => absurd hi (Nat.not_lt_zero _)⟩⟩
    step
  -- Coherence: for every `n`, `seq (n + 1)` agrees with `seq n` on all `i` with `enc i < n`!
  have hstep_eq : ∀ (n : ℕ) (i : ι) (hi : enc i < n),
      (seq (n + 1)).1 i (Nat.lt_succ_of_lt hi) = (seq n).1 i hi := by
    intro n i hi
    change (step n (seq n)).1 i (Nat.lt_succ_of_lt hi) = (seq n).1 i hi
    dsimp only [step]
    split_ifs with hex
    · have hne : i ≠ hex.choose := fun hEq => by rw [hEq, hex.choose_spec] at hi; exact lt_irrefl _ hi
      simp only [hne, ↓reduceDIte]
    · rfl
  have hcoh : ∀ (m n : ℕ) (hmn : m ≤ n) (i : ι) (hi : enc i < m),
      (seq n).1 i (lt_of_lt_of_le hi hmn) = (seq m).1 i hi := by
    intro m n hmn
    induction hmn with
    | refl => intro i hi; rfl
    | @step k hmk ih =>
      intro i hi
      rw [hstep_eq k i (lt_of_lt_of_le hi hmk), ih i hi]
  let H : ι → ℝ → ℝ → M4 := fun i => (seq (enc i + 1)).1 i (Nat.lt_succ_self _)
  refine ⟨H,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.2.1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.2.2.1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.2.2.2.1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.2.2.2.2.1,
    fun i => ((seq (enc i + 1)).2.1 i (Nat.lt_succ_self _)).2.2.2.2.2.2,
    fun i j hij t ht θ₁ θ₂ => ?_⟩
  let N : ℕ := max (enc i) (enc j) + 1
  have hiN : enc i + 1 ≤ N := Nat.succ_le_succ (le_max_left _ _)
  have hjN : enc j + 1 ≤ N := Nat.succ_le_succ (le_max_right _ _)
  have hHi : H i = (seq N).1 i (lt_of_lt_of_le (Nat.lt_succ_self _) hiN) :=
    (hcoh (enc i + 1) N hiN i (Nat.lt_succ_self _)).symm
  have hHj : H j = (seq N).1 j (lt_of_lt_of_le (Nat.lt_succ_self _) hjN) :=
    (hcoh (enc j + 1) N hjN j (Nat.lt_succ_self _)).symm
  rw [hHi, hHj]
  exact (seq N).2.2 i _ j _ hij t ht θ₁ θ₂

end Step24SimultaneousCircleIsotopies4D

/-! ## Part 3 — Simultaneous 5D Space-Time Collar-Twist Lifting (`exists_simultaneous_collar_twist_of_circle_isotopies_5d`) -/

section Part3SimultaneousCollarTwist5D

/-- Push a single compactly supported time-dependent 4D vector field `V` on `M4` tangentially onto
the regular collar `U_col ≃ M4 × (c - δ, c + ε + δ)` weighted by a smooth cutoff `χ` supported in
a compact subset `K_χ ⊆ U_col`. -/
private lemma push_timeDep_vf_5d
    {M4 M : Type} [TopologicalSpace M4] [T2Space M4]
    [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    [TopologicalSpace M] [T2Space M]
    [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {c ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {U_col : Set M} (hUcol_open : IsOpen U_col)
    {Ψ : M4 × ℝ → M} {π_M4 : M → M4}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo (c - δ) (c + ε + δ)))
    (hπ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 U_col)
    (hΨ_mem : ∀ y s, s ∈ Set.Ioo (c - δ) (c + ε + δ) → Ψ (y, s) ∈ U_col)
    (hΨ_inv : ∀ y s, s ∈ Set.Ioo (c - δ) (c + ε + δ) → π_M4 (Ψ (y, s)) = y ∧ F (Ψ (y, s)) = s)
    (hUcol_inv : ∀ x ∈ U_col, F x ∈ Set.Ioo (c - δ) (c + ε + δ) ∧ Ψ (π_M4 x, F x) = x)
    {K_χ : Set M} (hKχ_cpt : IsCompact K_χ) (hKχ_sub : K_χ ⊆ U_col)
    {χ : M → ℝ} (hχ_sm : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ)
    (hχ_zero : ∀ x ∉ K_χ, χ x = 0)
    {V : ℝ → SmoothVectorField 4 M4}
    (hV_sm : ∀ (e : OpenPartialHomeomorph M4 Euc4), e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
      ContDiffOn ℝ ∞ (fun q : ℝ × Euc4 => chartVec e (V q.1).toFun q.2) (Set.univ ×ˢ e.target))
    (hV_t0 : ∀ t x, t ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → (V t).toFun x = 0) :
    ∃ Y : SmoothVectorField 5 M,
      (∀ x ∈ U_col, Y.toFun x =
        (χ x * (X.lieDeriv F x / ε)) •
          mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
            ((V ((F x - c) / ε)).toFun (π_M4 x))) ∧
      (∀ x ∉ K_χ, Y.toFun x = 0) ∧
      (∀ x, (F x - c) / ε ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → Y.toFun x = 0) ∧
      (∀ x, Y.lieDeriv F x = 0) := by
  classical
  let Yfun : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    if x ∈ U_col then
      (χ x * (X.lieDeriv F x / ε)) •
        mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
          ((V ((F x - c) / ε)).toFun (π_M4 x))
    else 0
  have hY_out : ∀ x ∉ K_χ, Yfun x = 0 := fun x hx => by
    dsimp only [Yfun]
    by_cases h : x ∈ U_col
    · simp only [h, ↓reduceIte, hχ_zero x hx, zero_mul, zero_smul]; rfl
    · simp only [h, ↓reduceIte]
  have hY_t0 : ∀ x, (F x - c) / ε ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → Yfun x = 0 := fun x ht => by
    dsimp only [Yfun]
    by_cases h : x ∈ U_col
    · simp only [h, ↓reduceIte, hV_t0 _ _ ht, map_zero, smul_zero]; rfl
    · simp only [h, ↓reduceIte]
  -- Smoothness of `chartVec e₅ Yfun` on `e₅.target` for every maximal-atlas chart `e₅`:
  have hY_sm : ∀ e₅ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e₅ Yfun) e₅.target := by
    intro e₅ he₅_ma
    intro z₀ hz₀
    let x₀ : M := e₅.symm z₀
    by_cases hx₀_K : x₀ ∈ K_χ
    · have hx₀_U : x₀ ∈ U_col := hKχ_sub hx₀_K
      have hx₀_src : x₀ ∈ e₅.source := e₅.map_target hz₀
      let y₀ : M4 := π_M4 x₀
      let e₄ := chartAt Euc4 y₀
      have he₄_ma : e₄ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas y₀
      have hy₀_src : y₀ ∈ e₄.source := mem_chart_source Euc4 y₀
      have hFx₀_Ioo : F x₀ ∈ Set.Ioo (c - δ) (c + ε + δ) := (hUcol_inv x₀ hx₀_U).1
      -- Local coordinate formula of `Ψ` in charts `e₄`, `e₅`:
      let ψ_loc : Euc4 × ℝ → Euc5 := fun p => e₅ (Ψ (e₄.symm p.1, p.2))
      have hW_open : IsOpen ((e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
          (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e₅.source) := by
        have hc : ContinuousOn (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) (e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) :=
          hΨ_sm.continuousOn.comp ((e₄.continuousOn_symm.comp continuousOn_fst (fun _ hp => (by exact hp.1))).prodMk continuousOn_snd)
            (fun _ hp => ⟨trivial, hp.2⟩)
        exact hc.isOpen_inter_preimage (e₄.open_target.prod isOpen_Ioo) e₅.open_source
      have hp₀_W : (e₄ y₀, F x₀) ∈ (e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
          (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e₅.source := by
        refine ⟨⟨e₄.map_source hy₀_src, hFx₀_Ioo⟩, ?_⟩
        change Ψ (e₄.symm (e₄ y₀), F x₀) ∈ e₅.source
        rw [e₄.left_inv hy₀_src, (hUcol_inv x₀ hx₀_U).2]
        exact hx₀_src
      have hψloc_cd : ContDiffOn ℝ ∞ ψ_loc ((e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
          (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e₅.source) := by
        intro p hp
        have h1 : ContMDiffAt (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞
            (fun q : Euc4 × ℝ => (e₄.symm q.1, q.2)) p :=
          (((contMDiffOn_symm_of_mem_maximalAtlas he₄_ma).contMDiffAt (e₄.open_target.mem_nhds hp.1.1)).comp p
            contMDiffAt_fst).prodMk contMDiffAt_snd
        have h2 : ContMDiffAt (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (e₄.symm p.1, p.2) :=
          hΨ_sm.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hp.1.2⟩)
        have h3 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₅ (Ψ (e₄.symm p.1, p.2)) :=
          (contMDiffOn_of_mem_maximalAtlas he₅_ma).contMDiffAt (e₅.open_source.mem_nhds hp.2)
        have hid : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞ id p :=
          contMDiffAt_iff.mpr ⟨continuousAt_id, contDiffWithinAt_id⟩
        exact (contMDiffAt_iff_contDiffAt.mp ((h3.comp p (h2.comp p h1)).comp p hid)).contDiffWithinAt
      -- Open neighborhood `O_z ⊆ e₅.target` of `z₀` mapping into `U_col ∩ π_M4⁻¹(e₄.source)`:
      have hOz_open : IsOpen (e₅.target ∩ e₅.symm ⁻¹' (U_col ∩ π_M4 ⁻¹' e₄.source)) := by
        have hU_e4 : IsOpen (U_col ∩ π_M4 ⁻¹' e₄.source) :=
          hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open e₄.open_source
        exact e₅.continuousOn_symm.isOpen_inter_preimage e₅.open_target hU_e4
      have hz₀_Oz : z₀ ∈ e₅.target ∩ e₅.symm ⁻¹' (U_col ∩ π_M4 ⁻¹' e₄.source) := ⟨hz₀, hx₀_U, hy₀_src⟩
      -- Explicit formula for `chartVec e₅ Yfun` on `O_z`:
      let rhs : Euc5 → Euc5 := fun z =>
        (χ (e₅.symm z) * (X.lieDeriv F (e₅.symm z) / ε)) •
          fderiv ℝ ψ_loc (e₄ (π_M4 (e₅.symm z)), F (e₅.symm z))
            (chartVec e₄ (V ((F (e₅.symm z) - c) / ε)).toFun (e₄ (π_M4 (e₅.symm z))), 0)
      have hev_eq : chartVec e₅ Yfun =ᶠ[𝓝 z₀] rhs := by
        filter_upwards [hOz_open.mem_nhds hz₀_Oz] with z hz
        let x := e₅.symm z
        have hx_U : x ∈ U_col := hz.2.1
        have hπx_src : π_M4 x ∈ e₄.source := hz.2.2
        have hx_src : x ∈ e₅.source := e₅.map_target hz.1
        have hFx_Ioo : F x ∈ Set.Ioo (c - δ) (c + ε + δ) := (hUcol_inv x hx_U).1
        have hΨ_x : Ψ (π_M4 x, F x) = x := (hUcol_inv x hx_U).2
        have hp_W : (e₄ (π_M4 x), F x) ∈ (e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
            (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e₅.source := by
          refine ⟨⟨e₄.map_source hπx_src, hFx_Ioo⟩, ?_⟩
          change Ψ (e₄.symm (e₄ (π_M4 x)), F x) ∈ e₅.source
          rw [e₄.left_inv hπx_src, hΨ_x]; exact hx_src
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ x (Yfun x) = rhs z
        dsimp only [Yfun]
        simp only [hx_U, ↓reduceIte]
        have hcast_e5 : ∀ {a b : M}, a = b → ∀ (u : Euc5),
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ b u = mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ a u := by
          rintro a _ rfl _; rfl
        have hcast_eq : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ x
            ((χ x * (X.lieDeriv F x / ε)) •
              mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
                ((V ((F x - c) / ε)).toFun (π_M4 x))) =
            mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ (Ψ (π_M4 x, F x))
              ((χ x * (X.lieDeriv F x / ε)) •
                mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
                  ((V ((F x - c) / ε)).toFun (π_M4 x))) :=
          hcast_e5 hΨ_x _
        rw [hcast_eq, map_smul]
        congr 1
        -- Compute `mfderiv e₅ (Ψ (π_M4 x, F x)) (mfderiv (fun y => Ψ (y, F x)) (π_M4 x) v)` via `fderiv ψ_loc`!
        let v := (V ((F x - c) / ε)).toFun (π_M4 x)
        have hdiff_Ψy : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x) :=
          ((hΨ_sm.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hFx_Ioo⟩)).comp (π_M4 x)
            (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
        have hdiff_e₅ : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ ((fun y => Ψ (y, F x)) (π_M4 x)) := by
          dsimp only; rw [hΨ_x]
          exact ((contMDiffOn_of_mem_maximalAtlas he₅_ma).contMDiffAt (e₅.open_source.mem_nhds hx_src)).mdifferentiableAt (by simp)
        have hstep1 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ (Ψ (π_M4 x, F x))
            (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x) v) =
            mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (e₅ ∘ fun y => Ψ (y, F x)) (π_M4 x) v :=
          (congrArg (fun L => L v) (mfderiv_comp (π_M4 x) hdiff_e₅ hdiff_Ψy)).symm
        rw [hstep1]
        have hev_f : (e₅ ∘ fun y => Ψ (y, F x)) =ᶠ[𝓝 (π_M4 x)] (fun y => ψ_loc (e₄ y, F x)) := by
          filter_upwards [e₄.open_source.mem_nhds hπx_src] with y hy
          change e₅ (Ψ (y, F x)) = e₅ (Ψ (e₄.symm (e₄ y), F x))
          rw [e₄.left_inv hy]
        rw [hev_f.mfderiv_eq]
        change mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => ψ_loc (e₄ y, F x)) (π_M4 x) v = _
        have hdiff_e₄ : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ (π_M4 x) :=
          ((contMDiffOn_of_mem_maximalAtlas he₄_ma).contMDiffAt (e₄.open_source.mem_nhds hπx_src)).mdifferentiableAt (by simp)
        have hdiff_ψ : DifferentiableAt ℝ ψ_loc (e₄ (π_M4 x), F x) :=
          (hψloc_cd.contDiffAt (hW_open.mem_nhds hp_W)).differentiableAt (by simp)
        have hdiff_slice : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun u : Euc4 => ψ_loc (u, F x)) (e₄ (π_M4 x)) :=
          (DifferentiableAt.comp (g := ψ_loc) (f := fun u : Euc4 => (u, F x)) (e₄ (π_M4 x))
            hdiff_ψ (differentiableAt_id.prodMk (differentiableAt_const _))).mdifferentiableAt
        have hcomp2 := mfderiv_comp (π_M4 x) hdiff_slice hdiff_e₄
        have h2 := congrArg (fun L => L v) hcomp2
        dsimp only [Function.comp_def] at h2
        rw [h2]
        have hfd_slice : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun u : Euc4 => ψ_loc (u, F x)) (e₄ (π_M4 x)) =
            (fderiv ℝ ψ_loc (e₄ (π_M4 x), F x)).comp (ContinuousLinearMap.inl ℝ Euc4 ℝ) := by
          have hinl : HasFDerivAt (fun u : Euc4 => (u, F x)) (ContinuousLinearMap.inl ℝ Euc4 ℝ) (e₄ (π_M4 x)) := by
            have h1 := (hasFDerivAt_id (𝕜 := ℝ) (e₄ (π_M4 x))).prodMk (hasFDerivAt_const (𝕜 := ℝ) (F x) (e₄ (π_M4 x)))
            have heq : (ContinuousLinearMap.id ℝ Euc4).prod (0 : Euc4 →L[ℝ] ℝ) = ContinuousLinearMap.inl ℝ Euc4 ℝ := by
              ext u <;> simp
            rwa [heq] at h1
          have hcompF : HasFDerivAt (fun u : Euc4 => ψ_loc (u, F x))
              ((fderiv ℝ ψ_loc (e₄ (π_M4 x), F x)).comp (ContinuousLinearMap.inl ℝ Euc4 ℝ)) (e₄ (π_M4 x)) :=
            HasFDerivAt.comp (g := ψ_loc) (f := fun u : Euc4 => (u, F x)) (e₄ (π_M4 x)) hdiff_ψ.hasFDerivAt hinl
          exact (HasFDerivAt.hasMFDerivAt hcompF).mfderiv
        rw [hfd_slice]
        change fderiv ℝ ψ_loc (e₄ (π_M4 x), F x) (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ (π_M4 x) v, 0) = _
        have hcv4 : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ (π_M4 x) v =
            chartVec e₄ (V ((F x - c) / ε)).toFun (e₄ (π_M4 x)) := by
          unfold chartVec tangentSpaceCastModel; rw [e₄.left_inv hπx_src]; rfl
        rw [hcv4]
      -- Now prove `ContDiffAt ℝ ∞ rhs z₀`!
      have he₅s_cd : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e₅.symm z₀ :=
        (contMDiffOn_symm_of_mem_maximalAtlas he₅_ma).contMDiffAt (e₅.open_target.mem_nhds hz₀)
      have hχ_cd : ContDiffAt ℝ ∞ (fun z => χ (e₅.symm z)) z₀ :=
        contMDiffAt_iff_contDiffAt.mp ((hχ_sm x₀).comp z₀ he₅s_cd)
      have hXF_cd : ContDiffAt ℝ ∞ (fun z => X.lieDeriv F (e₅.symm z) / ε) z₀ :=
        (contMDiffAt_iff_contDiffAt.mp (((X.contMDiff_lieDeriv hF) x₀).comp z₀ he₅s_cd)).div_const ε
      have hF_cd : ContDiffAt ℝ ∞ (fun z => F (e₅.symm z)) z₀ :=
        contMDiffAt_iff_contDiffAt.mp ((hF x₀).comp z₀ he₅s_cd)
      have hπ_cd : ContDiffAt ℝ ∞ (fun z => e₄ (π_M4 (e₅.symm z))) z₀ :=
        contMDiffAt_iff_contDiffAt.mp
          (((contMDiffOn_of_mem_maximalAtlas he₄_ma).contMDiffAt (e₄.open_source.mem_nhds hy₀_src)).comp z₀
            ((hπ_sm.contMDiffAt (hUcol_open.mem_nhds hx₀_U)).comp z₀ he₅s_cd))
      have hpair_cd : ContDiffAt ℝ ∞ (fun z => (e₄ (π_M4 (e₅.symm z)), F (e₅.symm z))) z₀ :=
        hπ_cd.prodMk hF_cd
      have hfd_cd : ContDiffAt ℝ ∞ (fun p : Euc4 × ℝ => fderiv ℝ ψ_loc p) (e₄ y₀, F x₀) :=
        (hψloc_cd.contDiffAt (hW_open.mem_nhds hp₀_W)).fderiv_right (by simp)
      have hV_cd : ContDiffAt ℝ ∞
          (fun z => (chartVec e₄ (V ((F (e₅.symm z) - c) / ε)).toFun (e₄ (π_M4 (e₅.symm z))), (0 : ℝ))) z₀ := by
        have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × Euc4 => chartVec e₄ (V q.1).toFun q.2)
            ((F x₀ - c) / ε, e₄ y₀) :=
          (hV_sm e₄ he₄_ma).contDiffAt ((isOpen_univ.prod e₄.open_target).mem_nhds ⟨trivial, e₄.map_source hy₀_src⟩)
        have h2 : ContDiffAt ℝ ∞ (fun z => ((F (e₅.symm z) - c) / ε, e₄ (π_M4 (e₅.symm z)))) z₀ :=
          ((hF_cd.sub contDiffAt_const).div_const ε).prodMk hπ_cd
        exact (h1.comp z₀ h2).prodMk (contDiffAt_const (c := (0 : ℝ)))
      have hrhs_cd : ContDiffAt ℝ ∞ rhs z₀ :=
        (hχ_cd.mul hXF_cd).smul ((hfd_cd.comp z₀ hpair_cd).clm_apply hV_cd)
      exact (hrhs_cd.congr_of_eventuallyEq hev_eq).contDiffWithinAt
    · -- Outside compact `K_χ`, `Yfun = 0` on an open neighborhood!
      have hopen_out : IsOpen (e₅.target ∩ e₅.symm ⁻¹' K_χᶜ) :=
        e₅.continuousOn_symm.isOpen_inter_preimage e₅.open_target hKχ_cpt.isClosed.isOpen_compl
      have hev0 : chartVec e₅ Yfun =ᶠ[𝓝 z₀] fun _ => (0 : Euc5) := by
        filter_upwards [hopen_out.mem_nhds ⟨hz₀, hx₀_K⟩] with z hz
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e₅ (e₅.symm z) (Yfun (e₅.symm z)) = 0
        rw [hY_out (e₅.symm z) hz.2, map_zero]
      exact (contDiffAt_const.congr_of_eventuallyEq hev0).contDiffWithinAt
  let Y : SmoothVectorField 5 M := ⟨Yfun, hY_sm⟩
  refine ⟨Y, fun x hx => by change Yfun x = _; dsimp only [Yfun]; simp only [hx, ↓reduceIte]; rfl, hY_out, hY_t0, ?_⟩
  -- Verify `Y.lieDeriv F x = 0` identically for EVERY `x : M`!
  intro x
  by_cases hx_U : x ∈ U_col
  · have hFx_Ioo : F x ∈ Set.Ioo (c - δ) (c + ε + δ) := (hUcol_inv x hx_U).1
    have hΨ_x : Ψ (π_M4 x, F x) = x := (hUcol_inv x hx_U).2
    have hdiff_Ψy : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x) :=
      ((hΨ_sm.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hFx_Ioo⟩)).comp (π_M4 x)
        (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hdiff_F : MDifferentiableAt (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F ((fun y => Ψ (y, F x)) (π_M4 x)) :=
      (hF _).mdifferentiableAt (by simp)
    have hconst : (F ∘ fun y => Ψ (y, F x)) = fun _ => F x := funext fun y => (hΨ_inv y (F x) hFx_Ioo).2
    have hcomp := mfderiv_comp (π_M4 x) hdiff_F hdiff_Ψy
    rw [hconst, mfderiv_const] at hcomp
    have h0 := congrArg (fun L => L ((V ((F x - c) / ε)).toFun (π_M4 x))) hcomp
    dsimp only [ContinuousLinearMap.comp_apply] at h0
    have h0_zero : (mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F (Ψ (π_M4 x, F x)))
        (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
          ((V ((F x - c) / ε)).toFun (π_M4 x))) = 0 := h0.symm
    have hcast_F : ∀ {a b : M}, a = b → ∀ (u : Euc5),
        mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F b u = mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F a u := by
      rintro a _ rfl _; rfl
    change mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x (Yfun x) = 0
    dsimp only [Yfun]; simp only [hx_U, ↓reduceIte]
    have hceq : mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x
        ((χ x * (X.lieDeriv F x / ε)) •
          mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
            ((V ((F x - c) / ε)).toFun (π_M4 x))) =
        mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F (Ψ (π_M4 x, F x))
          ((χ x * (X.lieDeriv F x / ε)) •
            mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
              ((V ((F x - c) / ε)).toFun (π_M4 x))) :=
      hcast_F hΨ_x _
    rw [hceq, map_smul, h0_zero, smul_zero]; rfl
  · change mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x (Yfun x) = 0
    dsimp only [Yfun]; simp only [hx_U, ↓reduceIte, map_zero]

/-- **Part 3 — Simultaneous 5D Space-Time Collar-Twist Lifting of Countable Circle Isotopies**:
Given a locally finite family of pairwise-disjoint embedded smooth circle isotopies `H i` inside
open sets `U i ⊆ M4` on a regular collar `U_col ≃ M4 × (c - δ, c + ε + δ)` of `(F, X)`, constructs
ONE globally smooth 5D vector field `X_tw : SmoothVectorField 5 M` and a locally finite family of
pairwise-disjoint compact space-time tubes `K_i ⊆ U_col ∩ π_M4⁻¹(U i) ∩ F⁻¹(c + ε/32, c + 31ε/32)`
such that:
1. `X_tw.lieDeriv F x = X.lieDeriv F x` **EVERYWHERE** on `M`,
2. `X_tw.toFun x = X.toFun x` outside `⋃ i, K_i` (hence everywhere outside `F⁻¹(c + ε/32, c + 31ε/32)`
   AND outside `⋃ i, π_M4⁻¹(U i)`!),
3. For EVERY `i`, `θ`, and `s ∈ Ioo (c - δ) (c + ε + δ)`, the lifted space-time curve
   `s ↦ Ψ (H i ((s - c) / ε) θ, s)` is an **EXACT** integral curve of `(X.lieDeriv F)⁻¹ • X_tw`,
   transporting `Ψ (H i 0 θ, c)` at height `c` to `Ψ (H i 1 θ, c + ε)` at height `c + ε`! -/
theorem exists_simultaneous_collar_twist_of_circle_isotopies_5d
    {M4 M : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]
    [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {F : M → ℝ} (hF : ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ F)
    {X : SmoothVectorField 5 M}
    {c ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ)
    {U_col : Set M} (hUcol_open : IsOpen U_col)
    (hUcol_slab : ∀ x : M, F x ∈ Set.Ioo (c - δ) (c + ε + δ) → x ∈ U_col)
    {Ψ : M4 × ℝ → M} {π_M4 : M → M4}
    (hΨ_sm : ContMDiffOn (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (Set.univ ×ˢ Set.Ioo (c - δ) (c + ε + δ)))
    (hπ_sm : ContMDiffOn (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc4)) ∞ π_M4 U_col)
    (hΨ_mem : ∀ y s, s ∈ Set.Ioo (c - δ) (c + ε + δ) → Ψ (y, s) ∈ U_col)
    (hΨ_inv : ∀ y s, s ∈ Set.Ioo (c - δ) (c + ε + δ) → π_M4 (Ψ (y, s)) = y ∧ F (Ψ (y, s)) = s)
    (hUcol_inv : ∀ x ∈ U_col, F x ∈ Set.Ioo (c - δ) (c + ε + δ) ∧ Ψ (π_M4 x, F x) = x)
    (hX_pos : ∀ x ∈ U_col, 0 < X.lieDeriv F x)
    (hΨ_flow : ∀ (y : M4) (s : ℝ), s ∈ Set.Ioo (c - δ) (c + ε + δ) →
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, Ψ (y, s) ∈ e.source →
        HasDerivAt (fun τ => e (Ψ (y, τ)))
          ((X.lieDeriv F (Ψ (y, s)))⁻¹ • chartVec e X.toFun (e (Ψ (y, s)))) s)
    {ι : Type}
    {U : ι → Set M4} (hU_open : ∀ i, IsOpen (U i)) (hU_lf : LocallyFinite U)
    {H : ι → ℝ → ℝ → M4}
    (hH_sm : ∀ i, ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry (H i)))
    (hH_per : ∀ i t θ, H i t (θ + 2 * Real.pi) = H i t θ)
    (hH_const0 : ∀ i, ∀ t ≤ 1 / 8, ∀ θ, H i t θ = H i 0 θ)
    (hH_const1 : ∀ i, ∀ t, 7 / 8 ≤ t → ∀ θ, H i t θ = H i 1 θ)
    (hH_U : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, H i t θ ∈ U i)
    (hH_inj : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, Set.InjOn (H i t) (Set.Ico 0 (2 * Real.pi)))
    (hH_imm : ∀ i, ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      H i t θ ∈ e.source → deriv (fun s => e (H i t s)) θ ≠ 0)
    (hH_disj : ∀ i j, i ≠ j → ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ θ₁ θ₂, H i t θ₁ ≠ H j t θ₂) :
    ∃ (X_tw : SmoothVectorField 5 M) (K_i : ι → Set M),
      (∀ i, IsCompact (K_i i)) ∧
      (∀ i, K_i i ⊆ U_col ∩ π_M4 ⁻¹' (U i) ∩ F ⁻¹' Set.Ioo (c + ε / 32) (c + 31 * ε / 32)) ∧
      LocallyFinite K_i ∧
      Pairwise (Function.onFun Disjoint K_i) ∧
      (∀ x, X_tw.lieDeriv F x = X.lieDeriv F x) ∧
      (∀ x ∉ ⋃ i, K_i i, X_tw.toFun x = X.toFun x) ∧
      (∀ (i : ι) (θ : ℝ) (s : ℝ), s ∈ Set.Ioo (c - δ) (c + ε + δ) →
        ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M, Ψ (H i ((s - c) / ε) θ, s) ∈ e.source →
          HasDerivAt (fun τ => e (Ψ (H i ((τ - c) / ε) θ, τ)))
            ((X.lieDeriv F (Ψ (H i ((s - c) / ε) θ, s)))⁻¹ •
              chartVec e X_tw.toFun (e (Ψ (H i ((s - c) / ε) θ, s)))) s) := by
  classical
  -- Step 1: Compact 5D space-time tracks `Γ i` for `t ∈ [1/16, 15/16]` and open enclosing shells `W_i`:
  let S_dom : Set (ℝ × ℝ) := Set.Icc (1 / 16 : ℝ) (15 / 16 : ℝ) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hSdom_cpt : IsCompact S_dom := isCompact_Icc.prod isCompact_Icc
  let Γ : ι → Set M := fun i => (fun p : ℝ × ℝ => Ψ (H i p.1 p.2, c + ε * p.1)) '' S_dom
  let W_shell : ι → Set M := fun i =>
    U_col ∩ π_M4 ⁻¹' (U i) ∩ F ⁻¹' Set.Ioo (c + ε / 32) (c + 31 * ε / 32)
  have hW_open : ∀ i, IsOpen (W_shell i) := fun i =>
    (hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open (hU_open i)).inter
      (isOpen_Ioo.preimage hF.continuous)
  have hΓ_cpt : ∀ i, IsCompact (Γ i) := fun i => by
    have hc : ContinuousOn (fun p : ℝ × ℝ => Ψ (H i p.1 p.2, c + ε * p.1)) S_dom :=
      hΨ_sm.continuousOn.comp ((hH_sm i).continuous.continuousOn.prodMk
        (continuous_const.add (continuous_const.mul continuous_fst)).continuousOn)
        (fun p hp => ⟨trivial, ⟨by change c - δ < c + ε * p.1; nlinarith [hp.1.1],
          by change c + ε * p.1 < c + ε + δ; nlinarith [hp.1.2]⟩⟩)
    exact hSdom_cpt.image_of_continuousOn hc
  have hΓ_ne : ∀ i, (Γ i).Nonempty := fun i =>
    ⟨Ψ (H i (1 / 16) 0, c + ε * (1 / 16)), ⟨(1 / 16, 0), ⟨⟨le_rfl, by norm_num⟩, ⟨le_rfl, by positivity⟩⟩, rfl⟩⟩
  have hΓ_sub_W : ∀ i, Γ i ⊆ W_shell i := by
    rintro i _ ⟨p, hp, rfl⟩
    have hs_Ioo : c + ε * p.1 ∈ Set.Ioo (c - δ) (c + ε + δ) := ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩
    have hinv := hΨ_inv (H i p.1 p.2) (c + ε * p.1) hs_Ioo
    refine ⟨⟨hΨ_mem _ _ hs_Ioo, ?_⟩, ?_⟩
    · change π_M4 (Ψ (H i p.1 p.2, c + ε * p.1)) ∈ U i
      rw [hinv.1]; exact hH_U i p.1 ⟨by linarith [hp.1.1], by linarith [hp.1.2]⟩ p.2
    · change F (Ψ (H i p.1 p.2, c + ε * p.1)) ∈ Set.Ioo (c + ε / 32) (c + 31 * ε / 32)
      rw [hinv.2]; exact ⟨by nlinarith [hp.1.1], by nlinarith [hp.1.2]⟩
  have hΓ_disj : Pairwise (Function.onFun Disjoint Γ) := by
    intro i j hij
    change Disjoint (Γ i) (Γ j)
    rw [Set.disjoint_left]
    rintro _ ⟨p₁, hp₁, rfl⟩ ⟨p₂, hp₂, hEq⟩
    have hs₁ : c + ε * p₁.1 ∈ Set.Ioo (c - δ) (c + ε + δ) := ⟨by nlinarith [hp₁.1.1], by nlinarith [hp₁.1.2]⟩
    have hs₂ : c + ε * p₂.1 ∈ Set.Ioo (c - δ) (c + ε + δ) := ⟨by nlinarith [hp₂.1.1], by nlinarith [hp₂.1.2]⟩
    have hF_eq : c + ε * p₂.1 = c + ε * p₁.1 := by
      have := congrArg F hEq
      rwa [(hΨ_inv _ _ hs₁).2, (hΨ_inv _ _ hs₂).2] at this
    have ht_eq : p₂.1 = p₁.1 := mul_left_cancel₀ hε.ne' (by linarith)
    have hπ_eq : H j p₂.1 p₂.2 = H i p₁.1 p₁.2 := by
      have := congrArg π_M4 hEq
      rwa [(hΨ_inv _ _ hs₁).1, (hΨ_inv _ _ hs₂).1] at this
    rw [ht_eq] at hπ_eq
    exact hH_disj i j hij p₁.1 ⟨by linarith [hp₁.1.1], by linarith [hp₁.1.2]⟩ p₁.2 p₂.2 hπ_eq.symm
  -- Global local finiteness of `W_shell` (and hence `Γ`) on ALL of `M`!
  have hW_lf : LocallyFinite W_shell := by
    intro x
    by_cases hx_band : F x ∈ Set.Icc (c + ε / 32) (c + 31 * ε / 32)
    · have hx_U : x ∈ U_col := hUcol_slab x ⟨by linarith [hx_band.1], by linarith [hx_band.2]⟩
      obtain ⟨N₄, hN₄_nhd, hN₄_fin⟩ := hU_lf (π_M4 x)
      obtain ⟨O₄, hO₄_sub, hO₄_open, hπx_O₄⟩ := _root_.mem_nhds_iff.mp hN₄_nhd
      let O_M : Set M := U_col ∩ π_M4 ⁻¹' O₄
      have hOM_open : IsOpen O_M := hπ_sm.continuousOn.isOpen_inter_preimage hUcol_open hO₄_open
      refine ⟨O_M, hOM_open.mem_nhds ⟨hx_U, hπx_O₄⟩, hN₄_fin.subset fun i hi => ?_⟩
      obtain ⟨z, hzW, hzO⟩ := hi
      exact ⟨π_M4 z, hzW.1.2, hO₄_sub hzO.2⟩
    · have hopen_out : IsOpen (F ⁻¹' (Set.Icc (c + ε / 32) (c + 31 * ε / 32))ᶜ) :=
        isClosed_Icc.isOpen_compl.preimage hF.continuous
      refine ⟨F ⁻¹' (Set.Icc (c + ε / 32) (c + 31 * ε / 32))ᶜ, hopen_out.mem_nhds hx_band, ?_⟩
      have hemp : {i : ι | (W_shell i ∩ F ⁻¹' (Set.Icc (c + ε / 32) (c + 31 * ε / 32))ᶜ).Nonempty} = ∅ := by
        ext i; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        rintro ⟨z, hzW, hzO⟩; exact hzO ⟨hzW.2.1.le, hzW.2.2.le⟩
      rw [hemp]; exact Set.finite_empty
  have hΓ_lf : LocallyFinite Γ := hW_lf.subset hΓ_sub_W
  -- Step 2: Metric Voronoi pairwise-disjoint open neighborhoods `Ω i ⊆ W_shell i` of `Γ i`!
  let Z_other : ι → Set M := fun i => ⋃ (j : ι) (_ : j ≠ i), Γ j
  have hZ_closed : ∀ i, IsClosed (Z_other i) := fun i => by
    have hlf : LocallyFinite (fun j : {j : ι // j ≠ i} => Γ j.1) := fun x => by
      obtain ⟨t, ht, hfin⟩ := hΓ_lf x
      exact ⟨t, ht, hfin.preimage (f := Subtype.val) Subtype.val_injective.injOn⟩
    have hEq : Z_other i = ⋃ j : {j : ι // j ≠ i}, Γ j.1 := by ext x; simp [Z_other]
    rw [hEq]
    exact hlf.isClosed_iUnion fun j => (hΓ_cpt j.1).isClosed
  let Ω : ι → Set M := fun i =>
    if (Z_other i).Nonempty then W_shell i ∩ {x : M | Metric.infDist x (Γ i) < Metric.infDist x (Z_other i)}
    else W_shell i
  have hΩ_open : ∀ i, IsOpen (Ω i) := fun i => by
    dsimp only [Ω]; split_ifs
    · exact (hW_open i).inter (isOpen_lt (Metric.continuous_infDist_pt _) (Metric.continuous_infDist_pt _))
    · exact hW_open i
  have hΩ_sub_W : ∀ i, Ω i ⊆ W_shell i := fun i => by
    dsimp only [Ω]; split_ifs; exact Set.inter_subset_left; exact Subset.rfl
  have hΓ_sub_Ω : ∀ i, Γ i ⊆ Ω i := fun i x hx => by
    dsimp only [Ω]; split_ifs with hne
    · refine ⟨hΓ_sub_W i hx, ?_⟩
      change Metric.infDist x (Γ i) < Metric.infDist x (Z_other i)
      rw [Metric.infDist_zero_of_mem hx]
      have hx_notZ : x ∉ Z_other i := by
        simp only [Z_other, Set.mem_iUnion, not_exists]
        intro j hji hxj; exact Set.disjoint_left.mp (hΓ_disj hji.symm) hx hxj
      exact ((hZ_closed i).notMem_iff_infDist_pos hne).mp hx_notZ
    · exact hΓ_sub_W i hx
  have hΩ_disj : Pairwise (Function.onFun Disjoint Ω) := by
    intro i j hij
    change Disjoint (Ω i) (Ω j)
    rw [Set.disjoint_left]
    intro x hxi hxj
    have hZi_ne : (Z_other i).Nonempty := (hΓ_ne j).mono fun _ hx => Set.mem_iUnion₂.mpr ⟨j, hij.symm, hx⟩
    have hZj_ne : (Z_other j).Nonempty := (hΓ_ne i).mono fun _ hx => Set.mem_iUnion₂.mpr ⟨i, hij, hx⟩
    dsimp only [Ω] at hxi hxj
    simp only [hZi_ne, hZj_ne, ↓reduceIte] at hxi hxj
    have h1 : Metric.infDist x (Z_other i) ≤ Metric.infDist x (Γ j) :=
      Metric.infDist_le_infDist_of_subset (fun _ hx => Set.mem_iUnion₂.mpr ⟨j, hij.symm, hx⟩) (hΓ_ne j)
    have h2 : Metric.infDist x (Z_other j) ≤ Metric.infDist x (Γ i) :=
      Metric.infDist_le_infDist_of_subset (fun _ hx => Set.mem_iUnion₂.mpr ⟨i, hij, hx⟩) (hΓ_ne i)
    have hxi2 : Metric.infDist x (Γ i) < Metric.infDist x (Z_other i) := hxi.2
    have hxj2 : Metric.infDist x (Γ j) < Metric.infDist x (Z_other j) := hxj.2
    linarith
  -- Step 3: Smooth bump `χ i` on `Γ i ⊆ Ω i` + 4D isotopy extension `V i` + pushed 5D VF `Y i`!
  have hBump_ex : ∀ i : ι, ∃ (χ : M → ℝ) (W_b K_χ : Set M),
      IsOpen W_b ∧ Γ i ⊆ W_b ∧ W_b ⊆ K_χ ∧ IsCompact K_χ ∧ K_χ ⊆ Ω i ∧
      ContMDiff (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) ∞ χ ∧ (∀ x ∈ W_b, χ x = 1) ∧ (∀ x ∉ K_χ, χ x = 0) := fun i => by
    obtain ⟨χ, W_b, K_χ, hWb_open, hΓ_Wb, hWb_K, hK_cpt, hK_Ω, hχ_sm, _, hχ1, hχ0⟩ :=
      exists_smooth_bump_on_compact_in_open (n := 5) (hΓ_cpt i) (hΩ_open i) (hΓ_sub_Ω i)
    exact ⟨χ, W_b, K_χ, hWb_open, hΓ_Wb, hWb_K, hK_cpt, hK_Ω, hχ_sm, hχ1, hχ0⟩
  choose χ W_b K_χ hWb_open hΓ_Wb hWb_K hK_cpt hK_Ω hχ_sm hχ1 hχ0 using hBump_ex
  have hIso4_ex : ∀ i : ι, ∃ (K_V : Set M4) (V : ℝ → SmoothVectorField 4 M4),
      IsCompact K_V ∧ K_V ⊆ U i \ ∅ ∧
      (∀ (e : OpenPartialHomeomorph M4 Euc4), e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
        ContDiffOn ℝ ∞ (fun q : ℝ × Euc4 => chartVec e (V q.1).toFun q.2) (Set.univ ×ˢ e.target)) ∧
      (∀ t x, t ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → (V t).toFun x = 0) ∧
      (∀ t x, x ∉ K_V → (V t).toFun x = 0) ∧
      (∀ t θ, ∀ (e : OpenPartialHomeomorph M4 Euc4),
        e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 → H i t θ ∈ e.source →
        HasDerivAt (fun s => e (H i s θ)) (chartVec e (V t).toFun (e (H i t θ))) t) := fun i =>
    exists_isotopy_extension_circle_4d (hU_open i) isClosed_empty (hH_sm i) (hH_per i)
      (hH_const0 i) (hH_const1 i) (fun t ht θ => ⟨hH_U i t ht θ, Set.notMem_empty _⟩) (hH_inj i) (hH_imm i)
  choose K_V V _ _ hV_sm hV_t0 _ hV_match using hIso4_ex
  have hY_ex : ∀ i : ι, ∃ Y : SmoothVectorField 5 M,
      (∀ x ∈ U_col, Y.toFun x =
        (χ i x * (X.lieDeriv F x / ε)) •
          mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, F x)) (π_M4 x)
            ((V i ((F x - c) / ε)).toFun (π_M4 x))) ∧
      (∀ x ∉ K_χ i, Y.toFun x = 0) ∧
      (∀ x, (F x - c) / ε ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) → Y.toFun x = 0) ∧
      (∀ x, Y.lieDeriv F x = 0) := fun i =>
    push_timeDep_vf_5d hF hε hδ hUcol_open hΨ_sm hπ_sm hΨ_mem hΨ_inv hUcol_inv
      (hK_cpt i) ((hK_Ω i).trans ((hΩ_sub_W i).trans (Set.inter_subset_left.trans Set.inter_subset_left)))
      (hχ_sm i) (hχ0 i) (hV_sm i) (hV_t0 i)
  choose Y hY_eq hY_out hY_t0 hY_lie using hY_ex
  have hK_sub_W : ∀ i, K_χ i ⊆ W_shell i := fun i => (hK_Ω i).trans (hΩ_sub_W i)
  have hK_lf : LocallyFinite K_χ := hW_lf.subset hK_sub_W
  have hK_disj : Pairwise (Function.onFun Disjoint K_χ) := fun i j hij =>
    (hΩ_disj hij).mono (hK_Ω i) (hK_Ω j)
  -- Step 4: Sum `X_tw = X + ∑ᶠ i, Y i` (at most ONE nonzero `Y i` on every `Ω i`, ZERO outside `⋃ i, K_χ i`)!
  let Xtw_fun : ∀ x : M, TangentSpace (𝓘(ℝ, Euc5)) x := fun x =>
    X.toFun x + ∑ᶠ i : ι, (Y i).toFun x
  have hXtw_on_Ω : ∀ i x, x ∈ Ω i → Xtw_fun x = X.toFun x + (Y i).toFun x := by
    intro i x hxΩ
    dsimp only [Xtw_fun]; congr 1
    rw [finsum_eq_single _ i]
    intro j hji
    exact hY_out j x (fun hxj => Set.disjoint_left.mp (hΩ_disj hji) (hK_Ω j hxj) hxΩ)
  have hXtw_out_K : ∀ x, x ∉ ⋃ i, K_χ i → Xtw_fun x = X.toFun x := by
    intro x hx
    dsimp only [Xtw_fun]
    have h0 : ∀ i, (Y i).toFun x = 0 := fun i => hY_out i x (fun hxi => hx (Set.mem_iUnion.mpr ⟨i, hxi⟩))
    simp [h0]
  have hU_K_closed : IsClosed (⋃ i, K_χ i) := hK_lf.isClosed_iUnion fun i => (hK_cpt i).isClosed
  have hXtw_sm : ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ContDiffOn ℝ ∞ (chartVec e Xtw_fun) e.target := by
    intro e he_ma z₀ hz₀
    by_cases hmem : e.symm z₀ ∈ ⋃ i, K_χ i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      have hopen : IsOpen (e.target ∩ e.symm ⁻¹' Ω i) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target (hΩ_open i)
      have hev : chartVec e Xtw_fun =ᶠ[𝓝 z₀] fun z => chartVec e X.toFun z + chartVec e (Y i).toFun z := by
        filter_upwards [hopen.mem_nhds ⟨hz₀, hK_Ω i hi⟩] with z hz
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm z) (Xtw_fun (e.symm z)) = _
        rw [hXtw_on_Ω i (e.symm z) hz.2, map_add]; rfl
      exact (((X.smooth_chartVec e he_ma).contDiffAt (e.open_target.mem_nhds hz₀) |>.add
        ((Y i).smooth_chartVec e he_ma |>.contDiffAt (e.open_target.mem_nhds hz₀))).congr_of_eventuallyEq hev).contDiffWithinAt
    · have hopen : IsOpen (e.target ∩ e.symm ⁻¹' (⋃ i, K_χ i)ᶜ) :=
        e.continuousOn_symm.isOpen_inter_preimage e.open_target hU_K_closed.isOpen_compl
      have hev : chartVec e Xtw_fun =ᶠ[𝓝 z₀] chartVec e X.toFun := by
        filter_upwards [hopen.mem_nhds ⟨hz₀, hmem⟩] with z hz
        change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm z) (Xtw_fun (e.symm z)) = _
        rw [hXtw_out_K (e.symm z) hz.2]; rfl
      exact (((X.smooth_chartVec e he_ma).contDiffAt (e.open_target.mem_nhds hz₀)).congr_of_eventuallyEq hev).contDiffWithinAt
  let X_tw : SmoothVectorField 5 M := ⟨Xtw_fun, hXtw_sm⟩
  have hXtw_lie : ∀ x, X_tw.lieDeriv F x = X.lieDeriv F x := by
    intro x
    by_cases hmem : x ∈ ⋃ i, K_χ i
    · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hmem
      change mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x (Xtw_fun x) = _
      rw [hXtw_on_Ω i x (hK_Ω i hi), map_add]
      have h0 : mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x ((Y i).toFun x) = 0 := hY_lie i x
      rw [h0, add_zero]; rfl
    · change mfderiv (𝓘(ℝ, Euc5)) 𝓘(ℝ, ℝ) F x (Xtw_fun x) = _
      rw [hXtw_out_K x hmem]; rfl
  refine ⟨X_tw, K_χ, hK_cpt, hK_sub_W, hK_lf, hK_disj, hXtw_lie, hXtw_out_K, ?_⟩
  -- Step 5: Verify lifted curve `τ ↦ Ψ (H i ((τ - c) / ε) θ, τ)` is an EXACT integral curve of `(X.lieDeriv F)⁻¹ • X_tw`!
  intro i θ s hs e he_ma hsrc
  let t₀ : ℝ := (s - c) / ε
  let y₀ : M4 := H i t₀ θ
  let x₀ : M := Ψ (y₀, s)
  have hx₀_U : x₀ ∈ U_col := hΨ_mem y₀ s hs
  have hXpos : 0 < X.lieDeriv F x₀ := hX_pos x₀ hx₀_U
  have hinv_x₀ := hΨ_inv y₀ s hs
  -- Chain rule in chart `e₄ := chartAt Euc4 y₀`!
  let e₄ := chartAt Euc4 y₀
  have he₄_ma : e₄ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas y₀
  have hy₀_src : y₀ ∈ e₄.source := mem_chart_source Euc4 y₀
  let ψ_loc : Euc4 × ℝ → Euc5 := fun p => e (Ψ (e₄.symm p.1, p.2))
  have hW_open : IsOpen ((e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
      (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e.source) := by
    have hc : ContinuousOn (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) (e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) :=
      hΨ_sm.continuousOn.comp ((e₄.continuousOn_symm.comp continuousOn_fst (fun _ hp => (by exact hp.1))).prodMk continuousOn_snd)
        (fun _ hp => ⟨trivial, hp.2⟩)
    exact hc.isOpen_inter_preimage (e₄.open_target.prod isOpen_Ioo) e.open_source
  have hp₀_W : (e₄ y₀, s) ∈ (e₄.target ×ˢ Set.Ioo (c - δ) (c + ε + δ)) ∩
      (fun p : Euc4 × ℝ => Ψ (e₄.symm p.1, p.2)) ⁻¹' e.source := by
    refine ⟨⟨e₄.map_source hy₀_src, hs⟩, ?_⟩
    change Ψ (e₄.symm (e₄ y₀), s) ∈ e.source; rw [e₄.left_inv hy₀_src]; exact hsrc
  have hψloc_diff : DifferentiableAt ℝ ψ_loc (e₄ y₀, s) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞
        (fun q : Euc4 × ℝ => (e₄.symm q.1, q.2)) (e₄ y₀, s) :=
      (((contMDiffOn_symm_of_mem_maximalAtlas he₄_ma).contMDiffAt (e₄.open_target.mem_nhds (e₄.map_source hy₀_src))).comp
        (e₄ y₀, s) contMDiffAt_fst).prodMk contMDiffAt_snd
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ Ψ (e₄.symm (e₄ y₀), s) :=
      hΨ_sm.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hs⟩)
    have h3 : ContMDiffAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) ∞ e (Ψ (e₄.symm (e₄ y₀), s)) :=
      (contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds (by rw [e₄.left_inv hy₀_src]; exact hsrc))
    have hid : ContMDiffAt (𝓘(ℝ, Euc4 × ℝ)) (𝓘(ℝ, Euc4).prod 𝓘(ℝ, ℝ)) ∞ id (e₄ y₀, s) :=
      contMDiffAt_iff.mpr ⟨continuousAt_id, contDiffWithinAt_id⟩
    exact (contMDiffAt_iff_contDiffAt.mp ((h3.comp (e₄ y₀, s) (h2.comp (e₄ y₀, s) h1)).comp (e₄ y₀, s) hid)).differentiableAt (by simp)
  -- Partial derivative in `s` (`(0, 1)` direction) = `(X.lieDeriv F x₀)⁻¹ • chartVec e X.toFun (e x₀)`!
  have hderiv_s : fderiv ℝ ψ_loc (e₄ y₀, s) (0, 1) =
      (X.lieDeriv F x₀)⁻¹ • chartVec e X.toFun (e x₀) := by
    have h1 := hψloc_diff.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s (e₄ y₀)).prodMk (hasDerivAt_id' s))
    have hfn : (fun τ => ψ_loc (e₄ y₀, τ)) = fun τ => e (Ψ (y₀, τ)) := funext fun τ => by
      dsimp only [ψ_loc]; rw [e₄.left_inv hy₀_src]
    change HasDerivAt (fun τ => ψ_loc (e₄ y₀, τ)) _ s at h1
    rw [hfn] at h1
    exact h1.unique (hΨ_flow y₀ s hs e he_ma hsrc)
  -- Derivative of `τ ↦ e₄ (H i ((τ - c) / ε) θ)` at `s` = `ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀)`!
  have hderiv_H : HasDerivAt (fun τ => e₄ (H i ((τ - c) / ε) θ))
      (ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀)) s := by
    have hlin : HasDerivAt (fun τ : ℝ => (τ - c) / ε) ε⁻¹ s := by
      simpa [div_eq_mul_inv] using ((hasDerivAt_id' s).sub_const c).div_const ε
    have hV := hV_match i t₀ θ e₄ he₄_ma hy₀_src
    exact hV.scomp s hlin
  -- Combine via chain rule on `ψ_loc (e₄ (H i ((τ - c)/ε) θ), τ)`!
  have hcomb : HasDerivAt (fun τ => ψ_loc (e₄ (H i ((τ - c) / ε) θ), τ))
      (fderiv ℝ ψ_loc (e₄ y₀, s) (ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀), 1)) s := by
    have hψ_hd : HasFDerivAt ψ_loc (fderiv ℝ ψ_loc (e₄ y₀, s)) (e₄ (H i ((s - c) / ε) θ), s) :=
      hψloc_diff.hasFDerivAt
    have hpair : HasDerivAt (fun τ => (e₄ (H i ((τ - c) / ε) θ), τ))
        (ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀), (1 : ℝ)) s :=
      hderiv_H.prodMk (hasDerivAt_id' s)
    have hres := HasFDerivAt.comp_hasDerivAt (f := fun τ => (e₄ (H i ((τ - c) / ε) θ), τ)) s hψ_hd hpair
    exact hres
  have hev_curve : (fun τ => e (Ψ (H i ((τ - c) / ε) θ, τ))) =ᶠ[𝓝 s]
      fun τ => ψ_loc (e₄ (H i ((τ - c) / ε) θ), τ) := by
    have hcont : ContinuousAt (fun τ => H i ((τ - c) / ε) θ) s :=
      (hH_sm i).continuous.continuousAt.comp
        ((((continuous_id.sub continuous_const).div_const ε).continuousAt).prodMk continuousAt_const)
    filter_upwards [hcont.preimage_mem_nhds (e₄.open_source.mem_nhds hy₀_src)] with τ hτ
    dsimp only [ψ_loc]; rw [e₄.left_inv hτ]
  have hcomb' := hcomb.congr_of_eventuallyEq hev_curve
  -- Identify `fderiv ψ_loc (e₄ y₀, s) (ε⁻¹ • v₄, 1)` with `(X.lieDeriv F x₀)⁻¹ • chartVec e X_tw.toFun (e x₀)`!
  refine hcomb'.congr_deriv ?_
  have hsplit : fderiv ℝ ψ_loc (e₄ y₀, s) (ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀), (1 : ℝ)) =
      ε⁻¹ • fderiv ℝ ψ_loc (e₄ y₀, s) (chartVec e₄ (V i t₀).toFun (e₄ y₀), 0) +
      fderiv ℝ ψ_loc (e₄ y₀, s) (0, 1) := by
    rw [show (ε⁻¹ • chartVec e₄ (V i t₀).toFun (e₄ y₀), (1 : ℝ)) =
        ε⁻¹ • (chartVec e₄ (V i t₀).toFun (e₄ y₀), (0 : ℝ)) + (0, (1 : ℝ)) by
          ext <;> simp, map_add, map_smul]
  rw [hsplit, hderiv_s]
  -- Compare `chartVec e X_tw.toFun (e x₀)` on `t₀ ∈ [1/16, 15/16]` vs outside!
  by_cases ht₀_in : t₀ ∈ Set.Icc (1 / 16 : ℝ) (15 / 16 : ℝ)
  · have hx₀_Γ : x₀ ∈ Γ i := by
      let kθ : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (kθ : ℝ) * (2 * Real.pi)
      have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
      have hθ'_mem : θ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
        have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
      have hper_k : ∀ k : ℤ, H i t₀ (θ - (k : ℝ) * (2 * Real.pi)) = H i t₀ θ := fun k => by
        induction k using Int.induction_on with
        | zero => simp
        | succ n ih =>
          have h1 : θ - ((n : ℤ) + 1 : ℤ) * (2 * Real.pi) + 2 * Real.pi = θ - (n : ℤ) * (2 * Real.pi) := by push_cast; ring
          rw [← hH_per i t₀, h1, ih]
        | pred n ih =>
          have h1 : θ - ((n : ℤ) * -1 - 1 : ℤ) * (2 * Real.pi) = (θ - ((n : ℤ) * -1 : ℤ) * (2 * Real.pi)) + 2 * Real.pi := by push_cast; ring
          have h2 : (-(n : ℤ) - 1 : ℤ) = (n : ℤ) * -1 - 1 := by ring
          have h3 : (-(n : ℤ) : ℤ) = (n : ℤ) * -1 := by ring
          rw [h2, h1, hH_per i t₀, ← h3, ih]
      refine ⟨(t₀, θ'), ⟨ht₀_in, hθ'_mem⟩, ?_⟩
      change Ψ (H i t₀ θ', c + ε * t₀) = Ψ (H i t₀ θ, s)
      rw [hper_k kθ, show c + ε * t₀ = s by dsimp [t₀]; field_simp [hε.ne']; ring]
    have hx₀_Ω : x₀ ∈ Ω i := hΓ_sub_Ω i hx₀_Γ
    have hχ_val : χ i x₀ = 1 := hχ1 i x₀ (hΓ_Wb i hx₀_Γ)
    have hcv_Xtw : chartVec e X_tw.toFun (e x₀) = chartVec e X.toFun (e x₀) + chartVec e (Y i).toFun (e x₀) := by
      unfold chartVec tangentSpaceCastModel
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) (Xtw_fun (e.symm (e x₀))) =
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) (X.toFun (e.symm (e x₀))) +
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) ((Y i).toFun (e.symm (e x₀)))
      rw [e.left_inv hsrc, hXtw_on_Ω i x₀ hx₀_Ω, map_add]
    have hcv_Yi : chartVec e (Y i).toFun (e x₀) =
        (X.lieDeriv F x₀ / ε) • fderiv ℝ ψ_loc (e₄ y₀, s) (chartVec e₄ (V i t₀).toFun (e₄ y₀), 0) := by
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) ((Y i).toFun (e.symm (e x₀))) = _
      rw [e.left_inv hsrc, hY_eq i x₀ hx₀_U, hχ_val, one_mul, hinv_x₀.1, hinv_x₀.2, map_smul]
      congr 1
      let v := (V i t₀).toFun y₀
      have hdiff_Ψy : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, s)) y₀ :=
        ((hΨ_sm.contMDiffAt ((isOpen_univ.prod isOpen_Ioo).mem_nhds ⟨trivial, hs⟩)).comp y₀
          (contMDiffAt_id.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
      have hdiff_e : MDifferentiableAt (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (Ψ (y₀, s)) :=
        ((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).mdifferentiableAt (by simp)
      have hstep1 : mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e x₀
          (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => Ψ (y, s)) y₀ v) =
          mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (e ∘ fun y => Ψ (y, s)) y₀ v := by
        have hcomp := mfderiv_comp y₀ hdiff_e hdiff_Ψy
        exact (congrArg (fun L => L v) hcomp).symm
      rw [hstep1]
      have hev_f : (e ∘ fun y => Ψ (y, s)) =ᶠ[𝓝 y₀] (fun y => ψ_loc (e₄ y, s)) := by
        filter_upwards [e₄.open_source.mem_nhds hy₀_src] with y hy
        change e (Ψ (y, s)) = e (Ψ (e₄.symm (e₄ y), s)); rw [e₄.left_inv hy]
      rw [hev_f.mfderiv_eq]
      change mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun y => ψ_loc (e₄ y, s)) y₀ v = _
      have hdiff_e₄ : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ y₀ :=
        ((contMDiffOn_of_mem_maximalAtlas he₄_ma).contMDiffAt (e₄.open_source.mem_nhds hy₀_src)).mdifferentiableAt (by simp)
      have hdiff_slice : MDifferentiableAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun u : Euc4 => ψ_loc (u, s)) (e₄ y₀) :=
        (DifferentiableAt.comp (g := ψ_loc) (f := fun u : Euc4 => (u, s)) (e₄ y₀)
          hψloc_diff (differentiableAt_id.prodMk (differentiableAt_const _))).mdifferentiableAt
      have hcomp2 := congrArg (fun L => L v) (mfderiv_comp y₀ hdiff_slice hdiff_e₄)
      dsimp only [Function.comp_def] at hcomp2
      rw [hcomp2]
      have hfd_slice : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc5)) (fun u : Euc4 => ψ_loc (u, s)) (e₄ y₀) =
          (fderiv ℝ ψ_loc (e₄ y₀, s)).comp (ContinuousLinearMap.inl ℝ Euc4 ℝ) := by
        have hinl : HasFDerivAt (fun u : Euc4 => (u, s)) (ContinuousLinearMap.inl ℝ Euc4 ℝ) (e₄ y₀) := by
          have h1 := (hasFDerivAt_id (𝕜 := ℝ) (e₄ y₀)).prodMk (hasFDerivAt_const (𝕜 := ℝ) s (e₄ y₀))
          have heq : (ContinuousLinearMap.id ℝ Euc4).prod (0 : Euc4 →L[ℝ] ℝ) = ContinuousLinearMap.inl ℝ Euc4 ℝ := by
            ext u <;> simp
          rwa [heq] at h1
        have hcompF : HasFDerivAt (fun u : Euc4 => ψ_loc (u, s))
            ((fderiv ℝ ψ_loc (e₄ y₀, s)).comp (ContinuousLinearMap.inl ℝ Euc4 ℝ)) (e₄ y₀) :=
          HasFDerivAt.comp (g := ψ_loc) (f := fun u : Euc4 => (u, s)) (e₄ y₀) hψloc_diff.hasFDerivAt hinl
        exact (HasFDerivAt.hasMFDerivAt hcompF).mfderiv
      rw [hfd_slice]
      change fderiv ℝ ψ_loc (e₄ y₀, s) (mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ y₀ v, 0) = _
      have hcv4 : mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ y₀ v = chartVec e₄ (V i t₀).toFun (e₄ y₀) := by
        unfold chartVec tangentSpaceCastModel; rw [e₄.left_inv hy₀_src]; rfl
      rw [hcv4]
    rw [hcv_Xtw, hcv_Yi, smul_add, smul_smul, show (X.lieDeriv F x₀)⁻¹ * (X.lieDeriv F x₀ / ε) = ε⁻¹ by
      field_simp [hXpos.ne', hε.ne'], add_comm]
  · -- Outside `t₀ ∈ [1/16, 15/16]`: `V j t₀ = 0` for EVERY `j`, so `Y j x₀ = 0` for EVERY `j`!
    have ht₀_notIoo : t₀ ∉ Set.Ioo (1 / 16 : ℝ) (15 / 16 : ℝ) := fun h => ht₀_in ⟨h.1.le, h.2.le⟩
    have hVi0 : chartVec e₄ (V i t₀).toFun (e₄ y₀) = 0 := by
      unfold chartVec tangentSpaceCastModel
      change mfderiv (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) e₄ (e₄.symm (e₄ y₀)) ((V i t₀).toFun (e₄.symm (e₄ y₀))) = 0
      rw [e₄.left_inv hy₀_src, hV_t0 i t₀ y₀ ht₀_notIoo, map_zero]
    have hXtw_eq_X : Xtw_fun x₀ = X.toFun x₀ := by
      dsimp only [Xtw_fun]
      have h0 : ∀ j, (Y j).toFun x₀ = 0 := fun j => hY_t0 j x₀ (by rw [hinv_x₀.2]; exact ht₀_notIoo)
      simp [h0]
    have hcv_Xtw : chartVec e X_tw.toFun (e x₀) = chartVec e X.toFun (e x₀) := by
      unfold chartVec tangentSpaceCastModel
      change mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) (Xtw_fun (e.symm (e x₀))) =
        mfderiv (𝓘(ℝ, Euc5)) (𝓘(ℝ, Euc5)) e (e.symm (e x₀)) (X.toFun (e.symm (e x₀)))
      rw [e.left_inv hsrc, hXtw_eq_X]
    rw [hVi0, hcv_Xtw]; simp only [Prod.mk_zero_zero, map_zero, smul_zero, zero_add]; rfl

end Part3SimultaneousCollarTwist5D

end Poincare4DModern.Outer
