-- Close6 snapshot of Poincare4DModern/Outer/BKKPR20_Step1_SwarmTrade01B_SmoothCircle4D.lean (sha256 05548a8f9abb41eb64dcee56058daecd5a5c9a4ee232ccf53eeb582fc89685cd), taken 2026-12-06T10:04Z.
-- Copied (not imported) to avoid build races with the live SwarmTrade lane; only the
-- namespace (Poincare4DModern.Outer -> Poincare4DModern.Outer.Close6) and module names
-- (BKKPR20_Step1_SwarmTrade* -> BKKPR20_Step1_Close6_*) were changed.
-- Maintained by the Close6 worker that owns Accept/Close6_Step1B.lean; this is a stable,
-- import-safe snapshot: please do not edit (add new Close6_* files instead).
import Poincare4DModern.Outer.BKKPR20_Step1_HandleTradingCircleEmb5D
import Poincare4DModern.DiffTop.Smooth4DApproximation
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Step 1B Swarm Trade 01B — Smooth Embedded Circle Completion in 4-Manifolds

Upgrades a smooth embedded arc `γ_arc` on `(-2*δ₀, 2*δ₀)` together with a continuous return
path `β` inside an open subset `O ⊆ M4` into a `C^∞` `2π`-periodic **embedded** circle `γ`
in `M4` that:
1. agrees **identically** with `γ_arc` on `[-δ_keep, δ_keep]` (with `0 < δ_keep ≤ δ₀ / 2`),
2. stays inside `O` on `[δ_keep, 2π - δ_keep]`,
3. is immersed and globally injective on `[0, 2π)`, and
4. avoids any finite family of smooth `2π`-periodic circles `C : Fin m → ℝ → M4` disjoint
   from `γ_arc '' [-δ₀, δ₀]`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer.Close6

open Set Metric Topology Filter Function MeasureTheory unitInterval
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-! ## Helper: 1D Periodic Chart Perturbation Wrapper -/

section CirclePerturb1D

variable {M4 : Type} [MetricSpace M4] [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4]

/-- Wrapper around `exists_periodic_chart_perturb_family_4d` for a single smooth `2π`-periodic
circle `γ : ℝ → M4` perturbed by `ψ θ • v` in chart `e`. -/
private lemma exists_periodic_circle_perturb_4d
    {γ : ℝ → M4}
    (hγ_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ)
    (hγ_per : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    {e : OpenPartialHomeomorph M4 Euc4}
    (he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
    {θ₀ δ_θ : ℝ} (hδ_pos : 0 < δ_θ) (hδ_lt : δ_θ < Real.pi)
    (hsrc_box : ∀ θ ∈ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ), γ θ ∈ e.source)
    {ψ : ℝ → ℝ}
    (hψ_sm : ContDiff ℝ ∞ ψ)
    (hψ_per : ∀ θ, ψ (θ + 2 * Real.pi) = ψ θ)
    (hψ_supp : ∀ θ, (∀ k : ℤ, δ_θ ≤ |θ - θ₀ - (k : ℝ) * (2 * Real.pi)|) → ψ θ = 0) :
    ∃ (ε_v : ℝ) (γv : Euc4 → ℝ → M4),
      0 < ε_v ∧
      (∀ θ, γv 0 θ = γ θ) ∧
      (∀ v, ‖v‖ < ε_v → ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (γv v)) ∧
      (∀ v θ, γv v (θ + 2 * Real.pi) = γv v θ) ∧
      (∀ v θ, ψ θ = 0 → γv v θ = γ θ) ∧
      (∀ v, ‖v‖ < ε_v → ∀ θ ∈ Set.Icc (θ₀ - δ_θ) (θ₀ + δ_θ),
        γv v θ ∈ e.source ∧ e (γv v θ) = e (γ θ) + ψ θ • v) ∧
      ContinuousOn (fun p : Euc4 × ℝ => γv p.1 p.2) (Metric.ball (0 : Euc4) ε_v ×ˢ Set.univ) ∧
      (∀ (ch : OpenPartialHomeomorph M4 Euc4), ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 →
        ∀ (K : Set ℝ), IsCompact K → (∀ θ ∈ K, γ θ ∈ ch.source) →
          ∃ ε_ch > 0, ε_ch ≤ ε_v ∧
            (∀ v, ‖v‖ < ε_ch → ∀ θ ∈ K, γv v θ ∈ ch.source) ∧
            ContinuousOn (fun p : Euc4 × ℝ => deriv (ch ∘ γv p.1) p.2)
              (Metric.ball (0 : Euc4) ε_ch ×ˢ K)) := by
  let H : ℝ → ℝ → M4 := fun _ θ => γ θ
  have hH_sm : ContMDiff (𝓘(ℝ, ℝ).prod (𝓘(ℝ, ℝ))) (𝓘(ℝ, Euc4)) ∞ (Function.uncurry H) :=
    hγ_sm.comp contMDiff_snd
  let φ : ℝ → ℝ → ℝ := fun t θ => bump1D 0 1 1 t * ψ θ
  have hφ_sm : ContDiff ℝ ∞ (Function.uncurry φ) :=
    ((contDiff_bump1D 0 1 1).comp contDiff_fst).mul (hψ_sm.comp contDiff_snd)
  have hφ_per : ∀ t θ, φ t (θ + 2 * Real.pi) = φ t θ := fun t θ => by
    dsimp only [φ]; rw [hψ_per θ]
  have hφ_supp : ∀ t θ, (t ∉ Set.Ioo (-1 : ℝ) 2 ∨ ∀ k : ℤ, δ_θ ≤ |θ - θ₀ - (k : ℝ) * (2 * Real.pi)|) →
      φ t θ = 0 := by
    intro t θ h
    dsimp only [φ]
    rcases h with ht | hθ
    · rw [bump1D_zero zero_lt_one (by rw [show (0 : ℝ) - 1 = -1 by norm_num, show (1 : ℝ) + 1 = 2 by norm_num]; exact ht), zero_mul]
    · rw [hψ_supp θ hθ, mul_zero]
  obtain ⟨ε_v, Hv, hε_pos, hHv0, hHv_sm, hHv_per, hHv_zero, hHv_chart, hHv_cont, hHv_c1⟩ :=
    exists_periodic_chart_perturb_family_4d hH_sm (fun _ => hγ_per) he_ma
      (show (-1 : ℝ) < 2 by norm_num) hδ_pos hδ_lt (fun _ _ θ hθ => hsrc_box θ hθ)
      hφ_sm hφ_per hφ_supp
  have hb0 : bump1D 0 1 1 0 = 1 := bump1D_one zero_lt_one ⟨le_rfl, zero_le_one⟩
  refine ⟨ε_v, fun v θ => Hv v 0 θ, hε_pos, fun θ => hHv0 0 θ,
    fun v hv => (hHv_sm v hv).comp (contMDiff_const.prodMk contMDiff_id),
    fun v θ => hHv_per v 0 θ,
    fun v θ hψ0 => hHv_zero v 0 θ (by dsimp only [φ]; rw [hψ0, mul_zero]),
    fun v hv θ hθ => ?_,
    ?_, ?_⟩
  · have hc := hHv_chart v hv 0 ⟨by norm_num, by norm_num⟩ θ hθ
    refine ⟨hc.1, ?_⟩
    simpa only [H, φ, hb0, one_mul] using hc.2
  · exact hHv_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, trivial⟩)
  · intro ch hch K hK hKsrc
    let K2 : Set (ℝ × ℝ) := ({(0 : ℝ)} : Set ℝ) ×ˢ K
    obtain ⟨ε_ch, hεch_pos, hεch_le, hεch_src, hεch_cont⟩ :=
      hHv_c1 ch hch K2 (isCompact_singleton.prod hK) (fun q hq => hKsrc q.2 hq.2)
    refine ⟨ε_ch, hεch_pos, hεch_le, fun v hv θ hθ => hεch_src v hv (0, θ) ⟨rfl, hθ⟩, ?_⟩
    exact hεch_cont.comp (continuous_fst.prodMk (continuous_const.prodMk continuous_snd)).continuousOn
      (fun p hp => ⟨hp.1, ⟨rfl, hp.2⟩⟩)

/-- Compact positive lower bound in `v` for a continuous function on `ball 0 ε ×ˢ K` (`K ⊆ ℝ` compact). -/
private lemma exists_ball_pos_1d {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {g : Euc4 × ℝ → ℝ} (hg_cont : ContinuousOn g (Metric.ball (0 : Euc4) ε ×ˢ K))
    (hg_pos : ∀ θ ∈ K, 0 < g (0, θ)) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ v : Euc4, ‖v‖ < ε' → ∀ θ ∈ K, 0 < g (v, θ) := by
  let g2 : Euc4 × ℝ × ℝ → ℝ := fun p => g (p.1, p.2.2)
  have hg2_cont : ContinuousOn g2 (Metric.ball (0 : Euc4) ε ×ˢ (({(0 : ℝ)} : Set ℝ) ×ˢ K)) :=
    hg_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
      fun p hp => ⟨hp.1, hp.2.2⟩
  obtain ⟨ε', hε', hε'le, hval⟩ :=
    exists_ball_pos_of_compact_pos (isCompact_singleton.prod hK) hε hg2_cont (fun q hq => hg_pos q.2 hq.2)
  exact ⟨ε', hε', hε'le, fun v hv θ hθ => hval v hv (0, θ) ⟨rfl, hθ⟩⟩

omit [ChartedSpace Euc4 M4] [IsManifold (𝓘(ℝ, Euc4)) ∞ M4] in
/-- Compact open containment in `v`: if `γv 0 '' K ⊆ O` (`K` compact, `O` open), then `γv v '' K ⊆ O`
for all sufficiently small `v`. -/
private lemma exists_ball_mem_open_1d {K : Set ℝ} (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε)
    {O : Set M4} (hO : IsOpen O) {γv : Euc4 → ℝ → M4}
    (hcont : ContinuousOn (fun p : Euc4 × ℝ => γv p.1 p.2) (Metric.ball (0 : Euc4) ε ×ˢ Set.univ))
    (h0 : ∀ θ ∈ K, γv 0 θ ∈ O) :
    ∃ ε' > 0, ε' ≤ ε ∧ ∀ v : Euc4, ‖v‖ < ε' → ∀ θ ∈ K, γv v θ ∈ O := by
  have hO_pre : IsOpen ((Metric.ball (0 : Euc4) ε ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ => γv p.1 p.2) ⁻¹' O) :=
    hcont.isOpen_inter_preimage (Metric.isOpen_ball.prod isOpen_univ) hO
  have hslice : ({(0 : Euc4)} : Set Euc4) ×ˢ K ⊆
      (Metric.ball (0 : Euc4) ε ×ˢ Set.univ) ∩ (fun p : Euc4 × ℝ => γv p.1 p.2) ⁻¹' O := by
    rintro ⟨v, θ⟩ ⟨hv, hθ⟩
    have hv0 : v = 0 := hv; subst hv0
    exact ⟨⟨Metric.mem_ball_self hε, trivial⟩, h0 θ hθ⟩
  obtain ⟨U₁, U₂, hU₁, _, h0U₁, hKU₂, hsub⟩ :=
    generalized_tube_lemma isCompact_singleton hK hO_pre hslice
  obtain ⟨r, hr_pos, hr_sub⟩ := Metric.isOpen_iff.mp hU₁ 0 (h0U₁ rfl)
  refine ⟨min r ε, lt_min hr_pos hε, min_le_right _ _, fun v hv θ hθ => ?_⟩
  have hvU : v ∈ U₁ := hr_sub (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_left _ _))
  exact (hsub (show (v, θ) ∈ U₁ ×ˢ U₂ from ⟨hvU, hKU₂ hθ⟩)).2

/-- Periodicity shift helper: `γ (θ - k * 2π) = γ θ`. -/
private lemma circle_per_shift {α : Type*} {γ : ℝ → α} (hper : ∀ θ, γ (θ + 2 * Real.pi) = γ θ)
    (θ : ℝ) (k : ℤ) : γ (θ - (k : ℝ) * (2 * Real.pi)) = γ θ :=
  periodic_eq_of_cos_sin_eq hper
    (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.cos_add_int_mul_two_pi])
    (by rw [show θ - (k : ℝ) * (2 * Real.pi) = θ + ((-k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring,
          Real.sin_add_int_mul_two_pi])

/-- Step 1.1: Glue a smooth arc `γ_arc` on `(-2*δ₀, 2*δ₀)` with a continuous path `β` in `O`
into a globally `C^∞` `2π`-periodic loop `γ₀` agreeing with `γ_arc` on `[-3*δ₀/4, 3*δ₀/4]` and
staying in `O` on `[5*δ₀/8, 2*π - 5*δ₀/8]`. -/
private lemma exists_smooth_periodic_loop_of_arc_and_path_4d
    {O : Set M4} (hO : IsOpen O)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    {γ_arc : ℝ → M4}
    (harc_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_arc (Set.Ioo (-2 * δ₀) (2 * δ₀)))
    (harc_O : ∀ s ∈ Set.Icc (-δ₀) δ₀, s ≠ 0 → γ_arc s ∈ O)
    (β : Path (γ_arc δ₀) (γ_arc (-δ₀)))
    (hβ_O : ∀ t : unitInterval, β t ∈ O) :
    ∃ γ₀ : ℝ → M4,
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₀ ∧
      (∀ θ, γ₀ (θ + 2 * Real.pi) = γ₀ θ) ∧
      (∀ θ ∈ Set.Icc (-3 * δ₀ / 4) (3 * δ₀ / 4), γ₀ θ = γ_arc θ) ∧
      (∀ θ ∈ Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8), γ₀ θ ∈ O) := by
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hL : 0 < 2 * Real.pi - 2 * δ₀ := by linarith
  let p_lin : ℝ → unitInterval := fun t =>
    ⟨min 1 (max 0 ((t - δ₀) / (2 * Real.pi - 2 * δ₀))),
      le_min zero_le_one (le_max_left _ _), min_le_left _ _⟩
  have hplin_cont : Continuous p_lin :=
    (continuous_const.min (continuous_const.max ((continuous_id.sub continuous_const).div_const _))).subtype_mk _
  let f_mid : ℝ → M4 := fun t =>
    if t ≤ 2 * Real.pi - δ₀ then β (p_lin t)
    else γ_arc (min δ₀ (t - 2 * Real.pi))
  let f_raw : ℝ → M4 := fun t =>
    if t ≤ δ₀ then γ_arc (max (-δ₀) t) else f_mid t
  have harc_cont : ContinuousOn γ_arc (Set.Icc (-δ₀) δ₀) :=
    harc_sm.continuousOn.mono fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hfmid_cont : Continuous f_mid := by
    refine continuous_if_le continuous_id continuous_const
      (β.continuous.comp hplin_cont).continuousOn
      (harc_cont.comp (continuous_const.min (continuous_id.sub continuous_const)).continuousOn
        fun t ht => by
          have ht' : 2 * Real.pi - δ₀ ≤ t := ht
          exact ⟨le_min (by linarith) (by linarith), min_le_left _ _⟩) ?_
    intro t ht
    have h1 : p_lin t = 1 := Subtype.ext (by
      change min 1 (max 0 ((t - δ₀) / (2 * Real.pi - 2 * δ₀))) = 1
      rw [ht, show 2 * Real.pi - δ₀ - δ₀ = 2 * Real.pi - 2 * δ₀ by ring, div_self hL.ne']
      simp)
    rw [h1, β.target, ht, show 2 * Real.pi - δ₀ - 2 * Real.pi = -δ₀ by ring, min_eq_right (by linarith)]
  have hfraw_cont : Continuous f_raw := by
    refine continuous_if_le continuous_id continuous_const ?_ hfmid_cont.continuousOn ?_
    · exact harc_cont.comp (continuous_const.max continuous_id).continuousOn fun t ht =>
        ⟨le_max_left _ _, max_le (by linarith) ht⟩
    · intro t ht
      have ht_le : t ≤ 2 * Real.pi - δ₀ := by linarith
      dsimp only [f_mid]
      simp only [ht_le, ↓reduceIte]
      rw [ht, max_eq_right (by linarith)]
      have h0 : p_lin δ₀ = 0 := Subtype.ext (by
        change min 1 (max 0 ((δ₀ - δ₀) / (2 * Real.pi - 2 * δ₀))) = 0
        simp)
      rw [h0, β.source]
  let f : Euc 1 → M4 := fun x => f_raw (x 0)
  have hf_cont : Continuous f := hfraw_cont.comp (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
  let C_comp : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8)}
  have hC_cpt : IsCompact C_comp := by
    have hEq : C_comp = (fun t : ℝ => (WithLp.toLp 2 ![t] : Euc 1)) '' Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8) := by
      ext x; constructor
      · intro hx; refine ⟨x 0, hx, ?_⟩; ext i; fin_cases i; rfl
      · rintro ⟨t, ht, rfl⟩; exact ht
    rw [hEq]
    exact isCompact_Icc.image ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by fin_cases i; exact continuous_id))
  have hfC_O : f '' C_comp ⊆ O := by
    rintro _ ⟨x, hx, rfl⟩
    dsimp only [f, f_raw, f_mid]
    split_ifs with h1 h2
    · rw [max_eq_right (by linarith [hx.1])]
      exact harc_O (x 0) ⟨by linarith [hx.1], h1⟩ (by linarith [hx.1])
    · exact hβ_O (p_lin (x 0))
    · rw [min_eq_right (by linarith [hx.2])]
      exact harc_O (x 0 - 2 * Real.pi) ⟨by linarith [h2], by linarith [hx.2]⟩ (by linarith [hx.2])
  let V₀ : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Ioo (-δ₀) δ₀ ∪ Set.Ioo (2 * Real.pi - δ₀) (2 * Real.pi + δ₀)}
  let A : Set (Euc 1) := {x : Euc 1 | x 0 ∈ Set.Icc (-3 * δ₀ / 4) (3 * δ₀ / 4) ∪ Set.Icc (2 * Real.pi - 3 * δ₀ / 4) (2 * Real.pi + 3 * δ₀ / 4)}
  have hV₀_open : IsOpen V₀ :=
    (isOpen_Ioo.union isOpen_Ioo).preimage (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
  have hA_closed : IsClosed A :=
    (isClosed_Icc.union isClosed_Icc).preimage (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
  have hAV₀ : A ⊆ V₀ := by
    rintro x (hx | hx)
    · exact Or.inl ⟨by linarith [hx.1], by linarith [hx.2]⟩
    · exact Or.inr ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hfV₀ : ContMDiffOn (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ f V₀ := by
    intro x₀ hx₀
    have hproj : ContMDiff (𝓘(ℝ, Euc 1)) 𝓘(ℝ, ℝ) ∞ (fun x : Euc 1 => x 0) :=
      (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).contDiff.contMDiff
    rcases hx₀ with hx₀ | hx₀
    · have hopen1 : IsOpen {x : Euc 1 | x 0 ∈ Set.Ioo (-δ₀) δ₀} :=
        isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
      have hev : f =ᶠ[𝓝 x₀] fun x => γ_arc (x 0) := by
        filter_upwards [hopen1.mem_nhds hx₀] with x hx
        dsimp only [f, f_raw]
        simp only [hx.2.le, ↓reduceIte, max_eq_right hx.1.le]
      have hsm : ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun x : Euc 1 => γ_arc (x 0)) x₀ :=
        (harc_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩)).comp x₀ (hproj x₀)
      exact (hsm.congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hopen2 : IsOpen {x : Euc 1 | x 0 ∈ Set.Ioo (2 * Real.pi - δ₀) (2 * Real.pi + δ₀)} :=
        isOpen_Ioo.preimage (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).continuous
      have hev : f =ᶠ[𝓝 x₀] fun x => γ_arc (x 0 - 2 * Real.pi) := by
        filter_upwards [hopen2.mem_nhds hx₀] with x hx
        dsimp only [f, f_raw, f_mid]
        have hn1 : ¬ x 0 ≤ δ₀ := by linarith [hx.1]
        have hn2 : ¬ x 0 ≤ 2 * Real.pi - δ₀ := by linarith [hx.1]
        simp only [hn1, hn2, ↓reduceIte, min_eq_right (by linarith [hx.2] : x 0 - 2 * Real.pi ≤ δ₀)]
      have hsm : ContMDiffAt (𝓘(ℝ, Euc 1)) (𝓘(ℝ, Euc4)) ∞ (fun x : Euc 1 => γ_arc (x 0 - 2 * Real.pi)) x₀ :=
        (harc_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hx₀.1], by linarith [hx₀.2]⟩)).comp x₀
          ((hproj.sub contMDiff_const) x₀)
      exact (hsm.congr_of_eventuallyEq hev).contMDiffWithinAt
  obtain ⟨g, V, hV_open, hCV, hV₀V, _, hg_sm, hg_A, hg_O, _⟩ :=
    exists_rel_smooth_approx_manifold hf_cont hC_cpt hO hfC_O hA_closed hV₀_open hAV₀ hfV₀ zero_lt_one
  let emb1 : ℝ → Euc 1 := fun t => WithLp.toLp 2 ![t]
  have hemb1_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc 1)) ∞ emb1 := by
    have hcd : ContDiff ℝ ∞ emb1 :=
      (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 1 => ℝ)).symm.contDiff.comp
        (contDiff_pi.mpr fun i => by fin_cases i; exact contDiff_id)
    exact hcd.contMDiff
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let wrap : ℝ → ℝ := fun θ => θ - (⌊θ / (2 * Real.pi)⌋ : ℝ) * (2 * Real.pi)
  have hwrap_mem : ∀ θ, wrap θ ∈ Set.Ico (0 : ℝ) (2 * Real.pi) := fun θ => by
    have h1 := Int.floor_le (θ / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
    rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
    exact ⟨by dsimp [wrap]; linarith, by dsimp [wrap]; linarith⟩
  have hwrap_per : ∀ θ, wrap (θ + 2 * Real.pi) = wrap θ := fun θ => by
    dsimp only [wrap]
    have hdiv : (θ + 2 * Real.pi) / (2 * Real.pi) = θ / (2 * Real.pi) + 1 := by
      field_simp [h2pi_pos.ne']
    rw [hdiv, Int.floor_add_one]; push_cast; ring
  have hg_left : ∀ t ∈ Set.Icc (-3 * δ₀ / 4) (3 * δ₀ / 4), g (emb1 t) = γ_arc t := fun t ht => by
    have hmem : emb1 t ∈ A := Or.inl ht
    rw [hg_A (emb1 t) hmem]
    dsimp only [f, f_raw, emb1]
    change (if t ≤ δ₀ then γ_arc (max (-δ₀) t) else _) = γ_arc t
    have hle : t ≤ δ₀ := by linarith [ht.2]
    simp only [hle, ↓reduceIte, max_eq_right (by linarith [ht.1] : -δ₀ ≤ t)]
  have hg_right : ∀ t ∈ Set.Icc (2 * Real.pi - 3 * δ₀ / 4) (2 * Real.pi + 3 * δ₀ / 4),
      g (emb1 t) = γ_arc (t - 2 * Real.pi) := fun t ht => by
    have hmem : emb1 t ∈ A := Or.inr ht
    rw [hg_A (emb1 t) hmem]
    dsimp only [f, f_raw, f_mid, emb1]
    change (if t ≤ δ₀ then _ else if t ≤ 2 * Real.pi - δ₀ then _ else γ_arc (min δ₀ (t - 2 * Real.pi))) = _
    have hn1 : ¬ t ≤ δ₀ := by linarith [ht.1]
    have hn2 : ¬ t ≤ 2 * Real.pi - δ₀ := by linarith [ht.1]
    simp only [hn1, hn2, ↓reduceIte, min_eq_right (by linarith [ht.2] : t - 2 * Real.pi ≤ δ₀)]
  let γ₀ : ℝ → M4 := fun θ => g (emb1 (wrap θ))
  have hγ₀_per : ∀ θ, γ₀ (θ + 2 * Real.pi) = γ₀ θ := fun θ => by
    dsimp only [γ₀]; rw [hwrap_per θ]
  have hγ₀_arc : ∀ θ ∈ Set.Icc (-3 * δ₀ / 4) (3 * δ₀ / 4), γ₀ θ = γ_arc θ := by
    intro θ hθ
    by_cases hnn : 0 ≤ θ
    · have hw : wrap θ = θ := by
        have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; exact div_nonneg hnn h2pi_pos.le,
            by push_cast; rw [div_lt_iff₀ h2pi_pos]; linarith [hθ.2]⟩
        simp [wrap, hfl]
      dsimp only [γ₀]; rw [hw]; exact hg_left θ hθ
    · push Not at hnn
      have hw : wrap θ = θ + 2 * Real.pi := by
        have hfl : ⌊θ / (2 * Real.pi)⌋ = -1 :=
          Int.floor_eq_iff.mpr ⟨by push_cast; rw [le_div_iff₀ h2pi_pos]; linarith [hθ.1],
            by push_cast; rw [div_lt_iff₀ h2pi_pos]; linarith⟩
        dsimp [wrap]; rw [hfl]; push_cast; ring
      dsimp only [γ₀]; rw [hw]
      have h1 := hg_right (θ + 2 * Real.pi) ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
      simpa using h1
  have hγ₀_O : ∀ θ ∈ Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8), γ₀ θ ∈ O := by
    intro θ hθ
    have hw : wrap θ = θ := by
      have hfl : ⌊θ / (2 * Real.pi)⌋ = 0 :=
        Int.floor_eq_iff.mpr ⟨by push_cast; exact div_nonneg (by linarith [hθ.1]) h2pi_pos.le,
          by push_cast; rw [div_lt_iff₀ h2pi_pos]; linarith [hθ.2]⟩
      simp [wrap, hfl]
    dsimp only [γ₀]; rw [hw]
    exact hg_O (emb1 θ) hθ
  have hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₀ := by
    intro θ₀
    let k : ℤ := ⌊θ₀ / (2 * Real.pi)⌋
    let t₀ : ℝ := wrap θ₀
    have ht₀ := hwrap_mem θ₀
    by_cases hmid : t₀ ∈ Set.Ioo (δ₀ / 2) (2 * Real.pi - δ₀ / 2)
    · have hθ₀_in : θ₀ ∈ Set.Ioo ((k : ℝ) * (2 * Real.pi)) (((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
        constructor
        · have : 0 < t₀ := by linarith [hmid.1]
          dsimp [t₀, wrap] at this; linarith
        · have : t₀ < 2 * Real.pi := by linarith [hmid.2]
          dsimp [t₀, wrap] at this; push_cast; linarith
      have hev : γ₀ =ᶠ[𝓝 θ₀] fun θ => g (emb1 (θ - (k : ℝ) * (2 * Real.pi))) := by
        filter_upwards [isOpen_Ioo.mem_nhds hθ₀_in] with θ hθ
        have hfl : ⌊θ / (2 * Real.pi)⌋ = k := Int.floor_eq_iff.mpr
          ⟨(le_div_iff₀ h2pi_pos).mpr hθ.1.le, (div_lt_iff₀ h2pi_pos).mpr (by push_cast at hθ; exact hθ.2)⟩
        dsimp only [γ₀, wrap]; rw [hfl]
      have ht₀V : emb1 t₀ ∈ V := by
        by_cases hc : t₀ ∈ Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8)
        · exact hCV hc
        · apply hV₀V
          change (emb1 t₀) 0 ∈ Set.Ioo (-δ₀) δ₀ ∪ Set.Ioo (2 * Real.pi - δ₀) (2 * Real.pi + δ₀)
          have h0 : (emb1 t₀) 0 = t₀ := rfl
          rw [h0]
          by_cases h1 : t₀ < 5 * δ₀ / 8
          · exact Or.inl ⟨by linarith [hmid.1], by linarith⟩
          · have h2 : 2 * Real.pi - 5 * δ₀ / 8 < t₀ := by
              by_contra hle; exact hc ⟨not_lt.mp h1, not_lt.mp hle⟩
            exact Or.inr ⟨by linarith, by linarith [hmid.2]⟩
      have hsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (fun θ => g (emb1 (θ - (k : ℝ) * (2 * Real.pi)))) θ₀ :=
        (hg_sm.contMDiffAt (hV_open.mem_nhds ht₀V)).comp θ₀
          ((hemb1_sm.comp (contMDiff_id.sub contMDiff_const)) θ₀)
      exact hsm.congr_of_eventuallyEq hev
    · by_cases hlow : t₀ ≤ δ₀ / 2
      · have hθ₀_in : θ₀ - (k : ℝ) * (2 * Real.pi) ∈ Set.Ioo (-3 * δ₀ / 4) (3 * δ₀ / 4) :=
          ⟨by change -3 * δ₀ / 4 < t₀; linarith [ht₀.1], by change t₀ < 3 * δ₀ / 4; linarith⟩
        have hev : γ₀ =ᶠ[𝓝 θ₀] fun θ => γ_arc (θ - (k : ℝ) * (2 * Real.pi)) := by
          have hopen : IsOpen ((fun θ : ℝ => θ - (k : ℝ) * (2 * Real.pi)) ⁻¹' Set.Ioo (-3 * δ₀ / 4) (3 * δ₀ / 4)) :=
            isOpen_Ioo.preimage (continuous_id.sub continuous_const)
          filter_upwards [hopen.mem_nhds hθ₀_in] with θ hθ
          rw [← circle_per_shift hγ₀_per θ k]
          exact hγ₀_arc _ ⟨hθ.1.le, hθ.2.le⟩
        have hsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (fun θ => γ_arc (θ - (k : ℝ) * (2 * Real.pi))) θ₀ :=
          (harc_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hθ₀_in.1], by linarith [hθ₀_in.2]⟩)).comp θ₀
            ((contMDiff_id.sub contMDiff_const) θ₀)
        exact hsm.congr_of_eventuallyEq hev
      · have hhi : 2 * Real.pi - δ₀ / 2 ≤ t₀ := by
          by_contra hlt; exact hmid ⟨lt_of_not_ge hlow, lt_of_not_ge hlt⟩
        have hθ₀_in : θ₀ - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) ∈ Set.Ioo (-3 * δ₀ / 4) (3 * δ₀ / 4) := by
          have : θ₀ - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi) = t₀ - 2 * Real.pi := by dsimp [t₀, wrap]; push_cast; ring
          rw [this]; exact ⟨by linarith, by linarith [ht₀.2]⟩
        have hev : γ₀ =ᶠ[𝓝 θ₀] fun θ => γ_arc (θ - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) := by
          have hopen : IsOpen ((fun θ : ℝ => θ - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi)) ⁻¹' Set.Ioo (-3 * δ₀ / 4) (3 * δ₀ / 4)) :=
            isOpen_Ioo.preimage (continuous_id.sub continuous_const)
          filter_upwards [hopen.mem_nhds hθ₀_in] with θ hθ
          rw [← circle_per_shift hγ₀_per θ (k + 1)]
          exact hγ₀_arc _ ⟨hθ.1.le, hθ.2.le⟩
        have hsm : ContMDiffAt 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (fun θ => γ_arc (θ - ((k + 1 : ℤ) : ℝ) * (2 * Real.pi))) θ₀ :=
          (harc_sm.contMDiffAt (isOpen_Ioo.mem_nhds ⟨by linarith [hθ₀_in.1], by linarith [hθ₀_in.2]⟩)).comp θ₀
            ((contMDiff_id.sub contMDiff_const) θ₀)
        exact hsm.congr_of_eventuallyEq hev
  exact ⟨γ₀, hγ₀_sm, hγ₀_per, hγ₀_arc, hγ₀_O⟩

/-- Step 1.2: Upgrade a smooth `2π`-periodic loop `γ₀` (already immersed on `[-11*δ₀/16, 11*δ₀/16]`
and mapping `[δ₀/2, 2*π - δ₀/2]` into open `O`) to a globally immersed smooth `2π`-periodic
loop `γ₁` agreeing with `γ₀` on `[-δ₀/2, δ₀/2]` and staying in `O` on `[δ₀/2, 2*π - δ₀/2]`. -/
private lemma exists_smooth_immersed_circle_rel_arc_4d
    {O : Set M4} (hO : IsOpen O)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    {γ₀ : ℝ → M4}
    (hγ₀_sm : ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₀)
    (hγ₀_per : ∀ θ, γ₀ (θ + 2 * Real.pi) = γ₀ θ)
    (hγ₀_O : ∀ θ ∈ Set.Icc (δ₀ / 2) (2 * Real.pi - δ₀ / 2), γ₀ θ ∈ O)
    (hγ₀_imm_arc : ∀ θ ∈ Set.Icc (-11 * δ₀ / 16) (11 * δ₀ / 16),
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₀ θ ∈ e.source → deriv (e ∘ γ₀) θ ≠ 0) :
    ∃ γ₁ : ℝ → M4,
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ₁ ∧
      (∀ θ, γ₁ (θ + 2 * Real.pi) = γ₁ θ) ∧
      (∀ θ ∈ Set.Icc (-δ₀ / 2) (δ₀ / 2), γ₁ θ = γ₀ θ) ∧
      (∀ θ ∈ Set.Icc (δ₀ / 2) (2 * Real.pi - δ₀ / 2), γ₁ θ ∈ O) ∧
      (∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        γ₁ θ ∈ e.source → deriv (e ∘ γ₁) θ ≠ 0) := by
  classical
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  let K_mid : Set ℝ := Set.Icc (5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8)
  have hKmid_cpt : IsCompact K_mid := isCompact_Icc
  let K_O : Set ℝ := Set.Icc (δ₀ / 2) (2 * Real.pi - δ₀ / 2)
  have hKO_cpt : IsCompact K_O := isCompact_Icc
  let K_arc : Set ℝ := Set.Icc (-5 * δ₀ / 8) (5 * δ₀ / 8)
  have hKarc_cpt : IsCompact K_arc := isCompact_Icc
  have hloc_mid : ∀ c ∈ K_mid, ∃ r > 0, r < δ₀ / 8 ∧
      (∀ θ ∈ Set.Icc (c - r) (c + r), γ₀ θ ∈ (chartAt Euc4 (γ₀ c)).source) := by
    intro c _
    let e := chartAt Euc4 (γ₀ c)
    have hopen : IsOpen (γ₀ ⁻¹' e.source) := e.open_source.preimage hγ₀_sm.continuous
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen c (mem_chart_source Euc4 (γ₀ c))
    let r := min (ρ / 2) (δ₀ / 16)
    have hr_pos : 0 < r := lt_min (half_pos hρ) (by positivity)
    refine ⟨r, hr_pos, lt_of_le_of_lt (min_le_right _ _) (by linarith), fun θ hθ => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  choose r_m hrm_pos hrm_lt hrm_src using fun q : K_mid => hloc_mid q.1 q.2
  have hcov_mid : K_mid ⊆ ⋃ q : K_mid, Set.Ioo (q.1 - r_m q / 2) (q.1 + r_m q / 2) := fun c hc =>
    Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨by linarith [hrm_pos ⟨c, hc⟩], by linarith [hrm_pos ⟨c, hc⟩]⟩⟩
  obtain ⟨F_mid, hFmid_cov⟩ := hKmid_cpt.elim_finite_subcover
    (fun q : K_mid => Set.Ioo (q.1 - r_m q / 2) (q.1 + r_m q / 2)) (fun _ => isOpen_Ioo) hcov_mid
  have hloc_arc : ∀ c ∈ K_arc, ∃ r > 0,
      ∀ θ ∈ Set.Icc (c - r) (c + r), γ₀ θ ∈ (chartAt Euc4 (γ₀ c)).source ∧
        deriv ((chartAt Euc4 (γ₀ c)) ∘ γ₀) θ ≠ 0 := by
    intro c hc
    let e := chartAt Euc4 (γ₀ c)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hopen : IsOpen (Set.Ioo (-11 * δ₀ / 16) (11 * δ₀ / 16) ∩ γ₀ ⁻¹' e.source) :=
      isOpen_Ioo.inter (e.open_source.preimage hγ₀_sm.continuous)
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hopen c
      ⟨⟨by linarith [hc.1], by linarith [hc.2]⟩, mem_chart_source Euc4 (γ₀ c)⟩
    refine ⟨ρ / 2, half_pos hρ, fun θ hθ => ?_⟩
    have hm := hsub (show θ ∈ Metric.ball c ρ by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith [hθ.1, hθ.2])
    exact ⟨hm.2, hγ₀_imm_arc θ ⟨hm.1.1.le, hm.1.2.le⟩ e he_ma hm.2⟩
  choose r_a hra_pos hra_prop using fun q : K_arc => hloc_arc q.1 q.2
  obtain ⟨F_arc, hFarc_cov⟩ := hKarc_cpt.elim_finite_subcover
    (fun q : K_arc => Set.Ioo (q.1 - r_a q) (q.1 + r_a q)) (fun _ => isOpen_Ioo)
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨by linarith [hra_pos ⟨c, hc⟩], by linarith [hra_pos ⟨c, hc⟩]⟩⟩)
  let e_m (q : K_mid) := chartAt Euc4 (γ₀ q.1)
  let e_a (q : K_arc) := chartAt Euc4 (γ₀ q.1)
  have hem_ma (q : K_mid) : e_m q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
  have hea_ma (q : K_arc) : e_a q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
  let Box (q : K_mid) : Set ℝ := Set.Icc (q.1 - r_m q / 2) (q.1 + r_m q / 2)
  let PBox (q : K_mid) : Set ℝ := Set.Icc (q.1 - r_m q) (q.1 + r_m q)
  let ABox (q : K_arc) : Set ℝ := Set.Icc (q.1 - r_a q) (q.1 + r_a q)
  have hInd : ∀ S : Finset K_mid, S ⊆ F_mid →
      ∃ γ : ℝ → M4,
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ ∧
        (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
        (∀ θ ∈ Set.Icc (-δ₀ / 2) (δ₀ / 2), γ θ = γ₀ θ) ∧
        (∀ θ ∈ K_O, γ θ ∈ O) ∧
        (∀ q ∈ F_mid, ∀ θ ∈ PBox q, γ θ ∈ (e_m q).source) ∧
        (∀ q ∈ F_arc, ∀ θ ∈ ABox q, γ θ ∈ (e_a q).source ∧ deriv ((e_a q) ∘ γ) θ ≠ 0) ∧
        (∀ q ∈ S, ∀ θ ∈ Box q, deriv ((e_m q) ∘ γ) θ ≠ 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨γ₀, hγ₀_sm, hγ₀_per, fun _ _ => rfl, hγ₀_O,
        fun q _ θ hθ => hrm_src q θ hθ, fun q _ θ hθ => hra_prop q θ hθ, fun _ h => by simp at h⟩
    | @insert j S hj_not ih =>
      intro hjS_sub
      obtain ⟨γ, hγ_sm, hγ_per, hγ_arc, hγ_O, hγ_PBox, hγ_Farc, hγ_S⟩ :=
        ih (fun q hq => hjS_sub (Finset.mem_insert_of_mem hq))
      have hj_F : j ∈ F_mid := hjS_sub (Finset.mem_insert_self j S)
      have hrj_pos : 0 < r_m j := hrm_pos j
      have hrj_lt : r_m j < δ₀ / 8 := hrm_lt j
      have hrj_pi : r_m j < Real.pi := by linarith
      obtain ⟨ε_v, γv, hεv_pos, hγv0, hγv_sm, hγv_per, hγv_zero, hγv_chart, hγv_cont, hγv_c1⟩ :=
        exists_periodic_circle_perturb_4d hγ_sm hγ_per (hem_ma j) hrj_pos hrj_pi
          (hγ_PBox j hj_F) (contDiff_perSinBump j.1 (r_m j)) (perSinBump_periodic j.1 (r_m j))
          (fun θ hfar => perSinBump_zero_of_dist_ge hrj_pos hrj_pi hfar)
      have hfix_arc : ∀ v, ∀ θ ∈ Set.Icc (-δ₀ / 2) (δ₀ / 2), γv v θ = γ₀ θ := by
        intro v θ hθ
        rw [hγv_zero v θ (perSinBump_zero_of_dist_ge hrj_pos hrj_pi fun k => ?_), hγ_arc θ hθ]
        by_cases hk0 : k = 0
        · subst hk0; simp; rw [abs_of_neg (by linarith [j.2.1, hθ.2])]; linarith [j.2.1, hθ.2]
        · by_cases hkm1 : k = -1
          · subst hkm1; push_cast
            rw [abs_of_pos (by linarith [j.2.2, hθ.1])]; linarith [j.2.2, hθ.1]
          · by_cases hkpos : 1 ≤ k
            · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
              rw [abs_of_neg (by nlinarith [j.2.1, hθ.2])]; nlinarith [j.2.1, hθ.2]
            · have hkle : k ≤ -2 := by omega
              have hkR : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hkle
              rw [abs_of_pos (by nlinarith [j.2.2, hθ.1])]; nlinarith [j.2.2, hθ.1]
      obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_O⟩ :=
        exists_ball_mem_open_1d hKO_cpt hεv_pos hO hγv_cont (fun θ hθ => by rw [hγv0]; exact hγ_O θ hθ)
      have hε_PBox : ∃ ε₂ > 0, ε₂ ≤ ε₁ ∧ ∀ v, ‖v‖ < ε₂ → ∀ q ∈ F_mid, ∀ θ ∈ PBox q, γv v θ ∈ (e_m q).source := by
        have h1 : ∀ q : {q // q ∈ F_mid}, ∃ e > 0, e ≤ ε₁ ∧ ∀ v, ‖v‖ < e → ∀ θ ∈ PBox q.1, γv v θ ∈ (e_m q.1).source :=
          fun q => exists_ball_mem_open_1d isCompact_Icc hε₁_pos (e_m q.1).open_source
            (hγv_cont.mono (Set.prod_mono (Metric.ball_subset_ball hε₁_le) Subset.rfl))
            (fun θ hθ => by rw [hγv0]; exact hγ_PBox q.1 q.2 θ hθ)
        choose eq heq_pos heq_le heq_prop using h1
        by_cases hne : F_mid.attach.Nonempty
        · refine ⟨min ε₁ (F_mid.attach.inf' hne eq), lt_min hε₁_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
            min_le_left _ _, fun v hv q hq => heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₁, hε₁_pos, le_rfl, fun _ _ q hq => by
            have : (⟨q, hq⟩ : {q // q ∈ F_mid}) ∈ F_mid.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₂, hε₂_pos, hε₂_le, hε₂_PBox⟩ := hε_PBox
      have hε_Farc : ∃ ε₃ > 0, ε₃ ≤ ε₂ ∧ ∀ v, ‖v‖ < ε₃ → ∀ q ∈ F_arc, ∀ θ ∈ ABox q,
          γv v θ ∈ (e_a q).source ∧ deriv ((e_a q) ∘ γv v) θ ≠ 0 := by
        have h1 : ∀ q : {q // q ∈ F_arc}, ∃ e > 0, e ≤ ε₂ ∧ ∀ v, ‖v‖ < e → ∀ θ ∈ ABox q.1,
            γv v θ ∈ (e_a q.1).source ∧ deriv ((e_a q.1) ∘ γv v) θ ≠ 0 := fun q => by
          obtain ⟨ec, hec_pos, hec_le, hec_src, hec_cont⟩ :=
            hγv_c1 (e_a q.1) (hea_ma q.1) (ABox q.1) isCompact_Icc (fun θ hθ => (hγ_Farc q.1 q.2 θ hθ).1)
          obtain ⟨ed, hed_pos, hed_le, hed_pos_val⟩ :=
            exists_ball_pos_1d isCompact_Icc hec_pos (continuous_norm.comp_continuousOn hec_cont)
              (fun θ hθ => by
                change 0 < ‖deriv ((e_a q.1) ∘ γv 0) θ‖
                have hEq : (e_a q.1) ∘ γv 0 = (e_a q.1) ∘ γ := funext fun s => by simp [hγv0]
                rw [hEq]; exact norm_pos_iff.mpr (hγ_Farc q.1 q.2 θ hθ).2)
          refine ⟨min ed ε₂, lt_min hed_pos hε₂_pos, min_le_right _ _, fun v hv θ hθ =>
            ⟨hec_src v (lt_of_lt_of_le hv ((min_le_left _ _).trans hed_le)) θ hθ,
             norm_pos_iff.mp (hed_pos_val v (lt_of_lt_of_le hv (min_le_left _ _)) θ hθ)⟩⟩
        choose eq heq_pos heq_le heq_prop using h1
        by_cases hne : F_arc.attach.Nonempty
        · refine ⟨min ε₂ (F_arc.attach.inf' hne eq), lt_min hε₂_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
            min_le_left _ _, fun v hv q hq => heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₂, hε₂_pos, le_rfl, fun _ _ q hq => by
            have : (⟨q, hq⟩ : {q // q ∈ F_arc}) ∈ F_arc.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₃, hε₃_pos, hε₃_le, hε₃_Farc⟩ := hε_Farc
      have hε_S : ∃ ε₄ > 0, ε₄ ≤ ε₃ ∧ ∀ v, ‖v‖ < ε₄ → ∀ q ∈ S, ∀ θ ∈ Box q, deriv ((e_m q) ∘ γv v) θ ≠ 0 := by
        have h1 : ∀ q : {q // q ∈ S}, ∃ e > 0, e ≤ ε₃ ∧ ∀ v, ‖v‖ < e → ∀ θ ∈ Box q.1, deriv ((e_m q.1) ∘ γv v) θ ≠ 0 := fun q => by
          have hqF : q.1 ∈ F_mid := hjS_sub (Finset.mem_insert_of_mem q.2)
          obtain ⟨ec, hec_pos, _, _, hec_cont⟩ :=
            hγv_c1 (e_m q.1) (hem_ma q.1) (Box q.1) isCompact_Icc
              (fun θ hθ => hγ_PBox q.1 hqF θ ⟨by linarith [hθ.1, hrm_pos q.1], by linarith [hθ.2, hrm_pos q.1]⟩)
          obtain ⟨ed, hed_pos, _, hed_pos_val⟩ :=
            exists_ball_pos_1d isCompact_Icc hec_pos (continuous_norm.comp_continuousOn hec_cont)
              (fun θ hθ => by
                change 0 < ‖deriv ((e_m q.1) ∘ γv 0) θ‖
                have hEq : (e_m q.1) ∘ γv 0 = (e_m q.1) ∘ γ := funext fun s => by simp [hγv0]
                rw [hEq]; exact norm_pos_iff.mpr (hγ_S q.1 q.2 θ hθ))
          refine ⟨min ed ε₃, lt_min hed_pos hε₃_pos, min_le_right _ _, fun v hv θ hθ =>
            norm_pos_iff.mp (hed_pos_val v (lt_of_lt_of_le hv (min_le_left _ _)) θ hθ)⟩
        choose eq heq_pos heq_le heq_prop using h1
        by_cases hne : S.attach.Nonempty
        · refine ⟨min ε₃ (S.attach.inf' hne eq), lt_min hε₃_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
            min_le_left _ _, fun v hv q hq => heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₃, hε₃_pos, le_rfl, fun _ _ q hq => by
            have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₄, hε₄_pos, hε₄_le, hε₄_S⟩ := hε_S
      let S_euc : Set (Euc 1) := {u : Euc 1 | u 0 ∈ Box j}
      let f_bad : Euc 1 → Euc4 := fun u =>
        -(Real.cos (u 0 - j.1))⁻¹ • deriv ((e_m j) ∘ γ) (u 0)
      have hfbad_diff : DifferentiableOn ℝ f_bad S_euc := by
        intro u hu
        have hcos_pos : 0 < Real.cos (u 0 - j.1) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have hsrc_u : γ (u 0) ∈ (e_m j).source :=
          hγ_PBox j hj_F (u 0) ⟨by linarith [hu.1], by linarith [hu.2]⟩
        have heγ_cd : ContDiffAt ℝ ∞ ((e_m j) ∘ γ) (u 0) :=
          contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (hem_ma j)).contMDiffAt
              ((e_m j).open_source.mem_nhds hsrc_u)).comp (u 0) (hγ_sm (u 0)))
        have hd_diff : DifferentiableAt ℝ (deriv ((e_m j) ∘ γ)) (u 0) := by
          have h1 : ContDiffAt ℝ ∞ (fun t => fderiv ℝ ((e_m j) ∘ γ) t (1 : ℝ)) (u 0) :=
            (ContinuousLinearMap.apply ℝ Euc4 (1 : ℝ)).contDiff.contDiffAt.comp (u 0)
              (heγ_cd.fderiv_right (by simp))
          exact h1.differentiableAt (by simp)
        have hproj_diff : DifferentiableAt ℝ (fun w : Euc 1 => w 0) u :=
          (EuclideanSpace.proj (0 : Fin 1) : Euc 1 →L[ℝ] ℝ).differentiableAt
        have hcoef_diff : DifferentiableAt ℝ (fun w : Euc 1 => -(Real.cos (w 0 - j.1))⁻¹) u :=
          ((Real.differentiableAt_cos.comp u (hproj_diff.sub_const _)).inv hcos_pos.ne').neg
        exact (hcoef_diff.smul (hd_diff.comp u hproj_diff)).differentiableWithinAt
      obtain ⟨v, hv_norm, hv_not⟩ :=
        exists_small_avoiding_image_of_lt (m := 1) (n := 4) (by norm_num) hfbad_diff hε₄_pos
      have hv_e3 : ‖v‖ < ε₃ := lt_of_lt_of_le hv_norm hε₄_le
      have hv_e2 : ‖v‖ < ε₂ := lt_of_lt_of_le hv_e3 hε₃_le
      have hv_e1 : ‖v‖ < ε₁ := lt_of_lt_of_le hv_e2 hε₂_le
      have hv_ev : ‖v‖ < ε_v := lt_of_lt_of_le hv_e1 hε₁_le
      refine ⟨γv v, hγv_sm v hv_ev, hγv_per v, hfix_arc v, hε₁_O v hv_e1,
        hε₂_PBox v hv_e2, hε₃_Farc v hv_e3, ?_⟩
      intro q hq θ hθ
      rcases Finset.mem_insert.mp hq with hqj | hqS
      · rw [hqj] at hθ ⊢
        have hθ_open : θ ∈ Set.Ioo (j.1 - r_m j) (j.1 + r_m j) :=
          ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        have hev_s : ((e_m j) ∘ γv v) =ᶠ[𝓝 θ] fun s => (e_m j) (γ s) + (perSinBump j.1 (r_m j) s) • v := by
          filter_upwards [isOpen_Ioo.mem_nhds hθ_open] with s hs
          exact (hγv_chart v hv_ev s ⟨hs.1.le, hs.2.le⟩).2
        have hpb_val : perBump j.1 (r_m j) θ = 1 :=
          perBump_one_of_abs_le hrj_pos hrj_pi (abs_le.mpr ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
        have hpb_d0 : HasDerivAt (perBump j.1 (r_m j)) 0 θ := by
          have hmax : IsLocalMax (perBump j.1 (r_m j)) θ :=
            Filter.Eventually.of_forall fun s => by
              change perBump j.1 (r_m j) s ≤ perBump j.1 (r_m j) θ
              rw [hpb_val]; exact (perBump_Icc _ _ s).2
          rw [← hmax.deriv_eq_zero]
          exact ((contDiff_perBump j.1 (r_m j)).differentiable (by simp) θ).hasDerivAt
        have hpsb_d : HasDerivAt (perSinBump j.1 (r_m j)) (Real.cos (θ - j.1)) θ := by
          have hsin : HasDerivAt (fun s => Real.sin (s - j.1)) (Real.cos (θ - j.1)) θ := by
            simpa [Function.comp_def] using (Real.hasDerivAt_sin (θ - j.1)).comp θ ((hasDerivAt_id' θ).sub_const j.1)
          have hmul := hsin.mul hpb_d0
          rw [hpb_val, mul_one, mul_zero, add_zero] at hmul; exact hmul
        have hγ_d : DifferentiableAt ℝ ((e_m j) ∘ γ) θ := by
          have hsrc := hγ_PBox j hj_F θ ⟨hθ_open.1.le, hθ_open.2.le⟩
          exact (contMDiffAt_iff_contDiffAt.mp
            (((contMDiffOn_of_mem_maximalAtlas (hem_ma j)).contMDiffAt
              ((e_m j).open_source.mem_nhds hsrc)).comp θ (hγ_sm θ))).differentiableAt (by simp)
        have hderiv_eq : deriv ((e_m j) ∘ γv v) θ = deriv ((e_m j) ∘ γ) θ + Real.cos (θ - j.1) • v := by
          rw [hev_s.deriv_eq]; exact (hγ_d.hasDerivAt.add (hpsb_d.smul_const v)).deriv
        rw [hderiv_eq]
        intro hzero
        have hcos_pos : 0 < Real.cos (θ - j.1) :=
          Real.cos_pos_of_mem_Ioo ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
        apply hv_not
        refine ⟨WithLp.toLp 2 ![θ], hθ, ?_⟩
        dsimp only [f_bad]
        change -(Real.cos (θ - j.1))⁻¹ • deriv ((e_m j) ∘ γ) θ = v
        have h1 : Real.cos (θ - j.1) • v = -deriv ((e_m j) ∘ γ) θ := eq_neg_of_add_eq_zero_right hzero
        calc -(Real.cos (θ - j.1))⁻¹ • deriv ((e_m j) ∘ γ) θ
            = (Real.cos (θ - j.1))⁻¹ • (-deriv ((e_m j) ∘ γ) θ) := by rw [smul_neg, neg_smul]
          _ = (Real.cos (θ - j.1))⁻¹ • (Real.cos (θ - j.1) • v) := by rw [← h1]
          _ = v := by rw [smul_smul, inv_mul_cancel₀ hcos_pos.ne', one_smul]
      · exact hε₄_S v hv_norm q hqS θ hθ
  obtain ⟨γ₁, hγ₁_sm, hγ₁_per, hγ₁_arc, hγ₁_O, hγ₁_PBox, hγ₁_Farc, hγ₁_Fmid⟩ := hInd F_mid Subset.rfl
  refine ⟨γ₁, hγ₁_sm, hγ₁_per, hγ₁_arc, hγ₁_O, ?_⟩
  intro θ ch hch_ma hch_src
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  let k : ℤ := ⌊(θ + 5 * δ₀ / 8) / (2 * Real.pi)⌋
  let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
  have hθ'_mem : θ' ∈ Set.Ico (-5 * δ₀ / 8) (2 * Real.pi - 5 * δ₀ / 8) := by
    have h1 := Int.floor_le ((θ + 5 * δ₀ / 8) / (2 * Real.pi))
    have h2 := Int.lt_floor_add_one ((θ + 5 * δ₀ / 8) / (2 * Real.pi))
    rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
    exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
  have hshift : ∀ s, γ₁ (s - (k : ℝ) * (2 * Real.pi)) = γ₁ s := fun s => circle_per_shift hγ₁_per s k
  have hsrc' : γ₁ θ' ∈ ch.source := by dsimp [θ']; rwa [hshift θ]
  have hderiv_eq : deriv (ch ∘ γ₁) θ = deriv (ch ∘ γ₁) θ' := by
    have hcomp : ch ∘ γ₁ = fun s => (ch ∘ γ₁) (s - (k : ℝ) * (2 * Real.pi)) := funext fun s => by
      change ch (γ₁ s) = ch (γ₁ (s - _)); rw [hshift s]
    conv_lhs => rw [hcomp]
    exact deriv_comp_sub_const (f := ch ∘ γ₁) ((k : ℝ) * (2 * Real.pi)) θ
  rw [hderiv_eq]
  by_cases hmid : θ' ∈ K_mid
  · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFmid_cov hmid)
    have hq_box : θ' ∈ Box q := ⟨hq_in.1.le, hq_in.2.le⟩
    have hq_pbox : θ' ∈ PBox q := ⟨by linarith [hq_box.1, hrm_pos q], by linarith [hq_box.2, hrm_pos q]⟩
    exact (deriv_chart_ne_zero_iff hγ₁_sm (hem_ma q) hch_ma (hγ₁_PBox q hqF θ' hq_pbox) hsrc').mp
      (hγ₁_Fmid q hqF θ' hq_box)
  · have harc : θ' ∈ K_arc := ⟨hθ'_mem.1, by by_contra hgt; exact hmid ⟨(not_le.mp hgt).le, hθ'_mem.2.le⟩⟩
    obtain ⟨q, hqA, hq_in⟩ := Set.mem_iUnion₂.mp (hFarc_cov harc)
    have hpair := hγ₁_Farc q hqA θ' ⟨hq_in.1.le, hq_in.2.le⟩
    exact (deriv_chart_ne_zero_iff hγ₁_sm (hea_ma q) hch_ma hpair.1 hsrc').mp hpair.2

set_option maxHeartbeats 1200000 in
/-- **Main 4D Smooth Embedded Circle Completion Theorem**:
Given a smooth immersed arc `γ_arc` on `(-2*δ₀, 2*δ₀)` (`0 < δ₀ < 1/4`), a continuous return
path `β` from `γ_arc δ₀` to `γ_arc (-δ₀)` inside open `O ⊆ M4`, and a finite family of smooth
`2π`-periodic circles `C : Fin m → ℝ → M4` disjoint from `γ_arc '' [-δ₀, δ₀]`, constructs a
`C^∞` `2π`-periodic **embedded** circle `γ` in `M4` agreeing identically with `γ_arc` on
`[-δ_keep, δ_keep]` (`0 < δ_keep ≤ δ₀ / 2`), staying in `O` on `[δ_keep, 2π - δ_keep]`, and
disjoint from every `C k`! -/
theorem w2_swarm_smooth_embedded_circle_of_arc_and_path_4d
    {O : Set M4} (hO : IsOpen O)
    {δ₀ : ℝ} (hδ₀_pos : 0 < δ₀) (hδ₀_lt : δ₀ < 1 / 4)
    {γ_arc : ℝ → M4}
    (harc_sm : ContMDiffOn 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ_arc (Set.Ioo (-2 * δ₀) (2 * δ₀)))
    (harc_imm : ∀ s ∈ Set.Icc (-δ₀) δ₀, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
      γ_arc s ∈ e.source → deriv (e ∘ γ_arc) s ≠ 0)
    (harc_O : ∀ s ∈ Set.Icc (-δ₀) δ₀, s ≠ 0 → γ_arc s ∈ O)
    (β : Path (γ_arc δ₀) (γ_arc (-δ₀)))
    (hβ_O : ∀ t : unitInterval, β t ∈ O)
    {m : ℕ} (C : Fin m → ℝ → M4)
    (hC_sm : ∀ k, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ (C k))
    (hC_per : ∀ k θ, C k (θ + 2 * Real.pi) = C k θ)
    (hC_disj : ∀ k, ∀ s ∈ Set.Icc (-δ₀) δ₀, ∀ φ : ℝ, γ_arc s ≠ C k φ) :
    ∃ (δ_keep : ℝ) (γ : ℝ → M4),
      0 < δ_keep ∧ δ_keep ≤ δ₀ / 2 ∧
      ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ ∧
      (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
      (∀ θ ∈ Set.Icc (-δ_keep) δ_keep, γ θ = γ_arc θ) ∧
      (∀ θ ∈ Set.Icc δ_keep (2 * Real.pi - δ_keep), γ θ ∈ O) ∧
      (∀ θ : ℝ, ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4,
        γ θ ∈ e.source → deriv (e ∘ γ) θ ≠ 0) ∧
      Set.InjOn γ (Set.Ico 0 (2 * Real.pi)) ∧
      (∀ k : Fin m, ∀ θ₁ θ₂ : ℝ, γ θ₁ ≠ C k θ₂) := by
  classical
  have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have h2pi_pos : (0 : ℝ) < 2 * Real.pi := by positivity
  -- Step 1: Smooth `2π`-periodic loop `γ₀` agreeing with `γ_arc` on `[-3*δ₀/4, 3*δ₀/4]`.
  obtain ⟨γ₀, hγ₀_sm, hγ₀_per, hγ₀_arc, hγ₀_Omid⟩ :=
    exists_smooth_periodic_loop_of_arc_and_path_4d hO hδ₀_pos hδ₀_lt harc_sm harc_O β hβ_O
  have hγ₀_O : ∀ θ ∈ Set.Icc (δ₀ / 2) (2 * Real.pi - δ₀ / 2), γ₀ θ ∈ O := by
    intro θ hθ
    by_cases h1 : θ ≤ 5 * δ₀ / 8
    · rw [hγ₀_arc θ ⟨by linarith [hθ.1], by linarith⟩]
      exact harc_O θ ⟨by linarith [hθ.1], by linarith⟩ (by linarith [hθ.1])
    · by_cases h2 : 2 * Real.pi - 5 * δ₀ / 8 ≤ θ
      · have hEq : γ₀ θ = γ₀ (θ - 2 * Real.pi) := by
          rw [← hγ₀_per (θ - 2 * Real.pi), sub_add_cancel]
        rw [hEq, hγ₀_arc (θ - 2 * Real.pi) ⟨by linarith [h2], by linarith [hθ.2]⟩]
        exact harc_O (θ - 2 * Real.pi) ⟨by linarith [h2], by linarith [hθ.2]⟩ (by linarith [hθ.2])
      · exact hγ₀_Omid θ ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
  have hγ₀_imm_arc : ∀ θ ∈ Set.Icc (-11 * δ₀ / 16) (11 * δ₀ / 16),
      ∀ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ₀ θ ∈ e.source → deriv (e ∘ γ₀) θ ≠ 0 := by
    intro θ hθ e he hsrc
    have hev : (e ∘ γ₀) =ᶠ[𝓝 θ] (e ∘ γ_arc) := by
      filter_upwards [isOpen_Ioo.mem_nhds (show θ ∈ Set.Ioo (-3 * δ₀ / 4) (3 * δ₀ / 4) from
        ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)] with s hs
      change e (γ₀ s) = e (γ_arc s)
      rw [hγ₀_arc s ⟨hs.1.le, hs.2.le⟩]
    rw [hev.deriv_eq]
    rw [hγ₀_arc θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩] at hsrc
    exact harc_imm θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ e he hsrc
  -- Step 2: Upgrade `γ₀` to a globally immersed smooth `2π`-periodic loop `γ₁` fixing `[-δ₀/2, δ₀/2]`.
  obtain ⟨γ₁, hγ₁_sm, hγ₁_per, hγ₁_arc0, hγ₁_O0, hγ₁_imm⟩ :=
    exists_smooth_immersed_circle_rel_arc_4d hO hδ₀_pos hδ₀_lt hγ₀_sm hγ₀_per hγ₀_O hγ₀_imm_arc
  have hγ₁_arc : ∀ θ ∈ Set.Icc (-δ₀ / 2) (δ₀ / 2), γ₁ θ = γ_arc θ := fun θ hθ =>
    (hγ₁_arc0 θ hθ).trans (hγ₀_arc θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩)
  -- Step 3: Build a `C¹`-open finite local-injectivity cover `L_fin` of `[0, 2π]` for `γ₁`.
  let K_full : Set ℝ := Set.Icc (0 : ℝ) (2 * Real.pi)
  have hKfull_cpt : IsCompact K_full := isCompact_Icc
  have hloc_inj : ∀ q ∈ K_full,
      ∃ (e : OpenPartialHomeomorph M4 Euc4) (_ : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4)
        (v₀ : Euc4) (r : ℝ), 0 < r ∧ r < Real.pi / 4 ∧
        ∀ θ ∈ Set.Icc (q - r) (q + r), γ₁ θ ∈ e.source ∧ 0 < inner ℝ v₀ (deriv (e ∘ γ₁) θ) := by
    intro q _
    let e := chartAt Euc4 (γ₁ q)
    have he_ma : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
    have hsrc : γ₁ q ∈ e.source := mem_chart_source Euc4 (γ₁ q)
    let v₀ : Euc4 := deriv (e ∘ γ₁) q
    have hv₀_pos : 0 < inner ℝ v₀ v₀ := by
      rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr (hγ₁_imm q e he_ma hsrc))
    have heγ_cd : ContDiffAt ℝ ∞ (e ∘ γ₁) q :=
      contMDiffAt_iff_contDiffAt.mp
        (((contMDiffOn_of_mem_maximalAtlas he_ma).contMDiffAt (e.open_source.mem_nhds hsrc)).comp q (hγ₁_sm q))
    have hd_cont : ContinuousAt (fun θ => inner ℝ v₀ (deriv (e ∘ γ₁) θ)) q := by
      have h1 : ContDiffAt ℝ ∞ (fun t => fderiv ℝ (e ∘ γ₁) t (1 : ℝ)) q :=
        (ContinuousLinearMap.apply ℝ Euc4 (1 : ℝ)).contDiff.contDiffAt.comp q
          (heγ_cd.fderiv_right (by simp))
      exact continuousAt_const.inner h1.continuousAt
    have hev : ∀ᶠ θ in 𝓝 q, γ₁ θ ∈ e.source ∧ 0 < inner ℝ v₀ (deriv (e ∘ γ₁) θ) :=
      (hγ₁_sm.continuous.continuousAt.eventually (e.open_source.mem_nhds hsrc)).and
        (hd_cont.eventually (Ioi_mem_nhds hv₀_pos))
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.mem_nhds_iff.mp hev
    let r := min (ρ / 2) (Real.pi / 8)
    refine ⟨e, he_ma, v₀, r, lt_min (half_pos hρ_pos) (by positivity),
      lt_of_le_of_lt (min_le_right _ _) (by linarith), fun θ hθ => hρ_sub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hrρ : r < ρ := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hρ_pos)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  choose e_L heL_ma v_L r_L hrL_pos hrL_lt hrL_prop using fun q : K_full => hloc_inj q.1 q.2
  obtain ⟨L_fin, hLfin_cov⟩ := hKfull_cpt.elim_finite_subcover
    (fun q : K_full => Set.Ioo (q.1 - r_L q / 2) (q.1 + r_L q / 2)) (fun _ => isOpen_Ioo)
    (fun q hq => Set.mem_iUnion.mpr ⟨⟨q, hq⟩, ⟨by linarith [hrL_pos ⟨q, hq⟩], by linarith [hrL_pos ⟨q, hq⟩]⟩⟩)
  have hLne : L_fin.Nonempty := by
    by_contra h; rw [Finset.not_nonempty_iff_eq_empty] at h
    have := hLfin_cov (show (0 : ℝ) ∈ K_full from ⟨le_rfl, by positivity⟩); simp [h] at this
  let δ_diag : ℝ := min (Real.pi / 8) (min (δ₀ / 4) ((L_fin.inf' hLne r_L) / 4))
  have hδd_pos : 0 < δ_diag := lt_min (by positivity)
    (lt_min (by positivity) (by have := (Finset.lt_inf'_iff hLne).mpr fun q _ => hrL_pos q; positivity))
  have hδd_pi : δ_diag ≤ Real.pi / 8 := min_le_left _ _
  have hδd_δ0 : δ_diag ≤ δ₀ / 4 := (min_le_right _ _).trans (min_le_left _ _)
  have hδd_L : ∀ q ∈ L_fin, 2 * δ_diag ≤ r_L q / 2 := fun q hq => by
    have hle : δ_diag ≤ r_L q / 4 := (min_le_right _ _).trans ((min_le_right _ _).trans
      (div_le_div_of_nonneg_right (Finset.inf'_le r_L hq) (by norm_num)))
    linarith
  let δ_keep : ℝ := δ_diag / 4
  have hδk_pos : 0 < δ_keep := by dsimp [δ_keep]; linarith
  have hδk_le : δ_keep ≤ δ₀ / 2 := by dsimp [δ_keep]; linarith
  -- Any smooth `2π`-periodic `γ` satisfying the `L_fin` `C¹`-condition is immersed AND `2*δ_diag`-locally injective!
  have hLfin_implies : ∀ γ : ℝ → M4, ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ →
      (∀ θ, γ (θ + 2 * Real.pi) = γ θ) →
      (∀ q ∈ L_fin, ∀ θ ∈ Set.Icc (q.1 - r_L q) (q.1 + r_L q),
        γ θ ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv ((e_L q) ∘ γ) θ)) →
      (∀ θ : ℝ, ∀ ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4, γ θ ∈ ch.source → deriv (ch ∘ γ) θ ≠ 0) ∧
      (∀ θ₁ θ₂ : ℝ, 0 < |θ₁ - θ₂| → |θ₁ - θ₂| < 2 * δ_diag → γ θ₁ ≠ γ θ₂) := by
    intro γ hγ_sm hγ_per hL
    constructor
    · intro θ ch hch_ma hch_src
      let k : ℤ := ⌊θ / (2 * Real.pi)⌋
      let θ' : ℝ := θ - (k : ℝ) * (2 * Real.pi)
      have hθ'_K : θ' ∈ K_full := by
        have h1 := Int.floor_le (θ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ']; linarith, by dsimp [θ']; linarith⟩
      obtain ⟨q, hqL, hq_in⟩ := Set.mem_iUnion₂.mp (hLfin_cov hθ'_K)
      have hq_Icc : θ' ∈ Set.Icc (q.1 - r_L q) (q.1 + r_L q) :=
        ⟨by linarith [hq_in.1, hrL_pos q], by linarith [hq_in.2, hrL_pos q]⟩
      have hpair := hL q hqL θ' hq_Icc
      have hne0 : deriv ((e_L q) ∘ γ) θ' ≠ 0 := fun hz => by rw [hz, inner_zero_right] at hpair; exact lt_irrefl _ hpair.2
      have hshift : ∀ s, γ (s - (k : ℝ) * (2 * Real.pi)) = γ s := fun s => circle_per_shift hγ_per s k
      have hsrc' : γ θ' ∈ ch.source := by dsimp [θ']; rwa [hshift θ]
      have hderiv_eq : deriv (ch ∘ γ) θ = deriv (ch ∘ γ) θ' := by
        have hcomp : ch ∘ γ = fun s => (ch ∘ γ) (s - (k : ℝ) * (2 * Real.pi)) := funext fun s => by
          change ch (γ s) = ch (γ (s - _)); rw [hshift s]
        conv_lhs => rw [hcomp]; exact deriv_comp_sub_const (f := ch ∘ γ) ((k : ℝ) * (2 * Real.pi)) θ
      rw [hderiv_eq]
      exact (deriv_chart_ne_zero_iff hγ_sm (heL_ma q) hch_ma hpair.1 hsrc').mp hne0
    · intro θ₁ θ₂ hpos_d hlt_d hEq
      let k : ℤ := ⌊θ₁ / (2 * Real.pi)⌋
      let θ₁' : ℝ := θ₁ - (k : ℝ) * (2 * Real.pi)
      let θ₂' : ℝ := θ₂ - (k : ℝ) * (2 * Real.pi)
      have hθ₁'_K : θ₁' ∈ K_full := by
        have h1 := Int.floor_le (θ₁ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₁ / (2 * Real.pi))
        rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
        exact ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩
      obtain ⟨q, hqL, hq_in⟩ := Set.mem_iUnion₂.mp (hLfin_cov hθ₁'_K)
      have hdiff_eq : θ₁' - θ₂' = θ₁ - θ₂ := by dsimp [θ₁', θ₂']; ring
      have h1_in : θ₁' ∈ Set.Ioo (q.1 - r_L q) (q.1 + r_L q) :=
        ⟨by linarith [hq_in.1, hrL_pos q], by linarith [hq_in.2, hrL_pos q]⟩
      have h2_in : θ₂' ∈ Set.Ioo (q.1 - r_L q) (q.1 + r_L q) := by
        have habs := abs_lt.mp (hdiff_eq ▸ hlt_d)
        have h2δ := hδd_L q hqL
        exact ⟨by linarith [hq_in.1, habs.2], by linarith [hq_in.2, habs.1]⟩
      have hmono : StrictMonoOn (fun s => inner ℝ (v_L q) ((e_L q) (γ s))) (Set.Ioo (q.1 - r_L q) (q.1 + r_L q)) := by
        refine strictMonoOn_of_deriv_pos (convex_Ioo _ _) ?_ ?_
        · intro s hs
          have hpair := hL q hqL s ⟨hs.1.le, hs.2.le⟩
          exact (continuousAt_const.inner (((e_L q).continuousAt hpair.1).comp (hγ_sm.continuous.continuousAt))).continuousWithinAt
        · intro s hs
          have hsi := interior_subset hs
          have hpair := hL q hqL s ⟨hsi.1.le, hsi.2.le⟩
          have hd : DifferentiableAt ℝ ((e_L q) ∘ γ) s :=
            (contMDiffAt_iff_contDiffAt.mp (((contMDiffOn_of_mem_maximalAtlas (heL_ma q)).contMDiffAt
              ((e_L q).open_source.mem_nhds hpair.1)).comp s (hγ_sm s))).differentiableAt (by simp)
          have hcomp := (innerSL ℝ (v_L q)).hasFDerivAt.comp_hasDerivAt s hd.hasDerivAt
          have hEq : (fun s => inner ℝ (v_L q) ((e_L q) (γ s))) = innerSL ℝ (v_L q) ∘ ((e_L q) ∘ γ) := rfl
          rw [hEq, hcomp.deriv]; exact hpair.2
      have hEq' : γ θ₁' = γ θ₂' := by
        dsimp [θ₁', θ₂']; rw [circle_per_shift hγ_per θ₁ k, circle_per_shift hγ_per θ₂ k]; exact hEq
      have hne' : θ₁' ≠ θ₂' := fun h => by
        rw [h, sub_self] at hdiff_eq
        rw [← hdiff_eq, abs_zero] at hpos_d
        exact lt_irrefl _ hpos_d
      exact hne' (hmono.injOn h1_in h2_in (congrArg (fun x => inner ℝ (v_L q) ((e_L q) x)) hEq'))
  -- Step 4: Cover `K_emb = [2*δ_keep, 2*π - 2*δ_keep]` by tiny chart intervals `I_q = [q - ρ/2, q + ρ/2]` (`ρ < δ_keep / 2`).
  let K_emb : Set ℝ := Set.Icc (2 * δ_keep) (2 * Real.pi - 2 * δ_keep)
  have hKemb_cpt : IsCompact K_emb := isCompact_Icc
  let K_O : Set ℝ := Set.Icc δ_keep (2 * Real.pi - δ_keep)
  have hKO_cpt : IsCompact K_O := isCompact_Icc
  have hγ₁_O : ∀ θ ∈ K_O, γ₁ θ ∈ O := by
    intro θ hθ
    by_cases h1 : θ ≤ δ₀ / 2
    · rw [hγ₁_arc θ ⟨by linarith [hθ.1], h1⟩]
      exact harc_O θ ⟨by linarith [hθ.1], by linarith⟩ (by linarith [hθ.1])
    · by_cases h2 : 2 * Real.pi - δ₀ / 2 ≤ θ
      · have hEq : γ₁ θ = γ₁ (θ - 2 * Real.pi) := by
          rw [← hγ₁_per (θ - 2 * Real.pi), sub_add_cancel]
        rw [hEq, hγ₁_arc (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩]
        exact harc_O (θ - 2 * Real.pi) ⟨by linarith, by linarith [hθ.2]⟩ (by linarith [hθ.2])
      · exact hγ₁_O0 θ ⟨(not_le.mp h1).le, (not_le.mp h2).le⟩
  have hloc_emb : ∀ c ∈ K_emb, ∃ ρ > 0, ρ < δ_keep / 2 ∧
      ∀ θ ∈ Set.Icc (c - ρ) (c + ρ), γ₁ θ ∈ (chartAt Euc4 (γ₁ c)).source := by
    intro c _
    let e := chartAt Euc4 (γ₁ c)
    have hopen : IsOpen (γ₁ ⁻¹' e.source) := e.open_source.preimage hγ₁_sm.continuous
    obtain ⟨r, hr, hsub⟩ := Metric.isOpen_iff.mp hopen c (mem_chart_source Euc4 (γ₁ c))
    let ρ := min (r / 2) (δ_keep / 4)
    refine ⟨ρ, lt_min (half_pos hr) (by positivity), lt_of_le_of_lt (min_le_right _ _) (by linarith), fun θ hθ => hsub ?_⟩
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    have hρr : ρ < r := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr)
    exact ⟨by linarith [hθ.1], by linarith [hθ.2]⟩
  choose ρ_e hρe_pos hρe_lt hρe_src using fun q : K_emb => hloc_emb q.1 q.2
  obtain ⟨F_emb, hFemb_cov⟩ := hKemb_cpt.elim_finite_subcover
    (fun q : K_emb => Set.Ioo (q.1 - ρ_e q / 2) (q.1 + ρ_e q / 2)) (fun _ => isOpen_Ioo)
    (fun c hc => Set.mem_iUnion.mpr ⟨⟨c, hc⟩, ⟨by linarith [hρe_pos ⟨c, hc⟩], by linarith [hρe_pos ⟨c, hc⟩]⟩⟩)
  let e_e (q : K_emb) := chartAt Euc4 (γ₁ q.1)
  have hee_ma (q : K_emb) : e_e q ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M4 := IsManifold.chart_mem_maximalAtlas _
  let IBox (q : K_emb) : Set ℝ := Set.Icc (q.1 - ρ_e q / 2) (q.1 + ρ_e q / 2)
  let PBox (q : K_emb) : Set ℝ := Set.Icc (q.1 - ρ_e q) (q.1 + ρ_e q)
  let K_arc2 : Set ℝ := Set.Icc (-2 * δ_keep) (2 * δ_keep)
  -- Step 5: Finite induction over `S ⊆ F_emb` eliminating self-intersections and `C k` intersections (`2 < 4` Sard)!
  have hInd : ∀ S : Finset K_emb, S ⊆ F_emb →
      ∃ γ : ℝ → M4,
        ContMDiff 𝓘(ℝ, ℝ) (𝓘(ℝ, Euc4)) ∞ γ ∧
        (∀ θ, γ (θ + 2 * Real.pi) = γ θ) ∧
        (∀ θ ∈ Set.Icc (-δ_keep) δ_keep, γ θ = γ_arc θ) ∧
        (∀ θ ∈ K_O, γ θ ∈ O) ∧
        (∀ q ∈ L_fin, ∀ θ ∈ Set.Icc (q.1 - r_L q) (q.1 + r_L q),
          γ θ ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv ((e_L q) ∘ γ) θ)) ∧
        (∀ q ∈ F_emb, ∀ θ ∈ PBox q, γ θ ∈ (e_e q).source) ∧
        (∀ θ ∈ K_arc2, ∀ k : Fin m, ∀ φ : ℝ, γ θ ≠ C k φ) ∧
        (∀ q ∈ S, ∀ θ₁ ∈ IBox q, ∀ θ₂ : ℝ, CircleSep δ_diag θ₁ θ₂ → γ θ₁ ≠ γ θ₂) ∧
        (∀ q ∈ S, ∀ θ₁ ∈ IBox q, ∀ k : Fin m, ∀ φ : ℝ, γ θ₁ ≠ C k φ) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      refine ⟨γ₁, hγ₁_sm, hγ₁_per, fun θ hθ => hγ₁_arc θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩,
        hγ₁_O, fun q _ θ hθ => hrL_prop q θ hθ, fun q _ θ hθ => hρe_src q θ hθ, ?_,
        fun _ h => by simp at h, fun _ h => by simp at h⟩
      intro θ hθ k φ
      have h2dk : 2 * δ_keep ≤ δ₀ / 2 := by dsimp [δ_keep]; linarith
      rw [hγ₁_arc θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩]
      exact hC_disj k θ ⟨by linarith [hθ.1], by linarith [hθ.2]⟩ φ
    | @insert j S hj_not ih =>
      intro hjS_sub
      obtain ⟨γ, hγ_sm, hγ_per, hγ_arc, hγ_O, hγ_L, hγ_PBox, hγ_arcC, hγ_Sself, hγ_SC⟩ :=
        ih (fun q hq => hjS_sub (Finset.mem_insert_of_mem hq))
      have hj_F : j ∈ F_emb := hjS_sub (Finset.mem_insert_self j S)
      have hρj_pos : 0 < ρ_e j := hρe_pos j
      have hρj_lt : ρ_e j < δ_keep / 2 := hρe_lt j
      have hρj_pi : ρ_e j < Real.pi := by linarith
      obtain ⟨ε_v, γv, hεv_pos, hγv0, hγv_sm, hγv_per, hγv_zero, hγv_chart, hγv_cont, hγv_c1⟩ :=
        exists_periodic_circle_perturb_4d hγ_sm hγ_per (hee_ma j) hρj_pos hρj_pi
          (hγ_PBox j hj_F) (contDiff_perBump j.1 (ρ_e j)) (perBump_periodic j.1 (ρ_e j))
          (fun θ hfar => perBump_zero_of_dist_ge hρj_pos hρj_pi hfar)
      -- Every `θ ∈ [-δ_keep, δ_keep]` is outside the perturbation support of `j`!
      have hfix_keep : ∀ v, ∀ θ ∈ Set.Icc (-δ_keep) δ_keep, γv v θ = γ_arc θ := by
        intro v θ hθ
        rw [hγv_zero v θ (perBump_zero_of_dist_ge hρj_pos hρj_pi fun k => ?_), hγ_arc θ hθ]
        by_cases hk0 : k = 0
        · subst hk0; simp; rw [abs_of_neg (by linarith [j.2.1, hθ.2])]; linarith [j.2.1, hθ.2]
        · by_cases hkm1 : k = -1
          · subst hkm1; push_cast
            rw [abs_of_pos (by linarith [j.2.2, hθ.1])]; linarith [j.2.2, hθ.1]
          · by_cases hkpos : 1 ≤ k
            · have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hkpos
              rw [abs_of_neg (by nlinarith [j.2.1, hθ.2])]; nlinarith [j.2.1, hθ.2]
            · have hkle : k ≤ -2 := by omega
              have hkR : (k : ℝ) ≤ (-2 : ℝ) := by exact_mod_cast hkle
              rw [abs_of_pos (by nlinarith [j.2.2, hθ.1])]; nlinarith [j.2.2, hθ.1]
      -- Shrink `ε` to preserve `K_O`, `L_fin`, `F_emb`, `K_arc2` vs `C`, and `S` clearances!
      obtain ⟨ε₁, hε₁_pos, hε₁_le, hε₁_O⟩ :=
        exists_ball_mem_open_1d hKO_cpt hεv_pos hO hγv_cont (fun θ hθ => by rw [hγv0]; exact hγ_O θ hθ)
      have hε_L : ∃ ε₂ > 0, ε₂ ≤ ε₁ ∧ ∀ v, ‖v‖ < ε₂ → ∀ q ∈ L_fin,
          ∀ θ ∈ Set.Icc (q.1 - r_L q) (q.1 + r_L q),
            γv v θ ∈ (e_L q).source ∧ 0 < inner ℝ (v_L q) (deriv ((e_L q) ∘ γv v) θ) := by
        have h1 : ∀ q : {q // q ∈ L_fin}, ∃ e > 0, e ≤ ε₁ ∧ ∀ v, ‖v‖ < e →
            ∀ θ ∈ Set.Icc (q.1.1 - r_L q.1) (q.1.1 + r_L q.1),
              γv v θ ∈ (e_L q.1).source ∧ 0 < inner ℝ (v_L q.1) (deriv ((e_L q.1) ∘ γv v) θ) := fun q => by
          obtain ⟨ec, hec_pos, hec_le, hec_src, hec_cont⟩ :=
            hγv_c1 (e_L q.1) (heL_ma q.1) (Set.Icc (q.1.1 - r_L q.1) (q.1.1 + r_L q.1)) isCompact_Icc
              (fun θ hθ => (hγ_L q.1 q.2 θ hθ).1)
          obtain ⟨ed, hed_pos, hed_le, hed_val⟩ :=
            exists_ball_pos_1d isCompact_Icc hec_pos (continuousOn_const.inner hec_cont)
              (fun θ hθ => by
                change 0 < inner ℝ (v_L q.1) (deriv ((e_L q.1) ∘ γv 0) θ)
                have hEq : (e_L q.1) ∘ γv 0 = (e_L q.1) ∘ γ := funext fun s => by simp [hγv0]
                rw [hEq]; exact (hγ_L q.1 q.2 θ hθ).2)
          refine ⟨min ed ε₁, lt_min hed_pos hε₁_pos, min_le_right _ _, fun v hv θ hθ =>
            ⟨hec_src v (lt_of_lt_of_le hv ((min_le_left _ _).trans hed_le)) θ hθ,
             hed_val v (lt_of_lt_of_le hv (min_le_left _ _)) θ hθ⟩⟩
        choose eq heq_pos heq_le heq_prop using h1
        have hne : L_fin.attach.Nonempty := by
          obtain ⟨q, hq⟩ := hLne; exact ⟨⟨q, hq⟩, Finset.mem_attach _ _⟩
        refine ⟨min ε₁ (L_fin.attach.inf' hne eq), lt_min hε₁_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
          min_le_left _ _, fun v hv q hq => heq_prop ⟨q, hq⟩ v
            (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))⟩
      obtain ⟨ε₂, hε₂_pos, hε₂_le, hε₂_L⟩ := hε_L
      have hε_PBox : ∃ ε₃ > 0, ε₃ ≤ ε₂ ∧ ∀ v, ‖v‖ < ε₃ → ∀ q ∈ F_emb, ∀ θ ∈ PBox q, γv v θ ∈ (e_e q).source := by
        have h1 : ∀ q : {q // q ∈ F_emb}, ∃ e > 0, e ≤ ε₂ ∧ ∀ v, ‖v‖ < e → ∀ θ ∈ PBox q.1, γv v θ ∈ (e_e q.1).source :=
          fun q => exists_ball_mem_open_1d isCompact_Icc hε₂_pos (e_e q.1).open_source
            (hγv_cont.mono (Set.prod_mono (Metric.ball_subset_ball (hε₂_le.trans hε₁_le)) Subset.rfl))
            (fun θ hθ => by rw [hγv0]; exact hγ_PBox q.1 q.2 θ hθ)
        choose eq heq_pos heq_le heq_prop using h1
        by_cases hne : F_emb.attach.Nonempty
        · refine ⟨min ε₂ (F_emb.attach.inf' hne eq), lt_min hε₂_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
            min_le_left _ _, fun v hv q hq => heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₂, hε₂_pos, le_rfl, fun _ _ q hq => by
            have : (⟨q, hq⟩ : {q // q ∈ F_emb}) ∈ F_emb.attach := Finset.mem_attach _ _; simp [hne] at this⟩
      obtain ⟨ε₃, hε₃_pos, hε₃_le, hε₃_PBox⟩ := hε_PBox
      -- Compact avoidance helper: `γv v '' K` disjoint from compact `⋃ k, C k '' [0, 2π]`!
      have hC_img_closed : IsClosed (⋃ k : Fin m, C k '' Set.Icc (0 : ℝ) (2 * Real.pi)) :=
        isClosed_iUnion_of_finite fun k => (isCompact_Icc.image (hC_sm k).continuous).isClosed
      have hdisj_C_of_compl : ∀ (γ' : ℝ → M4) (θ : ℝ),
          γ' θ ∈ (⋃ k : Fin m, C k '' Set.Icc (0 : ℝ) (2 * Real.pi))ᶜ →
          ∀ k : Fin m, ∀ φ : ℝ, γ' θ ≠ C k φ := by
        intro γ' θ hnot k φ hEq
        let l : ℤ := ⌊φ / (2 * Real.pi)⌋
        let φ' : ℝ := φ - (l : ℝ) * (2 * Real.pi)
        have hφ'_mem : φ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
          have h1 := Int.floor_le (φ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (φ / (2 * Real.pi))
          rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
          exact ⟨by dsimp [φ']; linarith, by dsimp [φ']; linarith⟩
        apply hnot
        refine Set.mem_iUnion.mpr ⟨k, φ', hφ'_mem, ?_⟩
        rw [circle_per_shift (hC_per k) φ l]; exact hEq.symm
      obtain ⟨ε₄, hε₄_pos, hε₄_le, hε₄_arcC⟩ :=
        exists_ball_mem_open_1d (K := K_arc2) isCompact_Icc hε₃_pos hC_img_closed.isOpen_compl
          (hγv_cont.mono (Set.prod_mono (Metric.ball_subset_ball (hε₃_le.trans (hε₂_le.trans hε₁_le))) Subset.rfl))
          (fun θ hθ hmem => by
            rw [hγv0] at hmem
            obtain ⟨k, φ, _, hEq⟩ := Set.mem_iUnion.mp hmem
            exact hγ_arcC θ hθ k φ hEq.symm)
      -- Preserve `q ∈ S` avoidance of `C k` and `CircleSep δ_diag` self-intersections!
      have hε_S : ∃ ε₅ > 0, ε₅ ≤ ε₄ ∧ ∀ v, ‖v‖ < ε₅ →
          (∀ q ∈ S, ∀ θ₁ ∈ IBox q, ∀ k : Fin m, ∀ φ : ℝ, γv v θ₁ ≠ C k φ) ∧
          (∀ q ∈ S, ∀ θ₁ ∈ IBox q, ∀ θ₂ : ℝ, CircleSep δ_diag θ₁ θ₂ → γv v θ₁ ≠ γv v θ₂) := by
        have h1 : ∀ q : {q // q ∈ S}, ∃ e > 0, e ≤ ε₄ ∧ ∀ v, ‖v‖ < e →
            (∀ θ₁ ∈ IBox q.1, ∀ k : Fin m, ∀ φ : ℝ, γv v θ₁ ≠ C k φ) ∧
            (∀ θ₁ ∈ IBox q.1, ∀ θ₂ : ℝ, CircleSep δ_diag θ₁ θ₂ → γv v θ₁ ≠ γv v θ₂) := fun q => by
          obtain ⟨ec1, hec1_pos, hec1_le, hec1_prop⟩ :=
            exists_ball_mem_open_1d (K := IBox q.1) isCompact_Icc hε₄_pos hC_img_closed.isOpen_compl
              (hγv_cont.mono (Set.prod_mono (Metric.ball_subset_ball (hε₄_le.trans (hε₃_le.trans (hε₂_le.trans hε₁_le)))) Subset.rfl))
              (fun θ hθ hmem => by
                rw [hγv0] at hmem
                obtain ⟨k, φ, _, hEq⟩ := Set.mem_iUnion.mp hmem
                exact hγ_SC q.1 q.2 θ hθ k φ hEq.symm)
          -- Compact set `D_q = {(θ₁, θ₂) ∈ IBox q × [0, 2π] | CircleSep δ_diag θ₁ θ₂}`!
          let D_q : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.1 ∈ IBox q.1 ∧ p.2 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧
            CircleSep δ_diag p.1 p.2}
          have hDq_closed : IsClosed D_q := by
            have hcs : IsClosed {p : ℝ × ℝ | CircleSep δ_diag p.1 p.2} := by
              have hEq : {p : ℝ × ℝ | CircleSep δ_diag p.1 p.2} =
                  ⋂ k : ℤ, {p : ℝ × ℝ | δ_diag ≤ |p.1 - p.2 - (k : ℝ) * (2 * Real.pi)|} := by
                ext p; simp [CircleSep]
              rw [hEq]
              exact isClosed_iInter fun k =>
                isClosed_le continuous_const (continuous_abs.comp ((continuous_fst.sub continuous_snd).sub continuous_const))
            exact (isClosed_Icc.preimage continuous_fst).inter ((isClosed_Icc.preimage continuous_snd).inter hcs)
          have hDq_cpt : IsCompact D_q :=
            (isCompact_Icc.prod isCompact_Icc).of_isClosed_subset hDq_closed (fun p hp => ⟨hp.1, hp.2.1⟩)
          have hdist_cont : ContinuousOn (fun p : Euc4 × ℝ × ℝ => dist (γv p.1 p.2.1) (γv p.1 p.2.2))
              (Metric.ball (0 : Euc4) ec1 ×ˢ D_q) := by
            have hsub : ec1 ≤ ε_v := hec1_le.trans (hε₄_le.trans (hε₃_le.trans (hε₂_le.trans hε₁_le)))
            have hcont1 : ContinuousOn (fun p : Euc4 × ℝ × ℝ => γv p.1 p.2.1) (Metric.ball (0 : Euc4) ec1 ×ˢ D_q) :=
              hγv_cont.comp (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousOn
                (fun p hp => ⟨Metric.ball_subset_ball hsub hp.1, trivial⟩)
            have hcont2 : ContinuousOn (fun p : Euc4 × ℝ × ℝ => γv p.1 p.2.2) (Metric.ball (0 : Euc4) ec1 ×ˢ D_q) :=
              hγv_cont.comp (continuous_fst.prodMk (continuous_snd.comp continuous_snd)).continuousOn
                (fun p hp => ⟨Metric.ball_subset_ball hsub hp.1, trivial⟩)
            exact continuous_dist.comp_continuousOn (hcont1.prodMk hcont2)
          obtain ⟨ec2, hec2_pos, hec2_le, hec2_val⟩ :=
            exists_ball_pos_of_compact_pos hDq_cpt hec1_pos hdist_cont (fun p hp => by
              change 0 < dist (γv 0 p.1) (γv 0 p.2)
              rw [hγv0, hγv0, dist_pos]
              exact hγ_Sself q.1 q.2 p.1 hp.1 p.2 hp.2.2)
          refine ⟨ec2, hec2_pos, hec2_le.trans hec1_le, fun v hv => ⟨fun θ₁ hθ₁ =>
            hdisj_C_of_compl (γv v) θ₁ (hec1_prop v (lt_of_lt_of_le hv hec2_le) θ₁ hθ₁), ?_⟩⟩
          intro θ₁ hθ₁ θ₂ hsep hEq
          let l : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
          let θ₂' : ℝ := θ₂ - (l : ℝ) * (2 * Real.pi)
          have hθ₂'_Icc : θ₂' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have h1 := Int.floor_le (θ₂ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
            rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
            exact ⟨by dsimp [θ₂']; linarith, by dsimp [θ₂']; linarith⟩
          have hsep' : CircleSep δ_diag θ₁ θ₂' := fun k => by
            have h1 := hsep (k - l)
            have h2 : θ₁ - θ₂' - (k : ℝ) * (2 * Real.pi) = θ₁ - θ₂ - ((k - l : ℤ) : ℝ) * (2 * Real.pi) := by
              dsimp [θ₂']; push_cast; ring
            rwa [h2]
          have hpos := hec2_val v hv (θ₁, θ₂') ⟨hθ₁, hθ₂'_Icc, hsep'⟩
          have hEq' : γv v θ₁ = γv v θ₂' := by rw [circle_per_shift (hγv_per v) θ₂ l]; exact hEq
          rw [hEq', dist_self] at hpos; exact lt_irrefl _ hpos
        choose eq heq_pos heq_le heq_prop using h1
        by_cases hne : S.attach.Nonempty
        · refine ⟨min ε₄ (S.attach.inf' hne eq), lt_min hε₄_pos ((Finset.lt_inf'_iff hne).mpr fun q _ => heq_pos q),
            min_le_left _ _, fun v hv => ⟨fun q hq => (heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))).1,
              fun q hq => (heq_prop ⟨q, hq⟩ v
              (lt_of_lt_of_le hv ((min_le_right _ _).trans (Finset.inf'_le eq (Finset.mem_attach _ _))))).2⟩⟩
        · rw [Finset.not_nonempty_iff_eq_empty] at hne
          exact ⟨ε₄, hε₄_pos, le_rfl, fun _ _ =>
            ⟨fun q hq => by have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _; simp [hne] at this,
             fun q hq => by have : (⟨q, hq⟩ : {q // q ∈ S}) ∈ S.attach := Finset.mem_attach _ _; simp [hne] at this⟩⟩
      obtain ⟨ε₅, hε₅_pos, hε₅_le, hε₅_S⟩ := hε_S
      -- Sard `2 < 4` on `Option (Fin m)`: clear `IBox j` against ALL `CircleSep δ_diag` self-pairs AND ALL `C k`!
      let s_bad : Option (Fin m) → Set (Euc 2)
        | none => {u : Euc 2 | u 0 ∈ IBox j ∧ u 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ γ (u 1) ∈ (e_e j).source}
        | some k => {u : Euc 2 | u 0 ∈ IBox j ∧ u 1 ∈ Set.Icc (0 : ℝ) (2 * Real.pi) ∧ C k (u 1) ∈ (e_e j).source}
      let f_bad : Option (Fin m) → Euc 2 → Euc4
        | none => fun u => (e_e j) (γ (u 1)) - (e_e j) (γ (u 0))
        | some k => fun u => (e_e j) (C k (u 1)) - (e_e j) (γ (u 0))
      have hfbad_diff : ∀ idx, DifferentiableOn ℝ (f_bad idx) (s_bad idx) := by
        intro idx u hu
        have hproj0 : ContMDiff (𝓘(ℝ, Euc 2)) 𝓘(ℝ, ℝ) ∞ (fun w : Euc 2 => w 0) :=
          (EuclideanSpace.proj (0 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contMDiff
        have hproj1 : ContMDiff (𝓘(ℝ, Euc 2)) 𝓘(ℝ, ℝ) ∞ (fun w : Euc 2 => w 1) :=
          (EuclideanSpace.proj (1 : Fin 2) : Euc 2 →L[ℝ] ℝ).contDiff.contMDiff
        cases idx with
        | none =>
          have hu0_src : γ (u 0) ∈ (e_e j).source :=
            hγ_PBox j hj_F (u 0) ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
          have h0_diff : DifferentiableAt ℝ (fun w : Euc 2 => (e_e j) (γ (w 0))) u := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => (e_e j) (γ (w 0))) u :=
              ((contMDiffOn_of_mem_maximalAtlas (hee_ma j)).contMDiffAt
                ((e_e j).open_source.mem_nhds hu0_src)).comp u ((hγ_sm (u 0)).comp u (hproj0 u))
            exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
          have h1_diff : DifferentiableAt ℝ (fun w : Euc 2 => (e_e j) (γ (w 1))) u := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => (e_e j) (γ (w 1))) u :=
              ((contMDiffOn_of_mem_maximalAtlas (hee_ma j)).contMDiffAt
                ((e_e j).open_source.mem_nhds hu.2.2)).comp u ((hγ_sm (u 1)).comp u (hproj1 u))
            exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
          exact (h1_diff.sub h0_diff).differentiableWithinAt
        | some k =>
          have hu0_src : γ (u 0) ∈ (e_e j).source :=
            hγ_PBox j hj_F (u 0) ⟨by linarith [hu.1.1], by linarith [hu.1.2]⟩
          have h0_diff : DifferentiableAt ℝ (fun w : Euc 2 => (e_e j) (γ (w 0))) u := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => (e_e j) (γ (w 0))) u :=
              ((contMDiffOn_of_mem_maximalAtlas (hee_ma j)).contMDiffAt
                ((e_e j).open_source.mem_nhds hu0_src)).comp u ((hγ_sm (u 0)).comp u (hproj0 u))
            exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
          have h1_diff : DifferentiableAt ℝ (fun w : Euc 2 => (e_e j) (C k (w 1))) u := by
            have h1 : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (fun w : Euc 2 => (e_e j) (C k (w 1))) u :=
              ((contMDiffOn_of_mem_maximalAtlas (hee_ma j)).contMDiffAt
                ((e_e j).open_source.mem_nhds hu.2.2)).comp u ((hC_sm k (u 1)).comp u (hproj1 u))
            exact (contMDiffAt_iff_contDiffAt.mp h1).differentiableAt (by simp)
          exact (h1_diff.sub h0_diff).differentiableWithinAt
      obtain ⟨v, hv_norm, hv_not⟩ :=
        exists_small_avoiding_countable_images_of_lt (m := 2) (n := 4) (by norm_num) hfbad_diff hε₅_pos
      have hv_e4 : ‖v‖ < ε₄ := lt_of_lt_of_le hv_norm hε₅_le
      have hv_e3 : ‖v‖ < ε₃ := lt_of_lt_of_le hv_e4 hε₄_le
      have hv_e2 : ‖v‖ < ε₂ := lt_of_lt_of_le hv_e3 hε₃_le
      have hv_e1 : ‖v‖ < ε₁ := lt_of_lt_of_le hv_e2 hε₂_le
      have hv_ev : ‖v‖ < ε_v := lt_of_lt_of_le hv_e1 hε₁_le
      refine ⟨γv v, hγv_sm v hv_ev, hγv_per v, hfix_keep v, hε₁_O v hv_e1,
        hε₂_L v hv_e2, hε₃_PBox v hv_e3,
        fun θ hθ => hdisj_C_of_compl (γv v) θ (hε₄_arcC v hv_e4 θ hθ), ?_, ?_⟩
      · intro q hq θ₁ hθ₁ θ₂ hsep
        rcases Finset.mem_insert.mp hq with hqj | hqS
        · rw [hqj] at hθ₁
          intro hEq
          have hfar2 : ∀ k : ℤ, ρ_e j ≤ |θ₂ - j.1 - (k : ℝ) * (2 * Real.pi)| := fun k => by
            have h1 := (circleSep_symm hsep) k
            have h2 : |θ₂ - θ₁ - (k : ℝ) * (2 * Real.pi)| ≤ |θ₂ - j.1 - (k : ℝ) * (2 * Real.pi)| + |j.1 - θ₁| := by
              have : θ₂ - θ₁ - (k : ℝ) * (2 * Real.pi) = (θ₂ - j.1 - (k : ℝ) * (2 * Real.pi)) + (j.1 - θ₁) := by ring
              rw [this]; exact abs_add_le _ _
            have h3 : |j.1 - θ₁| ≤ ρ_e j / 2 := abs_le.mpr ⟨by linarith [hθ₁.2], by linarith [hθ₁.1]⟩
            have h4 : 4 * δ_keep = δ_diag := by dsimp [δ_keep]; ring
            linarith
          have hγ2_eq : γv v θ₂ = γ θ₂ :=
            hγv_zero v θ₂ (perBump_zero_of_dist_ge hρj_pos hρj_pi hfar2)
          have hpb1 : perBump j.1 (ρ_e j) θ₁ = 1 :=
            perBump_one_of_abs_le hρj_pos hρj_pi (abs_le.mpr ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩)
          have hch1 := hγv_chart v hv_ev θ₁ ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
          rw [hpb1, one_smul] at hch1
          let l : ℤ := ⌊θ₂ / (2 * Real.pi)⌋
          let θ₂' : ℝ := θ₂ - (l : ℝ) * (2 * Real.pi)
          have hθ₂'_Icc : θ₂' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have h1 := Int.floor_le (θ₂ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (θ₂ / (2 * Real.pi))
            rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
            exact ⟨by dsimp [θ₂']; linarith, by dsimp [θ₂']; linarith⟩
          have hγ2'_eq : γ θ₂' = γv v θ₁ := by
            rw [circle_per_shift hγ_per θ₂ l, ← hγ2_eq, hEq]
          have hγ2'_src : γ θ₂' ∈ (e_e j).source := hγ2'_eq ▸ hch1.1
          apply hv_not none
          refine ⟨WithLp.toLp 2 ![θ₁, θ₂'], ⟨hθ₁, hθ₂'_Icc, hγ2'_src⟩, ?_⟩
          change (e_e j) (γ θ₂') - (e_e j) (γ θ₁) = v
          rw [hγ2'_eq, hch1.2, add_sub_cancel_left]
        · exact (hε₅_S v hv_norm).2 q hqS θ₁ hθ₁ θ₂ hsep
      · intro q hq θ₁ hθ₁ k φ
        rcases Finset.mem_insert.mp hq with hqj | hqS
        · rw [hqj] at hθ₁
          intro hEq
          have hpb1 : perBump j.1 (ρ_e j) θ₁ = 1 :=
            perBump_one_of_abs_le hρj_pos hρj_pi (abs_le.mpr ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩)
          have hch1 := hγv_chart v hv_ev θ₁ ⟨by linarith [hθ₁.1], by linarith [hθ₁.2]⟩
          rw [hpb1, one_smul] at hch1
          let l : ℤ := ⌊φ / (2 * Real.pi)⌋
          let φ' : ℝ := φ - (l : ℝ) * (2 * Real.pi)
          have hφ'_Icc : φ' ∈ Set.Icc (0 : ℝ) (2 * Real.pi) := by
            have h1 := Int.floor_le (φ / (2 * Real.pi)); have h2 := Int.lt_floor_add_one (φ / (2 * Real.pi))
            rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
            exact ⟨by dsimp [φ']; linarith, by dsimp [φ']; linarith⟩
          have hC'_eq : C k φ' = γv v θ₁ := by
            rw [circle_per_shift (hC_per k) φ l, hEq]
          have hC'_src : C k φ' ∈ (e_e j).source := hC'_eq ▸ hch1.1
          apply hv_not (some k)
          refine ⟨WithLp.toLp 2 ![θ₁, φ'], ⟨hθ₁, hφ'_Icc, hC'_src⟩, ?_⟩
          change (e_e j) (C k φ') - (e_e j) (γ θ₁) = v
          rw [hC'_eq, hch1.2, add_sub_cancel_left]
        · exact (hε₅_S v hv_norm).1 q hqS θ₁ hθ₁ k φ
  obtain ⟨γ, hγ_sm, hγ_per, hγ_arc, hγ_O, hγ_L, _, hγ_arcC, hγ_Fself, hγ_FC⟩ := hInd F_emb Subset.rfl
  obtain ⟨hγ_imm, hγ_locinj⟩ := hLfin_implies γ hγ_sm hγ_per hγ_L
  refine ⟨δ_keep, γ, hδk_pos, hδk_le, hγ_sm, hγ_per, hγ_arc, hγ_O, hγ_imm, ?_, ?_⟩
  · -- Global injectivity on `[0, 2π)`:
    intro θ₁ hθ₁ θ₂ hθ₂ hEq
    by_contra hne
    by_cases hlt1 : |θ₁ - θ₂| < 2 * δ_diag
    · exact hγ_locinj θ₁ θ₂ (abs_pos.mpr (sub_ne_zero.mpr hne)) hlt1 hEq
    · by_cases hlt2 : 2 * Real.pi - |θ₁ - θ₂| < 2 * δ_diag
      · rcases lt_or_gt_of_ne hne with h12 | h21
        · have habs : |θ₁ - θ₂| = θ₂ - θ₁ := by rw [abs_of_neg (sub_neg.mpr h12)]; ring
          rw [habs] at hlt2
          have hne_s : 0 < |(θ₁ + 2 * Real.pi) - θ₂| := abs_pos.mpr (by linarith [hθ₁.1, hθ₂.2])
          have hlt_s : |(θ₁ + 2 * Real.pi) - θ₂| < 2 * δ_diag := by
            rw [abs_of_pos (by linarith [hθ₁.1, hθ₂.2])]; linarith
          exact hγ_locinj (θ₁ + 2 * Real.pi) θ₂ hne_s hlt_s (by rw [hγ_per]; exact hEq)
        · have habs : |θ₁ - θ₂| = θ₁ - θ₂ := abs_of_pos (sub_pos.mpr h21)
          rw [habs] at hlt2
          have hne_s : 0 < |θ₁ - (θ₂ + 2 * Real.pi)| := abs_pos.mpr (by linarith [hθ₁.2, hθ₂.1])
          have hlt_s : |θ₁ - (θ₂ + 2 * Real.pi)| < 2 * δ_diag := by
            rw [abs_of_neg (by linarith [hθ₁.2, hθ₂.1])]; linarith
          exact hγ_locinj θ₁ (θ₂ + 2 * Real.pi) hne_s hlt_s (by rw [hγ_per]; exact hEq)
      · have hsep : CircleSep δ_diag θ₁ θ₂ :=
          circleSep_of_Ico_dist_ge (by linarith) hθ₁ hθ₂ ⟨by linarith [not_lt.mp hlt1], by linarith [not_lt.mp hlt2]⟩
        by_cases h1K : θ₁ ∈ K_emb
        · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFemb_cov h1K)
          exact hγ_Fself q hqF θ₁ ⟨hq_in.1.le, hq_in.2.le⟩ θ₂ hsep hEq
        · by_cases h2K : θ₂ ∈ K_emb
          · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFemb_cov h2K)
            exact hγ_Fself q hqF θ₂ ⟨hq_in.1.le, hq_in.2.le⟩ θ₁ (circleSep_symm hsep) hEq.symm
          · -- Impossible: both `θ₁, θ₂` lie in `[0, 2*δ_keep) ∪ (2π - 2*δ_keep, 2π)`, so circular distance `< 4*δ_keep = δ_diag`!
            have h1_or : θ₁ < 2 * δ_keep ∨ 2 * Real.pi - 2 * δ_keep < θ₁ := by
              by_contra hn; push Not at hn; exact h1K ⟨hn.1, hn.2⟩
            have h2_or : θ₂ < 2 * δ_keep ∨ 2 * Real.pi - 2 * δ_keep < θ₂ := by
              by_contra hn; push Not at hn; exact h2K ⟨hn.1, hn.2⟩
            have h4dk : 4 * δ_keep = δ_diag := by dsimp [δ_keep]; ring
            rcases h1_or with h1a | h1b <;> rcases h2_or with h2a | h2b
            · have h0 := hsep 0; simp only [Int.cast_zero, zero_mul, sub_zero] at h0
              have : |θ₁ - θ₂| < δ_diag := abs_lt.mpr ⟨by linarith [hθ₁.1], by linarith [hθ₂.1]⟩
              linarith
            · have h0 := hsep (-1); push_cast at h0
              have : |θ₁ - θ₂ - -1 * (2 * Real.pi)| < δ_diag := abs_lt.mpr ⟨by linarith [hθ₁.1, hθ₂.2], by linarith [hθ₁.1, hθ₂.2]⟩
              linarith
            · have h0 := hsep 1; push_cast at h0
              have : |θ₁ - θ₂ - 1 * (2 * Real.pi)| < δ_diag := abs_lt.mpr ⟨by linarith [hθ₁.2, hθ₂.1], by linarith [hθ₁.2, hθ₂.1]⟩
              linarith
            · have h0 := hsep 0; simp only [Int.cast_zero, zero_mul, sub_zero] at h0
              have : |θ₁ - θ₂| < δ_diag := abs_lt.mpr ⟨by linarith [hθ₁.2, hθ₂.2], by linarith [hθ₁.2, hθ₂.2]⟩
              linarith
  · -- Global disjointness from every `C k`:
    intro k θ₁ θ₂
    let l : ℤ := ⌊(θ₁ + 2 * δ_keep) / (2 * Real.pi)⌋
    let θ₁' : ℝ := θ₁ - (l : ℝ) * (2 * Real.pi)
    have hθ₁'_mem : θ₁' ∈ Set.Ico (-2 * δ_keep) (2 * Real.pi - 2 * δ_keep) := by
      have h1 := Int.floor_le ((θ₁ + 2 * δ_keep) / (2 * Real.pi))
      have h2 := Int.lt_floor_add_one ((θ₁ + 2 * δ_keep) / (2 * Real.pi))
      rw [le_div_iff₀ h2pi_pos] at h1; rw [div_lt_iff₀ h2pi_pos] at h2
      exact ⟨by dsimp [θ₁']; linarith, by dsimp [θ₁']; linarith⟩
    rw [← circle_per_shift hγ_per θ₁ l]
    by_cases hK : θ₁' ∈ K_emb
    · obtain ⟨q, hqF, hq_in⟩ := Set.mem_iUnion₂.mp (hFemb_cov hK)
      exact hγ_FC q hqF θ₁' ⟨hq_in.1.le, hq_in.2.le⟩ k θ₂
    · have harc : θ₁' ∈ K_arc2 :=
        ⟨hθ₁'_mem.1, by by_contra hgt; exact hK ⟨(not_le.mp hgt).le, hθ₁'_mem.2.le⟩⟩
      exact hγ_arcC θ₁' harc k θ₂

end CirclePerturb1D

#print axioms w2_swarm_smooth_embedded_circle_of_arc_and_path_4d

end Poincare4DModern.Outer.Close6
