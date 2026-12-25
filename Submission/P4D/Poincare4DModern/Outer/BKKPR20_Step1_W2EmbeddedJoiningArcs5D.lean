import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2SmoothJoiningCurves5D
import Submission.P4D.Poincare4DModern.Outer.MiddleLevelOneConnectedAndCollar5D
import Submission.P4D.Poincare4DModern.DiffTop.GuidingArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Smooth embedded arcs in dimension five avoiding closed countable smooth two-dimensional traces.
The proof uses local chart perturbations with the Sard dimension inequalities
1 < 5, 2 < 5 and 3 < 5. -/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function MeasureTheory
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Topology ContDiff Manifold BigOperators RealInnerProductSpace
private abbrev Euc5 := Euc 5

private lemma exists_smooth_bump_1d {r₁ s₁ s₂ r₂ : ℝ} (h1 : r₁ < s₁) (_h2 : s₁ ≤ s₂) (h3 : s₂ < r₂) :
    ∃ χ : ℝ → ℝ,
      ContDiff ℝ ∞ χ ∧
      (∀ t, 0 ≤ χ t ∧ χ t ≤ 1) ∧
      (∀ t ∈ Set.Icc s₁ s₂, χ t = 1) ∧
      (∀ t ∉ Set.Ioo r₁ r₂, χ t = 0) := by
  let e1 : ℝ ≃L[ℝ] Euc 1 :=
    (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
      (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
  have he1_apply : ∀ t : ℝ, (e1 t) 0 = t := fun _ => rfl
  let K : Set (Euc 1) := e1 '' Set.Icc s₁ s₂
  let U : Set (Euc 1) := e1 '' Set.Ioo r₁ r₂
  have hK_cpt : IsCompact K := isCompact_Icc.image e1.continuous
  have hU_open : IsOpen U := by
    have hEq : U = (fun x : Euc 1 => x 0) ⁻¹' Set.Ioo r₁ r₂ := by
      ext x; constructor
      · rintro ⟨t, ht, rfl⟩; exact ht
      · intro hx; refine ⟨x 0, hx, ?_⟩; ext i; fin_cases i; rfl
    rw [hEq]; exact isOpen_Ioo.preimage (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous
  have hKU : K ⊆ U := Set.image_mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
  obtain ⟨g, hg_cd, hg_rng, hg_one, hg_zero⟩ :=
    exists_smooth_cutoff_between_compact_open hK_cpt hU_open hKU
  refine ⟨g ∘ e1, hg_cd.comp e1.contDiff, fun t => hg_rng (e1 t),
    fun t ht => hg_one (e1 t) ⟨t, ht, rfl⟩, fun t ht => hg_zero (e1 t) ?_⟩
  rintro ⟨s, hs, hEq⟩
  have hst : s = t := e1.injective hEq
  exact ht (hst ▸ hs)

/-- Local smooth chart perturbation `pertCurve5D e γ φ r₁ r₂ v` of a curve `γ : ℝ → M` inside
chart `e` along `Ioo r₁ r₂`, where `φ` vanishes outside a strictly smaller open subinterval
`Ioo r₁' r₂' ⊂ Icc r₁' r₂' ⊂ Ioo r₁ r₂`! -/
private def pertCurve5D {M : Type*} [TopologicalSpace M] (e : OpenPartialHomeomorph M Euc5) (γ : ℝ → M)
    (φ : ℝ → ℝ) (r₁ r₂ : ℝ) (v : Euc5) (t : ℝ) : M :=
  if t ∈ Set.Ioo r₁ r₂ then e.symm (e (γ t) + φ t • v) else γ t

/-- Joint `C^∞` regularity, derivative formula, and uniform `C⁰`/`C¹`/embedding stability of
`pertCurve5D e γ φ r₁ r₂ v` for sufficiently small `‖v‖ < ε`! -/
private lemma pertCurve5D_regularity_and_stability
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0) :
    ∃ ε₀ > 0,
      (∀ v : Euc5, ‖v‖ < ε₀ → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target) ∧
      (∀ v : Euc5, ‖v‖ < ε₀ →
        ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (pertCurve5D e γ φ r₁ r₂ v) (Set.Ioo a b)) ∧
      (∀ v : Euc5, ‖v‖ < ε₀ → ∀ t ∈ Set.Ioo r₁ r₂,
        e (pertCurve5D e γ φ r₁ r₂ v t) = e (γ t) + φ t • v ∧
        deriv (e ∘ pertCurve5D e γ φ r₁ r₂ v) t = deriv (e ∘ γ) t + deriv φ t • v) ∧
      (∀ v : Euc5, ∀ t ∉ Set.Ioo r₁' r₂', pertCurve5D e γ φ r₁ r₂ v t = γ t) ∧
      ContMDiffOn (𝓘(ℝ, ℝ × Euc5)) (𝓘(ℝ, Euc5)) ∞
        (fun p : ℝ × Euc5 => pertCurve5D e γ φ r₁ r₂ p.2 p.1)
        (Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε₀) ∧
      (∀ v : Euc5, ‖v‖ < ε₀ → ∀ t ∈ Set.Ioo a b, ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M →
        pertCurve5D e γ φ r₁ r₂ v t ∈ ch.source →
        deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ v) t =
          fderiv ℝ (fun p : ℝ × Euc5 => ch (pertCurve5D e γ φ r₁ r₂ p.2 p.1)) (t, v) (1, 0)) := by
  -- Step 1: Compactness of `e (γ '' Icc r₁ r₂) ⊆ e.target` gives `ε₀ > 0`!
  have hIcc_Ioo : Set.Icc r₁ r₂ ⊆ Set.Ioo a b := fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have heγ_cd : ContDiffOn ℝ ∞ (e ∘ γ) (Set.Ioo a b ∩ γ ⁻¹' e.source) :=
    contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas he_max).comp (hγ_sm.mono Set.inter_subset_left) Set.inter_subset_right
  have hO_esrc : IsOpen (Set.Ioo a b ∩ γ ⁻¹' e.source) :=
    hγ_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
  have hIcc_O : Set.Icc r₁ r₂ ⊆ Set.Ioo a b ∩ γ ⁻¹' e.source := fun t ht => ⟨hIcc_Ioo ht, hγ_esrc t ht⟩
  have hK_cpt : IsCompact ((e ∘ γ) '' Set.Icc r₁ r₂) :=
    isCompact_Icc.image_of_continuousOn (heγ_cd.continuousOn.mono hIcc_O)
  have hK_tgt : (e ∘ γ) '' Set.Icc r₁ r₂ ⊆ e.target := by
    rintro _ ⟨t, ht, rfl⟩; exact e.map_source (hγ_esrc t ht)
  obtain ⟨δ_tgt, hδtgt_pos, hδtgt_sub⟩ : ∃ δ > 0, ∀ x ∈ (e ∘ γ) '' Set.Icc r₁ r₂, Metric.ball x δ ⊆ e.target := by
    have hcov : ∀ x : Euc5, ∃ ρ > 0, x ∈ (e ∘ γ) '' Set.Icc r₁ r₂ → Metric.ball x ρ ⊆ e.target := fun x => by
      by_cases hx : x ∈ (e ∘ γ) '' Set.Icc r₁ r₂
      · obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp e.open_target x (hK_tgt hx)
        exact ⟨ρ, hρ, fun _ => hsub⟩
      · exact ⟨1, zero_lt_one, fun h => False.elim (hx h)⟩
    choose ρ hρ_pos hρ_sub using hcov
    have hK_ne : ((e ∘ γ) '' Set.Icc r₁ r₂).Nonempty := ⟨e (γ r₁), r₁, ⟨le_rfl, by linarith⟩, rfl⟩
    obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hK_cpt.elim_finite_subcover_image
      (fun _ _ => Metric.isOpen_ball) (fun x hx => mem_iUnion₂.mpr ⟨x, hx, Metric.mem_ball_self (half_pos (hρ_pos x))⟩)
    have hF_ne : F.Nonempty := by
      rcases hK_ne with ⟨x₀, hx₀⟩; obtain ⟨y, hyF, _⟩ := mem_iUnion₂.mp (hF_cov hx₀); exact ⟨y, hyF⟩
    let Ffin := hF_fin.toFinset
    have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
    let δ : ℝ := Ffin.inf' hFfin_ne fun x => ρ x / 2
    have hδ_pos : 0 < δ := by rw [Finset.lt_inf'_iff]; intro x _; exact half_pos (hρ_pos x)
    refine ⟨δ, hδ_pos, fun x hx y hy => ?_⟩
    obtain ⟨w, hwF, hxw⟩ := mem_iUnion₂.mp (hF_cov hx)
    have hδ_le : δ ≤ ρ w / 2 := Finset.inf'_le (f := fun x => ρ x / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    rw [Metric.mem_ball] at hxw hy
    exact hρ_sub w (hFK hwF) (Metric.mem_ball.mpr (by linarith [dist_triangle y x w]))
  obtain ⟨Mφ, hMφ_pos, hMφ_bd⟩ : ∃ M > 0, ∀ t ∈ Set.Icc r₁ r₂, |φ t| ≤ M := by
    obtain ⟨t₀, _, ht₀_max⟩ := (isCompact_Icc (a := r₁) (b := r₂)).exists_isMaxOn
      ⟨r₁, le_rfl, by linarith⟩ hφ_cd.continuous.abs.continuousOn
    exact ⟨|φ t₀| + 1, by positivity, fun t ht => by
      have h1 : |φ t| ≤ |φ t₀| := ht₀_max ht
      linarith⟩
  let ε₀ : ℝ := δ_tgt / (Mφ + 1)
  have hε₀_pos : 0 < ε₀ := div_pos hδtgt_pos (by positivity)
  have hmaps_tgt : ∀ v : Euc5, ‖v‖ < ε₀ → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target := by
    intro v hv t ht
    refine hδtgt_sub (e (γ t)) ⟨t, ht, rfl⟩ ?_
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs]
    have h1 : |φ t| * ‖v‖ ≤ Mφ * ‖v‖ := mul_le_mul_of_nonneg_right (hMφ_bd t ht) (norm_nonneg v)
    have h2 : Mφ * ε₀ < δ_tgt := by
      dsimp only [ε₀]; rw [mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < Mφ + 1)]
      nlinarith [hδtgt_pos]
    nlinarith [hMφ_pos]
  have hEq_outside : ∀ v : Euc5, ∀ t ∉ Set.Ioo r₁' r₂', pertCurve5D e γ φ r₁ r₂ v t = γ t := by
    intro v t ht
    dsimp only [pertCurve5D]
    split_ifs with hIoo
    · rw [hφ_supp t ht, zero_smul, add_zero, e.left_inv (hγ_esrc t ⟨hIoo.1.le, hIoo.2.le⟩)]
    · rfl
  -- Step 2: Joint `ContMDiffOn ∞` on `Ioo a b ×ˢ ball 0 ε₀` by covering with TWO open sets!
  have hjoint_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc5)) (𝓘(ℝ, Euc5)) ∞
      (fun p : ℝ × Euc5 => pertCurve5D e γ φ r₁ r₂ p.2 p.1)
      (Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε₀) := by
    intro ⟨t, v⟩ ⟨ht, hv⟩
    rw [Metric.mem_ball, dist_zero_right] at hv
    by_cases hIoo : t ∈ Set.Ioo r₁ r₂
    · have hO : IsOpen (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc5) ε₀) := isOpen_Ioo.prod Metric.isOpen_ball
      have hmem : (t, v) ∈ Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc5) ε₀ :=
        ⟨hIoo, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
      have hadd_cd : ContDiffOn ℝ ∞ (fun p : ℝ × Euc5 => e (γ p.1) + φ p.1 • p.2)
          (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc5) ε₀) :=
        ((heγ_cd.mono (t := Set.Ioo r₁ r₂) fun s hs => hIcc_O ⟨hs.1.le, hs.2.le⟩).comp contDiff_fst.contDiffOn
          fun _ hp => (by exact hp.1)).add
          ((hφ_cd.comp contDiff_fst).contDiffOn.smul contDiff_snd.contDiffOn)
      have hloc_sm : ContMDiffOn (𝓘(ℝ, ℝ × Euc5)) (𝓘(ℝ, Euc5)) ∞
          (fun p : ℝ × Euc5 => e.symm (e (γ p.1) + φ p.1 • p.2))
          (Set.Ioo r₁ r₂ ×ˢ Metric.ball (0 : Euc5) ε₀) :=
        (contMDiffOn_symm_of_mem_maximalAtlas he_max).comp hadd_cd.contMDiffOn
          fun p hp => hmaps_tgt p.2 (by simpa [Metric.mem_ball, dist_zero_right] using hp.2) p.1
            ⟨hp.1.1.le, hp.1.2.le⟩
      have hev : (fun p : ℝ × Euc5 => pertCurve5D e γ φ r₁ r₂ p.2 p.1) =ᶠ[𝓝 (t, v)]
          (fun p : ℝ × Euc5 => e.symm (e (γ p.1) + φ p.1 • p.2)) := by
        filter_upwards [hO.mem_nhds hmem] with p hp
        dsimp only [pertCurve5D]; simp only [hp.1, ↓reduceIte]
      exact ((hloc_sm.contMDiffAt (hO.mem_nhds hmem)).congr_of_eventuallyEq hev).contMDiffWithinAt
    · have hnot : t ∉ Set.Icc r₁' r₂' := fun h => hIoo ⟨by linarith [h.1], by linarith [h.2]⟩
      have hO : IsOpen ((Set.Ioo a b \ Set.Icc r₁' r₂') ×ˢ Metric.ball (0 : Euc5) ε₀) :=
        (isOpen_Ioo.sdiff isClosed_Icc).prod Metric.isOpen_ball
      have hmem : (t, v) ∈ (Set.Ioo a b \ Set.Icc r₁' r₂') ×ˢ Metric.ball (0 : Euc5) ε₀ :=
        ⟨⟨ht, hnot⟩, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
      have hev : (fun p : ℝ × Euc5 => pertCurve5D e γ φ r₁ r₂ p.2 p.1) =ᶠ[𝓝 (t, v)]
          (fun p : ℝ × Euc5 => γ p.1) := by
        filter_upwards [hO.mem_nhds hmem] with p hp
        exact hEq_outside p.2 p.1 (fun h => hp.1.2 ⟨h.1.le, h.2.le⟩)
      have hγ_fst : ContMDiffAt (𝓘(ℝ, ℝ × Euc5)) (𝓘(ℝ, Euc5)) ∞ (fun p : ℝ × Euc5 => γ p.1) (t, v) :=
        (hγ_sm.contMDiffAt (isOpen_Ioo.mem_nhds ht)).comp (t, v) contDiffAt_fst.contMDiffAt
      exact (hγ_fst.congr_of_eventuallyEq hev).contMDiffWithinAt
  have hv_sm : ∀ v : Euc5, ‖v‖ < ε₀ →
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (pertCurve5D e γ φ r₁ r₂ v) (Set.Ioo a b) := fun v hv =>
    hjoint_sm.comp (contDiff_id.prodMk contDiff_const).contMDiff.contMDiffOn
      fun t ht => ⟨ht, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩
  refine ⟨ε₀, hε₀_pos, hmaps_tgt, hv_sm, fun v hv t ht => ?_, hEq_outside, hjoint_sm,
    fun v hv t ht ch hch_max hsrc => ?_⟩
  · have he_eq : ∀ s ∈ Set.Ioo r₁ r₂, e (pertCurve5D e γ φ r₁ r₂ v s) = e (γ s) + φ s • v := fun s hs => by
      dsimp only [pertCurve5D]; rw [ite_eq_left hs]
      exact e.right_inv (hmaps_tgt v hv s ⟨hs.1.le, hs.2.le⟩)
    refine ⟨he_eq t ht, ?_⟩
    have hev : (e ∘ pertCurve5D e γ φ r₁ r₂ v) =ᶠ[𝓝 t] fun s => e (γ s) + φ s • v := by
      filter_upwards [isOpen_Ioo.mem_nhds ht] with s hs; exact he_eq s hs
    rw [hev.deriv_eq]
    have hd1 : HasDerivAt (e ∘ γ) (deriv (e ∘ γ) t) t :=
      ((heγ_cd.contDiffAt (hO_esrc.mem_nhds (hIcc_O ⟨ht.1.le, ht.2.le⟩))).differentiableAt (by simp)).hasDerivAt
    have hd2 : HasDerivAt (fun s => φ s • v) (deriv φ t • v) t :=
      ((hφ_cd.contDiffAt.differentiableAt (by simp)).hasDerivAt).smul_const v
    exact (hd1.fun_add hd2).deriv
  · -- Partial derivative identity: `deriv (ch ∘ pertCurve v) t = fderiv (ch ∘ pertCurve) (t, v) (1, 0)`!
    have hO_ch : IsOpen ((Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε₀) ∩
        (fun p : ℝ × Euc5 => pertCurve5D e γ φ r₁ r₂ p.2 p.1) ⁻¹' ch.source) :=
      hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) ch.open_source
    have hcd_p : ContDiffAt ℝ ∞ (fun p : ℝ × Euc5 => ch (pertCurve5D e γ φ r₁ r₂ p.2 p.1)) (t, v) :=
      contMDiffAt_iff_contDiffAt.mp <|
        ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hsrc)).comp (t, v)
          (hjoint_sm.contMDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
            ⟨ht, by simpa [Metric.mem_ball, dist_zero_right] using hv⟩))
    have hline : HasDerivAt (fun s : ℝ => (s, v)) (1, (0 : Euc5)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t v)
    exact ((hcd_p.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t hline).deriv

/-- **Quantitative Openness / Stability of `pertCurve5D`**:
For any `γ : ℝ → M` (`C^∞` on `Ioo a b`) and chart perturbation `pertCurve5D e γ φ r₁ r₂ v`:
1. If `γ '' K_sub ⊆ W` (`K_sub ⊆ Ioo a b` compact, `W` open), then `∃ ε > 0`, `‖v‖ < ε → pertCurve '' K_sub ⊆ W`.
2. If `deriv (ch ∘ γ) t ≠ 0` on compact `K_imm ⊆ Ioo a b`, then `∃ ε > 0`, `‖v‖ < ε → deriv ≠ 0` on `K_imm`.
3. If `γ` is an injective immersion on `Icc a₁ b₁ ⊆ Ioo a b`, then `∃ ε > 0`, `‖v‖ < ε → Set.InjOn (pertCurve v) (Icc a₁ b₁)`! -/
private lemma pertCurve5D_stability_open_imm_emb
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ)
    (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {K_open : Set ℝ} (hKopen_cpt : IsCompact K_open) (hKopen_sub : K_open ⊆ Set.Ioo a b)
    {W : Set M} (hW_open : IsOpen W) (hγ_W : γ '' K_open ⊆ W)
    {K_imm : Set ℝ} (hKimm_cpt : IsCompact K_imm) (hKimm_sub : K_imm ⊆ Set.Ioo a b)
    (hγ_immK : ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc5),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) :
    ∃ ε > 0,
      (∀ v : Euc5, ‖v‖ < ε → ∀ t ∈ Set.Icc r₁ r₂, e (γ t) + φ t • v ∈ e.target) ∧
      (∀ v : Euc5, ‖v‖ < ε → ∀ t ∈ K_open, pertCurve5D e γ φ r₁ r₂ v t ∈ W) ∧
      (∀ v : Euc5, ‖v‖ < ε → ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M →
        pertCurve5D e γ φ r₁ r₂ v t ∈ ch.source → deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ v) t ≠ 0) ∧
      (∀ (a₁ b₁ : ℝ), Set.Icc a₁ b₁ ⊆ K_imm → Set.InjOn γ (Set.Icc a₁ b₁) →
        ∃ ε_emb > 0, ε_emb ≤ ε ∧ ∀ v : Euc5, ‖v‖ < ε_emb →
          Set.InjOn (pertCurve5D e γ φ r₁ r₂ v) (Set.Icc a₁ b₁)) := by
  obtain ⟨ε₀, hε₀_pos, hmaps_tgt, _, _, _, hjoint_sm, hderiv_eq⟩ :=
    pertCurve5D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
  let P : ℝ × Euc5 → M := fun p => pertCurve5D e γ φ r₁ r₂ p.2 p.1
  have hP0 : ∀ t ∈ Set.Ioo a b, P (t, 0) = γ t := fun t _ => by
    dsimp only [P, pertCurve5D]; split_ifs with h
    · rw [smul_zero, add_zero, e.left_inv (hγ_esrc t ⟨h.1.le, h.2.le⟩)]
    · rfl
  -- Part A: Tube lemma for `K_open` staying in `W`!
  have hεW_ex : ∃ ε_W > 0, ε_W ≤ ε₀ ∧ ∀ v : Euc5, ‖v‖ < ε_W → ∀ t ∈ K_open, P (t, v) ∈ W := by
    let O_W : Set (ℝ × Euc5) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε₀) ∩ P ⁻¹' W
    have hOW_open : IsOpen O_W :=
      hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) hW_open
    have hsub : K_open ×ˢ ({(0 : Euc5)} : Set Euc5) ⊆ O_W := by
      rintro ⟨t, v⟩ ⟨ht, hv⟩
      rw [Set.mem_singleton_iff] at hv; subst hv
      refine ⟨⟨hKopen_sub ht, Metric.mem_ball_self hε₀_pos⟩, ?_⟩
      change P (t, 0) ∈ W; rw [hP0 t (hKopen_sub ht)]; exact hγ_W ⟨t, ht, rfl⟩
    obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, h0U₂, hprod⟩ :=
      generalized_tube_lemma hKopen_cpt isCompact_singleton hOW_open hsub
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU₂_open 0 (h0U₂ rfl)
    refine ⟨min ε₀ ρ, lt_min hε₀_pos hρ_pos, min_le_left _ _, fun v hv t ht => ?_⟩
    have hv_ball : v ∈ Metric.ball (0 : Euc5) ρ := by
      rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _)
    have hmem : (t, v) ∈ O_W := hprod (Set.mk_mem_prod (hKU₁ ht) (hρ_sub hv_ball))
    exact hmem.2
  obtain ⟨ε_W, hεW_pos, hεW_le, hεW_prop⟩ := hεW_ex
  -- Part B: Tube lemma for `deriv ≠ 0` on `K_imm`!
  have hεI_ex : ∃ ε_I > 0, ε_I ≤ ε_W ∧
      ∀ v : Euc5, ‖v‖ < ε_I → ∀ t ∈ K_imm, ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → P (t, v) ∈ ch.source →
        deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ v) t ≠ 0 := by
    have hpt_open : ∀ t₀ ∈ K_imm, ∃ (U_t : Set ℝ) (δ_t : ℝ),
        IsOpen U_t ∧ t₀ ∈ U_t ∧ U_t ⊆ Set.Ioo a b ∧ 0 < δ_t ∧ δ_t ≤ ε_W ∧
        ∀ t ∈ U_t, ∀ v : Euc5, ‖v‖ < δ_t →
          P (t, v) ∈ (chartAt Euc5 (γ t₀)).source ∧
          deriv (chartAt Euc5 (γ t₀) ∘ pertCurve5D e γ φ r₁ r₂ v) t ≠ 0 := by
      intro t₀ ht₀
      let ch₀ := chartAt Euc5 (γ t₀)
      have hch₀_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ t₀)
      have hsrc₀ : γ t₀ ∈ ch₀.source := mem_chart_source Euc5 (γ t₀)
      let O₀ : Set (ℝ × Euc5) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε_W) ∩ P ⁻¹' ch₀.source
      have hO₀_open : IsOpen O₀ :=
        (hjoint_sm.continuousOn.mono (Set.prod_mono Subset.rfl (Metric.ball_subset_ball hεW_le))).isOpen_inter_preimage
          (isOpen_Ioo.prod Metric.isOpen_ball) ch₀.open_source
      have ht₀0_O₀ : (t₀, (0 : Euc5)) ∈ O₀ :=
        ⟨⟨hKimm_sub ht₀, Metric.mem_ball_self hεW_pos⟩, by change P (t₀, 0) ∈ ch₀.source; rwa [hP0 t₀ (hKimm_sub ht₀)]⟩
      have hcomp_cd : ContDiffOn ℝ ∞ (ch₀ ∘ P) O₀ :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas hch₀_max).comp
            (hjoint_sm.mono (by exact fun p hp => ⟨hp.1.1, Metric.ball_subset_ball hεW_le hp.1.2⟩)) Set.inter_subset_right
      have hdf_cont : ContinuousOn (fun p : ℝ × Euc5 => fderiv ℝ (ch₀ ∘ P) p (1, 0)) O₀ :=
        ((ContinuousLinearMap.apply ℝ Euc5 ((1 : ℝ), (0 : Euc5))).continuous.comp_continuousOn
          (hcomp_cd.fderiv_of_isOpen hO₀_open (m := 0) (by simp)).continuousOn)
      let O₁ : Set (ℝ × Euc5) := {p ∈ O₀ | fderiv ℝ (ch₀ ∘ P) p (1, 0) ≠ 0}
      have hO₁_open : IsOpen O₁ := hdf_cont.isOpen_inter_preimage hO₀_open isOpen_ne
      have ht₀_O₁ : (t₀, (0 : Euc5)) ∈ O₁ := by
        refine ⟨ht₀0_O₀, ?_⟩
        have hEq_d := hderiv_eq 0 (by simpa using hε₀_pos) t₀ (hKimm_sub ht₀) ch₀ hch₀_max
          (by change P (t₀, 0) ∈ ch₀.source; rwa [hP0 t₀ (hKimm_sub ht₀)])
        have hP0_fn : (ch₀ ∘ pertCurve5D e γ φ r₁ r₂ 0) =ᶠ[𝓝 t₀] (ch₀ ∘ γ) := by
          filter_upwards [isOpen_Ioo.mem_nhds (hKimm_sub ht₀)] with s hs
          change ch₀ (P (s, 0)) = ch₀ (γ s); rw [hP0 s hs]
        change (fderiv ℝ (fun p : ℝ × Euc5 => ch₀ (pertCurve5D e γ φ r₁ r₂ p.2 p.1)) (t₀, 0)) (1, 0) ≠ 0
        rw [← hEq_d, hP0_fn.deriv_eq]
        exact hγ_immK t₀ ht₀ ch₀ hch₀_max hsrc₀
      obtain ⟨U_t, V_v, hUt_open, hVv_open, ht₀U, h0V, hprod⟩ :=
        isOpen_prod_iff.mp hO₁_open t₀ 0 ht₀_O₁
      obtain ⟨δ_t, hδt_pos, hδt_sub⟩ := Metric.isOpen_iff.mp hVv_open 0 h0V
      refine ⟨U_t ∩ Set.Ioo a b, min ε_W δ_t, hUt_open.inter isOpen_Ioo, ⟨ht₀U, hKimm_sub ht₀⟩,
        Set.inter_subset_right, lt_min hεW_pos hδt_pos, min_le_left _ _, fun t ht v hv => ?_⟩
      have hv_V : v ∈ V_v := hδt_sub (by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _))
      have hmem1 : (t, v) ∈ O₁ := hprod (Set.mk_mem_prod ht.1 hv_V)
      refine ⟨hmem1.1.2, ?_⟩
      rw [hderiv_eq v (lt_of_lt_of_le hv ((min_le_left _ _).trans hεW_le)) t ht.2 ch₀ hch₀_max hmem1.1.2]
      exact hmem1.2
    -- Finite subcover of compact `K_imm`!
    by_cases hKne : K_imm.Nonempty
    · have hcov_all : ∀ t : ℝ, ∃ (U_t : Set ℝ) (δ_t : ℝ),
          IsOpen U_t ∧ (t ∈ K_imm → t ∈ U_t) ∧ 0 < δ_t ∧ δ_t ≤ ε_W ∧
          (t ∈ K_imm → ∀ s ∈ U_t, ∀ v : Euc5, ‖v‖ < δ_t →
            P (s, v) ∈ (chartAt Euc5 (γ t)).source ∧
            deriv (chartAt Euc5 (γ t) ∘ pertCurve5D e γ φ r₁ r₂ v) s ≠ 0) := fun t => by
        by_cases ht : t ∈ K_imm
        · obtain ⟨U_t, δ_t, hUo, htU, _, hδp, hδle, hprop⟩ := hpt_open t ht
          exact ⟨U_t, δ_t, hUo, fun _ => htU, hδp, hδle, fun _ => hprop⟩
        · exact ⟨Set.univ, ε_W, isOpen_univ, fun h => False.elim (ht h), hεW_pos, le_rfl, fun h => False.elim (ht h)⟩
      choose U_t δ_t hUt_open hUt_mem hδt_pos hδt_le hUt_prop using hcov_all
      obtain ⟨F, hFK, hF_fin, hF_cov⟩ := hKimm_cpt.elim_finite_subcover_image
        (fun t _ => hUt_open t) (fun t ht => mem_iUnion₂.mpr ⟨t, ht, hUt_mem t ht⟩)
      have hF_ne : F.Nonempty := by
        rcases hKne with ⟨t₀, ht₀⟩; obtain ⟨t₁, ht₁F, _⟩ := mem_iUnion₂.mp (hF_cov ht₀); exact ⟨t₁, ht₁F⟩
      let Ffin := hF_fin.toFinset
      have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
      let ε_I : ℝ := Ffin.inf' hFfin_ne δ_t
      have hεI_pos : 0 < ε_I := by rw [Finset.lt_inf'_iff]; intro t _; exact hδt_pos t
      have hεI_le : ε_I ≤ ε_W := by
        rcases hFfin_ne with ⟨t₀, ht₀⟩
        exact (Finset.inf'_le δ_t ht₀).trans (hδt_le t₀)
      refine ⟨ε_I, hεI_pos, hεI_le, fun v hv t ht ch hch_max hsrc => ?_⟩
      obtain ⟨t₀, ht₀F, htU₀⟩ := mem_iUnion₂.mp (hF_cov ht)
      have hv_t0 : ‖v‖ < δ_t t₀ := lt_of_lt_of_le hv (Finset.inf'_le δ_t ((Set.Finite.mem_toFinset _).mpr ht₀F))
      obtain ⟨hsrc0, hne0⟩ := hUt_prop t₀ (hFK ht₀F) t htU₀ v hv_t0
      -- Transfer non-vanishing derivative from `ch₀ = chartAt (γ t₀)` to arbitrary chart `ch`!
      let ch₀ := chartAt Euc5 (γ t₀)
      have hch₀_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ t₀)
      have hv_sm_t : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ (pertCurve5D e γ φ r₁ r₂ v) t :=
        (hjoint_sm.contMDiffAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
          ⟨hKimm_sub ht, by rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (hεI_le.trans hεW_le)⟩)).comp t
          (contDiffAt_id.prodMk contDiffAt_const).contMDiffAt
      have hev : (ch₀ ∘ pertCurve5D e γ φ r₁ r₂ v) =ᶠ[𝓝 t] (ch₀ ∘ ch.symm) ∘ (ch ∘ pertCurve5D e γ φ r₁ r₂ v) := by
        filter_upwards [hv_sm_t.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hsrc)] with s hs
        change ch₀ (pertCurve5D e γ φ r₁ r₂ v s) = ch₀ (ch.symm (ch (pertCurve5D e γ φ r₁ r₂ v s)))
        rw [ch.left_inv hs]
      have htr_cd : ContDiffAt ℝ ∞ (ch₀ ∘ ch.symm) (ch (P (t, v))) :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas hch₀_max).contMDiffAt
            (by rw [ch.left_inv hsrc]; exact ch₀.open_source.mem_nhds hsrc0)).comp (ch (P (t, v)))
            ((contMDiffOn_symm_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_target.mem_nhds (ch.map_source hsrc)))
      have hch_cd : ContDiffAt ℝ ∞ (ch ∘ pertCurve5D e γ φ r₁ r₂ v) t :=
        contMDiffAt_iff_contDiffAt.mp <|
          ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hsrc)).comp t hv_sm_t
      have hfd_eq : deriv (ch₀ ∘ pertCurve5D e γ φ r₁ r₂ v) t =
          fderiv ℝ (ch₀ ∘ ch.symm) (ch (P (t, v))) (deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ v) t) := by
        rw [hev.deriv_eq]
        exact ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
          (hch_cd.differentiableAt (by simp)).hasDerivAt).deriv
      intro hzero
      rw [hzero, map_zero] at hfd_eq
      exact hne0 hfd_eq
    · exact ⟨ε_W, hεW_pos, le_rfl, fun _ _ t ht => False.elim (hKne ⟨t, ht⟩)⟩
  obtain ⟨ε_I, hεI_pos, hεI_le, hεI_prop⟩ := hεI_ex
  refine ⟨ε_I, hεI_pos, fun v hv => hmaps_tgt v (lt_of_lt_of_le hv (hεI_le.trans hεW_le)),
    fun v hv => hεW_prop v (lt_of_lt_of_le hv hεI_le), hεI_prop, ?_⟩
  -- Part C: Global embedding stability on any `Icc a₁ b₁ ⊆ K_imm` via sequential compactness + 1D Rolle's theorem!
  intro a₁ b₁ hIcc_K hγ_inj
  by_contra hnot
  push Not at hnot
  have hbad : ∀ n : ℕ, ∃ (v : Euc5) (s t : ℝ),
      ‖v‖ < ε_I / ((n : ℝ) + 1) ∧ s ∈ Set.Icc a₁ b₁ ∧ t ∈ Set.Icc a₁ b₁ ∧
      s ≠ t ∧ P (s, v) = P (t, v) := by
    intro n
    have hrn_pos : 0 < ε_I / ((n : ℝ) + 1) := div_pos hεI_pos (by positivity)
    have hrn_le : ε_I / ((n : ℝ) + 1) ≤ ε_I :=
      div_le_self hεI_pos.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    obtain ⟨v, hv, hnot_inj⟩ := hnot (ε_I / ((n : ℝ) + 1)) hrn_pos hrn_le
    unfold Set.InjOn at hnot_inj; push Not at hnot_inj
    obtain ⟨s, hs, t, ht, hEq, hne⟩ := hnot_inj
    exact ⟨v, s, t, hv, hs, ht, hne, hEq⟩
  choose vSeq sSeq tSeq hvSeq hsSeq htSeq hst_ne hst_Eq using hbad
  obtain ⟨⟨s₀, t₀⟩, ⟨hs₀, ht₀⟩, ψ, hψ_mono, hψ_lim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun n => (sSeq n, tSeq n))
      fun n => ⟨hsSeq n, htSeq n⟩
  have hs_lim : Tendsto (sSeq ∘ ψ) atTop (𝓝 s₀) := (continuous_fst.tendsto (s₀, t₀)).comp hψ_lim
  have ht_lim : Tendsto (tSeq ∘ ψ) atTop (𝓝 t₀) := (continuous_snd.tendsto (s₀, t₀)).comp hψ_lim
  have hv_lim : Tendsto (vSeq ∘ ψ) atTop (𝓝 (0 : Euc5)) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h1 : Tendsto (fun n : ℕ => ε_I / ((ψ n : ℝ) + 1)) atTop (𝓝 0) :=
      (tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)).comp
        hψ_mono.tendsto_atTop
    exact squeeze_zero (fun _ => norm_nonneg _) (fun n => (hvSeq (ψ n)).le) h1
  have hPs : Tendsto (fun n => P (sSeq (ψ n), vSeq (ψ n))) atTop (𝓝 (γ s₀)) := by
    rw [← hP0 s₀ (hKimm_sub (hIcc_K hs₀))]
    exact (hjoint_sm.continuousOn.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨hKimm_sub (hIcc_K hs₀), Metric.mem_ball_self hε₀_pos⟩)).tendsto.comp (hs_lim.prodMk_nhds hv_lim)
  have hPt : Tendsto (fun n => P (tSeq (ψ n), vSeq (ψ n))) atTop (𝓝 (γ t₀)) := by
    rw [← hP0 t₀ (hKimm_sub (hIcc_K ht₀))]
    exact (hjoint_sm.continuousOn.continuousAt ((isOpen_Ioo.prod Metric.isOpen_ball).mem_nhds
      ⟨hKimm_sub (hIcc_K ht₀), Metric.mem_ball_self hε₀_pos⟩)).tendsto.comp (ht_lim.prodMk_nhds hv_lim)
  have hs₀_eq_t₀ : s₀ = t₀ := by
    have hEq_lim : γ s₀ = γ t₀ :=
      tendsto_nhds_unique hPs (hPt.congr fun n => (hst_Eq (ψ n)).symm)
    exact hγ_inj hs₀ ht₀ hEq_lim
  subst hs₀_eq_t₀
  -- Rolle's theorem on `s ↦ ⟪ch (P (s, v)), u₀⟫` near `(s₀, 0)`!
  let ch := chartAt Euc5 (γ s₀)
  have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ s₀)
  have hsrc₀ : γ s₀ ∈ ch.source := mem_chart_source Euc5 (γ s₀)
  let O_ch : Set (ℝ × Euc5) := (Set.Ioo a b ×ˢ Metric.ball (0 : Euc5) ε₀) ∩ P ⁻¹' ch.source
  have hOch_open : IsOpen O_ch :=
    hjoint_sm.continuousOn.isOpen_inter_preimage (isOpen_Ioo.prod Metric.isOpen_ball) ch.open_source
  have hs₀0_O : (s₀, (0 : Euc5)) ∈ O_ch :=
    ⟨⟨hKimm_sub (hIcc_K hs₀), Metric.mem_ball_self hε₀_pos⟩,
     by change P (s₀, 0) ∈ ch.source; rwa [hP0 s₀ (hKimm_sub (hIcc_K hs₀))]⟩
  have hcomp_cd : ContDiffOn ℝ ∞ (ch ∘ P) O_ch :=
    contMDiffOn_iff_contDiffOn.mp <|
      (contMDiffOn_of_mem_maximalAtlas hch_max).comp (hjoint_sm.mono Set.inter_subset_left) Set.inter_subset_right
  let u₀ : Euc5 := deriv (ch ∘ γ) s₀
  have hu₀_ne : u₀ ≠ 0 := hγ_immK s₀ (hIcc_K hs₀) ch hch_max hsrc₀
  have hpos₀ : 0 < ⟪fderiv ℝ (ch ∘ P) (s₀, 0) (1, 0), u₀⟫ := by
    have hEq_d := hderiv_eq 0 (by simpa using hε₀_pos) s₀ (hKimm_sub (hIcc_K hs₀)) ch hch_max
      (by change P (s₀, 0) ∈ ch.source; rwa [hP0 s₀ (hKimm_sub (hIcc_K hs₀))])
    have hP0_fn : (ch ∘ pertCurve5D e γ φ r₁ r₂ 0) =ᶠ[𝓝 s₀] (ch ∘ γ) := by
      filter_upwards [isOpen_Ioo.mem_nhds (hKimm_sub (hIcc_K hs₀))] with s hs
      change ch (P (s, 0)) = ch (γ s); rw [hP0 s hs]
    change 0 < ⟪fderiv ℝ (fun p : ℝ × Euc5 => ch (pertCurve5D e γ φ r₁ r₂ p.2 p.1)) (s₀, 0) (1, 0), u₀⟫
    rw [← hEq_d, hP0_fn.deriv_eq, real_inner_self_eq_norm_sq]
    exact sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)
  have hsc_cont : ContinuousOn (fun p : ℝ × Euc5 => ⟪fderiv ℝ (ch ∘ P) p (1, 0), u₀⟫) O_ch :=
    ((ContinuousLinearMap.apply ℝ Euc5 ((1 : ℝ), (0 : Euc5))).continuous.comp_continuousOn
      (hcomp_cd.fderiv_of_isOpen hOch_open (m := 0) (by simp)).continuousOn).inner (𝕜 := ℝ) continuousOn_const
  let O_pos : Set (ℝ × Euc5) := {p ∈ O_ch | 0 < ⟪fderiv ℝ (ch ∘ P) p (1, 0), u₀⟫}
  have hOpos_open : IsOpen O_pos := hsc_cont.isOpen_inter_preimage hOch_open isOpen_Ioi
  obtain ⟨U_s, V_v, hUs_open, hVv_open, hs₀U, h0V, hprod⟩ :=
    isOpen_prod_iff.mp hOpos_open s₀ 0 ⟨hs₀0_O, hpos₀⟩
  obtain ⟨η, hη_pos, hη_sub⟩ := Metric.isOpen_iff.mp hUs_open s₀ hs₀U
  have hEvS : ∀ᶠ n in atTop, sSeq (ψ n) ∈ Metric.ball s₀ η :=
    hs_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
  have hEvT : ∀ᶠ n in atTop, tSeq (ψ n) ∈ Metric.ball s₀ η :=
    ht_lim.eventually (Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self hη_pos))
  have hEvV : ∀ᶠ n in atTop, vSeq (ψ n) ∈ V_v := hv_lim.eventually (hVv_open.mem_nhds h0V)
  obtain ⟨n, hsn, htn, hvn⟩ := (hEvS.and (hEvT.and hEvV)).exists
  let s1 := min (sSeq (ψ n)) (tSeq (ψ n))
  let t1 := max (sSeq (ψ n)) (tSeq (ψ n))
  have hlt : s1 < t1 := by
    rcases lt_or_gt_of_ne (hst_ne (ψ n)) with h | h
    · dsimp only [s1, t1]; rwa [min_eq_left h.le, max_eq_right h.le]
    · dsimp only [s1, t1]; rwa [min_eq_right h.le, max_eq_left h.le]
  let g : ℝ → ℝ := fun r => ⟪ch (P (r, vSeq (ψ n))), u₀⟫
  have hIcc_ball : Set.Icc s1 t1 ⊆ Metric.ball s₀ η := fun r hr => by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hsn htn ⊢
    dsimp only [s1, t1] at hr
    have hmin : s₀ - η < min (sSeq (ψ n)) (tSeq (ψ n)) := lt_min (by linarith [hsn.1]) (by linarith [htn.1])
    have hmax : max (sSeq (ψ n)) (tSeq (ψ n)) < s₀ + η := max_lt (by linarith [hsn.2]) (by linarith [htn.2])
    exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
  have hg_cont : ContinuousOn g (Set.Icc s1 t1) := by
    refine ContinuousOn.inner (𝕜 := ℝ) ?_ continuousOn_const
    exact hcomp_cd.continuousOn.comp (continuous_id.prodMk continuous_const).continuousOn
      fun r hr => (hprod (Set.mk_mem_prod (hη_sub (hIcc_ball hr)) hvn)).1
  have hg_eq : g s1 = g t1 := by
    dsimp only [g, s1, t1]
    rcases le_total (sSeq (ψ n)) (tSeq (ψ n)) with h | h
    · rw [min_eq_left h, max_eq_right h, hst_Eq (ψ n)]
    · rw [min_eq_right h, max_eq_left h, hst_Eq (ψ n)]
  obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_deriv_eq_zero hlt hg_cont hg_eq
  have hξ_O : (ξ, vSeq (ψ n)) ∈ O_pos :=
    hprod (Set.mk_mem_prod (hη_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)) hvn)
  have hξ_vlt : ‖vSeq (ψ n)‖ < ε₀ := by
    have h := hξ_O.1.1.2; rwa [Metric.mem_ball, dist_zero_right] at h
  have hg_deriv : deriv g ξ = ⟪fderiv ℝ (ch ∘ P) (ξ, vSeq (ψ n)) (1, 0), u₀⟫ := by
    have h1 : HasDerivAt (ch ∘ pertCurve5D e γ φ r₁ r₂ (vSeq (ψ n)))
        (deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ (vSeq (ψ n))) ξ) ξ := by
      have hcd : ContDiffAt ℝ ∞ ((ch ∘ P) ∘ fun s : ℝ => (s, vSeq (ψ n))) ξ :=
        (hcomp_cd.contDiffAt (hOch_open.mem_nhds hξ_O.1)).comp ξ (contDiffAt_id.prodMk contDiffAt_const)
      exact (hcd.differentiableAt (by simp)).hasDerivAt
    have h2 : HasDerivAt (fun r => ⟪u₀, (ch ∘ pertCurve5D e γ φ r₁ r₂ (vSeq (ψ n))) r⟫)
        ⟪u₀, deriv (ch ∘ pertCurve5D e γ φ r₁ r₂ (vSeq (ψ n))) ξ⟫ ξ :=
      (innerSL ℝ u₀).hasFDerivAt.comp_hasDerivAt ξ h1
    have hg_eq_fn : g = fun r => ⟪u₀, (ch ∘ pertCurve5D e γ φ r₁ r₂ (vSeq (ψ n))) r⟫ :=
      funext fun r => real_inner_comm _ _
    rw [hg_eq_fn, h2.deriv, real_inner_comm]
    have hd_eq := hderiv_eq (vSeq (ψ n)) hξ_vlt ξ hξ_O.1.1.1 ch hch_max hξ_O.1.2
    exact congrArg (fun y => ⟪y, u₀⟫) hd_eq
  have hpos_ξ : 0 < ⟪fderiv ℝ (ch ∘ P) (ξ, vSeq (ψ n)) (1, 0), u₀⟫ := hξ_O.2
  rw [hg_deriv] at hξ_zero; linarith

/-- Transfer non-vanishing derivative of a `C^∞` curve from one maximal-atlas chart to another. -/
private lemma deriv_ne_zero_of_chart_deriv_ne_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {γ : ℝ → M} {t : ℝ}
    (hγ_at : ContMDiffAt (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ t)
    {e ch : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hch_max : ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (he_src : γ t ∈ e.source) (hch_src : γ t ∈ ch.source)
    (hne : deriv (e ∘ γ) t ≠ 0) :
    deriv (ch ∘ γ) t ≠ 0 := by
  have hev : (e ∘ γ) =ᶠ[𝓝 t] (e ∘ ch.symm) ∘ (ch ∘ γ) := by
    filter_upwards [hγ_at.continuousAt.preimage_mem_nhds (ch.open_source.mem_nhds hch_src)] with s hs
    change e (γ s) = e (ch.symm (ch (γ s))); rw [ch.left_inv hs]
  have htr_cd : ContDiffAt ℝ ∞ (e ∘ ch.symm) (ch (γ t)) :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas he_max).contMDiffAt
        (by rw [ch.left_inv hch_src]; exact e.open_source.mem_nhds he_src)).comp (ch (γ t))
        ((contMDiffOn_symm_of_mem_maximalAtlas hch_max).contMDiffAt
          (ch.open_target.mem_nhds (ch.map_source hch_src)))
  have hch_cd : ContDiffAt ℝ ∞ (ch ∘ γ) t :=
    contMDiffAt_iff_contDiffAt.mp <|
      ((contMDiffOn_of_mem_maximalAtlas hch_max).contMDiffAt (ch.open_source.mem_nhds hch_src)).comp t hγ_at
  have hfd : deriv (e ∘ γ) t = fderiv ℝ (e ∘ ch.symm) (ch (γ t)) (deriv (ch ∘ γ) t) := by
    rw [hev.deriv_eq]
    exact ((htr_cd.differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t
      (hch_cd.differentiableAt (by simp)).hasDerivAt).deriv
  intro hzero
  rw [hzero, map_zero] at hfd
  exact hne hfd

/-- `pertCurve5D` leaves `γ t` unchanged wherever `φ t = 0`. -/
private lemma pertCurve5D_eq_of_phi_zero
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M]
    (e : OpenPartialHomeomorph M Euc5) (γ : ℝ → M) (φ : ℝ → ℝ) (r₁ r₂ : ℝ)
    (v : Euc5) {t : ℝ} (hsrc : t ∈ Set.Ioo r₁ r₂ → γ t ∈ e.source) (hφ0 : φ t = 0) :
    pertCurve5D e γ φ r₁ r₂ v t = γ t := by
  dsimp only [pertCurve5D]; split_ifs with h
  · rw [hφ0, zero_smul, add_zero, e.left_inv (hsrc h)]
  · rfl

/-- Tube lemma for preserving a finite family of compact-in-open conditions under `pertCurve5D`. -/
private lemma pertCurve5D_preserves_finite_open_conds
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {ι : Type*} [Fintype ι]
    (K : ι → Set ℝ) (hK_cpt : ∀ i, IsCompact (K i)) (hK_sub : ∀ i, K i ⊆ Set.Ioo a b)
    (W : ι → Set M) (hW_open : ∀ i, IsOpen (W i)) (hγ_W : ∀ i, γ '' K i ⊆ W i) :
    ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε → ∀ i : ι, ∀ t ∈ K i, pertCurve5D e γ φ r₁ r₂ v t ∈ W i := by
  classical
  have hsingle : ∀ i : ι, ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε → ∀ t ∈ K i,
      pertCurve5D e γ φ r₁ r₂ v t ∈ W i := fun i => by
    obtain ⟨ε, hε_pos, _, hW, _, _⟩ := pertCurve5D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2
      hγ_sm he_max hγ_esrc hφ_cd hφ_supp (hK_cpt i) (hK_sub i) (hW_open i) (hγ_W i)
      isCompact_empty (Set.empty_subset _) (fun _ h => False.elim h)
    exact ⟨ε, hε_pos, hW⟩
  choose εi hεi_pos hεi_prop using hsingle
  by_cases hne : (Finset.univ : Finset ι).Nonempty
  · refine ⟨(Finset.univ : Finset ι).inf' hne εi,
      (Finset.lt_inf'_iff hne).mpr (fun i _ => hεi_pos i), fun v hv i t ht => ?_⟩
    exact hεi_prop i v (lt_of_lt_of_le hv (Finset.inf'_le εi (Finset.mem_univ i))) t ht
  · refine ⟨1, zero_lt_one, fun _ _ i => False.elim (hne ⟨i, Finset.mem_univ i⟩)⟩

/-- Tube lemma for preserving disjointness of images of two compact intervals under `pertCurve5D`. -/
private lemma pertCurve5D_preserves_disjoint_images
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {a b r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : a < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < b)
    {γ : ℝ → M} (hγ_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo a b))
    {e : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    {K₁ K₂ : Set ℝ} (hK1_cpt : IsCompact K₁) (hK1_sub : K₁ ⊆ Set.Ioo a b)
    (hK2_cpt : IsCompact K₂) (hK2_sub : K₂ ⊆ Set.Ioo a b)
    (hdisj : Disjoint (γ '' K₁) (γ '' K₂)) :
    ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε →
      Disjoint (pertCurve5D e γ φ r₁ r₂ v '' K₁) (pertCurve5D e γ φ r₁ r₂ v '' K₂) := by
  obtain ⟨ε₀, hε₀_pos, _, _, _, _, hjoint_sm, _⟩ :=
    pertCurve5D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
  let P : ℝ × Euc5 → M := fun p => pertCurve5D e γ φ r₁ r₂ p.2 p.1
  have hP0 : ∀ t ∈ Set.Ioo a b, P (t, 0) = γ t := fun t _ => by
    dsimp only [P, pertCurve5D]; split_ifs with h
    · rw [smul_zero, add_zero, e.left_inv (hγ_esrc t ⟨h.1.le, h.2.le⟩)]
    · rfl
  let Qmap : (ℝ × ℝ) × Euc5 → M × M := fun q => (P (q.1.1, q.2), P (q.1.2, q.2))
  let D : Set ((ℝ × ℝ) × Euc5) := (Set.Ioo a b ×ˢ Set.Ioo a b) ×ˢ Metric.ball (0 : Euc5) ε₀
  have hD_open : IsOpen D := (isOpen_Ioo.prod isOpen_Ioo).prod Metric.isOpen_ball
  have hQ_cont : ContinuousOn Qmap D := by
    have h1 : ContinuousOn (fun q : (ℝ × ℝ) × Euc5 => P (q.1.1, q.2)) D :=
      hjoint_sm.continuousOn.comp
        ((continuous_fst.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨hq.1.1, hq.2⟩
    have h2 : ContinuousOn (fun q : (ℝ × ℝ) × Euc5 => P (q.1.2, q.2)) D :=
      hjoint_sm.continuousOn.comp
        ((continuous_snd.comp continuous_fst).prodMk continuous_snd).continuousOn
        fun q hq => ⟨hq.1.2, hq.2⟩
    exact h1.prodMk h2
  have hne_open : IsOpen {xy : M × M | xy.1 ≠ xy.2} := isOpen_ne_fun continuous_fst continuous_snd
  let O_disj : Set ((ℝ × ℝ) × Euc5) := D ∩ Qmap ⁻¹' {xy : M × M | xy.1 ≠ xy.2}
  have hO_open : IsOpen O_disj := hQ_cont.isOpen_inter_preimage hD_open hne_open
  have hsub : (K₁ ×ˢ K₂) ×ˢ ({(0 : Euc5)} : Set Euc5) ⊆ O_disj := by
    rintro ⟨⟨s, t⟩, v⟩ ⟨⟨hs, ht⟩, hv⟩
    rw [Set.mem_singleton_iff] at hv; subst hv
    refine ⟨⟨⟨hK1_sub hs, hK2_sub ht⟩, Metric.mem_ball_self hε₀_pos⟩, ?_⟩
    change P (s, 0) ≠ P (t, 0)
    rw [hP0 s (hK1_sub hs), hP0 t (hK2_sub ht)]
    intro hEq
    exact Set.disjoint_left.mp hdisj ⟨s, hs, rfl⟩ ⟨t, ht, hEq.symm⟩
  obtain ⟨U₁, U₂, _, hU₂_open, hKU₁, h0U₂, hprod⟩ :=
    generalized_tube_lemma (hK1_cpt.prod hK2_cpt) isCompact_singleton hO_open hsub
  obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hU₂_open 0 (h0U₂ rfl)
  refine ⟨min ε₀ ρ, lt_min hε₀_pos hρ_pos, fun v hv => ?_⟩
  rw [Set.disjoint_left]
  rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
  have hv_ball : v ∈ Metric.ball (0 : Euc5) ρ := by
    rw [Metric.mem_ball, dist_zero_right]; exact lt_of_lt_of_le hv (min_le_right _ _)
  have hmem : ((s, t), v) ∈ O_disj :=
    hprod (Set.mk_mem_prod (hKU₁ (Set.mk_mem_prod hs ht)) (hρ_sub hv_ball))
  exact hmem.2 hEq.symm

/-- Uniform grid Lebesgue-number lemma on a compact interval `Icc a₁ b₁`:
if a downward-closed property `H : Set ℝ → Prop` holds on some open ball around every point of
`Icc a₁ b₁`, then there exists `N ≥ 16` such that `H` holds on every single AND every adjacent
double grid subinterval! -/
private lemma exists_uniform_grid_of_lebesgue_5d {a₁ b₁ : ℝ} (hab : a₁ < b₁)
    {H : Set ℝ → Prop} (hH_mono : ∀ {S T : Set ℝ}, S ⊆ T → H T → H S)
    (hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0, H (Metric.ball t ρ)) :
    ∃ N : ℕ, 16 ≤ N ∧
      (∀ k : Fin N,
        H (Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)))) ∧
      (∀ k : Fin N, (k : ℕ) + 1 < N →
        H (Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 2) * ((b₁ - a₁) / N)))) := by
  classical
  have hcov : ∀ t : ℝ, ∃ ρ > 0, t ∈ Set.Icc a₁ b₁ → H (Metric.ball t ρ) := fun t => by
    by_cases ht : t ∈ Set.Icc a₁ b₁
    · obtain ⟨ρ, hρ, hH⟩ := hH_loc t ht; exact ⟨ρ, hρ, fun _ => hH⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (ht h)⟩
  choose ρ hρ_pos hρ_H using hcov
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball)
    (fun t ht => mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (half_pos (hρ_pos t))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov (show a₁ ∈ Set.Icc a₁ b₁ from ⟨le_rfl, hab.le⟩))
    exact ⟨w, hwF⟩
  let Ffin := hF_fin.toFinset
  have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
  let δ : ℝ := Ffin.inf' hFfin_ne fun t => ρ t / 2
  have hδ_pos : 0 < δ := (Finset.lt_inf'_iff hFfin_ne).mpr fun t _ => half_pos (hρ_pos t)
  have hδ_H : ∀ t ∈ Set.Icc a₁ b₁, H (Metric.ball t δ) := fun t ht => by
    obtain ⟨w, hwF, htw⟩ := mem_iUnion₂.mp (hF_cov ht)
    have hδ_le : δ ≤ ρ w / 2 := Finset.inf'_le (f := fun t => ρ t / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    refine hH_mono (fun x hx => ?_) (hρ_H w (hFK hwF))
    rw [Metric.mem_ball] at htw hx ⊢
    linarith [dist_triangle x t w]
  obtain ⟨N0, hN0⟩ := exists_nat_gt (max (16 : ℝ) (3 * (b₁ - a₁) / δ))
  have hN0_ge16 : 16 ≤ N0 := by
    have h1 : (16 : ℝ) < (N0 : ℝ) := lt_of_le_of_lt (le_max_left _ _) hN0
    exact_mod_cast h1.le
  have hN0_pos : (0 : ℝ) < (N0 : ℝ) := by positivity
  let h : ℝ := (b₁ - a₁) / (N0 : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hN0_pos
  have h3h_lt : 3 * h < δ := by
    have h1 : 3 * (b₁ - a₁) / δ < (N0 : ℝ) := lt_of_le_of_lt (le_max_right _ _) hN0
    have h2 : 3 * (b₁ - a₁) < (N0 : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp h1
    dsimp only [h]
    rw [mul_div_assoc', div_lt_iff₀ hN0_pos]; linarith
  refine ⟨N0, hN0_ge16, ?_, ?_⟩
  · intro k
    have htk_mem : a₁ + (k : ℝ) * h ∈ Set.Icc a₁ b₁ := by
      have hk_le : ((k : ℕ) : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast k.isLt.le
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      · have : (k : ℝ) * h ≤ (N0 : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
        have hNh : (N0 : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN0_pos.ne'
        linarith
    refine hH_mono (fun x hx => ?_) (hδ_H (a₁ + (k : ℝ) * h) htk_mem)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]
  · intro k _
    have htk_mem : a₁ + (k : ℝ) * h ∈ Set.Icc a₁ b₁ := by
      have hk_le : ((k : ℕ) : ℝ) ≤ (N0 : ℝ) := by exact_mod_cast k.isLt.le
      constructor
      · nlinarith [Nat.cast_nonneg (α := ℝ) (k : ℕ)]
      · have : (k : ℝ) * h ≤ (N0 : ℝ) * h := mul_le_mul_of_nonneg_right hk_le hh_pos.le
        have hNh : (N0 : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN0_pos.ne'
        linarith
    refine hH_mono (fun x hx => ?_) (hδ_H (a₁ + (k : ℝ) * h) htk_mem)
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    constructor <;> linarith [hx.1, hx.2]

/-- Every point of `Icc a₁ b₁` lies in at least one uniform grid subinterval of `N ≥ 1` steps. -/
private lemma mem_uniform_grid_interval {a₁ b₁ : ℝ} (hab : a₁ < b₁) {N : ℕ} (hN : 0 < N)
    {t : ℝ} (ht : t ∈ Set.Icc a₁ b₁) :
    ∃ k : Fin N, t ∈ Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := by
  have hNpos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab) hNpos
  by_cases ht_top : t = b₁
  · refine ⟨⟨N - 1, Nat.sub_lt hN zero_lt_one⟩, ?_⟩
    rw [ht_top]
    have hcast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by rw [Nat.cast_sub hN, Nat.cast_one]
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hNpos.ne'
    constructor <;> simp only [hcast] <;> linarith
  · have ht_lt : t < b₁ := lt_of_le_of_ne ht.2 ht_top
    let u : ℝ := (t - a₁) / h
    have hu_nn : 0 ≤ u := div_nonneg (sub_nonneg.mpr ht.1) hh_pos.le
    have hu_lt : u < (N : ℝ) := by
      dsimp only [u, h]
      rw [div_lt_iff₀ hh_pos]
      have hNh : (N : ℝ) * ((b₁ - a₁) / (N : ℝ)) = b₁ - a₁ := mul_div_cancel₀ _ hNpos.ne'
      linarith
    let kNat : ℕ := Nat.floor u
    have hk_lt : kNat < N := by
      have h1 : (kNat : ℝ) ≤ u := Nat.floor_le hu_nn
      exact_mod_cast lt_of_le_of_lt h1 hu_lt
    refine ⟨⟨kNat, hk_lt⟩, ?_⟩
    have h1 : (kNat : ℝ) ≤ u := Nat.floor_le hu_nn
    have h2 : u < (kNat : ℝ) + 1 := Nat.lt_floor_add_one u
    have h1' : (kNat : ℝ) * h ≤ t - a₁ := (le_div_iff₀ hh_pos).mp h1
    have h2' : t - a₁ < ((kNat : ℝ) + 1) * h := (div_lt_iff₀ hh_pos).mp h2
    exact ⟨by linarith, by linarith⟩

/-- Open padding inside `O_open` around a compact interval `Icc s₁ s₂ ⊆ O_open`. -/
private lemma exists_interval_pad_in_open {s₁ s₂ : ℝ} (hs12 : s₁ ≤ s₂)
    {O : Set ℝ} (hO_open : IsOpen O) (hsub : Set.Icc s₁ s₂ ⊆ O) {δmax : ℝ} (hδmax : 0 < δmax) :
    ∃ δ > 0, δ < δmax ∧ Set.Icc (s₁ - δ) (s₂ + δ) ⊆ O := by
  have hcov : ∀ t : ℝ, ∃ ρ > 0, t ∈ Set.Icc s₁ s₂ → Metric.ball t ρ ⊆ O := fun t => by
    by_cases ht : t ∈ Set.Icc s₁ s₂
    · obtain ⟨ρ, hρ, hsub_t⟩ := Metric.isOpen_iff.mp hO_open t (hsub ht)
      exact ⟨ρ, hρ, fun _ => hsub_t⟩
    · exact ⟨1, zero_lt_one, fun h => False.elim (ht h)⟩
  choose ρ hρ_pos hρ_sub using hcov
  obtain ⟨F, hFK, hF_fin, hF_cov⟩ := isCompact_Icc.elim_finite_subcover_image
    (fun _ _ => Metric.isOpen_ball)
    (fun t ht => mem_iUnion₂.mpr ⟨t, ht, Metric.mem_ball_self (half_pos (hρ_pos t))⟩)
  have hF_ne : F.Nonempty := by
    obtain ⟨w, hwF, _⟩ := mem_iUnion₂.mp (hF_cov (show s₁ ∈ Set.Icc s₁ s₂ from ⟨le_rfl, hs12⟩))
    exact ⟨w, hwF⟩
  let Ffin := hF_fin.toFinset
  have hFfin_ne : Ffin.Nonempty := by simpa [Ffin] using hF_ne
  let δ₀ : ℝ := Ffin.inf' hFfin_ne fun t => ρ t / 2
  have hδ₀_pos : 0 < δ₀ := (Finset.lt_inf'_iff hFfin_ne).mpr fun t _ => half_pos (hρ_pos t)
  have hδ₀_sub : ∀ t ∈ Set.Icc s₁ s₂, Metric.ball t δ₀ ⊆ O := fun t ht x hx => by
    obtain ⟨w, hwF, htw⟩ := mem_iUnion₂.mp (hF_cov ht)
    have hδ_le : δ₀ ≤ ρ w / 2 := Finset.inf'_le (f := fun t => ρ t / 2) ((Set.Finite.mem_toFinset _).mpr hwF)
    rw [Metric.mem_ball] at htw hx
    exact hρ_sub w (hFK hwF) (Metric.mem_ball.mpr (by linarith [dist_triangle x t w]))
  refine ⟨min (δmax / 2) (δ₀ / 2), lt_min (half_pos hδmax) (half_pos hδ₀_pos),
    lt_of_le_of_lt (min_le_left _ _) (half_lt_self hδmax), fun t ht => ?_⟩
  by_cases h1 : t < s₁
  · exact hδ₀_sub s₁ ⟨le_rfl, hs12⟩ (by
      rw [Metric.mem_ball, Real.dist_eq, abs_of_neg (by linarith)]
      linarith [ht.1, min_le_right (δmax / 2) (δ₀ / 2)])
  · by_cases h2 : s₂ < t
    · exact hδ₀_sub s₂ ⟨hs12, le_rfl⟩ (by
        rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (by linarith)]
        linarith [ht.2, min_le_right (δmax / 2) (δ₀ / 2)])
    · exact hδ₀_sub t ⟨le_of_not_gt h1, le_of_not_gt h2⟩ (Metric.mem_ball_self hδ₀_pos)

/-- **Step 2B — Upgrade Any Smooth Curve to a Smooth Immersion (`1 < 5` Sard Perturbation)**:
Perturbs `γ₀` on a finite uniform grid covering `Icc (-1/8) (9/8)` (fixing `0` and `1`) so that
`deriv (ch ∘ γ) t ≠ 0` everywhere on `Icc (-1/8) (9/8)`! -/
private lemma exists_smooth_immersion_of_curve_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M}
    {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(1 / 4 : ℝ)) (5 / 4 : ℝ), γ₀ t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
  classical
  -- Step 1: Choose a uniform grid `N ≥ 16` on `Icc (-1/8) (9/8)` where each grid interval maps into a chart!
  let a₁ : ℝ := -(1 / 8 : ℝ)
  let b₁ : ℝ := 9 / 8
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; norm_num
  have hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0,
      ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let e := chartAt Euc5 (γ₀ t)
    have he_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ₀ t)
    have hO : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₀ ⁻¹' e.source) :=
      hγ₀_sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hO t
      ⟨⟨by dsimp only [a₁] at ht; linarith [ht.1], by dsimp only [b₁] at ht; linarith [ht.2]⟩,
       mem_chart_source Euc5 (γ₀ t)⟩
    exact ⟨ρ, hρ, e, he_max, fun s hs => hsub hs⟩
  obtain ⟨N, hN16, hgrid, _⟩ := exists_uniform_grid_of_lebesgue_5d hab₁
    (H := fun S => ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨e, he_max, hT⟩ => ⟨e, he_max, fun s hs => hT s (hST hs)⟩) hH_loc
  choose eG heG_max heG_src using hgrid
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab₁) hN_pos
  have hh_lt : h < 1 / 4 := by
    dsimp only [h, a₁, b₁]
    rw [div_lt_iff₀ hN_pos]
    have hN16R : (16 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN16
    linarith
  let tG : ℕ → ℝ := fun k => a₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N))
      (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc a₁ b₁ := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG] at ht
    constructor
    · nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1]
    · have : ((k.1 + 1 : ℕ) : ℝ) * h ≤ (N : ℝ) * h := mul_le_mul_of_nonneg_right hk1_le hh_pos.le
      linarith [ht.2]
  have hIG_cpt : ∀ k : Fin N, IsCompact (IG k) := fun _ => isCompact_Icc
  -- Step 2: Induct over `S : Finset (Fin N)` making `γ` an immersion on `⋃ i ∈ S, IG i`!
  have hInd : ∀ S : Finset (Fin N), ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source) ∧
      (∀ t ∈ (⋃ i ∈ S, IG i), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1,
        fun t ht => hγ₀_U t ⟨by linarith [ht.1], by linarith [ht.2]⟩,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2,
        fun _ ht => by simp at ht⟩
    | @insert j S hjS ih =>
      obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_eG, hγ_imm⟩ := ih
      let s₁ : ℝ := tG j.1
      let s₂ : ℝ := tG (j.1 + 1)
      have hs12 : s₁ < s₂ := by
        dsimp only [s₁, s₂, tG]; push_cast; linarith
      have hs1_ge : -(1 / 8 : ℝ) ≤ s₁ := (hIG_sub j ⟨le_rfl, hs12.le⟩).1
      have hs2_le : s₂ ≤ 9 / 8 := (hIG_sub j ⟨hs12.le, le_rfl⟩).2
      have hlen : s₂ - s₁ < 1 / 4 := by
        have hEq : s₂ - s₁ = h := by dsimp only [s₁, s₂, tG]; push_cast; ring
        linarith
      let e := eG j
      have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M := heG_max j
      have hO_esrc : IsOpen (Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) :=
        (hγ_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
          isOpen_Ioo e.open_source
      obtain ⟨δ_pad, hδpad_pos, hδpad_lt, hδpad_sub⟩ := exists_interval_pad_in_open hs12.le hO_esrc
        (fun t ht => ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, hγ_eG j t ht⟩)
        (show (0 : ℝ) < 1 / 16 by norm_num)
      let r₁ : ℝ := s₁ - δ_pad
      let r₁' : ℝ := s₁ - δ_pad / 2
      let r₂' : ℝ := s₂ + δ_pad / 2
      let r₂ : ℝ := s₂ + δ_pad
      have hr1 : -(1 / 4 : ℝ) < r₁ := by dsimp only [r₁]; linarith
      have hr1' : r₁ < r₁' := by dsimp only [r₁, r₁']; linarith
      have hr12 : r₁' < r₂' := by dsimp only [r₁', r₂']; linarith
      have hr2' : r₂' < r₂ := by dsimp only [r₂', r₂]; linarith
      have hr2 : r₂ < 5 / 4 := by dsimp only [r₂]; linarith
      have hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source := fun t ht => (hδpad_sub ht).2
      -- Bump `χ = 1` on `Icc (s₁ - δ_pad / 4) (s₂ + δ_pad / 4)` and `0` outside `Ioo r₁' r₂'`!
      obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
        (show r₁' < s₁ - δ_pad / 4 by dsimp only [r₁']; linarith)
        (show s₁ - δ_pad / 4 ≤ s₂ + δ_pad / 4 by linarith)
        (show s₂ + δ_pad / 4 < r₂' by dsimp only [r₂']; linarith)
      let c : ℝ := if s₁ - δ_pad < 0 ∧ 0 < s₂ + δ_pad then 0 else 1
      let φ : ℝ → ℝ := fun t => (t - c) * χ t
      have hφ_cd : ContDiff ℝ ∞ φ := (contDiff_id.sub contDiff_const).mul hχ_cd
      have hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0 := fun t ht => by
        dsimp only [φ]; rw [hχ_zero t ht, mul_zero]
      have hφ0 : φ 0 = 0 := by
        dsimp only [φ, c]; split_ifs with h0
        · ring
        · have hnot : (0 : ℝ) ∉ Set.Ioo r₁' r₂' := fun hm =>
            h0 ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩
          rw [hχ_zero 0 hnot, mul_zero]
      have hφ1 : φ 1 = 0 := by
        dsimp only [φ, c]; split_ifs with h0
        · have hnot : (1 : ℝ) ∉ Set.Ioo r₁' r₂' := fun hm => by
            dsimp only [r₂'] at hm; linarith [hm.2, h0.1, hlen, hδpad_lt]
          rw [hχ_zero 1 hnot, mul_zero]
        · ring
      have hφ_deriv_one : ∀ t ∈ Set.Icc s₁ s₂, deriv φ t = 1 := fun t ht => by
        have hev : φ =ᶠ[𝓝 t] fun s => s - c := by
          filter_upwards [isOpen_Ioo.mem_nhds (show t ∈ Set.Ioo (s₁ - δ_pad / 4) (s₂ + δ_pad / 4) from
            ⟨by linarith [ht.1], by linarith [ht.2]⟩)] with s hs
          dsimp only [φ]; rw [hχ_one s ⟨hs.1.le, hs.2.le⟩, mul_one]
        rw [hev.deriv_eq]
        exact ((hasDerivAt_id t).sub (hasDerivAt_const t c)).deriv.trans (sub_zero 1)
      -- Collect all stability tolerances!
      obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, hpert_e_deriv, _, _, _⟩ :=
        pertCurve5D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
      let K_done : Set ℝ := ⋃ i ∈ S, IG i
      have hKd_cpt : IsCompact K_done := S.isCompact_biUnion fun i _ => hIG_cpt i
      have hKd_sub : K_done ⊆ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) := fun t ht => by
        obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp ht
        have h1 := hIG_sub i hi; dsimp only [a₁, b₁] at h1
        exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, _⟩ :=
        pertCurve5D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
          (isCompact_Icc (a := -(3 / 16 : ℝ)) (b := 19 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          hU (by rintro _ ⟨t, ht, rfl⟩; exact hγU t ht)
          hKd_cpt hKd_sub hγ_imm
      obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
        pertCurve5D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hφ_cd hφ_supp
          IG hIG_cpt (fun k t ht => by
            have h1 := hIG_sub k ht; dsimp only [a₁, b₁] at h1; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
          (fun k => (eG k).source) (fun k => (eG k).open_source)
          (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hγ_eG k t ht)
      let ε : ℝ := min ε_reg (min ε_st ε_eG)
      have hε_pos : 0 < ε := lt_min hεreg_pos (lt_min hεst_pos hεeG_pos)
      -- Sard `1 < 5`: avoid `-deriv (e ∘ γ) '' Icc s₁ s₂`!
      let e1 : ℝ ≃L[ℝ] Euc 1 :=
        (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
          (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
      let F : Euc 1 → Euc5 := fun x => -(deriv (e ∘ γ) (e1.symm x))
      have heγ_cd : ContDiffOn ℝ ∞ (e ∘ γ) (Set.Ioo r₁ r₂) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas he_max).comp
            (hγ_sm.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => hγ_esrc t ⟨ht.1.le, ht.2.le⟩
      have hderiv_cd : ContDiffOn ℝ ∞ (deriv (e ∘ γ)) (Set.Ioo r₁ r₂) :=
        heγ_cd.deriv_of_isOpen isOpen_Ioo (by simp)
      have hF_diff : DifferentiableOn ℝ F (e1 '' Set.Icc s₁ s₂) := by
        intro x hx
        rcases hx with ⟨t, ht, rfl⟩
        have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht.1], by dsimp only [r₂]; linarith [ht.2]⟩
        have hd_at : DifferentiableAt ℝ (deriv (e ∘ γ)) t :=
          (hderiv_cd.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)).differentiableAt (by simp)
        have hcomp : DifferentiableAt ℝ F (e1 t) :=
          (hd_at.comp (e1 t) (by simpa using e1.symm.differentiableAt)).neg
        exact hcomp.differentiableWithinAt
      obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 1 < 5) hF_diff hε_pos
      have hv_reg : ‖v‖ < ε_reg := lt_of_lt_of_le hv_lt (min_le_left _ _)
      have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_right _ _))
      refine ⟨pertCurve5D e γ φ r₁ r₂ v, hpert_sm v hv_reg, ?_, ?_, hpert_U v hv_st,
        fun k t ht => hpert_eG v hv_eG k t ht, ?_⟩
      · rw [pertCurve5D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hφ0, hγ0]
      · rw [pertCurve5D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hφ1, hγ1]
      · intro t ht ch hch_max hch_src
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at ht
        rcases ht with ht_j | ht_S
        · have ht_Ioo : t ∈ Set.Ioo r₁ r₂ :=
            ⟨by dsimp only [r₁]; linarith [ht_j.1], by dsimp only [r₂]; linarith [ht_j.2]⟩
          have hde_ne : deriv (e ∘ pertCurve5D e γ φ r₁ r₂ v) t ≠ 0 := by
            rw [(hpert_e_deriv v hv_reg t ht_Ioo).2, hφ_deriv_one t ht_j, one_smul]
            intro hzero
            have hv_eq : v = -(deriv (e ∘ γ) t) := eq_neg_of_add_eq_zero_right hzero
            exact hv_not ⟨e1 t, ⟨t, ht_j, rfl⟩, by simp [F, hv_eq]⟩
          have hmem_e : pertCurve5D e γ φ r₁ r₂ v t ∈ e.source := by
            dsimp only [pertCurve5D]; simp only [ht_Ioo, ↓reduceIte]
            exact e.map_target (hmaps_tgt v hv_reg t ⟨ht_Ioo.1.le, ht_Ioo.2.le⟩)
          exact deriv_ne_zero_of_chart_deriv_ne_zero
            ((hpert_sm v hv_reg).contMDiffAt (isOpen_Ioo.mem_nhds
              ⟨by linarith [ht_j.1], by linarith [ht_j.2]⟩))
            he_max hch_max hmem_e hch_src hde_ne
        · exact hpert_imm v hv_st t ht_S ch hch_max hch_src
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, _, hγ_imm⟩ := hInd Finset.univ
  refine ⟨γ, hγ_sm, hγ0, hγ1, hγU, fun t ht ch hch_max hch_src => ?_⟩
  obtain ⟨k, hk⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) ht
  refine hγ_imm t ?_ ch hch_max hch_src
  exact Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, by rwa [hIG_eq k]⟩

/-- Invariant bundle for the uniform-grid non-adjacent-pair separation loop in Step 2C. -/
private structure EmbedGridInv5D
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    (U : Set M) (p q : M) {N : ℕ}
    (eG : Fin N → OpenPartialHomeomorph M Euc5)
    (IG DG : Fin N → Set ℝ)
    (S : Finset (Fin N × Fin N)) (γ : ℝ → M) : Prop where
  sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ))
  at0 : γ 0 = p
  at1 : γ 1 = q
  inU : ∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U
  inCharts : ∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source
  imm : ∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
    ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0
  injI : ∀ k : Fin N, Set.InjOn γ (IG k)
  injD : ∀ k : Fin N, Set.InjOn γ (DG k)
  disj : ∀ pr ∈ S, Disjoint (γ '' IG pr.1) (γ '' IG pr.2)

/-- Openness of `EmbedGridInv5D` under small `pertCurve5D` perturbations fixing `0` and `1`. -/
private lemma embedGridInv5D_stab
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M} {N : ℕ} (hN_pos : 0 < N)
    {eG : Fin N → OpenPartialHomeomorph M Euc5}
    {tG : ℕ → ℝ}
    {IG DG : Fin N → Set ℝ}
    (hIG_def : ∀ k : Fin N, IG k = Set.Icc (tG k.1) (tG (k.1 + 1)))
    (hDG_def : ∀ k : Fin N, DG k = if k.1 + 1 < N then Set.Icc (tG k.1) (tG (k.1 + 2)) else IG k)
    (hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    (hDG_sub : ∀ k : Fin N, DG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    {S : Finset (Fin N × Fin N)} {γ : ℝ → M} (hInv : EmbedGridInv5D U p q eG IG DG S γ)
    {e : OpenPartialHomeomorph M Euc5}
    (he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M)
    {r₁ r₁' r₂' r₂ : ℝ}
    (hr1 : -(1 / 4 : ℝ) < r₁) (hr1' : r₁ < r₁') (hr12 : r₁' < r₂') (hr2' : r₂' < r₂) (hr2 : r₂ < 5 / 4)
    (hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source)
    {φ : ℝ → ℝ} (hφ_cd : ContDiff ℝ ∞ φ) (hφ_supp : ∀ t ∉ Set.Ioo r₁' r₂', φ t = 0)
    (hφ0 : φ 0 = 0) (hφ1 : φ 1 = 0) :
    ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε →
      EmbedGridInv5D U p q eG IG DG S (pertCurve5D e γ φ r₁ r₂ v) ∧
      (∀ t ∈ Set.Ioo r₁ r₂, pertCurve5D e γ φ r₁ r₂ v t ∈ e.source ∧
        e (pertCurve5D e γ φ r₁ r₂ v t) = e (γ t) + φ t • v) := by
  classical
  obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, hpert_e_deriv, _, _, _⟩ :=
    pertCurve5D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
  obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, hpert_emb⟩ :=
    pertCurve5D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      (isCompact_Icc (a := -(3 / 16 : ℝ)) (b := 19 / 16))
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hU (by rintro _ ⟨t, ht, rfl⟩; exact hInv.inU t ht)
      (isCompact_Icc (a := -(1 / 8 : ℝ)) (b := 9 / 8))
      (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hInv.imm
  have hIG_cpt : ∀ k : Fin N, IsCompact (IG k) := fun k => by rw [hIG_def k]; exact isCompact_Icc
  obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
    pertCurve5D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      IG hIG_cpt
      (fun k t ht => by have h1 := hIG_sub k ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (fun k => (eG k).source) (fun k => (eG k).open_source)
      (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hInv.inCharts k t ht)
  have hεI_ex : ∀ k : Fin N, ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε → Set.InjOn (pertCurve5D e γ φ r₁ r₂ v) (IG k) := fun k => by
    rw [hIG_def k]
    obtain ⟨εk, hεk_pos, _, hk_inj⟩ := hpert_emb (tG k.1) (tG (k.1 + 1))
      (fun t ht => by have h1 := hIG_sub k (by rwa [hIG_def k]); exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (by have := hInv.injI k; rwa [hIG_def k] at this)
    exact ⟨εk, hεk_pos, hk_inj⟩
  choose εI hεI_pos hεI_prop using hεI_ex
  have hεD_ex : ∀ k : Fin N, ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε → Set.InjOn (pertCurve5D e γ φ r₁ r₂ v) (DG k) := fun k => by
    rw [hDG_def k]; split_ifs with hk2
    · obtain ⟨εk, hεk_pos, _, hk_inj⟩ := hpert_emb (tG k.1) (tG (k.1 + 2))
        (fun t ht => by
          have h1 := hDG_sub k (by rw [hDG_def k]; simp only [hk2, ↓reduceIte]; exact ht)
          exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
        (by have := hInv.injD k; rw [hDG_def k] at this; simpa only [hk2, ↓reduceIte] using this)
      exact ⟨εk, hεk_pos, hk_inj⟩
    · exact ⟨εI k, hεI_pos k, hεI_prop k⟩
  choose εD hεD_pos hεD_prop using hεD_ex
  have hεS_ex : ∀ pr : {x // x ∈ S}, ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε →
      Disjoint (pertCurve5D e γ φ r₁ r₂ v '' IG pr.1.1) (pertCurve5D e γ φ r₁ r₂ v '' IG pr.1.2) := fun pr =>
    pertCurve5D_preserves_disjoint_images hr1 hr1' hr12 hr2' hr2 hInv.sm he_max hγ_esrc hφ_cd hφ_supp
      (hIG_cpt pr.1.1) (fun t ht => by have h1 := hIG_sub pr.1.1 ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (hIG_cpt pr.1.2) (fun t ht => by have h1 := hIG_sub pr.1.2 ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
      (hInv.disj pr.1 pr.2)
  choose εS hεS_pos hεS_prop using hεS_ex
  have hFinN_ne : (Finset.univ : Finset (Fin N)).Nonempty := ⟨⟨0, hN_pos⟩, Finset.mem_univ _⟩
  let ε_Iall := (Finset.univ : Finset (Fin N)).inf' hFinN_ne εI
  let ε_Dall := (Finset.univ : Finset (Fin N)).inf' hFinN_ne εD
  have hεIall_pos : 0 < ε_Iall := (Finset.lt_inf'_iff hFinN_ne).mpr fun k _ => hεI_pos k
  have hεDall_pos : 0 < ε_Dall := (Finset.lt_inf'_iff hFinN_ne).mpr fun k _ => hεD_pos k
  obtain ⟨ε_Sall, hεSall_pos, hεSall_prop⟩ : ∃ ε > 0, ∀ v : Euc5, ‖v‖ < ε →
      ∀ pr ∈ S, Disjoint (pertCurve5D e γ φ r₁ r₂ v '' IG pr.1) (pertCurve5D e γ φ r₁ r₂ v '' IG pr.2) := by
    by_cases hSne : (Finset.univ : Finset {x // x ∈ S}).Nonempty
    · refine ⟨(Finset.univ : Finset {x // x ∈ S}).inf' hSne εS,
        (Finset.lt_inf'_iff hSne).mpr fun pr _ => hεS_pos pr, fun v hv pr hpr => ?_⟩
      exact hεS_prop ⟨pr, hpr⟩ v (lt_of_lt_of_le hv (Finset.inf'_le εS (Finset.mem_univ ⟨pr, hpr⟩)))
    · refine ⟨1, zero_lt_one, fun _ _ pr hpr => False.elim (hSne ⟨⟨pr, hpr⟩, Finset.mem_univ _⟩)⟩
  let ε : ℝ := min ε_reg (min ε_st (min ε_eG (min ε_Iall (min ε_Dall ε_Sall))))
  have hε_pos : 0 < ε := lt_min hεreg_pos (lt_min hεst_pos (lt_min hεeG_pos (lt_min hεIall_pos (lt_min hεDall_pos hεSall_pos))))
  refine ⟨ε, hε_pos, fun v hv => ?_⟩
  have hv_reg : ‖v‖ < ε_reg := lt_of_lt_of_le hv (min_le_left _ _)
  have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv ((min_le_right _ _).trans (min_le_left _ _))
  have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hv_I : ‖v‖ < ε_Iall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hv_D : ‖v‖ < ε_Dall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))))
  have hv_S : ‖v‖ < ε_Sall := lt_of_lt_of_le hv ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))))
  refine ⟨⟨hpert_sm v hv_reg,
    by rw [pertCurve5D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hφ0, hInv.at0],
    by rw [pertCurve5D_eq_of_phi_zero e γ φ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hφ1, hInv.at1],
    hpert_U v hv_st,
    fun k t ht => hpert_eG v hv_eG k t ht,
    hpert_imm v hv_st,
    fun k => hεI_prop k v (lt_of_lt_of_le hv_I (Finset.inf'_le εI (Finset.mem_univ k))),
    fun k => hεD_prop k v (lt_of_lt_of_le hv_D (Finset.inf'_le εD (Finset.mem_univ k))),
    hεSall_prop v hv_S⟩,
    fun t ht => ⟨by
      dsimp only [pertCurve5D]; simp only [ht, ↓reduceIte]
      exact e.map_target (hmaps_tgt v hv_reg t ⟨ht.1.le, ht.2.le⟩),
      (hpert_e_deriv v hv_reg t ht).1⟩⟩

/-- **Step 2C — Upgrade Any Smooth Immersion With `p ≠ q` to a Smooth Embedding (`2 < 5` + `1 < 5` Sard)**:
Uses a uniform Lebesgue grid where every single and adjacent double interval is already injective,
then separates all non-adjacent interval pairs `(I_j, I_k)` (`j + 2 ≤ k`) while fixing `0` and `1`! -/
private lemma exists_smooth_embedding_of_immersion_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U : Set M} (hU : IsOpen U) {p q : M} (hpq : p ≠ q)
    {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ₀ t ∈ U)
    (hγ₀_imm : ∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ₀ t ∈ ch.source → deriv (ch ∘ γ₀) t ≠ 0) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(3 / 16 : ℝ)) (19 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 8 : ℝ)) (9 / 8 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) := by
  classical
  let a₁ : ℝ := -(1 / 16 : ℝ)
  let b₁ : ℝ := 17 / 16
  have hab₁ : a₁ < b₁ := by dsimp only [a₁, b₁]; norm_num
  have hH_loc : ∀ t ∈ Set.Icc a₁ b₁, ∃ ρ > 0,
      Set.InjOn γ₀ (Metric.ball t ρ) ∧
      ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let ch := chartAt Euc5 (γ₀ t)
    have hch_max := IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (γ₀ t)
    have hsrc : γ₀ t ∈ ch.source := mem_chart_source Euc5 (γ₀ t)
    let O : Set ℝ := Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∩ γ₀ ⁻¹' ch.source
    have hO_open : IsOpen O :=
      (hγ₀_sm.continuousOn.mono (by exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo ch.open_source
    have ht_O : t ∈ O := ⟨⟨by dsimp only [a₁] at ht; linarith [ht.1], by dsimp only [b₁] at ht; linarith [ht.2]⟩, hsrc⟩
    have hcd : ContDiffOn ℝ ∞ (ch ∘ γ₀) O :=
      contMDiffOn_iff_contDiffOn.mp <|
        (contMDiffOn_of_mem_maximalAtlas hch_max).comp
          (hγ₀_sm.mono (by exact fun s hs => ⟨by linarith [hs.1.1], by linarith [hs.1.2]⟩)) Set.inter_subset_right
    let u₀ : Euc5 := deriv (ch ∘ γ₀) t
    have hu₀_ne : u₀ ≠ 0 := hγ₀_imm t ⟨by dsimp only [a₁] at ht; linarith [ht.1],
      by dsimp only [b₁] at ht; linarith [ht.2]⟩ ch hch_max hsrc
    have hsc_cont : ContinuousOn (fun s => ⟪deriv (ch ∘ γ₀) s, u₀⟫) O :=
      (hcd.deriv_of_isOpen hO_open (m := 0) (by simp)).continuousOn.inner (𝕜 := ℝ) continuousOn_const
    let O_pos : Set ℝ := {s ∈ O | 0 < ⟪deriv (ch ∘ γ₀) s, u₀⟫}
    have hOpos_open : IsOpen O_pos := hsc_cont.isOpen_inter_preimage hO_open isOpen_Ioi
    have ht_Opos : t ∈ O_pos := ⟨ht_O, by
      dsimp only [u₀]; rw [real_inner_self_eq_norm_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hu₀_ne)⟩
    obtain ⟨ρ, hρ_pos, hρ_sub⟩ := Metric.isOpen_iff.mp hOpos_open t ht_Opos
    refine ⟨ρ, hρ_pos, ?_, ch, hch_max, fun s hs => (hρ_sub hs).1⟩
    intro s₁ hs₁ s₂ hs₂ hEq
    by_contra hne
    let m1 := min s₁ s₂; let m2 := max s₁ s₂
    have hlt : m1 < m2 := by
      rcases lt_or_gt_of_ne hne with h | h
      · dsimp only [m1, m2]; rwa [min_eq_left h.le, max_eq_right h.le]
      · dsimp only [m1, m2]; rwa [min_eq_right h.le, max_eq_left h.le]
    have hIcc_ball : Set.Icc m1 m2 ⊆ Metric.ball t ρ := fun r hr => by
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs₁ hs₂ ⊢
      dsimp only [m1, m2] at hr
      have hmin : t - ρ < min s₁ s₂ := lt_min (by linarith [hs₁.1]) (by linarith [hs₂.1])
      have hmax : max s₁ s₂ < t + ρ := max_lt (by linarith [hs₁.2]) (by linarith [hs₂.2])
      exact ⟨by linarith [hr.1], by linarith [hr.2]⟩
    let g : ℝ → ℝ := fun r => ⟪ch (γ₀ r), u₀⟫
    have hg_cont : ContinuousOn g (Set.Icc m1 m2) :=
      (hcd.continuousOn.mono fun r hr => (hρ_sub (hIcc_ball hr)).1).inner (𝕜 := ℝ) continuousOn_const
    have hg_eq : g m1 = g m2 := by
      dsimp only [g, m1, m2]
      rcases le_total s₁ s₂ with h | h
      · rw [min_eq_left h, max_eq_right h, hEq]
      · rw [min_eq_right h, max_eq_left h, hEq]
    obtain ⟨ξ, hξ_Ioo, hξ_zero⟩ := exists_deriv_eq_zero hlt hg_cont hg_eq
    have hξ_pos : 0 < ⟪deriv (ch ∘ γ₀) ξ, u₀⟫ := (hρ_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)).2
    have hξ_deriv : deriv g ξ = ⟪deriv (ch ∘ γ₀) ξ, u₀⟫ := by
      have h1 : HasDerivAt (ch ∘ γ₀) (deriv (ch ∘ γ₀) ξ) ξ :=
        ((hcd.contDiffAt (hO_open.mem_nhds (hρ_sub (hIcc_ball ⟨hξ_Ioo.1.le, hξ_Ioo.2.le⟩)).1)).differentiableAt
          (by simp)).hasDerivAt
      have h2 : HasDerivAt (fun r => ⟪u₀, (ch ∘ γ₀) r⟫) ⟪u₀, deriv (ch ∘ γ₀) ξ⟫ ξ :=
        (innerSL ℝ u₀).hasFDerivAt.comp_hasDerivAt ξ h1
      have hg_eq_fn : g = fun r => ⟪u₀, (ch ∘ γ₀) r⟫ := funext fun r => real_inner_comm _ _
      rw [hg_eq_fn, h2.deriv, real_inner_comm]
    rw [hξ_deriv] at hξ_zero; linarith
  obtain ⟨N, hN16, hgrid1, hgrid2⟩ := exists_uniform_grid_of_lebesgue_5d hab₁
    (H := fun S => Set.InjOn γ₀ S ∧ ∃ e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 8 : ℝ)) (9 / 8 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨hI, e, he, hT⟩ => ⟨hI.mono hST, e, he, fun s hs => hT s (hST hs)⟩) hH_loc
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := (b₁ - a₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hab₁) hN_pos
  let tG : ℕ → ℝ := fun k => a₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  let DG : Fin N → Set ℝ := fun k => if k.1 + 1 < N then Set.Icc (tG k.1) (tG (k.1 + 2)) else IG k
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N))
      (a₁ + ((k : ℝ) + 1) * ((b₁ - a₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG, a₁, b₁] at ht hNh ⊢
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
      by have := mul_le_mul_of_nonneg_right hk1_le hh_pos.le; linarith [ht.2]⟩
  have hDG_sub : ∀ k : Fin N, DG k ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := fun k t ht => by
    dsimp only [DG] at ht; split_ifs at ht with hk2
    · have hk2_le : ((k.1 + 2 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : k.1 + 2 ≤ N)
      have hNh : (N : ℝ) * h = b₁ - a₁ := mul_div_cancel₀ _ hN_pos.ne'
      dsimp only [tG, a₁, b₁] at ht hNh ⊢
      exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
        by have := mul_le_mul_of_nonneg_right hk2_le hh_pos.le; linarith [ht.2]⟩
    · exact hIG_sub k ht
  have hIG_inj0 : ∀ k : Fin N, Set.InjOn γ₀ (IG k) := fun k => by rw [hIG_eq k]; exact (hgrid1 k).1
  have hDG_inj0 : ∀ k : Fin N, Set.InjOn γ₀ (DG k) := fun k => by
    dsimp only [DG]; split_ifs with hk2
    · have hEq : Set.Icc (tG k.1) (tG (k.1 + 2)) =
          Set.Icc (a₁ + (k : ℝ) * ((b₁ - a₁) / N)) (a₁ + ((k : ℝ) + 2) * ((b₁ - a₁) / N)) := by
        simp only [tG, h, Nat.cast_add, Nat.cast_ofNat]
      rw [hEq]; exact (hgrid2 k hk2).1
    · exact hIG_inj0 k
  choose eG heG_max heG_src using fun k => (hgrid1 k).2
  -- Free-interval separation helper (`0, 1 ∉ IG i_m`, `2 < 5` Sard):
  have hSep_free : ∀ (S : Finset (Fin N × Fin N)) (γ : ℝ → M) (i_m i_f : Fin N),
      EmbedGridInv5D U p q eG IG DG S γ → (i_m.1 + 2 ≤ i_f.1 ∨ i_f.1 + 2 ≤ i_m.1) →
      (0 : ℝ) ∉ IG i_m → (1 : ℝ) ∉ IG i_m →
      ∃ γ' : ℝ → M, EmbedGridInv5D U p q eG IG DG S γ' ∧ Disjoint (γ' '' IG i_m) (γ' '' IG i_f) := by
    intro S γ i_m i_f hInv hsep h0not h1not
    let s₁ := tG i_m.1; let s₂ := tG (i_m.1 + 1)
    have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
    have hs1_ge : -(1 / 16 : ℝ) ≤ s₁ := (hIG_sub i_m ⟨le_rfl, hs12.le⟩).1
    have hs2_le : s₂ ≤ 17 / 16 := (hIG_sub i_m ⟨hs12.le, le_rfl⟩).2
    let e := eG i_m
    have hO_open : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩
        ({(0 : ℝ), 1} ∪ IG i_f)ᶜ) :=
      ((hInv.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo e.open_source).inter ((isClosed_singleton.union isClosed_singleton).union isClosed_Icc).isOpen_compl
    have hIG_disj_f : Disjoint (IG i_m) (IG i_f) := by
      rw [Set.disjoint_left]; intro t htm htf
      dsimp only [IG, tG] at htm htf
      rcases hsep with hlt | hlt
      · have hle : ((i_m.1 + 1 : ℕ) : ℝ) < (i_f.1 : ℝ) := by exact_mod_cast (by omega : i_m.1 + 1 < i_f.1)
        nlinarith [htm.2, htf.1]
      · have hle : ((i_f.1 + 1 : ℕ) : ℝ) < (i_m.1 : ℝ) := by exact_mod_cast (by omega : i_f.1 + 1 < i_m.1)
        nlinarith [htm.1, htf.2]
    have hsub_O : IG i_m ⊆ (Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩
        ({(0 : ℝ), 1} ∪ IG i_f)ᶜ := fun t ht => by
      have h1 := hIG_sub i_m ht
      refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts i_m t ht⟩, ?_⟩
      rintro ((rfl | rfl) | htf)
      · exact h0not ht
      · exact h1not ht
      · exact Set.disjoint_left.mp hIG_disj_f ht htf
    obtain ⟨δ_pad, hδpad_pos, hδpad_lt, hδpad_sub⟩ :=
      exists_interval_pad_in_open hs12.le hO_open hsub_O (show (0 : ℝ) < 1 / 32 by norm_num)
    let r₁ := s₁ - δ_pad; let r₁' := s₁ - δ_pad / 2; let r₂' := s₂ + δ_pad / 2; let r₂ := s₂ + δ_pad
    obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
      (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
    have hnot_r : ∀ t ∈ ({(0 : ℝ), 1} ∪ IG i_f), t ∉ Set.Ioo r₁' r₂' := fun t ht hm =>
      (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 ht
    have hχ0 : χ 0 = 0 := hχ_zero 0 (hnot_r 0 (Or.inl (Or.inl rfl)))
    have hχ1 : χ 1 = 0 := hχ_zero 1 (hnot_r 1 (Or.inl (Or.inr rfl)))
    obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv5D_stab hU (by omega : 0 < N)
      (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv (heG_max i_m)
      (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
      (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
      (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
      (fun t ht => (hδpad_sub ht).1.2) hχ_cd hχ_zero hχ0 hχ1
    let eγ : ℝ → Euc5 := e ∘ γ
    let S_bad : Set (Euc 2) := {w : Euc 2 | w 0 ∈ IG i_m ∧ w 1 ∈ IG i_f ∧ γ (w 1) ∈ e.source}
    let F : Euc 2 → Euc5 := fun w => eγ (w 1) - eγ (w 0)
    have hF_diff : DifferentiableOn ℝ F S_bad := fun w hw => by
      have hO_es : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source) :=
        hInv.sm.continuousOn.isOpen_inter_preimage isOpen_Ioo e.open_source
      have hcd_eγ : ContDiffOn ℝ ∞ eγ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas (heG_max i_m)).comp (hInv.sm.mono Set.inter_subset_left) Set.inter_subset_right
      have hw0_O : w 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source := by
        have h1 := hIG_sub i_m hw.1
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts i_m (w 0) hw.1⟩
      have hw1_O : w 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ ⁻¹' e.source := by
        have h1 := hIG_sub i_f hw.2.1
        exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hw.2.2⟩
      have hd0 : DifferentiableAt ℝ (fun z : Euc 2 => eγ (z 0)) w :=
        ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw0_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 0) w
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
      have hd1 : DifferentiableAt ℝ (fun z : Euc 2 => eγ (z 1)) w :=
        ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw1_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 1) w
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
      exact (hd1.sub hd0).differentiableWithinAt
    obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 2 < 5) hF_diff hε_pos
    obtain ⟨hInv', hpert_e⟩ := hε_prop v hv_lt
    refine ⟨pertCurve5D e γ χ r₁ r₂ v, hInv', ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
    have hs_Ioo : s ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [hs.1], by dsimp only [r₂]; linarith [hs.2]⟩
    have hpt_eq : pertCurve5D e γ χ r₁ r₂ v t = γ t :=
      pertCurve5D_eq_of_phi_zero e γ χ r₁ r₂ v (fun htr => (hδpad_sub ⟨htr.1.le, htr.2.le⟩).1.2)
        (hχ_zero t (hnot_r t (Or.inr ht)))
    rw [hpt_eq] at hEq
    obtain ⟨hs_esrc, hs_eEq⟩ := hpert_e s hs_Ioo
    have ht_esrc : γ t ∈ e.source := by rwa [hEq]
    have hEq_e : e (γ t) = e (γ s) + v := by rw [hEq, hs_eEq, hχ_one s hs, one_smul]
    have hv_eq : v = eγ t - eγ s := by dsimp only [eγ]; rw [Function.comp_apply, Function.comp_apply, hEq_e]; abel
    let w : Euc 2 := WithLp.toLp 2 ![s, t]
    exact hv_not ⟨w, ⟨by simpa [w] using hs, by simpa [w] using ht, by simpa [w] using ht_esrc⟩,
      by simp [F, w, hv_eq]⟩
  -- Induct over `S ⊆ {(j, k) | j + 2 ≤ k}`!
  let allPairs : Finset (Fin N × Fin N) := Finset.univ.filter fun pr => pr.1.1 + 2 ≤ pr.2.1
  have hInd : ∀ S : Finset (Fin N × Fin N), S ⊆ allPairs → ∃ γ : ℝ → M, EmbedGridInv5D U p q eG IG DG S γ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      intro _
      exact ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1, hγ₀_U,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2, hγ₀_imm, hIG_inj0, hDG_inj0,
        fun _ h => by simp at h⟩
    | @insert pr S hprS ih =>
      intro hSub
      have hpr_all : pr ∈ allPairs := hSub (Finset.mem_insert_self pr S)
      have hS_all : S ⊆ allPairs := fun x hx => hSub (Finset.mem_insert_of_mem hx)
      obtain ⟨γ, hInv⟩ := ih hS_all
      rcases pr with ⟨j, k⟩
      have hjk : j.1 + 2 ≤ k.1 := (Finset.mem_filter.mp hpr_all).2
      have hInv_add : ∀ γ' : ℝ → M, EmbedGridInv5D U p q eG IG DG S γ' → Disjoint (γ' '' IG j) (γ' '' IG k) →
          EmbedGridInv5D U p q eG IG DG (insert (j, k) S) γ' := fun γ' hI' hD' =>
        ⟨hI'.sm, hI'.at0, hI'.at1, hI'.inU, hI'.inCharts, hI'.imm, hI'.injI, hI'.injD, fun q hq => by
          rcases Finset.mem_insert.mp hq with rfl | hqS
          · exact hD'
          · exact hI'.disj q hqS⟩
      by_cases hj_free : (0 : ℝ) ∉ IG j ∧ (1 : ℝ) ∉ IG j
      · obtain ⟨γ', hI', hD'⟩ := hSep_free S γ j k hInv (Or.inl hjk) hj_free.1 hj_free.2
        exact ⟨γ', hInv_add γ' hI' hD'⟩
      · by_cases hk_free : (0 : ℝ) ∉ IG k ∧ (1 : ℝ) ∉ IG k
        · obtain ⟨γ', hI', hD'⟩ := hSep_free S γ k j hInv (Or.inr hjk) hk_free.1 hk_free.2
          exact ⟨γ', hInv_add γ' hI' hD'.symm⟩
        · have hj_lt_k : ∀ s ∈ IG j, ∀ t ∈ IG k, s < t := fun s hs t ht => by
            dsimp only [IG, tG] at hs ht
            have hle : ((j.1 + 1 : ℕ) : ℝ) < (k.1 : ℝ) := by exact_mod_cast (by omega : j.1 + 1 < k.1)
            nlinarith [hs.2, ht.1]
          have h0j : (0 : ℝ) ∈ IG j := by
            by_contra h0not
            have h1j : (1 : ℝ) ∈ IG j := by tauto
            have h01k : (0 : ℝ) ∈ IG k ∨ (1 : ℝ) ∈ IG k := by tauto
            rcases h01k with h0k | h1k
            · linarith [hj_lt_k 1 h1j 0 h0k]
            · linarith [hj_lt_k 1 h1j 1 h1k]
          have h1k : (1 : ℝ) ∈ IG k := by
            by_contra h1not
            have h0k : (0 : ℝ) ∈ IG k := by tauto
            linarith [hj_lt_k 0 h0j 0 h0k]
          have h0_not_k : (0 : ℝ) ∉ IG k := fun h0k => by linarith [hj_lt_k 0 h0j 0 h0k]
          have h1_not_j : (1 : ℝ) ∉ IG j := fun h1j => by linarith [hj_lt_k 1 h1j 1 h1k]
          -- Substep 3a: Move `IG k` with `φ_k(t) = (t - 1) * χ_k(t)` (`1 < 5` Sard) so `p ∉ γ₁ '' IG k`!
          obtain ⟨γ₁, hInv₁, hp_not_k⟩ : ∃ γ₁ : ℝ → M, EmbedGridInv5D U p q eG IG DG S γ₁ ∧ p ∉ γ₁ '' IG k := by
            let u₁ := tG k.1; let u₂ := tG (k.1 + 1)
            have hu12 : u₁ < u₂ := by dsimp only [u₁, u₂, tG]; push_cast; linarith
            have hu1_ge : -(1 / 16 : ℝ) ≤ u₁ := (hIG_sub k ⟨le_rfl, hu12.le⟩).1
            have hu2_le : u₂ ≤ 17 / 16 := (hIG_sub k ⟨hu12.le, le_rfl⟩).2
            let ek := eG k
            have hOk : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ ⁻¹' ek.source) ∩ ({(0 : ℝ)} : Set ℝ)ᶜ) :=
              ((hInv.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
                isOpen_Ioo ek.open_source).inter isClosed_singleton.isOpen_compl
            obtain ⟨δk, hδk_pos, hδk_lt, hδk_sub⟩ := exists_interval_pad_in_open hu12.le hOk
              (fun t ht => by
                have h1 := hIG_sub k ht
                exact ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv.inCharts k t ht⟩,
                  fun h0 => h0_not_k (by rwa [← Set.mem_singleton_iff.mp h0])⟩)
              (show (0 : ℝ) < 1 / 32 by norm_num)
            let r₁ := u₁ - δk; let r₁' := u₁ - δk / 2; let r₂' := u₂ + δk / 2; let r₂ := u₂ + δk
            obtain ⟨χk, hχk_cd, _, hχk_one, hχk_zero⟩ := exists_smooth_bump_1d
              (show r₁' < u₁ by dsimp only [r₁']; linarith) hu12.le (show u₂ < r₂' by dsimp only [r₂']; linarith)
            let φk : ℝ → ℝ := fun t => (t - 1) * χk t
            have hφk_cd : ContDiff ℝ ∞ φk := (contDiff_id.sub contDiff_const).mul hχk_cd
            have hφk_supp : ∀ t ∉ Set.Ioo r₁' r₂', φk t = 0 := fun t ht => by dsimp only [φk]; rw [hχk_zero t ht, mul_zero]
            have hφk0 : φk 0 = 0 := hφk_supp 0 (fun hm =>
              (hδk_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 rfl)
            have hφk1 : φk 1 = 0 := by dsimp only [φk]; ring
            obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv5D_stab hU (by omega : 0 < N)
              (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv (heG_max k)
              (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
              (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
              (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
              (fun t ht => (hδk_sub ht).1.2) hφk_cd hφk_supp hφk0 hφk1
            let e1 : ℝ ≃L[ℝ] Euc 1 :=
              (ContinuousLinearEquiv.funUnique (Fin 1) ℝ ℝ).symm.trans
                (EuclideanSpace.equiv (Fin 1) ℝ).symm.toContinuousLinearEquiv
            let ekγ : ℝ → Euc5 := ek ∘ γ
            let F1 : Euc 1 → Euc5 := fun x => (e1.symm x - 1)⁻¹ • (ek p - ekγ (e1.symm x))
            have hF1_diff : DifferentiableOn ℝ F1 (e1 '' (IG k \ {1})) := by
              rintro x ⟨t, ⟨ht_k, ht_ne1⟩, rfl⟩
              have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_k.1], by dsimp only [r₂]; linarith [ht_k.2]⟩
              have hcd_ekγ : ContDiffOn ℝ ∞ ekγ (Set.Ioo r₁ r₂) :=
                contMDiffOn_iff_contDiffOn.mp <|
                  (contMDiffOn_of_mem_maximalAtlas (heG_max k)).comp
                    (hInv.sm.mono fun s hs => ⟨by dsimp only [r₁] at hs; linarith [hs.1], by dsimp only [r₂] at hs; linarith [hs.2]⟩)
                    fun s hs => (hδk_sub ⟨hs.1.le, hs.2.le⟩).1.2
              have hsub_ne : e1.symm (e1 t) - 1 ≠ 0 := by simpa [sub_eq_zero] using ht_ne1
              have hd_inv : DifferentiableAt ℝ (fun y : Euc 1 => (e1.symm y - 1)⁻¹) (e1 t) :=
                ((e1.symm.differentiableAt.sub (differentiableAt_const 1)).inv hsub_ne)
              have hd_comp : DifferentiableAt ℝ (fun y : Euc 1 => ekγ (e1.symm y)) (e1 t) :=
                (by simpa using (hcd_ekγ.contDiffAt (isOpen_Ioo.mem_nhds ht_Ioo)).differentiableAt (by simp) :
                  DifferentiableAt ℝ ekγ (e1.symm (e1 t))).comp (f := fun y : Euc 1 => e1.symm y) (e1 t)
                  e1.symm.differentiableAt
              exact (hd_inv.smul ((differentiableAt_const _).sub hd_comp)).differentiableWithinAt
            obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 1 < 5) hF1_diff hε_pos
            obtain ⟨hInv₁, hpert_ek⟩ := hε_prop v hv_lt
            refine ⟨pertCurve5D ek γ φk r₁ r₂ v, hInv₁, ?_⟩
            rintro ⟨t, ht_k, hpt_eq⟩
            by_cases ht1 : t = 1
            · subst ht1; exact hpq (hpt_eq.symm.trans hInv₁.at1)
            · have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_k.1], by dsimp only [r₂]; linarith [ht_k.2]⟩
              obtain ⟨_, hEq_ek⟩ := hpert_ek t ht_Ioo
              rw [hpt_eq] at hEq_ek
              have hφk_t : φk t = t - 1 := by dsimp only [φk]; rw [hχk_one t ht_k, mul_one]
              rw [hφk_t] at hEq_ek
              have ht1_ne : t - 1 ≠ 0 := sub_ne_zero.mpr ht1
              have hv_eq : v = (t - 1)⁻¹ • (ek p - ekγ t) := by
                have hsm : (t - 1) • v = ek p - ekγ t := by dsimp only [ekγ]; rw [Function.comp_apply, hEq_ek]; abel
                rw [← hsm, inv_smul_smul₀ ht1_ne]
              exact hv_not ⟨e1 t, ⟨t, ⟨ht_k, ht1⟩, rfl⟩, by simp [F1, hv_eq]⟩
          -- Substep 3b: Move `IG j` with `φ_j(s) = s * χ_j(s)` (`2 < 5` Sard on `(IG j \ {0}) × IG k`)!
          let s₁ := tG j.1; let s₂ := tG (j.1 + 1)
          have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
          have hs1_ge : -(1 / 16 : ℝ) ≤ s₁ := (hIG_sub j ⟨le_rfl, hs12.le⟩).1
          have hs2_le : s₂ ≤ 17 / 16 := (hIG_sub j ⟨hs12.le, le_rfl⟩).2
          let ej := eG j
          have hOj : IsOpen ((Set.Ioo (-(3 / 16 : ℝ)) (19 / 16 : ℝ) ∩ γ₁ ⁻¹' ej.source) ∩
              ({(1 : ℝ)} ∪ IG k)ᶜ) :=
            ((hInv₁.sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
              isOpen_Ioo ej.open_source).inter (isClosed_singleton.union isClosed_Icc).isOpen_compl
          obtain ⟨δj, hδj_pos, hδj_lt, hδj_sub⟩ := exists_interval_pad_in_open hs12.le hOj
            (fun t ht => by
              have h1 := hIG_sub j ht
              refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv₁.inCharts j t ht⟩, ?_⟩
              rintro (h1t | htk)
              · exact h1_not_j (by rwa [← Set.mem_singleton_iff.mp h1t])
              · linarith [hj_lt_k t ht t htk])
            (show (0 : ℝ) < 1 / 32 by norm_num)
          let r₁ := s₁ - δj; let r₁' := s₁ - δj / 2; let r₂' := s₂ + δj / 2; let r₂ := s₂ + δj
          obtain ⟨χj, hχj_cd, _, hχj_one, hχj_zero⟩ := exists_smooth_bump_1d
            (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
          let φj : ℝ → ℝ := fun s => s * χj s
          have hφj_cd : ContDiff ℝ ∞ φj := contDiff_id.mul hχj_cd
          have hφj_supp : ∀ t ∉ Set.Ioo r₁' r₂', φj t = 0 := fun t ht => by dsimp only [φj]; rw [hχj_zero t ht, mul_zero]
          have hnot_rj : ∀ t ∈ ({(1 : ℝ)} ∪ IG k), t ∉ Set.Ioo r₁' r₂' := fun t ht hm =>
            (hδj_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 ht
          have hφj0 : φj 0 = 0 := by dsimp only [φj]; ring
          have hφj1 : φj 1 = 0 := hφj_supp 1 (hnot_rj 1 (Or.inl rfl))
          obtain ⟨ε, hε_pos, hε_prop⟩ := embedGridInv5D_stab hU (by omega : 0 < N)
            (fun _ => rfl) (fun _ => rfl) hIG_sub hDG_sub hInv₁ (heG_max j)
            (r₁ := r₁) (r₁' := r₁') (r₂' := r₂') (r₂ := r₂)
            (by dsimp only [r₁]; linarith) (by dsimp only [r₁, r₁']; linarith)
            (by dsimp only [r₁', r₂']; linarith) (by dsimp only [r₂', r₂]; linarith) (by dsimp only [r₂]; linarith)
            (fun t ht => (hδj_sub ht).1.2) hφj_cd hφj_supp hφj0 hφj1
          let ejγ₁ : ℝ → Euc5 := ej ∘ γ₁
          let S_bad : Set (Euc 2) := {w : Euc 2 | w 0 ∈ IG j ∧ w 0 ≠ 0 ∧ w 1 ∈ IG k ∧ γ₁ (w 1) ∈ ej.source}
          let F2 : Euc 2 → Euc5 := fun w => (w 0)⁻¹ • (ejγ₁ (w 1) - ejγ₁ (w 0))
          have hF2_diff : DifferentiableOn ℝ F2 S_bad := fun w hw => by
            have hO_es : IsOpen (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source) :=
              hInv₁.sm.continuousOn.isOpen_inter_preimage isOpen_Ioo ej.open_source
            have hcd_eγ : ContDiffOn ℝ ∞ ejγ₁ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source) :=
              contMDiffOn_iff_contDiffOn.mp <|
                (contMDiffOn_of_mem_maximalAtlas (heG_max j)).comp (hInv₁.sm.mono Set.inter_subset_left) Set.inter_subset_right
            have hw0_O : w 0 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source := by
              have h1 := hIG_sub j hw.1
              exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hInv₁.inCharts j (w 0) hw.1⟩
            have hw1_O : w 1 ∈ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) ∩ γ₁ ⁻¹' ej.source := by
              have h1 := hIG_sub k hw.2.2.1
              exact ⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hw.2.2.2⟩
            have hd_inv : DifferentiableAt ℝ (fun z : Euc 2 => (z 0)⁻¹) w :=
              (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt.inv hw.2.1
            have hd0 : DifferentiableAt ℝ (fun z : Euc 2 => ejγ₁ (z 0)) w :=
              ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw0_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 0) w
                (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).differentiableAt
            have hd1 : DifferentiableAt ℝ (fun z : Euc 2 => ejγ₁ (z 1)) w :=
              ((hcd_eγ.contDiffAt (hO_es.mem_nhds hw1_O)).differentiableAt (by simp)).comp (f := fun z : Euc 2 => z 1) w
                (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).differentiableAt
            exact (hd_inv.smul (hd1.sub hd0)).differentiableWithinAt
          obtain ⟨v, hv_lt, hv_not⟩ := exists_small_avoiding_image_of_lt (by norm_num : 2 < 5) hF2_diff hε_pos
          obtain ⟨hInv₂, hpert_ej⟩ := hε_prop v hv_lt
          refine ⟨pertCurve5D ej γ₁ φj r₁ r₂ v, hInv_add _ hInv₂ ?_⟩
          rw [Set.disjoint_left]
          rintro _ ⟨s, hs, rfl⟩ ⟨t, ht, hEq⟩
          have hpt_eq : pertCurve5D ej γ₁ φj r₁ r₂ v t = γ₁ t :=
            pertCurve5D_eq_of_phi_zero ej γ₁ φj r₁ r₂ v (fun htr => (hδj_sub ⟨htr.1.le, htr.2.le⟩).1.2)
              (hφj_supp t (hnot_rj t (Or.inr ht)))
          rw [hpt_eq] at hEq
          by_cases hs0 : s = 0
          · subst hs0
            have hp_eq : pertCurve5D ej γ₁ φj r₁ r₂ v 0 = p := hInv₂.at0
            rw [hp_eq] at hEq
            exact hp_not_k ⟨t, ht, hEq⟩
          · have hs_Ioo : s ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [hs.1], by dsimp only [r₂]; linarith [hs.2]⟩
            obtain ⟨hs_esrc, hs_eEq⟩ := hpert_ej s hs_Ioo
            have ht_esrc : γ₁ t ∈ ej.source := by rwa [hEq]
            have hφj_s : φj s = s := by dsimp only [φj]; rw [hχj_one s hs, mul_one]
            rw [hφj_s] at hs_eEq
            have hEq_e : ej (γ₁ t) = ej (γ₁ s) + s • v := by rw [hEq, hs_eEq]
            have hv_eq : v = s⁻¹ • (ejγ₁ t - ejγ₁ s) := by
              have hsm : s • v = ejγ₁ t - ejγ₁ s := by dsimp only [ejγ₁]; rw [Function.comp_apply, Function.comp_apply, hEq_e]; abel
              rw [← hsm, inv_smul_smul₀ hs0]
            let w : Euc 2 := WithLp.toLp 2 ![s, t]
            exact hv_not ⟨w, ⟨by simpa [w] using hs, by simpa [w] using hs0,
              by simpa [w] using ht, by simpa [w] using ht_esrc⟩, by simp [F2, w, hv_eq]⟩
  obtain ⟨γ, hInv⟩ := hInd allPairs Subset.rfl
  refine ⟨γ, hInv.sm, hInv.at0, hInv.at1, hInv.inU, hInv.imm, ?_⟩
  intro s hs t ht hEq
  obtain ⟨j, hj⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) hs
  obtain ⟨k, hk⟩ := mem_uniform_grid_interval hab₁ (by omega : 0 < N) ht
  rw [← hIG_eq j] at hj; rw [← hIG_eq k] at hk
  by_cases hjk : j.1 + 2 ≤ k.1
  · exfalso
    have hpr : (j, k) ∈ allPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hjk⟩
    exact Set.disjoint_left.mp (hInv.disj (j, k) hpr) ⟨s, hj, rfl⟩ ⟨t, hk, hEq.symm⟩
  · by_cases hkj : k.1 + 2 ≤ j.1
    · exfalso
      have hpr : (k, j) ∈ allPairs := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkj⟩
      exact Set.disjoint_left.mp (hInv.disj (k, j) hpr) ⟨t, hk, rfl⟩ ⟨s, hj, hEq⟩
    · by_cases heq_jk : j.1 = k.1
      · have hjk_eq : j = k := Fin.ext heq_jk
        subst hjk_eq
        exact hInv.injI j hj hk hEq
      · by_cases hlt : j.1 < k.1
        · have hk_eq : k.1 = j.1 + 1 := by omega
          have hj2 : j.1 + 1 < N := by omega
          have hDj : DG j = Set.Icc (tG j.1) (tG (j.1 + 2)) := by
            dsimp only [DG]; simp only [hj2, ↓reduceIte]
          have hsD : s ∈ DG j := by
            rw [hDj]; exact ⟨hj.1, hj.2.trans (by dsimp only [tG]; push_cast; linarith)⟩
          have htD : t ∈ DG j := by
            rw [hDj]; dsimp only [IG] at hk; rw [hk_eq] at hk
            exact ⟨(by dsimp only [tG]; push_cast; linarith : tG j.1 ≤ tG (j.1 + 1)).trans hk.1, hk.2⟩
          exact hInv.injD j hsD htD hEq
        · have hj_eq : j.1 = k.1 + 1 := by omega
          have hk2 : k.1 + 1 < N := by omega
          have hDk : DG k = Set.Icc (tG k.1) (tG (k.1 + 2)) := by
            dsimp only [DG]; simp only [hk2, ↓reduceIte]
          have hsD : s ∈ DG k := by
            rw [hDk]; dsimp only [IG] at hj; rw [hj_eq] at hj
            exact ⟨(by dsimp only [tG]; push_cast; linarith : tG k.1 ≤ tG (k.1 + 1)).trans hj.1, hj.2⟩
          have htD : t ∈ DG k := by
            rw [hDk]; exact ⟨hk.1, hk.2.trans (by dsimp only [tG]; push_cast; linarith)⟩
          exact hInv.injD k hsD htD hEq

/-- Helper for Step 2D: push a smooth embedded arc off a closed `IsSmooth2DTrace5D Z` on ONE compact
subinterval `Icc c₁ c₂ ⊆ Ioo (-1/16) (17/16)` avoiding `{0, 1}`, preserving `γ '' K_done ⊆ Zᶜ`,
`γ 0 = p`, `γ 1 = q`, `γ '' Icc (-1/16) (17/16) ⊆ U`, immersion, and `Set.InjOn γ (Icc (-1/16) (17/16))`! -/
private lemma avoid_2d_trace_on_subinterval_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    {p q : M} {γ₀ : ℝ → M}
    (hγ₀_sm : ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ₀ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)))
    (hγ₀_0 : γ₀ 0 = p) (hγ₀_1 : γ₀ 1 = q)
    (hγ₀_U : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ₀ t ∈ U)
    (hγ₀_imm : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ₀ t ∈ ch.source → deriv (ch ∘ γ₀) t ≠ 0)
    (hγ₀_inj : Set.InjOn γ₀ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)))
    {K_done : Set ℝ} (hKd_cpt : IsCompact K_done)
    (hKd_sub : K_done ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ))
    (hγ₀_Kd : γ₀ '' K_done ⊆ Zᶜ)
    {c₁ c₂ : ℝ} (hc1 : -(1 / 16 : ℝ) < c₁) (hc12 : c₁ < c₂) (hc2 : c₂ < 17 / 16)
    (h0_not : (0 : ℝ) ∉ Set.Icc c₁ c₂) (h1_not : (1 : ℝ) ∉ Set.Icc c₁ c₂) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ t ∈ U) ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) ∧
      γ '' (K_done ∪ Set.Icc c₁ c₂) ⊆ Zᶜ := by
  classical
  -- Step 1: Uniform grid `N ≥ 16` on `Icc c₁ c₂` where each interval maps into an ATLAS chart `chartAt`!
  have hH_loc : ∀ t ∈ Set.Icc c₁ c₂, ∃ ρ > 0,
      ∃ e ∈ atlas Euc5 M,
        ∀ s ∈ Metric.ball t ρ, s ∈ Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∧ γ₀ s ∈ e.source := by
    intro t ht
    let e := chartAt Euc5 (γ₀ t)
    have hO : IsOpen (Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ₀ ⁻¹' e.source) :=
      (hγ₀_sm.continuousOn.mono (by exact fun s hs => ⟨by linarith [hs.1], by linarith [hs.2]⟩)).isOpen_inter_preimage
        isOpen_Ioo e.open_source
    obtain ⟨ρ, hρ, hsub⟩ := Metric.isOpen_iff.mp hO t
      ⟨⟨by linarith [ht.1], by linarith [ht.2]⟩, mem_chart_source Euc5 (γ₀ t)⟩
    exact ⟨ρ, hρ, e, chart_mem_atlas Euc5 (γ₀ t), fun s hs => hsub hs⟩
  obtain ⟨N, hN16, hgrid, _⟩ := exists_uniform_grid_of_lebesgue_5d hc12
    (H := fun S => ∃ e ∈ atlas Euc5 M,
      ∀ s ∈ S, s ∈ Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∧ γ₀ s ∈ e.source)
    (fun hST ⟨e, he, hT⟩ => ⟨e, he, fun s hs => hT s (hST hs)⟩) hH_loc
  choose eG heG_atl heG_src using hgrid
  have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  let h : ℝ := (c₂ - c₁) / (N : ℝ)
  have hh_pos : 0 < h := div_pos (sub_pos.mpr hc12) hN_pos
  let tG : ℕ → ℝ := fun k => c₁ + (k : ℝ) * h
  let IG : Fin N → Set ℝ := fun k => Set.Icc (tG k.1) (tG (k.1 + 1))
  have hIG_eq : ∀ k : Fin N, IG k = Set.Icc (c₁ + (k : ℝ) * ((c₂ - c₁) / N))
      (c₁ + ((k : ℝ) + 1) * ((c₂ - c₁) / N)) := fun k => by
    simp only [IG, tG, h, Nat.cast_add, Nat.cast_one]
  have hIG_sub : ∀ k : Fin N, IG k ⊆ Set.Icc c₁ c₂ := fun k t ht => by
    have hk1_le : ((k.1 + 1 : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast k.isLt
    have hNh : (N : ℝ) * h = c₂ - c₁ := mul_div_cancel₀ _ hN_pos.ne'
    dsimp only [IG, tG] at ht
    exact ⟨by nlinarith [Nat.cast_nonneg (α := ℝ) k.1, ht.1],
      by have := mul_le_mul_of_nonneg_right hk1_le hh_pos.le; linarith [ht.2]⟩
  -- Step 2: Induct over `S : Finset (Fin N)` pushing `IG j` off `Z` by `3 < 5` Sard!
  have hInd : ∀ S : Finset (Fin N), ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ t ∈ U) ∧
      (∀ k : Fin N, ∀ t ∈ IG k, γ t ∈ (eG k).source) ∧
      (∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) ∧
      Set.InjOn γ (Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ)) ∧
      γ '' (K_done ∪ ⋃ i ∈ S, IG i) ⊆ Zᶜ := by
    intro S
    induction S using Finset.induction_on with
    | empty =>
      refine ⟨γ₀, hγ₀_sm, hγ₀_0, hγ₀_1, hγ₀_U,
        fun k t ht => (heG_src k t (by rwa [← hIG_eq k])).2,
        hγ₀_imm, hγ₀_inj, by simpa using hγ₀_Kd⟩
    | @insert j S hjS ih =>
      obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_eG, hγ_imm, hγ_inj, hγ_Z⟩ := ih
      let s₁ := tG j.1; let s₂ := tG (j.1 + 1)
      have hs12 : s₁ < s₂ := by dsimp only [s₁, s₂, tG]; push_cast; linarith
      let e := eG j
      have he_max : e ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M :=
        IsManifold.subset_maximalAtlas (I := 𝓘(ℝ, Euc5)) (n := ∞) (heG_atl j)
      have hO : IsOpen ((Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ ⁻¹' e.source) ∩ ({(0 : ℝ), 1} : Set ℝ)ᶜ) :=
        ((hγ_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
          isOpen_Ioo e.open_source).inter (isClosed_singleton.union isClosed_singleton).isOpen_compl
      obtain ⟨δ_pad, hδpad_pos, _, hδpad_sub⟩ := exists_interval_pad_in_open hs12.le hO
        (fun t ht => by
          have h1 := hIG_sub j ht
          refine ⟨⟨⟨by linarith [h1.1], by linarith [h1.2]⟩, hγ_eG j t ht⟩, ?_⟩
          rintro (rfl | rfl)
          · exact h0_not h1
          · exact h1_not h1)
        (show (0 : ℝ) < 1 / 32 by norm_num)
      let r₁ := s₁ - δ_pad; let r₁' := s₁ - δ_pad / 2; let r₂' := s₂ + δ_pad / 2; let r₂ := s₂ + δ_pad
      have hr1_in := (hδpad_sub (show r₁ ∈ Set.Icc (s₁ - δ_pad) (s₂ + δ_pad) from
        ⟨le_rfl, by dsimp only [r₁]; linarith⟩)).1.1
      have hr2_in := (hδpad_sub (show r₂ ∈ Set.Icc (s₁ - δ_pad) (s₂ + δ_pad) from
        ⟨by dsimp only [r₂]; linarith, le_rfl⟩)).1.1
      have hr1 : -(1 / 4 : ℝ) < r₁ := by linarith [hr1_in.1]
      have hr1' : r₁ < r₁' := by dsimp only [r₁, r₁']; linarith
      have hr12 : r₁' < r₂' := by dsimp only [r₁', r₂']; linarith
      have hr2' : r₂' < r₂ := by dsimp only [r₂', r₂]; linarith
      have hr2 : r₂ < 5 / 4 := by linarith [hr2_in.2]
      have hγ_esrc : ∀ t ∈ Set.Icc r₁ r₂, γ t ∈ e.source := fun t ht => (hδpad_sub ht).1.2
      obtain ⟨χ, hχ_cd, _, hχ_one, hχ_zero⟩ := exists_smooth_bump_1d
        (show r₁' < s₁ by dsimp only [r₁']; linarith) hs12.le (show s₂ < r₂' by dsimp only [r₂']; linarith)
      have hχ0 : χ 0 = 0 := hχ_zero 0 (fun hm =>
        (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 (Or.inl rfl))
      have hχ1 : χ 1 = 0 := hχ_zero 1 (fun hm =>
        (hδpad_sub ⟨by dsimp only [r₁'] at hm; linarith [hm.1], by dsimp only [r₂'] at hm; linarith [hm.2]⟩).2 (Or.inr rfl))
      -- Collect stability tolerances (U, eG, K_done ∪ S in Zᶜ, immersion, global InjOn, AND compact thickening in e.target)!
      obtain ⟨ε_reg, hεreg_pos, hmaps_tgt, hpert_sm, _, _, _, _⟩ :=
        pertCurve5D_regularity_and_stability hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
      obtain ⟨ε_st, hεst_pos, _, hpert_U, hpert_imm, hpert_emb⟩ :=
        pertCurve5D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          (isCompact_Icc (a := -(1 / 16 : ℝ)) (b := 17 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
          hU (by rintro _ ⟨t, ht, rfl⟩; exact hγU t ht)
          (isCompact_Icc (a := -(1 / 16 : ℝ)) (b := 17 / 16))
          (fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩) hγ_imm
      obtain ⟨ε_emb, hεemb_pos, _, hpert_inj⟩ := hpert_emb (-(1 / 16 : ℝ)) (17 / 16 : ℝ) Subset.rfl hγ_inj
      let K_cur : Set ℝ := K_done ∪ ⋃ i ∈ S, IG i
      have hKcur_cpt : IsCompact K_cur := hKd_cpt.union (S.isCompact_biUnion fun _ _ => isCompact_Icc)
      have hKcur_sub : K_cur ⊆ Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ) := by
        rintro t (ht | ht)
        · have h1 := hKd_sub ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
        · obtain ⟨i, _, hi⟩ := Set.mem_iUnion₂.mp ht
          have h1 := hIG_sub i hi; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
      obtain ⟨ε_Z, hεZ_pos, _, hpert_Zcur, _, _⟩ :=
        pertCurve5D_stability_open_imm_emb hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          hKcur_cpt hKcur_sub hZ_closed.isOpen_compl hγ_Z
          isCompact_empty (Set.empty_subset _) (fun _ h => False.elim h)
      obtain ⟨ε_eG, hεeG_pos, hpert_eG⟩ :=
        pertCurve5D_preserves_finite_open_conds hr1 hr1' hr12 hr2' hr2 hγ_sm he_max hγ_esrc hχ_cd hχ_zero
          IG (fun _ => isCompact_Icc)
          (fun k t ht => by have h1 := hIG_sub k ht; exact ⟨by linarith [h1.1], by linarith [h1.2]⟩)
          (fun k => (eG k).source) (fun k => (eG k).open_source)
          (fun k => by rintro _ ⟨t, ht, rfl⟩; exact hγ_eG k t ht)
      let ρ : ℝ := min (ε_reg / 2) (min ε_st (min ε_emb (min ε_Z ε_eG)))
      have hρ_pos : 0 < ρ := lt_min (half_pos hεreg_pos) (lt_min hεst_pos (lt_min hεemb_pos (lt_min hεZ_pos hεeG_pos)))
      have hρ_lt_reg : ρ < ε_reg := lt_of_le_of_lt (min_le_left _ _) (half_lt_self hεreg_pos)
      -- Compact box `K_M := e.symm '' { e (γ t) + w | t ∈ IG j, ‖w‖ ≤ ρ } ⊆ e.source`!
      let eγ : ℝ → Euc5 := e ∘ γ
      have heγ_cd : ContDiffOn ℝ ∞ eγ (Set.Ioo r₁ r₂) :=
        contMDiffOn_iff_contDiffOn.mp <|
          (contMDiffOn_of_mem_maximalAtlas he_max).comp
            (hγ_sm.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩))
            fun t ht => hγ_esrc t ⟨ht.1.le, ht.2.le⟩
      let addMap : ℝ × Euc5 → Euc5 := fun p => eγ p.1 + p.2
      let T_k : Set Euc5 := addMap '' (IG j ×ˢ Metric.closedBall (0 : Euc5) ρ)
      have hTk_cpt : IsCompact T_k :=
        (isCompact_Icc.prod (isCompact_closedBall 0 ρ)).image_of_continuousOn
          ((heγ_cd.continuousOn.comp continuousOn_fst fun p hp =>
              ⟨by dsimp only [r₁]; linarith [hp.1.1], by dsimp only [r₂]; linarith [hp.1.2]⟩).add continuousOn_snd)
      have hTk_tgt : T_k ⊆ e.target := by
        rintro _ ⟨⟨t, w⟩, ⟨ht, hw⟩, rfl⟩
        rw [Metric.mem_closedBall, dist_zero_right] at hw
        have hw_reg : ‖w‖ < ε_reg := lt_of_le_of_lt hw hρ_lt_reg
        have ht_r : t ∈ Set.Icc r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht.1], by dsimp only [r₂]; linarith [ht.2]⟩
        have h1 := hmaps_tgt w hw_reg t ht_r
        rwa [hχ_one t ht, one_smul] at h1
      let K_M : Set M := e.symm '' T_k
      have hKM_cpt : IsCompact K_M := hTk_cpt.image_of_continuousOn (e.continuousOn_symm.mono hTk_tgt)
      have hKM_src : K_M ⊆ e.source := by rintro _ ⟨y, hy, rfl⟩; exact e.map_target (hTk_tgt hy)
      -- Apply `IsSmooth2DTrace5D Z` on `(e, K_M)` and avoid its 3D shift union via `3 < 5` Sard!
      obtain ⟨ι, hcnt, s, ψ, hψ, hZcover⟩ := hZ_trace
      letI : Countable ι := hcnt
      let u : ι → Set (Euc 2) := fun l => s l ∩ ψ l ⁻¹' e.source
      let f : ι → Euc 2 → Euc5 := fun l => e ∘ ψ l
      have hf_diff (l : ι) : DifferentiableOn ℝ (f l) (u l) :=
        differentiableOn_chart_comp_of_mdifferentiableOn he_max (hψ l)
      have hZ_cov : e '' (Z ∩ K_M) ⊆ ⋃ l : ι, f l '' u l := by
        rintro _ ⟨z, hz, rfl⟩
        obtain ⟨l, x, hx, rfl⟩ := Set.mem_iUnion.mp (hZcover hz.1)
        exact Set.mem_iUnion.mpr ⟨l, x, ⟨hx, hKM_src hz.2⟩, rfl⟩
      let π2 : Euc 3 →L[ℝ] Euc 2 := projEucOfLe (by omega : 2 ≤ 3)
      let S_bad : ι → Set (Euc 3) := fun l => {w : Euc 3 | w 2 ∈ IG j ∧ π2 w ∈ u l}
      let G : ι → Euc 3 → Euc5 := fun l w => f l (π2 w) - eγ (w 2)
      have hG_null : ∀ l : ι, volume (G l '' S_bad l) = 0 := fun l => by
        refine volume_image_eq_zero_of_lt (by norm_num : 3 < 5) ?_
        intro w hw
        have hd1 : DifferentiableWithinAt ℝ (fun z : Euc 3 => f l (π2 z)) (S_bad l) w :=
          (hf_diff l (π2 w) hw.2).comp w π2.differentiableAt.differentiableWithinAt (fun _ hz => hz.2)
        have hw2_Ioo : w 2 ∈ Set.Ioo r₁ r₂ :=
          ⟨by dsimp only [r₁]; linarith [hw.1.1], by dsimp only [r₂]; linarith [hw.1.2]⟩
        have hd2 : DifferentiableAt ℝ (fun z : Euc 3 => eγ (z 2)) w :=
          ((heγ_cd.contDiffAt (isOpen_Ioo.mem_nhds hw2_Ioo)).differentiableAt (by simp)).comp (f := fun z : Euc 3 => z 2) w
            (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).differentiableAt
        exact hd1.sub hd2.differentiableWithinAt
      have hunion_null : volume (⋃ l : ι, G l '' S_bad l) = 0 := measure_iUnion_null hG_null
      have hball_ne : volume (Metric.ball (0 : Euc5) ρ) ≠ 0 :=
        Metric.isOpen_ball.measure_ne_zero volume (Metric.nonempty_ball.2 hρ_pos)
      have hnot_sub : ¬ Metric.ball (0 : Euc5) ρ ⊆ ⋃ l : ι, G l '' S_bad l := fun hsub =>
        hball_ne (measure_mono_null hsub hunion_null)
      obtain ⟨v, hv_ball, hv_not⟩ := Set.not_subset.1 hnot_sub
      have hv_lt : ‖v‖ < ρ := by simpa [Metric.mem_ball, dist_zero_right] using hv_ball
      have hv_reg : ‖v‖ < ε_reg := lt_trans hv_lt hρ_lt_reg
      have hv_st : ‖v‖ < ε_st := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans (min_le_left _ _))
      have hv_emb : ‖v‖ < ε_emb := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
      have hv_Z : ‖v‖ < ε_Z := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))))
      have hv_eG : ‖v‖ < ε_eG := lt_of_lt_of_le hv_lt ((min_le_right _ _).trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))))
      refine ⟨pertCurve5D e γ χ r₁ r₂ v, hpert_sm v hv_reg, ?_, ?_, hpert_U v hv_st,
        fun k t ht => hpert_eG v hv_eG k t ht, hpert_imm v hv_st, hpert_inj v hv_emb, ?_⟩
      · rw [pertCurve5D_eq_of_phi_zero e γ χ r₁ r₂ v (fun h0 => hγ_esrc 0 ⟨h0.1.le, h0.2.le⟩) hχ0, hγ0]
      · rw [pertCurve5D_eq_of_phi_zero e γ χ r₁ r₂ v (fun h1 => hγ_esrc 1 ⟨h1.1.le, h1.2.le⟩) hχ1, hγ1]
      · rintro _ ⟨t, ht, rfl⟩
        simp only [Finset.mem_insert, Set.iUnion_iUnion_eq_or_left, Set.mem_union] at ht
        rcases ht with ht_kd | ht_j | ht_S
        · exact hpert_Zcur v hv_Z t (Or.inl ht_kd)
        · -- Show `pertCurve5D e γ χ r₁ r₂ v t ∉ Z`!
          intro hz
          have ht_Ioo : t ∈ Set.Ioo r₁ r₂ := ⟨by dsimp only [r₁]; linarith [ht_j.1], by dsimp only [r₂]; linarith [ht_j.2]⟩
          have hmem_KM : pertCurve5D e γ χ r₁ r₂ v t ∈ K_M := by
            refine ⟨eγ t + v, ⟨⟨t, v⟩, ⟨ht_j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le⟩, rfl⟩, ?_⟩
            dsimp only [pertCurve5D, eγ]; simp only [ht_Ioo, ↓reduceIte, hχ_one t ht_j, one_smul, Function.comp_apply]
          have he_mem : e (pertCurve5D e γ χ r₁ r₂ v t) ∈ ⋃ l : ι, f l '' u l :=
            hZ_cov ⟨pertCurve5D e γ χ r₁ r₂ v t, ⟨hz, hmem_KM⟩, rfl⟩
          obtain ⟨l, x, hx_u, hfx_eq⟩ := Set.mem_iUnion.mp he_mem
          have he_val : e (pertCurve5D e γ χ r₁ r₂ v t) = eγ t + v := by
            dsimp only [pertCurve5D, eγ]; simp only [ht_Ioo, ↓reduceIte, hχ_one t ht_j, one_smul, Function.comp_apply]
            exact e.right_inv (hTk_tgt ⟨⟨t, v⟩, ⟨ht_j, by rw [Metric.mem_closedBall, dist_zero_right]; exact hv_lt.le⟩, rfl⟩)
          have hv_eq : v = f l x - eγ t := by rw [hfx_eq, he_val]; abel
          let w : Euc 3 := WithLp.toLp 2 ![x 0, x 1, t]
          have hπ2_w : π2 w = x := by
            ext i; fin_cases i <;> simp [π2, projEucOfLe, w]
          have hw_mem : w ∈ S_bad l := ⟨by simpa [w] using ht_j, by rwa [hπ2_w]⟩
          exact hv_not (Set.mem_iUnion.mpr ⟨l, w, hw_mem, by simp [G, hπ2_w, w, hv_eq]⟩)
        · exact hpert_Zcur v hv_Z t (Or.inr ht_S)
  obtain ⟨γ, hγ_sm, hγ0, hγ1, hγU, _, hγ_imm, hγ_inj, hγ_Z⟩ := hInd Finset.univ
  refine ⟨γ, hγ_sm, hγ0, hγ1, hγU, hγ_imm, hγ_inj, ?_⟩
  rintro _ ⟨t, ht | ht, rfl⟩
  · exact hγ_Z ⟨t, Or.inl ht, rfl⟩
  · obtain ⟨k, hk⟩ := mem_uniform_grid_interval hc12 (by omega : 0 < N) ht
    exact hγ_Z ⟨t, Or.inr (Set.mem_iUnion₂.mpr ⟨k, Finset.mem_univ k, by rwa [hIG_eq k]⟩), rfl⟩

/-- **Step 2D — Generic Smooth Embedded Arc in Any Open `U ⊆ M⁵` Avoiding Any Closed `IsSmooth2DTrace5D Z`**:
Upgrades any continuous path `α : Path p q` inside open `U` (`p ≠ q`, `p ∉ Z`, `q ∉ Z`) to a smooth
embedded arc `γ` on `Icc (-1/32) (33/32)` (`C^∞` on `Ioo (-1/4) (5/4)`) inside `U \ Z` with
`γ 0 = p` and `γ 1 = q`! -/
theorem w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d
    {M : Type} [MetricSpace M] [ChartedSpace Euc5 M] [IsManifold (𝓘(ℝ, Euc5)) ∞ M]
    {U Z : Set M} (hU : IsOpen U) (hZ_closed : IsClosed Z) (hZ_trace : IsSmooth2DTrace5D Z)
    {p q : M} (hpq : p ≠ q) (hpZ : p ∉ Z) (hqZ : q ∉ Z)
    (α : Path p q) (hα_U : ∀ t : unitInterval, α t ∈ U) :
    ∃ γ : ℝ → M,
      ContMDiffOn (𝓘(ℝ, ℝ)) (𝓘(ℝ, Euc5)) ∞ γ (Set.Ioo (-(1 / 4 : ℝ)) (5 / 4 : ℝ)) ∧
      γ 0 = p ∧ γ 1 = q ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), γ t ∈ U \ Z) ∧
      Set.InjOn γ (Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ)) ∧
      (∀ t ∈ Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
        ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ t ∈ ch.source → deriv (ch ∘ γ) t ≠ 0) := by
  obtain ⟨γ₁, hγ₁_sm, hγ₁_0, hγ₁_1, hγ₁_U⟩ := w2_exists_smooth_curve_of_path_5d hU α hα_U
  obtain ⟨γ₂, hγ₂_sm, hγ₂_0, hγ₂_1, hγ₂_U, hγ₂_imm⟩ :=
    exists_smooth_immersion_of_curve_5d hU hγ₁_sm hγ₁_0 hγ₁_1 hγ₁_U
  obtain ⟨γ₃, hγ₃_sm, hγ₃_0, hγ₃_1, hγ₃_U, hγ₃_imm, hγ₃_inj⟩ :=
    exists_smooth_embedding_of_immersion_5d hU hpq hγ₂_sm hγ₂_0 hγ₂_1 hγ₂_U hγ₂_imm
  -- Small closed neighborhoods `Icc (-η) η` and `Icc (1 - η) (1 + η)` already map into `Zᶜ`!
  have hO_Zc : IsOpen (Set.Ioo (-(1 / 16 : ℝ)) (17 / 16 : ℝ) ∩ γ₃ ⁻¹' Zᶜ) :=
    (hγ₃_sm.continuousOn.mono (by exact fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)).isOpen_inter_preimage
      isOpen_Ioo hZ_closed.isOpen_compl
  obtain ⟨η0, hη0_pos, hη0_sub⟩ := Metric.isOpen_iff.mp hO_Zc 0
    ⟨⟨by norm_num, by norm_num⟩, by change γ₃ 0 ∈ Zᶜ; rwa [hγ₃_0]⟩
  obtain ⟨η1, hη1_pos, hη1_sub⟩ := Metric.isOpen_iff.mp hO_Zc 1
    ⟨⟨by norm_num, by norm_num⟩, by change γ₃ 1 ∈ Zᶜ; rwa [hγ₃_1]⟩
  let η : ℝ := min (1 / 64 : ℝ) (min (η0 / 2) (η1 / 2))
  have hη_pos : 0 < η := lt_min (by norm_num) (lt_min (half_pos hη0_pos) (half_pos hη1_pos))
  have hη_le64 : η ≤ 1 / 64 := min_le_left _ _
  let K0 : Set ℝ := Set.Icc (-η) η ∪ Set.Icc (1 - η) (1 + η)
  have hK0_cpt : IsCompact K0 := isCompact_Icc.union isCompact_Icc
  have hK0_sub : K0 ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) := by
    rintro t (ht | ht) <;> constructor <;> linarith [ht.1, ht.2, hη_le64]
  have hγ₃_K0 : γ₃ '' K0 ⊆ Zᶜ := by
    rintro _ ⟨t, ht | ht, rfl⟩
    · refine (hη0_sub ?_).2
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
      have hlt : η < η0 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hη0_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
    · refine (hη1_sub ?_).2
      rw [Metric.mem_ball, Real.dist_eq, abs_lt]
      have hlt : η < η1 := lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hη1_pos)
      exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ₃_U' : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), γ₃ t ∈ U :=
    fun t ht => hγ₃_U t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hγ₃_imm' : ∀ t ∈ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ), ∀ (ch : OpenPartialHomeomorph M Euc5),
      ch ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc5)) ∞ M → γ₃ t ∈ ch.source → deriv (ch ∘ γ₃) t ≠ 0 :=
    fun t ht => hγ₃_imm t ⟨by linarith [ht.1], by linarith [ht.2]⟩
  -- Pass 1: avoid `Z` on `Icc (-1/32) (-η/2)`!
  obtain ⟨γ₄, hγ₄_sm, hγ₄_0, hγ₄_1, hγ₄_U, hγ₄_imm, hγ₄_inj, hγ₄_Z⟩ :=
    avoid_2d_trace_on_subinterval_5d hU hZ_closed hZ_trace hγ₃_sm hγ₃_0 hγ₃_1 hγ₃_U' hγ₃_imm' hγ₃_inj
      hK0_cpt hK0_sub hγ₃_K0
      (c₁ := -(1 / 32 : ℝ)) (c₂ := -(η / 2))
      (by norm_num) (by linarith) (by linarith)
      (fun h => by linarith [h.2]) (fun h => by linarith [h.2])
  -- Pass 2: avoid `Z` on `Icc (η/2) (1 - η/2)`!
  obtain ⟨γ₅, hγ₅_sm, hγ₅_0, hγ₅_1, hγ₅_U, hγ₅_imm, hγ₅_inj, hγ₅_Z⟩ :=
    avoid_2d_trace_on_subinterval_5d hU hZ_closed hZ_trace hγ₄_sm hγ₄_0 hγ₄_1 hγ₄_U hγ₄_imm hγ₄_inj
      (hK0_cpt.union isCompact_Icc)
      (Set.union_subset hK0_sub fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hγ₄_Z
      (c₁ := η / 2) (c₂ := 1 - η / 2)
      (by linarith) (by linarith) (by linarith)
      (fun h => by linarith [h.1]) (fun h => by linarith [h.2])
  -- Pass 3: avoid `Z` on `Icc (1 + η/2) (33/32)`!
  obtain ⟨γ₆, hγ₆_sm, hγ₆_0, hγ₆_1, hγ₆_U, hγ₆_imm, hγ₆_inj, hγ₆_Z⟩ :=
    avoid_2d_trace_on_subinterval_5d hU hZ_closed hZ_trace hγ₅_sm hγ₅_0 hγ₅_1 hγ₅_U hγ₅_imm hγ₅_inj
      ((hK0_cpt.union isCompact_Icc).union isCompact_Icc)
      (Set.union_subset (Set.union_subset hK0_sub fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
        fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩)
      hγ₅_Z
      (c₁ := 1 + η / 2) (c₂ := (33 / 32 : ℝ))
      (by linarith) (by linarith) (by norm_num)
      (fun h => by linarith [h.1]) (fun h => by linarith [h.1])
  have hIcc_sub : Set.Icc (-(1 / 32 : ℝ)) (33 / 32 : ℝ) ⊆ Set.Icc (-(1 / 16 : ℝ)) (17 / 16 : ℝ) :=
    fun t ht => ⟨by linarith [ht.1], by linarith [ht.2]⟩
  refine ⟨γ₆, hγ₆_sm, hγ₆_0, hγ₆_1, fun t ht => ⟨hγ₆_U t (hIcc_sub ht), ?_⟩,
    hγ₆_inj.mono hIcc_sub, fun t ht => hγ₆_imm t (hIcc_sub ht)⟩
  have ht_mem : t ∈ ((K0 ∪ Set.Icc (-(1 / 32 : ℝ)) (-(η / 2))) ∪
      Set.Icc (η / 2) (1 - η / 2)) ∪ Set.Icc (1 + η / 2) (33 / 32 : ℝ) := by
    by_cases h1 : t ≤ -(η / 2)
    · exact Or.inl (Or.inl (Or.inr ⟨ht.1, h1⟩))
    · by_cases h2 : t ≤ η / 2
      · exact Or.inl (Or.inl (Or.inl (Or.inl ⟨by linarith, by linarith⟩)))
      · by_cases h3 : t ≤ 1 - η / 2
        · exact Or.inl (Or.inr ⟨by linarith, h3⟩)
        · by_cases h4 : t ≤ 1 + η / 2
          · exact Or.inl (Or.inl (Or.inl (Or.inr ⟨by linarith, by linarith⟩)))
          · exact Or.inr ⟨by linarith, ht.2⟩
  exact hγ₆_Z ⟨t, ht_mem, rfl⟩



#print axioms w2_exists_smooth_embedded_arc_avoiding_2d_trace_5d

end Poincare4DModern.Outer
