import R10FArcPushR45
import DifferentialGeometry.Topology.Embedding.SliceChart

/-!
# T4 (Part 3b) — Unconditional Smooth Embedded Arc Engulfing

Proves smooth embedded arc engulfing with ZERO abstract tube-step hypotheses:
1. `smooth_engulf_slice_segment_R45`: engulfs one slice-chart subsegment `γ '' Icc a b`
   from an open neighborhood of `γ '' Icc 0 a` while fixing closed `C` pointwise.
2. `smooth_engulf_embedded_arc_R45`: **UNCONDITIONAL** smooth arc engulfing in ANY
   smooth boundaryless finite-dimensional manifold `W`: for any `Manifold.IsSmoothEmbedding`
   `γ : ℝ → W`, open `B₀ ∋ γ 0`, and closed `C` disjoint from `γ '' Ioc 0 1`, there exists
   `Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W` fixing `C` pointwise with `γ '' Icc 0 1 ⊆ Φ '' B₀`.
-/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false
set_option linter.style.haveILetI false

open Set Metric Topology TopologicalSpace Function
open scoped Manifold ContDiff

namespace Poincare4D.R10F.R45

section ArcEngulfing

private theorem smooth_engulf_slice_segment_mono
    {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace W] [T2Space W] [ChartedSpace E W]
    {γ : ℝ → W} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    {C : Set W} (hC : IsClosed C) (hC_disj : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (e : OpenPartialHomeomorph W (ℝ × V))
    (he_to : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) ∞ e e.source)
    (he_inv : ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hsrc : γ '' Icc a b ⊆ e.source)
    (hslice : e '' (e.source ∩ range γ) = e.target ∩ univ ×ˢ {(0 : V)})
    (hmono : StrictMonoOn (fun t => (e (γ t)).1) (Icc a b))
    {U : Set W} (hU : IsOpen U) (hUcov : γ '' Icc 0 a ⊆ U) :
    ∃ Ψ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Ψ id C ∧ EqOn Ψ.symm id C ∧ γ '' Icc 0 b ⊆ Ψ '' U := by
  have hγaU : γ a ∈ U := hUcov ⟨a, ⟨ha0.le, le_rfl⟩, rfl⟩
  obtain ⟨η, hη, hηU⟩ := Metric.mem_nhds_iff.mp ((hU.preimage hγ_cont).mem_nhds hγaU)
  let s_b : ℝ := a + min (η / 2) ((b - a) / 2)
  let s_a : ℝ := (a + s_b) / 2
  have hmin_pos : 0 < min (η / 2) ((b - a) / 2) := lt_min (half_pos hη) (half_pos (sub_pos.mpr hab))
  have has_a : a < s_a := by dsimp only [s_a, s_b]; linarith
  have hsab : s_a < s_b := by dsimp only [s_a, s_b]; linarith
  have hsbb : s_b < b := by
    have hle : min (η / 2) ((b - a) / 2) ≤ (b - a) / 2 := min_le_right _ _
    dsimp only [s_b]; linarith
  have hIcc_U : γ '' Icc a s_b ⊆ U := by
    rintro _ ⟨t, ht, rfl⟩
    apply hηU
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr ht.1)]
    have hle : min (η / 2) ((b - a) / 2) ≤ η / 2 := min_le_left _ _
    dsimp only [s_b] at ht; linarith [ht.2]
  let g : ℝ → ℝ := fun t => (e (γ t)).1
  have hsnd (t : ℝ) (ht : t ∈ Icc a b) : (e (γ t)).2 = 0 := by
    have hmem : e (γ t) ∈ e.target ∩ univ ×ˢ {(0 : V)} :=
      hslice ▸ ⟨γ t, ⟨hsrc ⟨t, ht, rfl⟩, mem_range_self t⟩, rfl⟩
    exact mem_singleton_iff.mp hmem.2.2
  have he_eq (t : ℝ) (ht : t ∈ Icc a b) : e (γ t) = (g t, (0 : V)) := Prod.ext rfl (hsnd t ht)
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuous_fst.comp_continuousOn
      (e.continuousOn.comp hγ_cont.continuousOn (fun t ht => hsrc ⟨t, ht, rfl⟩))
  let K_prev : Set W := γ '' Icc 0 a
  have hK_prev_closed : IsClosed K_prev := (isCompact_Icc.image hγ_cont).isClosed
  let G_src : Set W := e.source ∩ Cᶜ ∩ K_prevᶜ
  have hG_src_open : IsOpen G_src :=
    (e.open_source.inter hC.isOpen_compl).inter hK_prev_closed.isOpen_compl
  let O_good : Set (ℝ × V) := e.target ∩ e.symm ⁻¹' G_src
  have hO_good_open : IsOpen O_good :=
    e.continuousOn_invFun.isOpen_inter_preimage e.open_target hG_src_open
  have hgood_pt (t : ℝ) (ht : t ∈ Icc s_a b) : (g t, (0 : V)) ∈ O_good := by
    have htab : t ∈ Icc a b := ⟨has_a.le.trans ht.1, ht.2⟩
    have hγs : γ t ∈ e.source := hsrc ⟨t, htab, rfl⟩
    have hinv : e.symm (g t, (0 : V)) = γ t := by rw [← he_eq t htab, e.left_inv hγs]
    refine ⟨he_eq t htab ▸ e.map_source hγs, ?_⟩
    change e.symm (g t, (0 : V)) ∈ G_src
    rw [hinv]
    refine ⟨⟨hγs, hC_disj t ⟨lt_of_lt_of_le (ha0.trans has_a) ht.1, ht.2.trans hb1⟩⟩, ?_⟩
    rintro ⟨τ, hτ, hτt⟩; have heq := hγ_inj hτt; linarith [hτ.2, ht.1]
  have hsub_sa_b : Icc s_a b ⊆ Icc a b := fun t ht => ⟨has_a.le.trans ht.1, ht.2⟩
  have hsub_sa_sb : Icc s_a s_b ⊆ Icc a b := fun t ht => ⟨has_a.le.trans ht.1, ht.2.trans hsbb.le⟩
  let u₀ := g s_a; let u₁ := g s_b; let v₂ := g b
  have hu₀₁ : u₀ < u₁ := hmono ⟨has_a.le, (hsab.trans hsbb).le⟩ ⟨(has_a.trans hsab).le, hsbb.le⟩ hsab
  have hu₁₂ : u₁ < v₂ := hmono ⟨(has_a.trans hsab).le, hsbb.le⟩ ⟨hab.le, le_rfl⟩ hsbb
  have hseg : Icc u₀ v₂ ×ˢ {(0 : V)} ⊆ O_good := by
    rintro ⟨y, w⟩ ⟨hy, hw⟩; rw [mem_singleton_iff] at hw; subst hw
    obtain ⟨t, ht, hgt⟩ := intermediate_value_Icc (hsab.trans hsbb).le (hg_cont.mono hsub_sa_b) hy
    dsimp only at hgt; rw [← hgt]; exact hgood_pt t ht
  obtain ⟨ρ, hρ, hthick⟩ :=
    (isCompact_Icc.prod isCompact_singleton).exists_thickening_subset_open hO_good_open hseg
  have hBox : Ioo u₀ (v₂ + ρ / 2) ×ˢ ball (0 : V) (ρ / 2) ⊆ O_good := by
    rintro ⟨x, w⟩ ⟨hx, hw⟩
    apply hthick; rw [Metric.mem_thickening_iff]
    refine ⟨(min x v₂, (0 : V)), ⟨⟨le_min hx.1.le (hu₀₁.trans hu₁₂).le, min_le_right _ _⟩,
      mem_singleton _⟩, ?_⟩
    rw [Prod.dist_eq, Real.dist_eq, dist_zero_right]
    have hdx : |x - min x v₂| < ρ := by
      rcases le_total x v₂ with hxv | hvx
      · rw [min_eq_left hxv, sub_self, abs_zero]; exact hρ
      · rw [min_eq_right hvx, abs_of_nonneg (sub_nonneg.mpr hvx)]; linarith [hx.2]
    have hdw : ‖w‖ < ρ := by rw [Metric.mem_ball, dist_zero_right] at hw; linarith
    exact max_lt hdx hdw
  obtain ⟨f, K, hKc, hKO, hfix, hfixs, hcov⟩ :=
    exists_supported_arc_push_prod (V := V) (v₃ := v₂ + ρ / 2) hu₀₁ hu₁₂ (by linarith) (half_pos hρ)
  have hKO_good : K ⊆ O_good := hKO.trans hBox
  obtain ⟨Ψ, hΨ_on, hΨ_off, hΨs_off⟩ :=
    extendPartialChartProd e he_to he_inv f hKc (hKO_good.trans inter_subset_left) hfix hfixs
  have hC_off : C ⊆ (e.symm '' K)ᶜ := by
    rintro x hx ⟨z, hz, rfl⟩; exact (hKO_good hz).2.1.2 hx
  refine ⟨Ψ, hΨ_off.mono hC_off, hΨs_off.mono hC_off, ?_⟩
  rintro _ ⟨t, ht, rfl⟩
  by_cases hta : t ≤ a
  · have hnotK : γ t ∉ e.symm '' K := by
      rintro ⟨z, hz, hzx⟩; exact (hKO_good hz).2.2 ⟨t, ⟨ht.1, hta⟩, hzx.symm⟩
    exact ⟨γ t, hUcov ⟨t, ⟨ht.1, hta⟩, rfl⟩, hΨ_off hnotK⟩
  · push Not at hta
    by_cases htsa : t ≤ s_a
    · have htab : t ∈ Icc a b := ⟨hta.le, ht.2⟩
      have hgt : g t ≤ u₀ := by
        rcases eq_or_lt_of_le htsa with rfl | hlt
        · exact le_rfl
        · exact (hmono htab ⟨has_a.le, (hsab.trans hsbb).le⟩ hlt).le
      have hnotK : γ t ∉ e.symm '' K := by
        rintro ⟨z, hz, hzx⟩
        have hz_eq : z = (g t, (0 : V)) := by
          have := congrArg e hzx
          rw [e.right_inv (hKO_good hz).1, he_eq t htab] at this; exact this
        have := (hKO hz).1.1; rw [hz_eq] at this; linarith
      exact ⟨γ t, hIcc_U ⟨t, ⟨hta.le, htsa.trans hsab.le⟩, rfl⟩, hΨ_off hnotK⟩
    · push Not at htsa
      have htab : t ∈ Icc a b := ⟨hta.le, ht.2⟩
      have hgt_mem : g t ∈ Icc u₀ v₂ :=
        ⟨(hmono ⟨has_a.le, (hsab.trans hsbb).le⟩ htab htsa).le,
         by rcases eq_or_lt_of_le ht.2 with rfl | hlt
            · exact le_rfl
            · exact (hmono htab ⟨hab.le, le_rfl⟩ hlt).le⟩
      have hpt : (g t, (0 : V)) ∈ Icc u₀ v₂ ×ˢ {(0 : V)} := ⟨hgt_mem, mem_singleton _⟩
      obtain ⟨⟨y, w⟩, ⟨hy, hw⟩, hfy⟩ := hcov hpt
      rw [mem_singleton_iff] at hw; subst hw
      obtain ⟨t', ht', hgt'⟩ := intermediate_value_Icc hsab.le (hg_cont.mono hsub_sa_sb) hy
      have ht'ab : t' ∈ Icc a b := hsub_sa_sb ht'
      refine ⟨γ t', hIcc_U ⟨t', ⟨has_a.le.trans ht'.1, ht'.2⟩, rfl⟩, ?_⟩
      rw [hΨ_on (γ t') (hsrc ⟨t', ht'ab, rfl⟩), he_eq t' ht'ab, hgt', hfy, ← he_eq t htab,
        e.left_inv (hsrc ⟨t, htab, rfl⟩)]

/-- Engulfs one subsegment `γ '' Icc a b` lying inside a single slice chart `e` (either
orientation), fixing closed `C` pointwise and preserving `γ '' Icc 0 a`. -/
theorem smooth_engulf_slice_segment_R45
    {E V W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    [TopologicalSpace W] [T2Space W] [ChartedSpace E W]
    {γ : ℝ → W} (hγ_cont : Continuous γ) (hγ_inj : Injective γ)
    {C : Set W} (hC : IsClosed C) (hC_disj : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C)
    {a b : ℝ} (ha0 : 0 < a) (hab : a < b) (hb1 : b ≤ 1)
    (e : OpenPartialHomeomorph W (ℝ × V))
    (he_to : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) ∞ e e.source)
    (he_inv : ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ e.symm e.target)
    (hsrc : γ '' Icc a b ⊆ e.source)
    (hslice : e '' (e.source ∩ range γ) = e.target ∩ univ ×ˢ {(0 : V)})
    {U : Set W} (hU : IsOpen U) (hUcov : γ '' Icc 0 a ⊆ U) :
    ∃ Ψ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Ψ id C ∧ EqOn Ψ.symm id C ∧ γ '' Icc 0 b ⊆ Ψ '' U := by
  let g : ℝ → ℝ := fun t => (e (γ t)).1
  have hsnd (t : ℝ) (ht : t ∈ Icc a b) : (e (γ t)).2 = 0 := by
    have hmem : e (γ t) ∈ e.target ∩ univ ×ˢ {(0 : V)} :=
      hslice ▸ ⟨γ t, ⟨hsrc ⟨t, ht, rfl⟩, mem_range_self t⟩, rfl⟩
    exact mem_singleton_iff.mp hmem.2.2
  have hg_cont : ContinuousOn g (Icc a b) :=
    continuous_fst.comp_continuousOn
      (e.continuousOn.comp hγ_cont.continuousOn (fun t ht => hsrc ⟨t, ht, rfl⟩))
  have hg_inj : InjOn g (Icc a b) := fun s hs t ht hst => by
    have hest : e (γ s) = e (γ t) := Prod.ext hst ((hsnd s hs).trans (hsnd t ht).symm)
    exact hγ_inj (e.injOn (hsrc ⟨s, hs, rfl⟩) (hsrc ⟨t, ht, rfl⟩) hest)
  rcases strictMonoOn_or_strictAntiOn_of_continuousOn_injOn hab hg_cont hg_inj with hmono | hanti
  · exact smooth_engulf_slice_segment_mono hγ_cont hγ_inj hC hC_disj ha0 hab hb1
      e he_to he_inv hsrc hslice hmono hU hUcov
  · let R := negFstDiffeo V
    let e' : OpenPartialHomeomorph W (ℝ × V) := e.trans R.toHomeomorph.toOpenPartialHomeomorph
    have he'_src : e'.source = e.source := by simp [e', R]
    have he'_to : ContMDiffOn 𝓘(ℝ, E) 𝓘(ℝ, ℝ × V) ∞ e' e'.source := by
      rw [he'_src]; exact R.contMDiff.comp_contMDiffOn he_to
    have he'_inv : ContMDiffOn 𝓘(ℝ, ℝ × V) 𝓘(ℝ, E) ∞ e'.symm e'.target :=
      he_inv.comp R.symm.contMDiff.contMDiffOn (fun z hz => by simpa [e', R] using hz.2)
    have hslice' : e' '' (e'.source ∩ range γ) = e'.target ∩ univ ×ˢ {(0 : V)} := by
      ext p; constructor
      · rintro ⟨y, ⟨hys, hyr⟩, rfl⟩
        have hy_es : y ∈ e.source := he'_src ▸ hys
        have hmem : e y ∈ e.target ∩ univ ×ˢ {(0 : V)} := hslice ▸ ⟨y, ⟨hy_es, hyr⟩, rfl⟩
        refine ⟨?_, trivial, hmem.2.2⟩
        change R (e y) ∈ e'.target
        have hRsymm : R.symm (R (e y)) = e y := R.symm_apply_apply (e y)
        exact ⟨trivial, by change R.symm (R (e y)) ∈ e.target; rw [hRsymm]; exact hmem.1⟩
      · rintro ⟨ht, _, hw⟩
        have hRt : R p ∈ e.target := ht.2
        have hmem : R p ∈ e '' (e.source ∩ range γ) := by
          rw [hslice]; exact ⟨hRt, trivial, hw⟩
        obtain ⟨y, ⟨hys, hyr⟩, hey⟩ := hmem
        refine ⟨y, ⟨he'_src.symm ▸ hys, hyr⟩, ?_⟩
        change R (e y) = p; rw [hey]; exact R.left_inv p
    have hmono' : StrictMonoOn (fun t => (e' (γ t)).1) (Icc a b) := fun s hs t ht hst =>
      neg_lt_neg (hanti hs ht hst)
    exact smooth_engulf_slice_segment_mono hγ_cont hγ_inj hC hC_disj ha0 hab hb1
      e' he'_to he'_inv (he'_src.symm ▸ hsrc) hslice' hmono' hU hUcov

/-- **UNCONDITIONAL** smooth embedded arc engulfing in ANY smooth boundaryless
finite-dimensional manifold `W`: for any smooth embedding `γ : ℝ → W`, open `B₀ ∋ γ 0`,
and closed `C` disjoint from `γ '' Ioc 0 1`, there exists a smooth diffeomorphism
`Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W` fixing `C` pointwise with `γ '' Icc 0 1 ⊆ Φ '' B₀`. -/
theorem smooth_engulf_embedded_arc_R45
    {E W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [TopologicalSpace W] [T2Space W] [ChartedSpace E W] [IsManifold 𝓘(ℝ, E) ∞ W]
    {γ : ℝ → W} (hγ : Manifold.IsSmoothEmbedding 𝓘(ℝ, ℝ) 𝓘(ℝ, E) ∞ γ)
    {B₀ C : Set W} (hB₀ : IsOpen B₀) (hγ0 : γ 0 ∈ B₀)
    (hC : IsClosed C) (hC_disj : ∀ t ∈ Ioc (0 : ℝ) 1, γ t ∉ C) :
    ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Φ id C ∧ EqOn Φ.symm id C ∧ γ '' Icc (0 : ℝ) 1 ⊆ Φ '' B₀ := by
  let eqv := (hγ.isImmersion.isImmersionOfComplement_complement 0).equiv
  haveI : FiniteDimensional ℝ hγ.isImmersion.complement :=
    FiniteDimensional.of_injective
      (eqv.toLinearMap.comp (LinearMap.inr ℝ ℝ hγ.isImmersion.complement))
      (fun _ _ h => congrArg Prod.snd (eqv.injective h))
  have hγ_cont : Continuous γ := hγ.isEmbedding.continuous
  have hγ_inj : Injective γ := hγ.isEmbedding.injective
  obtain ⟨δ₀, hδ₀, hδ₀B⟩ := Metric.mem_nhds_iff.mp ((hB₀.preimage hγ_cont).mem_nhds hγ0)
  let ε : ℝ := min (1 / 2) (δ₀ / 2)
  have hε_pos : 0 < ε := lt_min (by norm_num) (half_pos hδ₀)
  have hε_lt : ε < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
  have hε_B : γ '' Icc 0 ε ⊆ B₀ := by
    rintro _ ⟨t, ht, rfl⟩; apply hδ₀B
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg ht.1]
    have : ε ≤ δ₀ / 2 := min_le_right _ _; linarith [ht.2]
  have hchart (t : ℝ) := hγ.exists_contMDiffOn_slice_chart t
  let Ucov (t : ℝ) : Set ℝ := γ ⁻¹' (hchart t).choose.source
  have hUcov_open (t : ℝ) : IsOpen (Ucov t) := (hchart t).choose.open_source.preimage hγ_cont
  have hUcov_cov : Icc ε 1 ⊆ ⋃ t, Ucov t := fun t _ => mem_iUnion.mpr ⟨t, (hchart t).choose_spec.1⟩
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric isCompact_Icc hUcov_open hUcov_cov
  obtain ⟨N, hN⟩ := exists_nat_gt ((1 - ε) / δ)
  let M : ℕ := N + 1
  have hM_pos : (0 : ℝ) < (M : ℝ) := by positivity
  have hstep_pos : 0 < (1 - ε) / (M : ℝ) := div_pos (sub_pos.mpr hε_lt) hM_pos
  have hNM : (N : ℝ) < (M : ℝ) := by exact_mod_cast Nat.lt_succ_self N
  have hstep_lt : (1 - ε) / (M : ℝ) < δ :=
    (div_lt_iff₀ hM_pos).mpr (by rw [mul_comm]; exact (div_lt_iff₀ hδ).mp (lt_trans hN hNM))
  let s (k : ℕ) : ℝ := ε + (k : ℝ) * ((1 - ε) / (M : ℝ))
  have hs0 : s 0 = ε := by simp [s]
  have hsM : s M = 1 := by dsimp only [s]; rw [mul_div_cancel₀ _ hM_pos.ne']; ring
  have hind : ∀ k ≤ M, ∃ Φ : W ≃ₘ⟮𝓘(ℝ, E), 𝓘(ℝ, E)⟯ W,
      EqOn Φ id C ∧ EqOn Φ.symm id C ∧ γ '' Icc 0 (s k) ⊆ Φ '' B₀ := by
    intro k
    induction k with
    | zero =>
      intro _
      exact ⟨Diffeomorph.refl 𝓘(ℝ, E) W ∞, fun _ _ => rfl, fun _ _ => rfl, by
        simpa [hs0] using hε_B⟩
    | succ k ih =>
      intro hkM
      obtain ⟨Φ, hΦfix, hΦsfix, hΦcov⟩ := ih (Nat.le_of_succ_le hkM)
      have hsk_pos : 0 < s k := by dsimp only [s]; positivity
      have hsk_lt : s k < s (k + 1) := by dsimp only [s]; push_cast; linarith
      have hsk1_le : s (k + 1) ≤ 1 := by
        rw [← hsM]; dsimp only [s]
        have hk : ((k + 1 : ℕ) : ℝ) ≤ (M : ℝ) := by exact_mod_cast hkM
        nlinarith [hstep_pos]
      have hsk_mem : s k ∈ Icc ε 1 :=
        ⟨le_add_of_nonneg_right (by positivity), hsk_lt.le.trans hsk1_le⟩
      obtain ⟨t, ht⟩ := hleb (s k) hsk_mem
      have hspec := (hchart t).choose_spec
      have hsrc : γ '' Icc (s k) (s (k + 1)) ⊆ (hchart t).choose.source := by
        rintro _ ⟨u, hu, rfl⟩; apply ht
        rw [Metric.mem_ball, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hu.1)]
        have hdiff : s (k + 1) - s k = (1 - ε) / (M : ℝ) := by dsimp only [s]; push_cast; ring
        linarith [hu.2]
      have hslice : (hchart t).choose '' ((hchart t).choose.source ∩ range γ) =
          (hchart t).choose.target ∩ univ ×ˢ {(0 : _)} := by simpa using hspec.2.2.2
      obtain ⟨Ψ, hΨfix, hΨsfix, hΨcov⟩ :=
        smooth_engulf_slice_segment_R45 hγ_cont hγ_inj hC hC_disj hsk_pos hsk_lt hsk1_le
          (hchart t).choose hspec.2.1 hspec.2.2.1 hsrc hslice
          (Φ.toHomeomorph.isOpenMap _ hB₀) hΦcov
      refine ⟨Φ.trans Ψ, fun x hx => ?_, fun x hx => ?_, ?_⟩
      · change Ψ (Φ x) = x; rw [hΦfix hx, id_eq, hΨfix hx]; rfl
      · change Φ.symm (Ψ.symm x) = x; rw [hΨsfix hx, id_eq, hΦsfix hx]; rfl
      · change γ '' Icc 0 (s (k + 1)) ⊆ Ψ '' (Φ '' B₀) at hΨcov
        rwa [← image_comp] at hΨcov
  obtain ⟨Φ, hfix, hfixs, hcov⟩ := hind M le_rfl
  exact ⟨Φ, hfix, hfixs, by rwa [hsM] at hcov⟩

end ArcEngulfing

end Poincare4D.R10F.R45
