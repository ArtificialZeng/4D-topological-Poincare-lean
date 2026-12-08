import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_80_GuardedTransitionAudit4D

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop Poincare4DModern.Outer
open scoped Manifold ContDiff Classical

/-- Every slope ending at a strict lower-arc parameter stays within the
parabolic lens (and strictly inside for positive time). Convexity of
the square gives the exact, rather than small-slope, admissible interval. -/
theorem cdx24_guidingSlope_geometry
    {p : Euc 2} (hp : p ∈ parabLensInt2D)
    {c : ℝ} (hc : |p 0 + c| < 1) :
    (∀ τ ∈ Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p 0) (p 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ parabLens2D) ∧
    (∀ τ ∈ Ioc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p 0) (p 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ parabLensInt2D) := by
  let L := p 1 - (p 0)^2 + 1
  have hLp : 0 < L := by dsimp [L]; linarith [hp.2.1]
  have ha : (p 0+c)^2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (p 0+c)]
  have hb : 2 * (p 0)^2 + L < 2 := by dsimp [L]; linarith [hp.2.2]
  have haux : ∀ t ∈ Icc (0 : ℝ) 1,
      2 * (p 0+c*(1-t))^2 + t*L < 2 := by
    intro t ht
    have h1 : 0 ≤ (1-t)*t*c^2 := mul_nonneg
      (mul_nonneg (sub_nonneg.mpr ht.2) ht.1) (sq_nonneg c)
    have hsq : (p 0+c*(1-t))^2 ≤ (1-t)*(p 0+c)^2+t*(p 0)^2 := by
      nlinarith only [h1]
    have hneg : (1-t)*(2*(p 0+c)^2-2)+t*(2*(p 0)^2+L-2) < 0 := by
      by_cases ht0 : t = 0
      · subst t; simp; linarith
      · have htt : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
        exact add_neg_of_nonpos_of_neg
          (mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ht.2) (by linarith))
          (mul_neg_of_pos_of_neg htt (by linarith))
    nlinarith only [hsq,hneg]
  have hs : ∀ t ∈ Icc (0 : ℝ) 1, |p 0+c*(1-t)| < 1 := by
    intro t ht
    have h := haux t ht
    have hnon := mul_nonneg ht.1 hLp.le
    rw [← sq_abs] at h
    nlinarith [abs_nonneg (p 0+c*(1-t))]
  refine ⟨?_,?_⟩
  · intro t ht
    simp only [parabLens2D,Set.mem_ofPred_eq,parabGuidingArcDiffeo,
      Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]
    refine ⟨(hs t ht).le,?_,?_⟩
    · dsimp [L] at hLp
      nlinarith only [mul_nonneg ht.1 hLp.le]
    · have h := haux t ht
      dsimp [L] at h
      nlinarith
  · intro t ht
    have htt : t ∈ Icc (0 : ℝ) 1 := ⟨ht.1.le,ht.2⟩
    simp only [parabLensInt2D,Set.mem_ofPred_eq,parabGuidingArcDiffeo,
      Matrix.cons_val_zero,Matrix.cons_val_one,add_zero]
    refine ⟨hs t htt,?_,?_⟩
    · dsimp [L] at hLp
      nlinarith only [mul_pos ht.1 hLp]
    · have h := haux t htt
      dsimp [L] at h
      nlinarith

/-- Any guard-clear *admissible* reference slope can be perturbed to
avoid all finite bad parameters; the reference need not be vertical. -/
theorem cdx24_exists_guarded_guiding_slope_of_reference
    {p_q : Euc 2} (hpq : p_q ∈ parabLensInt2D)
    {Z_W : Set (Euc 2)} (hZ_fin : Z_W.Finite) (hpq_Z : p_q ∉ Z_W)
    {G : Set (Euc 2)} (hG : IsClosed G)
    {c₀ : ℝ} (hc₀ : |p_q 0+c₀| < 1)
    (hRef : ∀ τ ∈ Icc (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c₀ (WithLp.toLp 2 ![(0 : ℝ),τ]) ∉ G) :
    ∃ c : ℝ,
      |p_q 0+c| < 1 ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ parabLens2D) ∧
      (∀ τ ∈ Ioc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∈ parabLensInt2D) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∉ Z_W) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1,
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ),τ]) ∉ G) := by
  have hL_pos : 0 < p_q 1 - (p_q 0 ^ 2 - 1) := by linarith [hpq.2.1]
  -- For any `c₁ ≠ c₂` and any `τ₁, τ₂ ∈ [0, 1)`, `β_{c₁}(τ₁) ≠ β_{c₂}(τ₂)`!
  have hdisj_c : ∀ {c₁ c₂ : ℝ}, c₁ ≠ c₂ → ∀ τ₁ ∈ Set.Ico (0 : ℝ) 1, ∀ τ₂ ∈ Set.Ico (0 : ℝ) 1,
      parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), τ₁]) ≠
        parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), τ₂]) := by
    intro c₁ c₂ hne τ₁ hτ₁ τ₂ hτ₂ hEq
    have h0 := congrArg (fun v : Euc 2 => v 0) hEq
    have h1 := congrArg (fun v : Euc 2 => v 1) hEq
    simp only [parabGuidingArcDiffeo, WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one,
      add_zero] at h0 h1
    rw [h0] at h1
    have hτ_eq : τ₁ = τ₂ := by
      have : (τ₁ - τ₂) * (p_q 1 - (p_q 0 ^ 2 - 1)) = 0 := by linarith
      exact sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right hL_pos.ne')
    subst hτ_eq
    have : (c₁ - c₂) * (1 - τ₁) = 0 := by linarith
    exact hne (sub_eq_zero.mp ((mul_eq_zero.mp this).resolve_right (by linarith only [hτ₁.2])))
  -- Hence the global set of bad slopes hitting `Z_W` is finite!
  let badC : Set ℝ := {c |
    ∃ τ ∈ Set.Icc (0 : ℝ) 1, parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ]) ∈ Z_W}
  have hbad_fin : badC.Finite := by
    let f_hit : badC → Z_W := fun ⟨c, hc⟩ =>
      ⟨parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), hc.choose]), hc.choose_spec.2⟩
    have hf_inj : Function.Injective f_hit := by
      rintro ⟨c₁, hc₁⟩ ⟨c₂, hc₂⟩ hEq
      apply Subtype.ext
      by_contra hne
      have hval : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), hc₁.choose]) =
          parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), hc₂.choose]) :=
        congrArg Subtype.val hEq
      have hτ1_lt : hc₁.choose < 1 := lt_of_le_of_ne hc₁.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₁ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₁.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      have hτ2_lt : hc₂.choose < 1 := lt_of_le_of_ne hc₂.choose_spec.1.2 fun h1 => by
        have hp_eq : parabGuidingArcDiffeo (p_q 0) (p_q 1) c₂ (WithLp.toLp 2 ![(0 : ℝ), 1]) = p_q := by
          ext i; fin_cases i <;> simp [parabGuidingArcDiffeo]
        have hmem := hc₂.choose_spec.2
        rw [h1, hp_eq] at hmem
        exact hpq_Z hmem
      exact hdisj_c hne hc₁.choose ⟨hc₁.choose_spec.1.1, hτ1_lt⟩ hc₂.choose ⟨hc₂.choose_spec.1.1, hτ2_lt⟩ hval
    have : Finite Z_W := hZ_fin.to_subtype
    have : Finite badC := Finite.of_injective f_hit hf_inj
    exact Set.toFinite badC
  let F : ℝ × ℝ → Euc 2 := fun a =>
    parabGuidingArcDiffeo (p_q 0) (p_q 1) a.1 (WithLp.toLp 2 ![(0 : ℝ),a.2])
  have hF : Continuous F := by
    unfold F parabGuidingArcDiffeo
    apply (EuclideanSpace.equiv (Fin 2) ℝ).symm.continuous.comp
    apply continuous_pi
    intro i
    fin_cases i <;> simp only [Matrix.cons_val_zero,Matrix.cons_val_one,add_zero] <;> fun_prop
  let L : Set (ℝ × ℝ) := (fun t : ℝ => (c₀,t)) '' Icc 0 1
  have hL : IsCompact L := isCompact_Icc.image (continuous_const.prodMk continuous_id)
  have hSub : L ⊆ F ⁻¹' Gᶜ := by
    rintro _ ⟨t,ht,rfl⟩
    exact hRef t ht
  obtain ⟨a,ha,hTh⟩ := hL.exists_thickening_subset_open (hG.isOpen_compl.preimage hF) hSub
  let d := min a (1 - |p_q 0+c₀|)
  have hd : 0 < d := lt_min ha (by linarith)
  obtain ⟨c,hc,hcn⟩ := ((Set.Ioo_infinite (by linarith only [hd] :
    c₀-d < c₀+d)).sdiff hbad_fin).nonempty
  have hdist : |c-c₀| < d := abs_lt.mpr ⟨by linarith [hc.1],by linarith [hc.2]⟩
  have hcs : |p_q 0+c| < 1 := calc
    |p_q 0+c| = |(p_q 0+c₀)+(c-c₀)| := by ring_nf
    _ ≤ |p_q 0+c₀| + |c-c₀| := abs_add_le _ _
    _ < 1 := by
      have hd1 := min_le_right a (1-|p_q 0+c₀|)
      change d ≤ _ at hd1
      linarith
  obtain ⟨hL₁,hL₂⟩ := cdx24_guidingSlope_geometry hpq hcs
  refine ⟨c,hcs,hL₁,hL₂,fun t ht hh => hcn ⟨t,ht,hh⟩,?_⟩
  intro t ht
  change F (c,t) ∈ Gᶜ
  apply hTh
  apply Metric.mem_thickening_iff.mpr
  refine ⟨(c₀,t),⟨t,ht,rfl⟩,?_⟩
  rw [Prod.dist_eq,dist_self,Real.dist_eq,max_eq_left (abs_nonneg _)]
  exact hdist.trans_le (min_le_left _ _)

#print axioms cdx24_guidingSlope_geometry
#print axioms cdx24_exists_guarded_guiding_slope_of_reference
end Poincare4DModern.Core
