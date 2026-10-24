import CutoffIsotopyRaw

noncomputable section
set_option autoImplicit false
universe u v
namespace Poincare4D.ActualSupportedCutoffIsotopy
open Set Metric
open ActualSupportedTranslation ActualCompactSupportedAvoidance
open scoped ContDiff NNReal

/-- Use the existing smooth perturbation isotopy, including its genuinely
jointly smooth inverse. The original cutoff is unchanged. -/
theorem cutoffIsotopyTarget_holds : cutoffIsotopyTarget.{u} := by
  intro V _ _ _ _ ρ K W hρ
  obtain ⟨η,hη,hmove⟩ := exists_supported_translation hρ
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hρ.2.1 hρ.1 (by simp)
  have hpos : 0 < (L : ℝ) + 1 := by positivity
  refine ⟨min η (1 / ((L : ℝ) + 1)),lt_min hη (by positivity),?_⟩
  intro v hv
  have hvη : ‖v‖ < η := lt_of_lt_of_le hv (min_le_left _ _)
  have hvL : ‖v‖ < 1 / ((L : ℝ) + 1) := lt_of_lt_of_le hv (min_le_right _ _)
  have hc : L * ‖v‖₊ < 1 := by
    have hh := (lt_div_iff₀ hpos).mp hvL
    have hh' : (L : ℝ) * ‖v‖ < 1 := by nlinarith [norm_nonneg v]
    exact_mod_cast hh'
  have hf : ContDiff ℝ ∞ (fun x => ρ x • v) := hρ.1.smul contDiff_const
  have hlip : LipschitzWith (L * ‖v‖₊) (fun x => ρ x • v) := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← sub_smul,norm_smul]
    calc
      ‖ρ x - ρ y‖ * ‖v‖ ≤ ((L : ℝ) * dist x y) * ‖v‖ :=
        mul_le_mul_of_nonneg_right (by simpa only [dist_eq_norm] using hL.dist_le_mul x y) (norm_nonneg v)
      _ = (↑(L * ‖v‖₊) : ℝ) * dist x y := by simp only [NNReal.coe_mul,coe_nnnorm]; ring
  let H : ℝ → V ≃ₜ V := fun t => (Diffeomorph.addLipschitzIsotopy hf hlip hc t).toHomeomorph
  have hformula (t : ℝ) (x : V) : H t x = push ρ (Real.smoothTransition t • v) x := by
    change x + Real.smoothTransition t • (ρ x • v) = x + ρ x • (Real.smoothTransition t • v)
    rw [smul_comm (Real.smoothTransition t) (ρ x) v]
  refine ⟨H,?_,?_,?_,?_,?_,?_⟩
  · intro t
    have hn : ‖Real.smoothTransition t • v‖ ≤ ‖v‖ := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (Real.smoothTransition.nonneg t)]
      exact mul_le_of_le_one_left (norm_nonneg _) (Real.smoothTransition.le_one t)
    obtain ⟨g,hg⟩ := hmove (Real.smoothTransition t • v) (lt_of_le_of_lt hn hvη)
    have he : H t = g := by
      ext x
      exact (hformula t x).trans (hg.1 x).symm
    rw [he]
    exact hg
  · intro t ht
    ext x
    simp only [hformula,push,Real.smoothTransition.zero_of_nonpos ht,zero_smul,
      smul_zero,add_zero,Homeomorph.refl_apply,id_eq]
  · intro t ht
    ext x
    simp only [hformula,Real.smoothTransition.one_of_one_le ht,
      Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 from le_rfl)]
  · exact Diffeomorph.contDiff_addLipschitzIsotopy hf hlip hc
  · exact Diffeomorph.contDiff_addLipschitzIsotopy_symm hf hlip hc
  · intro t x hx
    have hz : ρ x = 0 := image_eq_zero_of_notMem_tsupport hx
    have he : H t x = x := by simp only [hformula,push,hz,zero_smul,add_zero]
    exact ⟨he,(H t).symm_apply_eq.mpr he.symm⟩

/-- The terminal avoiding map is the endpoint of a genuine supported isotopy,
not merely an unrelated small homeomorphism. -/
theorem compactIsotopyAvoidanceTarget_holds : compactIsotopyAvoidanceTarget.{u,v} := by
  intro V _ _ _ _ hV ι κ _ _ a I b J c r R ε hr hR hε hI hJ ha hb hloc
  have hA : IsCompact (⋃ i, a i '' I i) :=
    isCompact_iUnion fun i => (hI i).image_of_continuousOn (ha i).continuousOn
  have hB : IsCompact (⋃ j, b j '' J j) :=
    isCompact_iUnion fun j => (hJ j).image_of_continuousOn (hb j).continuousOn
  obtain ⟨δ,hδ,hsep⟩ := compactShellTarget_holds V _ _ _ hA hB.isClosed isOpen_ball hloc
  obtain ⟨ρ,hρ⟩ := exists_normed_ball_cutoff c r R hr hR
  obtain ⟨η,hη,hiso⟩ := cutoffIsotopyTarget_holds V ρ _ _ hρ
  obtain ⟨v,g,hv,hg,havoid⟩ := supportedAvoidanceTarget_holds V hV ι κ a I b J
    ρ (closedBall c r) (ball c R) δ (min ε η) ha hb hρ hδ (lt_min hε hη) (by
      intro i s hs hn j t ht
      exact hsep (a i s) (mem_iUnion.mpr ⟨i,mem_image_of_mem _ hs⟩)
        (fun hh => hn (ball_subset_closedBall hh)) (b j t)
        (mem_iUnion.mpr ⟨j,mem_image_of_mem _ ht⟩))
  obtain ⟨H,hH⟩ := hiso v (lt_of_lt_of_le hv (min_le_right _ _))
  have hfinal : H 1 = g := by
    ext x
    rw [(hH.1 1).1 x,hg.1 x]
    simp only [Real.smoothTransition.one_of_one_le (show (1 : ℝ) ≤ 1 from le_rfl),one_smul]
  exact ⟨ρ,v,H,hρ,lt_of_lt_of_le hv (min_le_left _ _),hH,by simpa only [hfinal] using havoid⟩

theorem exact_consumer : cutoffIsotopyTarget.{u} ∧ compactIsotopyAvoidanceTarget.{u,v} :=
  exactRaw cutoffIsotopyTarget_holds compactIsotopyAvoidanceTarget_holds

end Poincare4D.ActualSupportedCutoffIsotopy
