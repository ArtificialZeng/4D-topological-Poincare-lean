import SubordinateNativeAtlasTarget

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersedNormalThickening
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame

theorem subordinateNativeAtlasTarget_holds : subordinateNativeAtlasTarget := by
  intro X _ _ _ _ d hd S hS O hO hSO hr hi
  by_cases hSempty : S = ∅
  · subst S
    exact ⟨{
      n := 0, charts := Fin.elim0, weights := Fin.elim0, cutoffs := Fin.elim0,
      compactSets := Fin.elim0, room := ∅, room_open := isOpen_empty,
      contains := subset_rfl, room_subset := empty_subset O,
      weights_smooth := fun i => Fin.elim0 i,
      cutoffs_smooth := fun i => Fin.elim0 i,
      weight_support := fun i => Fin.elim0 i,
      weight_sum := fun _ h => False.elim h,
      cutoff_one_near := fun i => Fin.elim0 i,
      compactSets_compact := fun i => Fin.elim0 i,
      cutoff_support := fun i => Fin.elim0 i,
      charts_contain := fun i => Fin.elim0 i }⟩
  · let C : ∀ z : S, ImmersionNormalFrame d z.val := fun z =>
      Classical.choice (immersionNormalFrameTarget_holds X d hd z (hr z z.2) (hi z z.2))
    let W : S → Set ℂ := fun z => ball (z : ℂ) ((C z).radius / 4) ∩ O
    obtain ⟨F,hF⟩ := hS.elim_finite_subcover W
      (fun _ => isOpen_ball.inter hO)
      (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩,
        ⟨mem_ball_self (div_pos (C ⟨z,hz⟩).radius_pos (by norm_num) : 0 < (C ⟨z,hz⟩).radius / 4),hSO hz⟩⟩)
    let U : F → Set ℂ := fun j => W j.val
    have hUopen (j : F) : IsOpen (U j) := isOpen_ball.inter hO
    have hcover : S ⊆ ⋃ j : F, U j := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hF hz)
      obtain ⟨hjF,hzj⟩ := mem_iUnion.mp hj
      exact mem_iUnion.mpr ⟨⟨j,hjF⟩,hzj⟩
    obtain ⟨δ,hδ,hδcover⟩ := hS.exists_cthickening_subset_open
      (isOpen_iUnion hUopen) hcover
    let T : Set ℂ := cthickening δ S
    let R : Set ℂ := thickening δ S
    have hTR : R ⊆ T := thickening_subset_cthickening δ S
    have hRO : R ⊆ O := by
      intro z hz
      obtain ⟨j,hj⟩ := mem_iUnion.mp (hδcover (hTR hz))
      exact hj.2
    obtain ⟨φ,hφU⟩ := SmoothPartitionOfUnity.exists_isSubordinate IPlane
      (show IsClosed T from isClosed_cthickening) U hUopen hδcover
    let K : F → Set ℂ := fun j => closedBall (j.val.val : ℂ) ((C j.val).radius / 2)
    have hφK (j : F) : tsupport (φ j) ⊆ interior (K j) := by
      intro z hz
      have hzU := hφU j hz
      have hquarter : dist z (j.val.val : ℂ) < (C j.val).radius / 4 := hzU.1
      have hhalf : z ∈ ball (j.val.val : ℂ) ((C j.val).radius / 2) := by
        change dist z (j.val.val : ℂ) < (C j.val).radius / 2
        have hp := (C j.val).radius_pos
        linarith
      exact (interior_maximal ball_subset_closedBall isOpen_ball) hhalf
    have hq : ∀ j : F, ∃ q : C^∞⟮IPlane, ℂ; 𝓘(ℝ), ℝ⟯,
        (∀ᶠ z in 𝓝ˢ (tsupport (φ j)), q z = 1) ∧
        (∀ z ∉ K j, q z = 0) ∧ ∀ z, q z ∈ Icc 0 1 := by
      intro j
      exact exists_contMDiffMap_one_nhds_of_subset_interior IPlane (isClosed_tsupport (φ j)) (hφK j)
    choose q hqone hqzero hqrange using hq
    have hqsupp (j : F) : tsupport (q j) ⊆ K j := by
      apply closure_minimal _ isClosed_closedBall
      intro z hz
      by_contra hn
      exact hz (hqzero j z hn)
    have hKchart (j : F) : MapsTo d (K j) (C j.val).chart.source := by
      intro z hz
      have hdist : dist z (j.val.val : ℂ) ≤ (C j.val).radius / 2 := hz
      have hnorm : z - (j.val.val : ℂ) ∈ ball (0 : ℂ) (C j.val).radius := by
        rw [mem_ball,dist_zero_right]
        rw [dist_eq_norm] at hdist
        have hp := (C j.val).radius_pos
        linarith
      simpa only [add_sub_cancel] using (C j.val).source_mem _ hnorm
    have hφsupp (j : F) : tsupport (φ j) ⊆ O ∩ d ⁻¹' (C j.val).chart.source := by
      intro z hz
      exact ⟨(hφU j hz).2,hKchart j (interior_subset (hφK j hz))⟩
    have hφsum : ∀ z ∈ R, ∑ j : F, φ j z = 1 := by
      intro z hz
      have hs := φ.sum_finsupport' z (hTR hz) (Finset.subset_univ _)
      simpa using hs
    let η : Fin (Fintype.card F) ≃ F := (Fintype.equivFin F).symm
    refine ⟨{
      n := Fintype.card F,
      charts := fun i => (C (η i).val).chart,
      weights := fun i => φ (η i),
      cutoffs := fun i => q (η i),
      compactSets := fun i => K (η i),
      room := R, room_open := isOpen_thickening,
      contains := self_subset_thickening hδ S, room_subset := hRO,
      weights_smooth := fun i => (φ (η i)).contMDiff.contDiff,
      cutoffs_smooth := fun i => (q (η i)).contMDiff.contDiff,
      weight_support := fun i => hφsupp (η i),
      weight_sum := ?_,
      cutoff_one_near := fun i => hqone (η i),
      compactSets_compact := fun i => isCompact_closedBall _ _,
      cutoff_support := fun i => hqsupp (η i),
      charts_contain := fun i => hKchart (η i) }⟩
    intro z hz
    exact (Equiv.sum_comp η (fun j : F => φ j z)).trans (hφsum z hz)

end Poincare4D.ActualImmersedNormalThickening
