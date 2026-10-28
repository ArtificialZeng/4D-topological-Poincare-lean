import JointCapRefinementCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalJointWholeSource
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion
open ActualOriginalIsolatedMixedPlumbing ActualOriginalFiniteMixedPlumbing
open ActualOriginalClosedMixedPairs ActualOriginalFiniteSelfPlumbing
open ActualOriginalJointPlumbing

/-- Excluding the ENTIRE opposite image gives the literal union/intersection law. -/
theorem union_inter_of_avoids {X : Type} {A B D : Set X} (hD : Disjoint D B) :
    (A∪B)∩D=A∩D := by
  ext z
  constructor
  · rintro ⟨hz|hz,hzD⟩
    · exact ⟨hz,hzD⟩
    · exact False.elim (Set.disjoint_left.mp hD hzD hz)
  · rintro ⟨hz,hzD⟩
    exact ⟨Or.inl hz,hzD⟩

theorem source_preimage_empty_of_avoids {X : Type} (f : ℂ → X) (S : Set ℂ)
    {D : Set X} (hD : Disjoint D (f '' S)) : S∩f ⁻¹' D=∅ := by
  apply Set.eq_empty_iff_forall_notMem.mpr
  rintro z ⟨hz,hzD⟩
  exact Set.disjoint_left.mp hD hzD ⟨z,hz,rfl⟩

/-- WHOLE two-disk images, BOTH actual source preimages, at EVERY actual joint
cell. Opposite-sheet emptiness is proved, not omitted as an unmarked third germ. -/
theorem whole_source_recognition {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap g : ℂ → X) (S C : Set ℂ) (J : JointFinitePlumbing cap g S C)
    (hCapAvoid : ∀ q, Disjoint (J.capSelf.localData q).localData.neighborhood (g '' C)) :
    WholeSourceRecognition J := by
  rintro (p|qc|qg)
  · obtain ⟨R⟩ := J.mixed_recognized p
    refine ⟨?_,R.left_source_preimage,R.right_source_preimage⟩
    change (J.mixed.localData p).plumbing.normalForm.chart ''
      (((cap '' S)∪(g '' C))∩mixedCell (J.mixed.localData p))=_
    rw [union_inter_distrib_right,image_union,R.left_model_image,R.right_model_image]
    rfl
  · have hD : Disjoint (selfCell (J.capSelf.localData qc)) (g '' C) :=
      (hCapAvoid qc).mono (mixedCell_subset_neighborhood _) Subset.rfl
    refine ⟨?_,(J.capSelf.localData qc).whole_source_preimage,
      source_preimage_empty_of_avoids g C hD⟩
    change (J.capSelf.localData qc).localData.plumbing.normalForm.chart ''
      (((cap '' S)∪(g '' C))∩selfCell (J.capSelf.localData qc))=_
    rw [union_inter_of_avoids hD]
    exact (J.capSelf.localData qc).whole_model_image
  · have hD : Disjoint (selfCell (J.opposingSelf.localData qg)) (cap '' S) :=
      (J.opposingSelf.avoids_obstacle qg).mono (mixedCell_subset_neighborhood _) Subset.rfl
    refine ⟨?_,source_preimage_empty_of_avoids cap S hD,
      (J.opposingSelf.localData qg).whole_source_preimage⟩
    change (J.opposingSelf.localData qg).localData.plumbing.normalForm.chart ''
      (((cap '' S)∪(g '' C))∩selfCell (J.opposingSelf.localData qg))=_
    rw [union_comm (cap '' S) (g '' C),union_inter_of_avoids hD]
    exact (J.opposingSelf.localData qg).whole_model_image

/-- Full exact raw generic target; all compact-image exclusion and recognition
inputs supplied from the actual record, retaining same mixed/opposing models. -/
theorem jointWholeSourceTarget_holds : jointWholeSourceTarget := by
  intro X _ _ _ _ cap g hcap hg S C hC J
  obtain ⟨J',hMixed,hG,hTrace,hAvoid⟩ := refine_cap_models cap g hcap hg S C hC J
  exact ⟨J',hMixed,hG,hTrace,hAvoid,whole_source_recognition cap g S C J' hAvoid⟩

end Poincare4D.ActualOriginalJointWholeSource
#print axioms Poincare4D.ActualOriginalJointWholeSource.jointWholeSourceTarget_holds
