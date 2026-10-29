import MixedInteriorSourceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalOpenNeighborhood
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalJointResidual ActualOriginalFiniteMixedPlumbing ActualOriginalFiniteSelfPlumbing

lemma interior_preimage_of_closed_empty {Y : Type} [TopologicalSpace Y]
    (d : ℂ → Y) (S : Set ℂ) (C : Set Y) (h : S∩d ⁻¹' C=∅) :
    S∩d ⁻¹' interior C=∅ := by
  apply Subset.antisymm ?_ (empty_subset _)
  intro z hz
  have hC : z∈S∩d ⁻¹' C := ⟨hz.1,(interior_subset : interior C⊆C) hz.2⟩
  rw [h] at hC
  exact False.elim hC

variable {X : Type} [TopologicalSpace X]
  [ChartedSpace (EuclideanHalfSpace 4) X]
  {cap g : ℂ → X} {S C : Set ℂ}

lemma joint_cap_open_preimage (J : JointFinitePlumbing cap g S C)
    (hWhole : WholeSourceRecognition J) : ∀ j,
    S∩cap ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j)=allCapOpenFoot J j := by
  rintro (p|q|q)
  · exact mixed_open_left_source (J.mixed.localData p)
  · exact self_open_whole_source (J.capSelf.localData q)
  · exact interior_preimage_of_closed_empty cap S _ (hWhole (Sum.inr (Sum.inr q))).2.1

lemma joint_opposing_open_preimage (J : JointFinitePlumbing cap g S C)
    (hWhole : WholeSourceRecognition J) : ∀ j,
    C∩g ⁻¹' interior (jointCells J.mixed J.capSelf J.opposingSelf j)=allOpposingOpenFoot J j := by
  rintro (p|q|q)
  · exact mixed_open_right_source (J.mixed.localData p)
  · exact interior_preimage_of_closed_empty g C _ (hWhole (Sum.inr (Sum.inl q))).2.2
  · exact self_open_whole_source (J.opposingSelf.localData q)

lemma joint_cap_open_union (J : JointFinitePlumbing cap g S C) :
    (⋃ j,allCapOpenFoot J j)=capOpenFeet J := by
  ext z
  constructor
  · intro hz
    obtain ⟨p|q|q,hp⟩ := mem_iUnion.mp hz
    · exact mem_iUnion.mpr ⟨Sum.inl p,hp⟩
    · exact mem_iUnion.mpr ⟨Sum.inr q,hp⟩
    · exact False.elim hp
  · intro hz
    obtain ⟨p|q,hp⟩ := mem_iUnion.mp hz
    · exact mem_iUnion.mpr ⟨Sum.inl p,hp⟩
    · exact mem_iUnion.mpr ⟨Sum.inr (Sum.inl q),hp⟩

lemma joint_opposing_open_union (J : JointFinitePlumbing cap g S C) :
    (⋃ j,allOpposingOpenFoot J j)=opposingOpenFeet J := by
  ext z
  constructor
  · intro hz
    obtain ⟨p|q|q,hp⟩ := mem_iUnion.mp hz
    · exact mem_iUnion.mpr ⟨Sum.inl p,hp⟩
    · exact False.elim hp
    · exact mem_iUnion.mpr ⟨Sum.inr q,hp⟩
  · intro hz
    obtain ⟨p|q,hp⟩ := mem_iUnion.mp hz
    · exact mem_iUnion.mpr ⟨Sum.inl p,hp⟩
    · exact mem_iUnion.mpr ⟨Sum.inr (Sum.inr q),hp⟩

end Poincare4D.ActualOriginalOpenNeighborhood
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.joint_cap_open_preimage
#print axioms Poincare4D.ActualOriginalOpenNeighborhood.joint_opposing_open_preimage
