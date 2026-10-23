import TwoBlockSeamOpen

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualTwoBlockSeamNeighborhood
open Set Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Manifold.Attachment
open ActualTwoBlockRelativeCollapse ActualCorrectedChildCollar ActualParentPortCollar
open ActualKinkyBlockMappingCylinder ActualAttachingCoreNDR CoreFramedTubeBridge GlobalSelfPlumbing
variable {n m : ℕ} (sign : Fin n → Bool) (childSign : Fin m → Bool) (k : Fin n)

theorem seamMap_positive (a : FiniteKinkPorts.OuterTorus m) (t : I) :
    seamMap sign childSign k (a,positiveTime t)=
      childInclusion sign childSign k (correctedCollar childSign (a,t)) :=
  TwoSidedCollarGlue.glue_nonneg _ _ _ (a,positiveTime t) t.property.1

theorem seamMap_negative (a : FiniteKinkPorts.OuterTorus m) (t : I) :
    seamMap sign childSign k (a,negativeTime t)=
      parentInclusion sign childSign k (parentCollar sign m k (a,t)) := by
  have h := TwoSidedCollarGlue.glue_nonpos (childLeg sign childSign k)
    (parentLeg sign childSign k) (legs_zero sign childSign k) (a,negativeTime t)
    (by change -(t:ℝ)≤0; linarith [t.property.1])
  apply h.trans
  change parentInclusion sign childSign k (parentCollar sign m k (a,⟨-(-(t:ℝ)),_⟩)) = _
  congr 2
  apply Prod.ext
  · rfl
  · apply Subtype.ext
    simp only [neg_neg]

theorem seamMap_zero (a : FiniteKinkPorts.OuterTorus m) :
    seamMap sign childSign k (a,positiveTime 0)=
      childInclusion sign childSign k (FiniteCorrectedOuterMark.correctedMark childSign a) := by
  rw [seamMap_positive,correctedCollar_zero]

theorem original_seam_mem (a : FiniteKinkPorts.OuterTorus m)
    (ha : ‖(a.2:Plane)‖<normalRadius) :
    childInclusion sign childSign k (FiniteCorrectedOuterMark.correctedMark childSign a) ∈
      seamMap sign childSign k '' strictMiddle m := by
  refine ⟨(a,positiveTime 0),?_,seamMap_zero sign childSign k a⟩
  exact ⟨ha,by norm_num [positiveTime],by norm_num [positiveTime]⟩

theorem actualTwoBlockSeamNeighborhoodTarget_holds : actualTwoBlockSeamNeighborhoodTarget := by
  intro n m sign childSign k
  exact ⟨seamMap sign childSign k,isClosedEmbedding_seamMap sign childSign k,
    seamMap_positive sign childSign k,seamMap_negative sign childSign k,
    seamMap_zero sign childSign k,isOpen_seamMap_strict_image sign childSign k,
    original_seam_mem sign childSign k⟩

/-- Actual strict-interior open embedding for the next coordinate-chart consumer. -/
theorem seamMap_strict_openEmbedding :
    IsOpenEmbedding (fun p : strictMiddle m => seamMap sign childSign k p.val) := by
  refine ⟨(isClosedEmbedding_seamMap sign childSign k).isEmbedding.comp
    IsEmbedding.subtypeVal,?_⟩
  rw [range_restrict_eq_image]
  exact isOpen_seamMap_strict_image sign childSign k

#print axioms actualTwoBlockSeamNeighborhoodTarget_holds
#print axioms seamMap_strict_openEmbedding
end Poincare4D.ActualTwoBlockSeamNeighborhood
