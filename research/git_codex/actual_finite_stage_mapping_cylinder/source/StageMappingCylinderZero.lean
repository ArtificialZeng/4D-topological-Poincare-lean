import StageMappingCylinderZeroGeometry
import MappingCylinderTransport

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary ActualStageConnectingSpine

abbrev zeroBlockPresentation (T : LevelTree) :=
  ActualKinkyBlockMappingCylinder.blockPresentation (T.sign 0 (rootVertex T))

def zeroProjection (T : LevelTree) : C(PositiveBoundary T 0,Spine T 0) :=
  (⟨zeroSpineHomeomorph T,(zeroSpineHomeomorph T).continuous⟩ : C(_, _)).comp
    ((zeroBlockPresentation T).projection.comp
      ⟨(zeroPositiveHomeomorph T).symm,(zeroPositiveHomeomorph T).symm.continuous⟩)

def zeroCylinderHomeomorph (T : LevelTree) :
    MappingCylinder (zeroBlockPresentation T).projection ≃ₜ MappingCylinder (zeroProjection T) :=
  ActualMappingCylinderTransport.homeomorph (zeroPositiveHomeomorph T) (zeroSpineHomeomorph T)
    (zeroBlockPresentation T).projection (zeroProjection T) (by
      intro z
      change _ = zeroSpineHomeomorph T ((zeroBlockPresentation T).projection
        ((zeroPositiveHomeomorph T).symm (zeroPositiveHomeomorph T z)))
      rw [Homeomorph.symm_apply_apply])

def zeroRealization (T : LevelTree) : MappingCylinder (zeroProjection T) ≃ₜ Stage T 0 :=
  (zeroCylinderHomeomorph T).symm.trans
    ((zeroBlockPresentation T).realization.trans (rootStageHomeomorph T))

theorem zeroRealization_core (T : LevelTree) (c : Spine T 0) :
    zeroRealization T (mappingCylinderOriginal (zeroProjection T) c) = c.val := by
  change rootStageHomeomorph T ((zeroBlockPresentation T).realization
    (mappingCylinderOriginal (zeroBlockPresentation T).projection ((zeroSpineHomeomorph T).symm c))) = _
  rw [(zeroBlockPresentation T).on_core,zeroSpineHomeomorph_symm_val]

theorem zeroRealization_positive (T : LevelTree) (a : PositiveBoundary T 0) :
    zeroRealization T (MappingCylinderHomotopy.freeEnd (zeroProjection T) a) = a.val := by
  change rootStageHomeomorph T ((zeroBlockPresentation T).realization
    (MappingCylinderHomotopy.freeEnd (zeroBlockPresentation T).projection
      ((zeroPositiveHomeomorph T).symm a))) = _
  rw [(zeroBlockPresentation T).on_positive_boundary,zeroPositiveHomeomorph_symm_val]

theorem zero_negative_mem (T : LevelTree)
    (x : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :
    rootStageHomeomorph T x ∈ negativeFace T 0 ↔
      x ∈ ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) := by
  rw [← zero_negative_image]
  exact (rootStageHomeomorph T).injective.mem_set_image

theorem zero_coreBoundary_mem (T : LevelTree)
    (x : FiniteKinkPlumbing.Space (T.sign 0 (rootVertex T))) :
    rootStageHomeomorph T x ∈ coreBoundary T 0 ↔
      x ∈ ActualReembeddingContract.coreBoundary (T.sign 0 (rootVertex T)) := by
  rw [← zero_coreBoundary_image]
  exact (rootStageHomeomorph T).injective.mem_set_image

theorem zero_corner_eq (T : LevelTree) :
    positiveBoundary T 0 ∩ negativeFace T 0 =
      stageRootMark T 0 '' FiniteCorrectedOuterMark.torusBoundary (T.kinkCount 0 (rootVertex T)) := by
  rw [← zero_positive_image,← zero_negative_image,← Set.image_inter (rootStageHomeomorph T).injective,
    (zeroBlockPresentation T).corner_eq,Set.image_image]
  rfl

theorem zeroProjection_edge (T : LevelTree) :
    MapsTo (zeroProjection T) (edge T 0) (coreEdge T 0) := by
  intro a ha
  have hb : ((zeroPositiveHomeomorph T).symm a).val ∈
      ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) :=
    (zero_negative_mem T _).mp (by simpa only [zeroPositiveHomeomorph_symm_val,edge,mem_ofPred_eq] using ha)
  have hc := (zeroBlockPresentation T).projection_edge hb
  change rootStageHomeomorph T _ ∈ coreBoundary T 0
  exact (zero_coreBoundary_mem T _).mpr hc

theorem zero_negativeCylinder_image (T : LevelTree) :
    (zeroCylinderHomeomorph T).symm '' negativeCylinder T 0 (zeroProjection T) =
      ActualReembeddingContract.negativeCylinder (T.sign 0 (rootVertex T))
        (zeroBlockPresentation T).projection := by
  ext z
  constructor
  · rintro ⟨w,hw,rfl⟩
    rcases hw with ⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨c,hc,rfl⟩
    · apply Or.inl
      refine ⟨((zeroPositiveHomeomorph T).symm a,t),⟨?_,mem_univ _⟩,rfl⟩
      exact (zero_negative_mem T _).mp (by simpa only [zeroPositiveHomeomorph_symm_val,edge,mem_ofPred_eq] using ha)
    · apply Or.inr
      refine ⟨(zeroSpineHomeomorph T).symm c,?_,rfl⟩
      exact (zero_coreBoundary_mem T _).mp (by simpa only [zeroSpineHomeomorph_symm_val,coreEdge,mem_ofPred_eq] using hc)
  · rintro (⟨⟨a,t⟩,⟨ha,_⟩,rfl⟩ | ⟨c,hc,rfl⟩)
    · refine ⟨mappingCylinderProduct (zeroProjection T) (zeroPositiveHomeomorph T a,t),?_,?_⟩
      · apply Or.inl
        refine ⟨(zeroPositiveHomeomorph T a,t),⟨?_,mem_univ _⟩,rfl⟩
        exact (zero_negative_mem T _).mpr ha
      · change mappingCylinderProduct (zeroBlockPresentation T).projection
          ((zeroPositiveHomeomorph T).symm (zeroPositiveHomeomorph T a),t) = _
        rw [Homeomorph.symm_apply_apply]
    · refine ⟨mappingCylinderOriginal (zeroProjection T) (zeroSpineHomeomorph T c),?_,?_⟩
      · exact Or.inr ⟨zeroSpineHomeomorph T c,(zero_coreBoundary_mem T _).mpr hc,rfl⟩
      · change mappingCylinderOriginal (zeroBlockPresentation T).projection
          ((zeroSpineHomeomorph T).symm (zeroSpineHomeomorph T c)) = _
        rw [Homeomorph.symm_apply_apply]

theorem zeroRealization_negative (T : LevelTree) :
    zeroRealization T '' negativeCylinder T 0 (zeroProjection T) = negativeFace T 0 := by
  change (rootStageHomeomorph T ∘ (zeroBlockPresentation T).realization ∘
    (zeroCylinderHomeomorph T).symm) '' negativeCylinder T 0 (zeroProjection T) = _
  rw [Set.image_comp,Set.image_comp,zero_negativeCylinder_image,
    (zeroBlockPresentation T).relative_negative_face,zero_negative_image]

/-- A proved base case, with all relative markings, NOT the all-stage target. -/
def zeroPresentation (T : LevelTree) : StageMappingCylinderPresentation T 0 where
  projection := zeroProjection T
  realization := zeroRealization T
  on_core := zeroRealization_core T
  on_positive_boundary := zeroRealization_positive T
  corner_eq := zero_corner_eq T
  projection_edge := zeroProjection_edge T
  relative_negative_face := zeroRealization_negative T

theorem finiteStageMappingCylinder_zero (T : LevelTree) :
    Nonempty (StageMappingCylinderPresentation T 0) := ⟨zeroPresentation T⟩

end Poincare4D.ActualFiniteStageMappingCylinder

#print axioms Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinder_zero
