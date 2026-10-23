import StageMappingCylinderGeometry

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualFiniteStageMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteBranchingPlumbingTower CassonDesignRealization.ArbitraryTree
open ActualCorrectedInfiniteCasson ActualStageRetainedBoundary ActualStageConnectingSpine

theorem zero_boundary_image (T : LevelTree) :
    rootStageHomeomorph T '' FiniteKinkBoundary.boundarySet (T.sign 0 (rootVertex T)) =
      retainedStageBoundary T 0 := by
  ext y
  obtain ⟨x,rfl⟩ := (rootStageHomeomorph T).surjective y
  rw [(rootStageHomeomorph T).injective.mem_set_image]
  exact (zeroStage_boundary_iff T (rootVertex T) x).symm

theorem zero_negative_image (T : LevelTree) :
    rootStageHomeomorph T '' ActualReembeddingContract.negativeFace (T.sign 0 (rootVertex T)) =
      negativeFace T 0 := by
  ext x
  constructor
  · rintro ⟨y,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem zero_positive_image (T : LevelTree) :
    rootStageHomeomorph T '' ActualReembeddingContract.positiveBoundary (T.sign 0 (rootVertex T)) =
      positiveBoundary T 0 := by
  unfold ActualReembeddingContract.positiveBoundary positiveBoundary
  rw [(rootStageHomeomorph T).image_closure,
    Set.image_sdiff (rootStageHomeomorph T).injective,zero_boundary_image,zero_negative_image]

theorem zero_coreBoundary_image (T : LevelTree) :
    rootStageHomeomorph T '' ActualReembeddingContract.coreBoundary (T.sign 0 (rootVertex T)) =
      coreBoundary T 0 := by
  ext x
  constructor
  · rintro ⟨y,⟨a,rfl⟩,rfl⟩
    exact ⟨a,rfl⟩
  · rintro ⟨a,rfl⟩
    exact ⟨_,⟨a,rfl⟩,rfl⟩

def zeroPositiveHomeomorph (T : LevelTree) :
    ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T)) ≃ₜ PositiveBoundary T 0 :=
  ((rootStageHomeomorph T).image _).trans (Homeomorph.setCongr (zero_positive_image T))

def zeroSpineHomeomorph (T : LevelTree) :
    ActualReembeddingContract.ActualCore (T.sign 0 (rootVertex T)) ≃ₜ Spine T 0 :=
  ((rootStageHomeomorph T).image _).trans (Homeomorph.setCongr (zero_connectingSpine T).symm)

@[simp] theorem zeroPositiveHomeomorph_val (T : LevelTree)
    (a : ActualReembeddingContract.PositiveBoundary (T.sign 0 (rootVertex T))) :
    (zeroPositiveHomeomorph T a).val = rootStageHomeomorph T a.val := rfl

@[simp] theorem zeroSpineHomeomorph_val (T : LevelTree)
    (c : ActualReembeddingContract.ActualCore (T.sign 0 (rootVertex T))) :
    (zeroSpineHomeomorph T c).val = rootStageHomeomorph T c.val := rfl

@[simp] theorem zeroPositiveHomeomorph_symm_val (T : LevelTree) (a : PositiveBoundary T 0) :
    rootStageHomeomorph T ((zeroPositiveHomeomorph T).symm a).val = a.val :=
  congrArg Subtype.val ((zeroPositiveHomeomorph T).apply_symm_apply a)

@[simp] theorem zeroSpineHomeomorph_symm_val (T : LevelTree) (c : Spine T 0) :
    rootStageHomeomorph T ((zeroSpineHomeomorph T).symm c).val = c.val :=
  congrArg Subtype.val ((zeroSpineHomeomorph T).apply_symm_apply c)

end Poincare4D.ActualFiniteStageMappingCylinder
