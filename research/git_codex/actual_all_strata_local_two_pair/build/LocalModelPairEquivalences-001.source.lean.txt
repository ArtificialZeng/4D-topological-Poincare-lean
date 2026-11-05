import LocalModelContractions
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Homotopy

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace ContinuousMap
open scoped Classical
namespace Poincare4D.ActualAllStrataLocalTwoPair
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Handle

def handleCoreHomotopyEquiv (k l : ℕ) : ClosedCell k ≃ₕ StandardHandle k l where
  toFun := handleCore k l
  invFun := handleProjection k l
  left_inv := by
    have h : (handleProjection k l).comp (handleCore k l)=ContinuousMap.id (ClosedCell k) := by
      ext q
      rfl
    rw [h]
  right_inv := ⟨handleContraction k l⟩

def handleFaceProjection (k l : ℕ) : C(handleFace k l,negativeBoundary k) :=
  ⟨fun q => ⟨q.val.1,q.property⟩,continuous_subtype_val.fst.subtype_mk _⟩

def handleFaceContraction (k l : ℕ) :
    ((singularPairRestriction (handleCore k l) (handleCore_maps k l)).comp
      (handleFaceProjection k l)).Homotopy (ContinuousMap.id (handleFace k l)) where
  toFun p := ⟨handleContraction k l (p.1,p.2.val),
    handleContraction_onFace k l p.1 p.2.val p.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (handleContraction k l).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left q := by
    apply Subtype.ext
    exact (handleContraction k l).map_zero_left q.val
  map_one_left q := by
    apply Subtype.ext
    exact (handleContraction k l).map_one_left q.val

def handleFaceCoreHomotopyEquiv (k l : ℕ) : negativeBoundary k ≃ₕ handleFace k l where
  toFun := singularPairRestriction (handleCore k l) (handleCore_maps k l)
  invFun := handleFaceProjection k l
  left_inv := by
    have h : (handleFaceProjection k l).comp
        (singularPairRestriction (handleCore k l) (handleCore_maps k l))=
        ContinuousMap.id (negativeBoundary k) := by
      ext q
      rfl
    rw [h]
  right_inv := ⟨handleFaceContraction k l⟩

/-- Actual relative map of the literal positive-disk core, in every degree. -/
theorem handleCore_relative_bijective (k l n : ℕ) :
    Bijective (integralRelativeHomologyMap n (handleCore k l) (handleCore_maps k l)) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
  · intro d
    exact (integralSingularHomologyHomotopyEquiv d (handleCoreHomotopyEquiv k l)).bijective
  · intro d
    exact (integralSingularHomologyHomotopyEquiv d (handleFaceCoreHomotopyEquiv k l)).bijective

def halfHandleCoreHomotopyEquiv (k l : ℕ) : ClosedCell k ≃ₕ StandardHandle k l × unitInterval where
  toFun := halfHandleCore k l
  invFun := halfHandleProjection k l
  left_inv := by
    have h : (halfHandleProjection k l).comp (halfHandleCore k l)=ContinuousMap.id (ClosedCell k) := by
      ext q
      rfl
    rw [h]
  right_inv := ⟨halfHandleContraction k l⟩

def halfHandleFaceProjection (k l : ℕ) : C(halfHandleFace k l,negativeBoundary k) :=
  ⟨fun q => ⟨q.val.1.1,q.property⟩,continuous_subtype_val.fst.fst.subtype_mk _⟩

def halfHandleFaceContraction (k l : ℕ) :
    ((singularPairRestriction (halfHandleCore k l) (halfHandleCore_maps k l)).comp
      (halfHandleFaceProjection k l)).Homotopy (ContinuousMap.id (halfHandleFace k l)) where
  toFun p := ⟨halfHandleContraction k l (p.1,p.2.val),
    halfHandleContraction_onFace k l p.1 p.2.val p.2.property⟩
  continuous_toFun := by
    apply Continuous.subtype_mk
    exact (halfHandleContraction k l).continuous.comp
      (continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd))
  map_zero_left q := by
    apply Subtype.ext
    exact (halfHandleContraction k l).map_zero_left q.val
  map_one_left q := by
    apply Subtype.ext
    exact (halfHandleContraction k l).map_one_left q.val

def halfHandleFaceCoreHomotopyEquiv (k l : ℕ) : negativeBoundary k ≃ₕ halfHandleFace k l where
  toFun := singularPairRestriction (halfHandleCore k l) (halfHandleCore_maps k l)
  invFun := halfHandleFaceProjection k l
  left_inv := by
    have h : (halfHandleFaceProjection k l).comp
        (singularPairRestriction (halfHandleCore k l) (halfHandleCore_maps k l))=
        ContinuousMap.id (negativeBoundary k) := by
      ext q
      rfl
    rw [h]
  right_inv := ⟨halfHandleFaceContraction k l⟩

/-- Actual relative map of the literal positive-disk/time core, in every
degree and including zero-dimensional negative disks. -/
theorem halfHandleCore_relative_bijective (k l n : ℕ) :
    Bijective (integralRelativeHomologyMap n (halfHandleCore k l) (halfHandleCore_maps k l)) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace
  · intro d
    exact (integralSingularHomologyHomotopyEquiv d (halfHandleCoreHomotopyEquiv k l)).bijective
  · intro d
    exact (integralSingularHomologyHomotopyEquiv d (halfHandleFaceCoreHomotopyEquiv k l)).bijective

#print axioms handleCore_relative_bijective
#print axioms halfHandleCore_relative_bijective
end Poincare4D.ActualAllStrataLocalTwoPair
