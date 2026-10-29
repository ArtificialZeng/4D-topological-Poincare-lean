import NativePatchMapCore
import EmbeddingOverlapCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalPatchGluing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualOriginalJointPlumbing ActualOriginalJointWholeSource
open ActualOriginalResidualNormalTubes ActualOriginalFiniteCollars ActualOriginalOpenWindows
open ActualOriginalTubeWindows ActualOriginalOpenNeighborhood
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
variable {cap g : ℂ → X} {S C : Set ℂ} {J : JointFinitePlumbing cap g S C}
  {D : ResidualTubePair cap g S C J} {B : ∀ i,BranchPacket D i} {H : SeparatedOriginalCollars D B}
  {L : WindowLocalizedResidualTubes D B H}

lemma tube_overlap_range_eq (N : PhysicalOpenNeighborhood D B H L) (t : Bool) (j : JointIndex cap g S C) :
    tubeOverlap L t j=(fun u : tubeSource L t => tubeMap D t u.val) ⁻¹'
      range (fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val) := by
  rw [cell_patch_range N j]
  rfl

lemma cell_overlap_range_eq (L : WindowLocalizedResidualTubes D B H) (t : Bool) (j : JointIndex cap g S C) :
    cellOverlap L t j=(fun v : openPolydisk (cellRadius J j) => cellInverse J j v.val) ⁻¹'
      range (fun u : tubeSource L t => tubeMap D t u.val) := by
  rw [tube_patch_range L t]
  rfl

def nativeTransition (N : PhysicalOpenNeighborhood D B H L) (t : Bool) (j : JointIndex cap g S C) :
    tubeOverlap L t j ≃ₜ cellOverlap L t j :=
  (Homeomorph.setCongr (tube_overlap_range_eq N t j)).trans
    ((embeddingOverlapHomeomorph (tube_patch_embedding L t).isEmbedding
      (cell_patch_embedding N j).isEmbedding).trans
      (Homeomorph.setCongr (cell_overlap_range_eq L t j).symm))

lemma nativeTransition_image (N : PhysicalOpenNeighborhood D B H L) (t : Bool)
    (j : JointIndex cap g S C) (u : tubeOverlap L t j) :
    cellInverse J j ((nativeTransition N t j u).val).val=tubeMap D t u.val.val := by
  exact embeddingOverlapHomeomorph_image (tube_patch_embedding L t).isEmbedding
    (cell_patch_embedding N j).isEmbedding (Homeomorph.setCongr (tube_overlap_range_eq N t j) u)

lemma nativeTransition_apply (N : PhysicalOpenNeighborhood D B H L) (t : Bool)
    (j : JointIndex cap g S C) (u : tubeOverlap L t j) :
    ((nativeTransition N t j u).val).val=cellChart J j (tubeMap D t u.val.val) := by
  calc
    ((nativeTransition N t j u).val).val=
      cellChart J j (cellInverse J j ((nativeTransition N t j u).val).val) :=
        (cell_inverse_right J j (nativeTransition N t j u).val).symm
    _=cellChart J j (tubeMap D t u.val.val) := congrArg _ (nativeTransition_image N t j u)

lemma nativeTransition_inverse (N : PhysicalOpenNeighborhood D B H L) (t : Bool)
    (j : JointIndex cap g S C) (v : cellOverlap L t j) :
    tubeMap D t (((nativeTransition N t j).symm v).val).val=cellInverse J j v.val.val := by
  exact embeddingOverlapHomeomorph_inverse_image (tube_patch_embedding L t).isEmbedding
    (cell_patch_embedding N j).isEmbedding (Homeomorph.setCongr (cell_overlap_range_eq L t j) v)

lemma native_overlap_localized (N : PhysicalOpenNeighborhood D B H L) (t : Bool)
    (j : JointIndex cap g S C) (u : tubeOverlap L t j) :
    tubeMap D t u.val.val∈matchingWindows H j t := by
  have hImage : tubeMap D t u.val.val∈tubeImage L t := by
    rw [←tube_patch_range L t]
    exact mem_range_self u.val
  cases t
  · exact N.opposing_overlap j ⟨hImage,u.property⟩
  · exact N.cap_overlap j ⟨hImage,u.property⟩

theorem patchGeometryTarget_holds : patchGeometryTarget := by
  intro X _ _ _ _ cap g S C J D B H L N
  have hTubeOpen : ∀ t,IsOpen (tubeImage L t) := by
    intro t
    cases t
    · exact L.opposing_image_open
    · exact L.cap_image_open
  exact ⟨{
    patch_embedding := actual_patch_embedding N
    patch_range := actual_patch_range N
    image_in := actual_patch_image_in N
    onto := actual_patch_onto N
    cell_inverse_eq := cell_inverse_eq_native N
    cell_inverse_chart := cell_inverse_right J
    tube_overlap_open := fun t _ => isOpen_interior.preimage (tube_patch_embedding L t).continuous
    cell_overlap_open := fun t j => (hTubeOpen t).preimage (cell_patch_embedding N j).continuous
    transition := nativeTransition N
    transition_apply := nativeTransition_apply N
    transition_inverse := nativeTransition_inverse N
    localized := native_overlap_localized N }⟩

end Poincare4D.ActualOriginalPatchGluing
#print axioms Poincare4D.ActualOriginalPatchGluing.patchGeometryTarget_holds
