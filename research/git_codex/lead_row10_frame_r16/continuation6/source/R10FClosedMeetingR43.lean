import R10FClosedEmbeddingR42
import R10FDesignFibersR43

noncomputable section
set_option autoImplicit false
open Set Topology Function
open scoped ContinuousMap

namespace Poincare4D.R10F.R43

open FiniteBranchingPlumbingTower (LevelTree)
open PlacementContractR3 JointAssociation JointAssociationR4 ActualBetaDesignR4
open IdealDesign IdealHandleModel ActualAlphaDesign
open R42

theorem includeDesign_range_compl_rim (S : CantorTreeCode) (hP : IsPathDesign (pathDesignOf S)) :
    range (includeDesign S) = (closedProjection S '' closedRim S)ᶜ := by
  ext z
  constructor
  · rintro ⟨⟨a⟩,rfl⟩ ⟨b,hb,he⟩
    have hr := closedProjection_rim_saturated S hP he
    exact openRepresentative_not_rim a (hr.mp hb)
  · intro hz
    obtain ⟨a,rfl⟩ := Quotient.mk_surjective z
    have ha : a ∉ closedRim S := fun h => hz ⟨a,h,rfl⟩
    obtain ⟨b,hb⟩ : a ∈ range (openRepresentative (S := S)) :=
      (openRepresentative_range S).symm ▸ ha
    exact ⟨designProjection S b,congrArg (closedProjection S) hb⟩

/-- The compact seam comparison can be supplied before choosing the open
meeting. This makes its actual geometric input independent of the descent. -/
structure ClosedDesignPlacement (S : CantorTreeCode) {T : LevelTree}
    {D : SBDefiningData T} (B : BetaPresentationR4 D) where
  identify : ClosedDesign S ≃ₜ B.design
  rim : (fun a => (identify (closedProjection S a)).val) '' closedRim S = D.positiveFrontier

section Restrict

variable {S : CantorTreeCode} {T : LevelTree} {D : SBDefiningData T}
  {B : BetaPresentationR4 D} (C : ClosedDesignPlacement S B)
  (hP : IsPathDesign (pathDesignOf S))

include hP in
theorem closedPlacement_open_read (z : ClosedDesign S) :
    (C.identify z).val ∉ D.positiveFrontier ↔ z ∈ range (includeDesign S) := by
  rw [← C.rim, includeDesign_range_compl_rim S hP]
  constructor
  · rintro h ⟨a,ha,rfl⟩
    exact h ⟨a,ha,rfl⟩
  · rintro h ⟨a,ha,he⟩
    exact h ⟨a,ha,C.identify.injective (Subtype.ext he)⟩

include C hP in
def restrictedClosedPlacement : C(DesignSpace S,D.Retained) :=
  ⟨fun z => ⟨(C.identify (includeDesign S z)).val,
      (closedPlacement_open_read C hP _).2 (mem_range_self z)⟩,
    (continuous_subtype_val.comp (C.identify.continuous.comp (includeDesign S).continuous)).subtype_mk _⟩

theorem restrictedClosedPlacement_embedding :
    IsEmbedding (restrictedClosedPlacement C hP) := by
  have hj : IsEmbedding ((Subtype.val : D.Retained → D.K) ∘ restrictedClosedPlacement C hP) := by
    change IsEmbedding ((Subtype.val : B.design → D.K) ∘ C.identify ∘ includeDesign S)
    exact IsEmbedding.subtypeVal.comp (C.identify.isEmbedding.comp
      (includeDesign_openEmbedding S hP).isEmbedding)
  exact (IsEmbedding.of_comp_iff IsEmbedding.subtypeVal).mp hj

theorem restrictedClosedPlacement_range : range (restrictedClosedPlacement C hP) = B.openDesign := by
  ext x
  constructor
  · rintro ⟨z,rfl⟩
    exact (C.identify (includeDesign S z)).property
  · intro hx
    let a : B.design := ⟨x.val,hx⟩
    let z := C.identify.symm a
    have he : C.identify z = a := C.identify.apply_symm_apply a
    have hr : z ∈ range (includeDesign S) :=
      (closedPlacement_open_read C hP z).1 (by rw [he]; exact x.property)
    obtain ⟨w,hw⟩ := hr
    exact ⟨w,Subtype.ext ((congrArg (fun t => (C.identify t).val) hw).trans (congrArg Subtype.val he))⟩

end Restrict

end Poincare4D.R10F.R43
