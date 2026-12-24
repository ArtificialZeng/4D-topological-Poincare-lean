import Submission.P4D.Port436
import Submission.P4D.ClosedParameterRepresentatives
import Submission.P4D.DoubleFaceOverlap

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual formal representatives on a whole coordinate horn, produced from
ordinary double-face equality in the original uniform spatial germ quotient. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open PunctureSmoothing.Microbundle.HornSpatial
open LashofFormalSpatialGerms LashofFormalHornAssembly
open LashofHornGermRepresentatives LashofSimplexHornPair LashofHornFaceCoordinates

namespace LashofFormalHornGermRepresentatives

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] {K : Set M}

/-- All representative domains and source witnesses are produced from the
ordinary quotient compatibility; no whole-horn compatibility is assumed. -/
theorem exists_representative_horn_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → FormalGerm (E := E) (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ G : FormalRepresentative (E := E) (horn m i) M Q K,
      ∀ j : {j : Fin (m+2) // j ≠ i},
        reparam (germ G) (faceInHorn j.val j.property) = f j := by
  classical
  obtain ⟨V,hKV,R,hVR,hR,hfaces⟩ := exists_common_face_representatives m i f hcompat
  let J := {j : Fin (m+2) // j ≠ i}
  let C (j : J) := faceCarrier m i j.val
  let D (j : J) := parameterClosedBase (C j) V
  let a (j : J) : C(C j,Face m) :=
    ⟨(faceHomeomorph m i j.val j.property).symm,
      (faceHomeomorph m i j.val j.property).symm.continuous⟩
  let ξ := FamilyBundle (E := E) (horn m i) M V
  let η := tangentMicrobundle (E := E) (M := Q)
  let g (j : J) := (R j).base.comp (closedParameterBase (C j) (a j) (hVR j))
  let ρ (j : J) := closedParameterRepresentative (C j) (a j) (R j) (hVR j)
  have hD (j : J) : IsClosed (D j) :=
    (isClosed_faceCarrier m i j.val).preimage continuous_fst
  have hcover : ⋃ j, D j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro b
    obtain ⟨j,hj⟩ := faceCarrier_cover m i b.1
    exact ⟨j,hj⟩
  have hoverlap (j k : J) :
      ∃ O : Set (FamilyTotal (E := E) (horn m i) M V), IsOpen O ∧
        (∀ b, b ∈ D j → b ∈ D k → ξ.sectionMap b ∈ O) ∧
        ∀ z (hj : ξ.projection z ∈ D j) (hk : ξ.projection z ∈ D k), z ∈ O →
          (ρ j).toFun (closedRestrictionPoint ξ (D j) z hj) =
          (ρ k).toFun (closedRestrictionPoint ξ (D k) z hk) := by
    rcases j with ⟨j,hj⟩
    rcases k with ⟨k,hk⟩
    by_cases he : j = k
    · subst k
      exact ⟨univ,isOpen_univ,(fun _ _ _ => mem_univ _),fun _ _ _ _ => rfl⟩
    · obtain ⟨b,rfl⟩ := Fin.exists_succAbove_eq (Ne.symm he)
      obtain ⟨S,hS,hs,hvalues⟩ := hfaces j b hj hk
      let e := doubleFaceHomeomorph m i j b hj hk
      obtain ⟨O,hO,hsO,hOS⟩ := exists_ambient_parameter_source
        (C ⟨j,hj⟩ ∩ C ⟨j.succAbove b,hk⟩) e V S hS hs
      refine ⟨O,hO,(fun p hp hq => hsO p ⟨hp,hq⟩),?_⟩
      intro z hzj hzk hzO
      let z' := (overlapTotalHomeomorph (E := E)
        (C ⟨j,hj⟩ ∩ C ⟨j.succAbove b,hk⟩) e V).symm ⟨z,⟨hzj,hzk⟩⟩
      have hzS : z' ∈ S := hOS z ⟨hzj,hzk⟩ hzO
      have hleft :
          closedParameterTotal (C ⟨j,hj⟩) (a ⟨j,hj⟩) (hVR ⟨j,hj⟩)
            (closedRestrictionPoint ξ (D ⟨j,hj⟩) z hzj) =
          faceTotal (cofaceMap b) (hVR ⟨j,hj⟩) z' := by
        apply Subtype.ext
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        exact (doubleFaceHomeomorph_symm_left_coface m i j b hj hk
          ⟨z.val.1.1,⟨hzj,hzk⟩⟩).symm
      have hright :
          closedParameterTotal (C ⟨j.succAbove b,hk⟩) (a ⟨j.succAbove b,hk⟩)
            (hVR ⟨j.succAbove b,hk⟩)
            (closedRestrictionPoint ξ (D ⟨j.succAbove b,hk⟩) z hzk) =
          faceTotal (cofaceMap (b.predAbove j)) (hVR ⟨j.succAbove b,hk⟩) z' := by
        apply Subtype.ext
        refine Prod.ext (Prod.ext ?_ rfl) rfl
        exact (doubleFaceHomeomorph_symm_right_coface m i j b hj hk
          ⟨z.val.1.1,⟨hzj,hzk⟩⟩).symm
      change (R ⟨j,hj⟩).map.toFun
          (closedParameterTotal (C ⟨j,hj⟩) (a ⟨j,hj⟩) (hVR ⟨j,hj⟩)
            (closedRestrictionPoint ξ (D ⟨j,hj⟩) z hzj)) =
        (R ⟨j.succAbove b,hk⟩).map.toFun
          (closedParameterTotal (C ⟨j.succAbove b,hk⟩) (a ⟨j.succAbove b,hk⟩)
            (hVR ⟨j.succAbove b,hk⟩)
            (closedRestrictionPoint ξ (D ⟨j.succAbove b,hk⟩) z hzk))
      rw [hleft,hright]
      exact (hvalues z' hzS).2.2
  choose O hO hsO hOvalue using hoverlap
  obtain ⟨gH,RH,hRH⟩ := glue_finite_closed_representatives ξ η D hD hcover g ρ O hO hsO hOvalue
  let G : FormalRepresentative (E := E) (horn m i) M Q K := ⟨V,hKV,gH,RH⟩
  refine ⟨G,?_⟩
  intro j
  rw [← hR j,reparam_germ]
  apply (germ_eq_iff _ _).mpr
  let L := parameterTotal (E := E) (faceInHorn j.val j.property) V
  refine ⟨V,hKV,le_rfl,hVR j,L ⁻¹' RH.source,
    RH.open_source.preimage L.continuous,?_,?_⟩
  · intro b
    change parameterTotal (faceInHorn j.val j.property) V
      ((FamilyBundle (E := E) (Face m) M V).sectionMap b) ∈ RH.source
    rw [parameterTotal_section]
    exact RH.section_mem_source _
  · intro z hz
    have hface : ξ.projection (L z) ∈ D j := coface_zero j.val z.val.1.1
    have hh := hRH j (L z) hz hface
    have he : closedParameterTotal (C j) (a j) (hVR j)
        (closedRestrictionPoint ξ (D j) (L z) hface) = totalInclusion (hVR j) z := by
      apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact (faceHomeomorph m i j.val j.property).symm_apply_apply z.val.1.1
    change closedParameterTotal (C j) (a j) (hVR j)
        (closedRestrictionPoint ξ (D j) (L z) hface) ∈ (R j).map.source ∧
      RH.toFun (L z) = (R j).map.toFun
        (closedParameterTotal (C j) (a j) (hVR j)
        (closedRestrictionPoint ξ (D j) (L z) hface)) at hh
    rw [he] at hh
    exact ⟨hz,hh⟩

/-- The actual whole-horn class in the existing formal germ quotient. -/
theorem exists_horn_germ_of_double_faces (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → FormalGerm (E := E) (Face m) M Q K)
    (hcompat : ∀ (a : Fin (m+2)) (b : Fin (m+1))
      (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) :
    ∃ G : FormalGerm (E := E) (horn m i) M Q K,
      ∀ j : {j : Fin (m+2) // j ≠ i}, reparam G (faceInHorn j.val j.property) = f j := by
  obtain ⟨G,hG⟩ := exists_representative_horn_of_double_faces m i f hcompat
  exact ⟨germ G,hG⟩

end LashofFormalHornGermRepresentatives

#print axioms LashofFormalHornGermRepresentatives.exists_representative_horn_of_double_faces
#print axioms LashofFormalHornGermRepresentatives.exists_horn_germ_of_double_faces
