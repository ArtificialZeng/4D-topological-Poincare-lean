import AdapterPieces
import LiftedCover
import FormalConcatSeam
import FormalPathReversal

/-! Concatenation in the original uniform formal spatial germ quotient.
The two actual half-cylinder representatives are glued using the original
endpoint agreement on the literal middle-time seam. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open PunctureSmoothing.Microbundle.HornSpatial
open LashofFormalSpatialGerms LashofFormalHornAssembly

namespace LashofFormalPathConcat

variable {E : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  {M Q P : Type*} [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace P]
  [ChartedSpace E M] [ChartedSpace E Q] {X : Set M}

abbrev half (j : Bool) : Set (P × unitInterval) :=
  if j then DS028.rightHalf else DS028.leftHalf

def halfMap : (j : Bool) → C(half (P := P) j, P × unitInterval)
  | false => DS028.doubleLeft
  | true => DS028.doubleRight

def halfInclusion (j : Bool) : C(half (P := P) j, P × unitInterval) :=
  ⟨Subtype.val, continuous_subtype_val⟩

/-- Actual representative gluing preserves the original classes on both
entire closed halves, not just their outer endpoint fibres. -/
theorem exists_representative_concat
    (F0 F1 : FormalRepresentative (E := E) (P × unitInterval) M Q X)
    (hjoin : UniformlyAgree (F0.reparam (DS028.atTime 1))
      (F1.reparam (DS028.atTime 0))) :
    ∃ G : FormalRepresentative (E := E) (P × unitInterval) M Q X,
      reparam (germ G) (halfInclusion false) = reparam (germ F0) DS028.doubleLeft ∧
      reparam (germ G) (halfInclusion true) = reparam (germ F1) DS028.doubleRight := by
  classical
  obtain ⟨W,hXW,hW0,hW1,S,hS,hs,he⟩ := hjoin
  have hW0' : W ≤ F0.domain := hW0
  have hW1' : W ≤ F1.domain := hW1
  let R : Bool → FormalRepresentative (E := E) (P × unitInterval) M Q X
    | false => F0
    | true => F1
  have hWR (j : Bool) : W ≤ (R j).domain := by
    cases j
    · exact hW0'
    · exact hW1'
  let D (j : Bool) := parameterClosedBase (half (P := P) j) W
  let ξ := FamilyBundle (E := E) (P × unitInterval) M W
  let η := tangentMicrobundle (E := E) (M := Q)
  let g (j : Bool) := (R j).base.comp (closedParameterBase (half j) (halfMap j) (hWR j))
  let ρ (j : Bool) : BundleMapRepresentative
      (pullback ξ (⟨Subtype.val, continuous_subtype_val⟩ : C(D j, (P × unitInterval) × W)))
      η (g j) := by
    cases j
    · exact DS028.leftBMR (F := F0) hW0'
    · exact DS028.rightBMR (F := F1) hW1'
  have hρ (j : Bool) : ρ j =
      closedParameterRepresentative (half j) (halfMap j) (R j) (hWR j) := by
    cases j <;> rfl
  have hD (j : Bool) : IsClosed (D j) := by
    cases j
    · exact DS028.isClosed_liftLeft W
    · exact DS028.isClosed_liftRight W
  have hcover : ⋃ j, D j = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro b
    rcases le_total (b.1.2 : ℝ) (1/2) with hl | hr
    · exact ⟨false,hl⟩
    · exact ⟨true,hr⟩
  obtain ⟨O,hO,hsO,hOS⟩ := exists_ambient_parameter_source
    (DS028.leftHalf (P := P) ∩ DS028.rightHalf) (seamHomeomorph P) W S hS hs
  have hseam (z : FamilyTotal (E := E) (P × unitInterval) M W)
      (hl : ξ.projection z ∈ D false) (hr : ξ.projection z ∈ D true) (hz : z ∈ O) :
      (ρ false).toFun (closedRestrictionPoint ξ (D false) z hl) =
        (ρ true).toFun (closedRestrictionPoint ξ (D true) z hr) := by
    let z' := (overlapTotalHomeomorph (E := E)
      (DS028.leftHalf (P := P) ∩ DS028.rightHalf) (seamHomeomorph P) W).symm
        ⟨z,⟨hl,hr⟩⟩
    have hzS : z' ∈ S := hOS z ⟨hl,hr⟩ hz
    have hleft :
        closedParameterTotal (half false) (halfMap false) (hWR false)
          (closedRestrictionPoint ξ (D false) z hl) =
        parameterTotal (DS028.atTime 1) F0.domain (totalInclusion hW0' z') := by
      apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact doubleLeft_seam ⟨z.val.1.1,⟨hl,hr⟩⟩
    have hright :
        closedParameterTotal (half true) (halfMap true) (hWR true)
          (closedRestrictionPoint ξ (D true) z hr) =
        parameterTotal (DS028.atTime 0) F1.domain (totalInclusion hW1' z') := by
      apply Subtype.ext
      refine Prod.ext (Prod.ext ?_ rfl) rfl
      exact doubleRight_seam ⟨z.val.1.1,⟨hl,hr⟩⟩
    change F0.map.toFun
        (closedParameterTotal (half false) (halfMap false) (hWR false)
          (closedRestrictionPoint ξ (D false) z hl)) =
      F1.map.toFun
        (closedParameterTotal (half true) (halfMap true) (hWR true)
          (closedRestrictionPoint ξ (D true) z hr))
    rw [hleft,hright]
    exact (he z' hzS).2.2
  have hoverlap (j k : Bool) :
      ∃ O' : Set (FamilyTotal (E := E) (P × unitInterval) M W), IsOpen O' ∧
        (∀ b, b ∈ D j → b ∈ D k → ξ.sectionMap b ∈ O') ∧
        ∀ z (hj : ξ.projection z ∈ D j) (hk : ξ.projection z ∈ D k), z ∈ O' →
          (ρ j).toFun (closedRestrictionPoint ξ (D j) z hj) =
          (ρ k).toFun (closedRestrictionPoint ξ (D k) z hk) := by
    cases j <;> cases k
    · exact ⟨univ,isOpen_univ,(fun _ _ _ => mem_univ _),fun _ _ _ _ => rfl⟩
    · exact ⟨O,hO,(fun b hl hr => hsO b ⟨hl,hr⟩),hseam⟩
    · exact ⟨O,hO,(fun b hr hl => hsO b ⟨hl,hr⟩),fun z hr hl hz => (hseam z hl hr hz).symm⟩
    · exact ⟨univ,isOpen_univ,(fun _ _ _ => mem_univ _),fun _ _ _ _ => rfl⟩
  choose O' hO' hsO' hvO' using hoverlap
  obtain ⟨gH,RH,hRH⟩ := glue_finite_closed_representatives
    ξ η D hD hcover g ρ O' hO' hsO' hvO'
  let G : FormalRepresentative (E := E) (P × unitInterval) M Q X := ⟨W,hXW,gH,RH⟩
  have hhalf (j : Bool) : reparam (germ G) (halfInclusion j) =
      reparam (germ (R j)) (halfMap j) := by
    apply (germ_eq_iff _ _).mpr
    let L := parameterTotal (E := E) (halfInclusion (P := P) j) W
    refine ⟨W,hXW,le_rfl,hWR j,L ⁻¹' RH.source,
      RH.open_source.preimage L.continuous,?_,?_⟩
    · intro b
      change parameterTotal (halfInclusion j) W
        ((FamilyBundle (E := E) (half (P := P) j) M W).sectionMap b) ∈ RH.source
      rw [parameterTotal_section]
      exact RH.section_mem_source _
    · intro z hz
      have hface : ξ.projection (L z) ∈ D j := z.val.1.1.property
      have hh := hRH j (L z) hz hface
      rw [hρ j] at hh
      have htotal : closedParameterTotal (half j) (halfMap j) (hWR j)
          (closedRestrictionPoint ξ (D j) (L z) hface) =
          parameterTotal (halfMap j) (R j).domain (totalInclusion (hWR j) z) := rfl
      change closedParameterTotal (half j) (halfMap j) (hWR j)
          (closedRestrictionPoint ξ (D j) (L z) hface) ∈ (R j).map.source ∧
        RH.toFun (L z) = (R j).map.toFun
          (closedParameterTotal (half j) (halfMap j) (hWR j)
            (closedRestrictionPoint ξ (D j) (L z) hface)) at hh
      rw [htotal] at hh
      exact ⟨hz,hh⟩
  exact ⟨G,hhalf false,hhalf true⟩

/-- Endpoint equality supplies an actual path whose two entire closed-half
restrictions are the reparametrized original paths. -/
theorem exists_concat_halves
    (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    ∃ H : FormalGerm (E := E) (P × unitInterval) M Q X,
      reparam H (halfInclusion false) = reparam H0 DS028.doubleLeft ∧
      reparam H (halfInclusion true) = reparam H1 DS028.doubleRight := by
  obtain ⟨F0,rfl⟩ := exists_representative H0
  obtain ⟨F1,rfl⟩ := exists_representative H1
  obtain ⟨G,hl,hr⟩ := exists_representative_concat F0 F1 ((germ_eq_iff _ _).mp hjoin)
  exact ⟨germ G,hl,hr⟩

/-- A chosen actual concatenated class; choice occurs only after construction
of a representative by finite closed-cover pasting. -/
def concat (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    FormalGerm (E := E) (P × unitInterval) M Q X :=
  Classical.choose (exists_concat_halves H0 H1 hjoin)

theorem concat_left (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    reparam (concat H0 H1 hjoin) (halfInclusion false) = reparam H0 DS028.doubleLeft :=
  (Classical.choose_spec (exists_concat_halves H0 H1 hjoin)).1

theorem concat_right (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    reparam (concat H0 H1 hjoin) (halfInclusion true) = reparam H1 DS028.doubleRight :=
  (Classical.choose_spec (exists_concat_halves H0 H1 hjoin)).2

theorem concat_zero (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    reparam (concat H0 H1 hjoin) (DS028.atTime 0) = reparam H0 (DS028.atTime 0) := by
  have h := congrArg (fun H => reparam H DS028.atZeroLeft) (concat_left H0 H1 hjoin)
  rw [reparam_comp,reparam_comp,DS028.doubleLeft_comp_atZeroLeft] at h
  exact h

theorem concat_one (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    reparam (concat H0 H1 hjoin) (DS028.atTime 1) = reparam H1 (DS028.atTime 1) := by
  have h := congrArg (fun H => reparam H DS028.atOneRight) (concat_right H0 H1 hjoin)
  rw [reparam_comp,reparam_comp,DS028.doubleRight_comp_atOneRight] at h
  exact h

/-- The outer endpoints are the original outer endpoints. -/
theorem exists_concat
    (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)) :
    ∃ H : FormalGerm (E := E) (P × unitInterval) M Q X,
      reparam H (DS028.atTime 0) = reparam H0 (DS028.atTime 0) ∧
      reparam H (DS028.atTime 1) = reparam H1 (DS028.atTime 1) :=
  ⟨concat H0 H1 hjoin,concat_zero H0 H1 hjoin,concat_one H0 H1 hjoin⟩

/-- Alias of the independently produced DS029 parameter reversal. -/
abbrev reverse (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    FormalGerm (E := E) (P × unitInterval) M Q X := DS029.reverse H

theorem reverse_zero (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reparam (reverse H) (DS028.atTime 0) = reparam H (DS028.atTime 1) :=
  DS029.reparam_reverse_atTime_zero H

theorem reverse_one (H : FormalGerm (E := E) (P × unitInterval) M Q X) :
    reparam (reverse H) (DS028.atTime 1) = reparam H (DS028.atTime 0) :=
  DS029.reparam_reverse_atTime_one H

/-- Two paths with a common final germ yield a path between their original
initial germs, without parameter compactness or closedness of the spatial set. -/
theorem exists_join_of_common_endpoint
    (H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X)
    (hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 1)) :
    ∃ H : FormalGerm (E := E) (P × unitInterval) M Q X,
      reparam H (DS028.atTime 0) = reparam H0 (DS028.atTime 0) ∧
      reparam H (DS028.atTime 1) = reparam H1 (DS028.atTime 0) := by
  obtain ⟨H,h0,h1⟩ := exists_concat H0 (DS029.reverse H1)
    (hjoin.trans (DS029.reparam_reverse_atTime_zero H1).symm)
  exact ⟨H,h0,h1.trans (DS029.reparam_reverse_atTime_one H1)⟩

end LashofFormalPathConcat

#print axioms LashofFormalPathConcat.exists_representative_concat
#print axioms LashofFormalPathConcat.exists_concat_halves
#print axioms LashofFormalPathConcat.exists_concat
#print axioms LashofFormalPathConcat.concat_left
#print axioms LashofFormalPathConcat.concat_right
#print axioms LashofFormalPathConcat.concat_zero
#print axioms LashofFormalPathConcat.concat_one
#print axioms LashofFormalPathConcat.reverse_zero
#print axioms LashofFormalPathConcat.reverse_one
#print axioms LashofFormalPathConcat.exists_join_of_common_endpoint
