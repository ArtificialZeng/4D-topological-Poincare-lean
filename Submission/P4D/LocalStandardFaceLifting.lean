import Submission.P4D.Port436
import Submission.P4D.LocalGermRestrictionLifting
import Submission.P4D.HornGermRepresentatives

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofRegularGerms LashofSimplexHornPair LashofHornFaceCoordinates
open LashofHornGermRepresentatives LashofLocalGermRestriction

namespace LashofLocalStandardFaces

variable {M Q : Type*} [TopologicalSpace M] [TopologicalSpace Q] {X K : Set M}

theorem restrict_reparam {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    (hXK : X ⊆ K) (f : Germ P M Q K) (r : C(P',P)) :
    restrict hXK (reparam f r) = reparam (restrict hXK f) r := by
  induction f using Quotient.inductionOn with
  | h f => rfl

theorem germ_eq_of_standard_faces (m : ℕ) (i : Fin (m+2))
    (f g : Germ (horn m i) M Q K)
    (heq : ∀ j : {j : Fin (m+2) // j ≠ i},
      reparam f (faceInHorn j.val j.property) =
      reparam g (faceInHorn j.val j.property)) : f = g := by
  classical
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  have hw (j : {j : Fin (m+2) // j ≠ i}) := exists_common_neighborhood_of_eq (heq j)
  choose W hKW hWf hWg hW using hw
  let V : TopologicalSpace.Opens M :=
    ⟨(fr.domain : Set M) ∩ gr.domain ∩ ⋂ j, (W j : Set M),
      (fr.domain.isOpen.inter gr.domain.isOpen).inter
        (isOpen_iInter_of_finite (fun j => (W j).isOpen))⟩
  have hKV : K ⊆ V := by
    intro x hx
    exact ⟨⟨fr.contains hx,gr.contains hx⟩,mem_iInter.mpr (fun j => hKW j hx)⟩
  apply (germ_eq_iff _ _).mpr
  refine ⟨V,hKV,(fun _ hx => hx.1.1),(fun _ hx => hx.1.2),?_⟩
  intro p x
  obtain ⟨j,hj,hz⟩ := p.property
  obtain ⟨z,he⟩ := (coface_range_iff j p.val).mpr hz
  have hp : faceInHorn j hj z = p := Subtype.ext he
  have h := hW ⟨j,hj⟩ z ⟨x.val,mem_iInter.mp x.property.2 ⟨j,hj⟩⟩
  change fr.family.eval (faceInHorn j hj z,_) = gr.family.eval (faceInHorn j hj z,_) at h
  rw [hp] at h
  convert h using 1 <;> congr 2

def StandardFaceLifting (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    (K X : Set M) (hXK : X ⊆ K) : Prop :=
  ∀ (m : ℕ) (i : Fin (m+2))
    (f : {j : Fin (m+2) // j ≠ i} → Germ (Face m) M Q K),
    (∀ (a : Fin (m+2)) (b : Fin (m+1)) (ha : a ≠ i) (hb : a.succAbove b ≠ i),
      reparam (f ⟨a,ha⟩) (cofaceMap b) =
        reparam (f ⟨a.succAbove b,hb⟩) (cofaceMap (b.predAbove a))) →
    ∀ g : Germ (Simplex m) M Q X,
    (∀ j : {j : Fin (m+2) // j ≠ i},
      restrict hXK (f j) = reparam g (cofaceMap j.val)) →
    ∃ F : Germ (Simplex m) M Q K,
      (∀ j : {j : Fin (m+2) // j ≠ i}, reparam F (cofaceMap j.val) = f j) ∧
      restrict hXK F = g

theorem of_horn_lift (hXK : X ⊆ K)
    (hlift : HornRestrictionLifting M Q K X hXK) : StandardFaceLifting M Q K X hXK := by
  intro m i f hcompat g hbase
  obtain ⟨G,hG⟩ := exists_horn_germ_of_double_faces m i f hcompat
  have hwhole : restrict hXK G = reparam g (hornInclusion m i) := by
    apply germ_eq_of_standard_faces m i
    intro j
    rw [← restrict_reparam,hG j,reparam_comp]
    exact hbase j
  obtain ⟨F,hF,hrestrict⟩ := hlift m i G g hwhole
  refine ⟨F,?_,hrestrict⟩
  intro j
  calc reparam F (cofaceMap j.val) =
      reparam (reparam F (hornInclusion m i)) (faceInHorn j.val j.property) :=
        (reparam_comp F (hornInclusion m i) (faceInHorn j.val j.property)).symm
    _ = f j := by rw [hF,hG j]

theorem index_zero (Q : Type*) [TopologicalSpace Q] :
    StandardFaceLifting LashofZeroHandle.Space Q LashofZeroHandle.core
      LashofZeroHandle.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_horn_lift _ (LashofLocalGermRestriction.index_zero Q)

theorem index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    StandardFaceLifting Poincare4D.Euclidean4 Q LashofHandleContract.handleCore
      LashofHandleContract.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_horn_lift _ (LashofLocalGermRestriction.index_one Q)

theorem index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    StandardFaceLifting LashofTwoHandleGeometry.Space Q LashofTwoHandleGeometry.core
      LashofTwoHandleGeometry.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_horn_lift _ (LashofLocalGermRestriction.index_two Q)

theorem index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    StandardFaceLifting LashofThreeHandleGeometry.Space Q LashofThreeHandleGeometry.core
      LashofThreeHandleGeometry.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_horn_lift _ (LashofLocalGermRestriction.index_three Q)

end LashofLocalStandardFaces
