import Submission.P4D.Port436
import Submission.P4D.ClosedRepresentativePasting
import Submission.P4D.FormalDisjointRepresentatives

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


noncomputable section
open Set Topology
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalRebase LashofFormalSpatialGerms LashofFormalTotalOpen
open LashofFormalDisjointRepresentatives

namespace LashofFormalClosedRebase
section General
variable {E M Q T T' A B : Type*} [TopologicalSpace E] [Zero E]
  [TopologicalSpace M] [TopologicalSpace Q] [TopologicalSpace T]
  [TopologicalSpace T'] [TopologicalSpace A] [TopologicalSpace B]

/-- Public composition of existing genuine rebase and pullback reassociation.
It is the existing closed-parameter construction, with no extension premise. -/
def restrictedRepresentative (ξ : Microbundle E M T) (η : Microbundle E Q T')
    (q : C(A,M)) (q' : C(B,M)) (C : Set A) (j : C(C,B))
    (hj : ∀ a, q' (j a) = q a.val)
    (f : C(B,Q)) (R : BundleMapRepresentative (pullback ξ q') η f) :
    BundleMapRepresentative
      (pullback (pullback ξ q) (⟨Subtype.val,continuous_subtype_val⟩ : C(C,A))) η
      (f.comp j) :=
  (rebaseRepresentative ξ η q' (q.comp ⟨Subtype.val,continuous_subtype_val⟩)
    j hj f R).comp
      (pullbackCompositionGermEquiv ξ q ⟨Subtype.val,continuous_subtype_val⟩).toBundleMapRepresentative

end General
variable {E P M : Type*} [TopologicalSpace E] [AddCommGroup E]
  [IsTopologicalAddGroup E] [TopologicalSpace P] [TopologicalSpace M]
  [ChartedSpace E M]

/-- Transport an actual open total-space set through the same ambient tangent
space, even when neither spatial domain contains the other. -/
def liftSet (D N : TopologicalSpace.Opens M)
    (S : Set (FamilyTotal (E := E) P M D)) : Set (FamilyTotal (E := E) P M N) :=
  totalInclusion (E := E) (show N ≤ ⊤ from le_top) ⁻¹'
    (totalInclusion (E := E) (show D ≤ ⊤ from le_top) '' S)

theorem liftSet_open (D N : TopologicalSpace.Opens M)
    {S : Set (FamilyTotal (E := E) P M D)} (hS : IsOpen S) :
    IsOpen (liftSet D N S) :=
  ((totalInclusion_open (show D ≤ ⊤ from le_top)).isOpenMap _ hS).preimage
    (totalInclusion (E := E) (P := P) (show N ≤ ⊤ from le_top)).continuous

theorem liftSet_section (D N : TopologicalSpace.Opens M)
    (S : Set (FamilyTotal (E := E) P M D))
    (hs : ∀ b, (FamilyBundle (E := E) P M D).sectionMap b ∈ S)
    (b : P × N) (hb : b.2.val ∈ D) :
    (FamilyBundle (E := E) P M N).sectionMap b ∈ liftSet D N S := by
  refine ⟨(FamilyBundle (E := E) P M D).sectionMap (b.1,⟨b.2.val,hb⟩),hs _,?_⟩
  rw [totalInclusion_section,totalInclusion_section]
  rfl

/-- The lifted overlap contains precisely the original physical total point. -/
theorem liftSet_iff (D N : TopologicalSpace.Opens M)
    (S : Set (FamilyTotal (E := E) P M D))
    (z : FamilyTotal (E := E) P M N) (hz : z.val.1.2.val ∈ D) :
    z ∈ liftSet D N S ↔ shrink z hz ∈ S := by
  constructor
  · rintro ⟨w,hw,he⟩
    have he' : shrink z hz = w := by
      apply (totalInclusion_open (E := E) (P := P) (show D ≤ ⊤ from le_top)).injective
      exact he.symm
    exact he' ▸ hw
  · intro hs
    exact ⟨shrink z hz,hs,rfl⟩

end LashofFormalClosedRebase
#print axioms LashofFormalClosedRebase.restrictedRepresentative
#print axioms LashofFormalClosedRebase.liftSet
#print axioms LashofFormalClosedRebase.liftSet_open
#print axioms LashofFormalClosedRebase.liftSet_section
#print axioms LashofFormalClosedRebase.liftSet_iff
