import Submission.P4D.Port436
import Submission.P4D.NeighborhoodHandleLifting
import Submission.P4D.RegularFamilyGerms
import Submission.P4D.HornHandleTransport

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Actual local germ restriction lifting. Representatives may have arbitrary
open source domains; their existence is obtained from the actual quotient.
The final four local results retain no expected filler premise. -/
noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms LashofSimplexHornPair

namespace LashofLocalGermRestriction

variable {P M Q : Type*} [TopologicalSpace P] [TopologicalSpace M]
  [TopologicalSpace Q] {X K : Set M}

def restrictRepresentative (hXK : X ⊆ K) (f : Representative P M Q K) :
    Representative P M Q X := ⟨f.domain,hXK.trans f.contains,f.family⟩

theorem restrict_agrees (hXK : X ⊆ K) {f g : Representative P M Q K}
    (h : AgreeNear K f.family.eval g.family.eval) :
    AgreeNear X (restrictRepresentative hXK f).family.eval
      (restrictRepresentative hXK g).family.eval := by
  obtain ⟨V,hKV,hVf,hVg,he⟩ := h
  exact ⟨V,hXK.trans hKV,hVf,hVg,he⟩

def restrict (hXK : X ⊆ K) (f : Germ P M Q K) : Germ P M Q X :=
  Quotient.map (restrictRepresentative hXK) (fun _ _ h => restrict_agrees hXK h) f

@[simp] theorem restrict_germ (hXK : X ⊆ K) (f : Representative P M Q K) :
    restrict hXK (germ f) = germ (restrictRepresentative hXK f) := rfl

def hornInclusion (m : ℕ) (i : Fin (m+2)) : C(horn m i,Simplex m) :=
  ⟨Subtype.val,continuous_subtype_val⟩

/-- This states a genuine quotient lifting property with the prescribed
simplex germ on X and every original horn germ on K. -/
def HornRestrictionLifting (M Q : Type*) [TopologicalSpace M] [TopologicalSpace Q]
    (K X : Set M) (hXK : X ⊆ K) : Prop :=
  ∀ (m : ℕ) (i : Fin (m+2)) (f : Germ (horn m i) M Q K)
    (g : Germ (Simplex m) M Q X),
    restrict hXK f = reparam g (hornInclusion m i) →
    ∃ F : Germ (Simplex m) M Q K,
      reparam F (hornInclusion m i) = f ∧ restrict hXK F = g

theorem of_neighborhood_lift (hXK : X ⊆ K)
    (hlift : LashofNeighborhoodLiftTransport.NeighborhoodLiftOn M Q K X) :
    HornRestrictionLifting M Q K X hXK := by
  intro m i f g hfg
  obtain ⟨fr,rfl⟩ := exists_representative f
  obtain ⟨gr,rfl⟩ := exists_representative g
  have ha : AgreeNear X fr.family.eval
      (gr.family.along (hornInclusion m i)) :=
    (germ_eq_iff (restrictRepresentative hXK fr)
      (gr.reparam (hornInclusion m i))).mp hfg
  obtain ⟨N,hKN,hNV,F,hfront,hgerm⟩ :=
    LashofHornHandleTransport.exists_horn_extension m i fr.domain gr.domain K X
      (hlift fr.domain fr.contains m gr.domain) fr.family gr.family ha
  refine ⟨germ (ofFamily N hKN F), ?_, ?_⟩
  · exact (germ_eq_iff _ _).mpr ⟨N,hKN,le_rfl,hNV,hfront⟩
  · exact (germ_eq_iff _ _).mpr hgerm

theorem index_zero (Q : Type*) [TopologicalSpace Q] :
    HornRestrictionLifting LashofZeroHandle.Space Q LashofZeroHandle.core
      LashofZeroHandle.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_neighborhood_lift _ (LashofNeighborhoodHandles.index_zero Q)

theorem index_one (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornRestrictionLifting Poincare4D.Euclidean4 Q LashofHandleContract.handleCore
      LashofHandleContract.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_neighborhood_lift _ (LashofNeighborhoodHandles.index_one Q)

theorem index_two (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornRestrictionLifting LashofTwoHandleGeometry.Space Q LashofTwoHandleGeometry.core
      LashofTwoHandleGeometry.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_neighborhood_lift _ (LashofNeighborhoodHandles.index_two Q)

theorem index_three (Q : Type*) [TopologicalSpace Q] [T2Space Q] :
    HornRestrictionLifting LashofThreeHandleGeometry.Space Q LashofThreeHandleGeometry.core
      LashofThreeHandleGeometry.attaching (fun _ hx => ⟨hx.1.le,hx.2⟩) :=
  of_neighborhood_lift _ (LashofNeighborhoodHandles.index_three Q)

end LashofLocalGermRestriction
