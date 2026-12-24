import Submission.P4D.Port436
import Submission.P4D.FormalGermSSet

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Model independence of the actual physical formal germs. Both atlases are
valid inputs, but no coordinate map or formal comparison is assumed. The
ambient pairs, original topology, representative domains and values remain
unchanged. Lashof Aarhus notes pp.292–300; consumer: comparison on p.306. -/
noncomputable section
set_option autoImplicit false
open Set Topology CategoryTheory
open scoped ContinuousMap
open PunctureSmoothing PunctureSmoothing.Microbundle
open LashofFormalSpatialGerms

namespace LashofFormalModelIndependence

variable {E E' : Type*} [TopologicalSpace E] [AddCommGroup E] [IsTopologicalAddGroup E]
  [TopologicalSpace E'] [AddCommGroup E'] [IsTopologicalAddGroup E']
  {P P' M Q : Type*} [TopologicalSpace P] [TopologicalSpace P']
  [TopologicalSpace M] [TopologicalSpace Q]
  [ChartedSpace E M] [ChartedSpace E Q] [ChartedSpace E' M] [ChartedSpace E' Q]
  {X K : Set M}

/-- Kernel-checked identity on the SAME physical pullback total space. -/
def familyTotalIdentity (U : TopologicalSpace.Opens M) :
    FamilyTotal (E := E) P M U ≃ₜ FamilyTotal (E := E') P M U :=
  Homeomorph.refl _

/-- Copy the actual physical data; only the tangent chart existence proofs
change. In particular no target map or spatial coordinate map is applied. -/
def changeRepresentative (F : FormalRepresentative (E := E) P M Q X) :
    FormalRepresentative (E := E') P M Q X where
  domain := F.domain
  contains := F.contains
  base := F.base
  map := {
    source := F.map.source
    open_source := F.map.open_source
    section_mem_source := F.map.section_mem_source
    toFun := F.map.toFun
    continuousOn_toFun := F.map.continuousOn_toFun
    map_section := F.map.map_section
    projection_eq := F.map.projection_eq
    fibre_injective := F.map.fibre_injective }

@[simp] theorem changeRepresentative_domain (F : FormalRepresentative (E := E) P M Q X) :
    (changeRepresentative (E' := E') F).domain = F.domain := rfl

@[simp] theorem changeRepresentative_base (F : FormalRepresentative (E := E) P M Q X) :
    (changeRepresentative (E' := E') F).base = F.base := rfl

@[simp] theorem changeRepresentative_source (F : FormalRepresentative (E := E) P M Q X) :
    (changeRepresentative (E' := E') F).map.source = F.map.source := rfl

@[simp] theorem changeRepresentative_apply (F : FormalRepresentative (E := E) P M Q X)
    (z : FamilyTotal (E := E') P M F.domain) :
    (changeRepresentative (E' := E') F).map.toFun z = F.map.toFun z := rfl

theorem changeRepresentative_agrees
    {F G : FormalRepresentative (E := E) P M Q X} (h : UniformlyAgree F G) :
    UniformlyAgree (changeRepresentative (E' := E') F)
      (changeRepresentative (E' := E') G) := h

@[simp] theorem changeRepresentative_symm (F : FormalRepresentative (E := E) P M Q X) :
    changeRepresentative (E' := E) (changeRepresentative (E' := E') F) = F := rfl

@[simp] theorem changeRepresentative_restrict (hXK : X ⊆ K)
    (F : FormalRepresentative (E := E) P M Q K) :
    changeRepresentative (E' := E') (restrictRepresentative hXK F) =
      restrictRepresentative hXK (changeRepresentative (E' := E') F) := rfl

@[simp] theorem changeRepresentative_reparam (F : FormalRepresentative (E := E) P M Q X)
    (a : C(P',P)) :
    changeRepresentative (E' := E') (F.reparam a) =
      (changeRepresentative (E' := E') F).reparam a := rfl

/-- Actual quotient map, respecting uniform whole-section agreement. -/
def changeGerm (F : FormalGerm (E := E) P M Q X) : FormalGerm (E := E') P M Q X :=
  Quotient.map (changeRepresentative (E' := E'))
    (fun _ _ h => changeRepresentative_agrees h) F

@[simp] theorem changeGerm_germ (F : FormalRepresentative (E := E) P M Q X) :
    changeGerm (E' := E') (germ F) = germ (changeRepresentative (E' := E') F) := rfl

@[simp] theorem changeGerm_symm (F : FormalGerm (E := E) P M Q X) :
    changeGerm (E' := E) (changeGerm (E' := E') F) = F := by
  induction F using Quotient.inductionOn with
  | h F => rfl

theorem changeGerm_restrict (hXK : X ⊆ K) (F : FormalGerm (E := E) P M Q K) :
    changeGerm (E' := E') (restrict hXK F) =
      restrict hXK (changeGerm (E' := E') F) := by
  induction F using Quotient.inductionOn with
  | h F => rfl

theorem changeGerm_reparam (F : FormalGerm (E := E) P M Q X) (a : C(P',P)) :
    changeGerm (E' := E') (reparam F a) = reparam (changeGerm (E' := E') F) a := by
  induction F using Quotient.inductionOn with
  | h F => rfl

def changeMap (X : Set M) :
    LashofFormalGermSSet.formal (E := E) M Q X ⟶
      LashofFormalGermSSet.formal (E := E') M Q X where
  app _ := ↾fun F => changeGerm F
  naturality _ _ a := by
    ext F
    exact changeGerm_reparam F (LashofRegularGermSSet.parameterMap a.unop)

/-- Actual inverse maps of the original simplicial sets, including degeneracies. -/
def modelIso (X : Set M) :
    LashofFormalGermSSet.formal (E := E) M Q X ≅
      LashofFormalGermSSet.formal (E := E') M Q X where
  hom := changeMap X
  inv := changeMap X
  hom_inv_id := by
    ext n F
    exact changeGerm_symm F
  inv_hom_id := by
    ext n F
    exact changeGerm_symm F

theorem restriction_square (hXK : X ⊆ K) :
    LashofFormalGermSSet.restriction (E := E) (Q := Q) hXK ≫
        (modelIso (E := E) (E' := E') (Q := Q) X).hom =
      (modelIso (E := E) (E' := E') (Q := Q) K).hom ≫
        LashofFormalGermSSet.restriction (E := E') (Q := Q) hXK := by
  ext n F
  exact changeGerm_restrict hXK F

end LashofFormalModelIndependence
#print axioms LashofFormalModelIndependence.familyTotalIdentity
#print axioms LashofFormalModelIndependence.changeRepresentative
#print axioms LashofFormalModelIndependence.changeRepresentative_domain
#print axioms LashofFormalModelIndependence.changeRepresentative_base
#print axioms LashofFormalModelIndependence.changeRepresentative_source
#print axioms LashofFormalModelIndependence.changeRepresentative_apply
#print axioms LashofFormalModelIndependence.changeRepresentative_agrees
#print axioms LashofFormalModelIndependence.changeRepresentative_symm
#print axioms LashofFormalModelIndependence.changeRepresentative_restrict
#print axioms LashofFormalModelIndependence.changeRepresentative_reparam
#print axioms LashofFormalModelIndependence.changeGerm
#print axioms LashofFormalModelIndependence.changeGerm_germ
#print axioms LashofFormalModelIndependence.changeGerm_symm
#print axioms LashofFormalModelIndependence.changeGerm_restrict
#print axioms LashofFormalModelIndependence.changeGerm_reparam
#print axioms LashofFormalModelIndependence.changeMap
#print axioms LashofFormalModelIndependence.modelIso
#print axioms LashofFormalModelIndependence.restriction_square
