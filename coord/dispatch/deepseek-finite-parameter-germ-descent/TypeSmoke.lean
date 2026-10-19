import RegularFamilyGerms
import FiniteGermAgreement
import FiniteParameterFamilyPasting

/-! Specification smoke only. The three propositions below are expressions,
not proved theorems, axioms, or promised extension certificates. -/
set_option autoImplicit false
open Set Topology
open scoped ContinuousMap
open LashofHandleContract (RegularFamily AgreeNear)
open LashofRegularGerms

namespace DS052Specification

variable {P M Q ι : Type*} [TopologicalSpace P]
  [TopologicalSpace M] [TopologicalSpace Q] [Finite ι] {X : Set M}

def overlapLeft (S T : Set P) : C(↥(S ∩ T), S) :=
  ⟨fun p => ⟨p.val, p.property.1⟩,
    continuous_subtype_val.subtype_mk _⟩

def overlapRight (S T : Set P) : C(↥(S ∩ T), T) :=
  ⟨fun p => ⟨p.val, p.property.2⟩,
    continuous_subtype_val.subtype_mk _⟩

variable (S : ι → Set P)

-- Main target: no literal overlap equality is assumed.
#check (∀ (_hclosed : ∀ i, IsClosed (S i))
    (_hcover : ∀ p, ∃ i, p ∈ S i)
    (r : ∀ i, Representative (S i) M Q X),
    (∀ i j,
      germ ((r i).reparam (overlapLeft (S i) (S j))) =
      germ ((r j).reparam (overlapRight (S i) (S j)))) →
    ∃ (U : TopologicalSpace.Opens M) (_hXU : X ⊆ U)
      (hUi : ∀ i, U ≤ (r i).domain)
      (F : RegularFamily P U Q),
      ∀ i (p : S i) (x : U),
        F.eval (p.val, x) =
          (r i).family.eval (p, ⟨x.val, hUi i x.property⟩) : Prop)

-- Direct quotient consumer: choose representatives and discharge their seams.
#check (∀ (_hclosed : ∀ i, IsClosed (S i))
    (_hcover : ∀ p, ∃ i, p ∈ S i)
    (g : ∀ i, Germ (S i) M Q X),
    (∀ i j,
      reparam (g i) (overlapLeft (S i) (S j)) =
      reparam (g j) (overlapRight (S i) (S j))) →
    ∃ R : Representative P M Q X,
      ∀ i, reparam (germ R) (parameterInclusion (S i)) = g i : Prop)

-- Preserve the whole prescribed parameter trace on the SAME final U.
-- B need not be closed for equality; the actual boundary consumer is closed.
#check (∀ (_hclosed : ∀ i, IsClosed (S i))
    (_hcover : ∀ p, ∃ i, p ∈ S i)
    (r : ∀ i, Representative (S i) M Q X)
    (B : Set P) (rB : Representative B M Q X),
    (∀ i j,
      germ ((r i).reparam (overlapLeft (S i) (S j))) =
      germ ((r j).reparam (overlapRight (S i) (S j)))) →
    (∀ i,
      germ ((r i).reparam (overlapLeft (S i) B)) =
      germ (rB.reparam (overlapRight (S i) B))) →
    ∃ (U : TopologicalSpace.Opens M) (_hXU : X ⊆ U)
      (hUi : ∀ i, U ≤ (r i).domain) (hUB : U ≤ rB.domain)
      (F : RegularFamily P U Q),
      (∀ i (p : S i) (x : U),
        F.eval (p.val, x) =
          (r i).family.eval (p, ⟨x.val, hUi i x.property⟩)) ∧
      (∀ (p : B) (x : U),
        F.eval (p.val, x) = rB.family.eval (p, ⟨x.val, hUB x.property⟩)) : Prop)

#check exists_common_neighborhood_of_eq
#check exists_representative
#check germ_eq_iff
#check LashofFiniteParameterPasting.exists_paste_finite
#check LashofFiniteParameterPasting.exists_paste_on_union
#check agreeNear_of_finite_parameter_cover

end DS052Specification
