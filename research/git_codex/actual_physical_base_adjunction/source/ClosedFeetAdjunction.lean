import ActualHalfhandlePhysicalTracePair

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace

namespace Poincare4D.ActualPhysicalBaseAdjunction.ClosedFeet

variable {X Z : Type*} [TopologicalSpace X] [TopologicalSpace Z]
variable (S : Set X) (f : Z → X) (feet : Set Z)

/-- Old physical points and entire base labels, before any identification. -/
abbrev Source := S ⊕ Z

/-- Comparison with the actual physical ambient space. -/
def comparison : Source S (Z:=Z) → X := Sum.elim Subtype.val f

/-- Only an actual foot is identified with its actual old point. In particular
this relation is not defined to be the kernel of the comparison. -/
def relation (x y : Source S (Z:=Z)) : Prop :=
  ∃ (a : S) (z : Z), z ∈ feet ∧ a.val = f z ∧ x = Sum.inl a ∧ y = Sum.inr z

def setoid : Setoid (Source S (Z:=Z)) := Relation.EqvGen.setoid (relation S f feet)

/-- A genuine foot identification preserves the actual physical value. -/
theorem relation_comparison_eq {x y : Source S (Z:=Z)} (h : relation S f feet x y) :
    comparison S f x = comparison S f y := by
  rcases h with ⟨a,z,_,ha,rfl,rfl⟩
  exact ha

/-- An injective base family with precisely its two feet in the old trace has
exactly the independently specified geometric identifications. -/
theorem eqvGen_iff (hf : Injective f) (hfeet : ∀ z, f z ∈ S ↔ z ∈ feet)
    (x y : Source S (Z:=Z)) :
    Relation.EqvGen (relation S f feet) x y ↔ comparison S f x = comparison S f y := by
  constructor
  · intro h
    induction h with
    | rel x y h => exact relation_comparison_eq S f feet h
    | refl x => rfl
    | symm x y _ ih => exact ih.symm
    | trans x y z _ _ ih₁ ih₂ => exact ih₁.trans ih₂
  · intro h
    cases x with
    | inl a =>
      cases y with
      | inl b =>
        have hab : a=b := Subtype.ext h
        subst b
        exact Relation.EqvGen.refl _
      | inr z =>
        have haz : a.val = f z := h
        have hz : f z ∈ S := haz ▸ a.property
        exact Relation.EqvGen.rel _ _ ⟨a,z,(hfeet z).mp hz,h,rfl,rfl⟩
    | inr z =>
      cases y with
      | inl a =>
        have haz : a.val = f z := h.symm
        have hz : f z ∈ S := haz ▸ a.property
        exact Relation.EqvGen.symm _ _
          (Relation.EqvGen.rel _ _ ⟨a,z,(hfeet z).mp hz,h.symm,rfl,rfl⟩)
      | inr w =>
        have hzw := hf h
        subst w
        exact Relation.EqvGen.refl _

/-- Compact base families and the closed old trace give a CLOSED comparison;
no invalid restriction theorem for arbitrary quotient maps is used. -/
theorem isClosedMap_comparison [T2Space X] [CompactSpace Z]
    (hS : IsClosed S) (hf : Continuous f) : IsClosedMap (comparison S f) :=
  hS.isClosedMap_subtype_val.sumElim hf.isClosedMap

theorem continuous_comparison (hf : Continuous f) : Continuous (comparison S f) :=
  continuous_subtype_val.sumElim hf

/-- Actual geometric base gluing is homeomorphic to the actual comparison
range, with the quotient topology, using its proved CLOSED comparison map. -/
def homeomorph [T2Space X] [CompactSpace Z] (hS : IsClosed S)
    (hcont : Continuous f) (hinj : Injective f) (hfeet : ∀ z, f z ∈ S ↔ z ∈ feet) :
    Quotient (setoid S f feet) ≃ₜ range (comparison S f) :=
  (Homeomorph.Quotient.congrRight (eqvGen_iff S f feet hinj hfeet)).trans
    (Homeomorph.quotientKerEquivRange
      ((isClosedMap_comparison S f hS hcont).isStrictMap (continuous_comparison S f hcont)))

@[simp] theorem homeomorph_mk_val [T2Space X] [CompactSpace Z] (hS : IsClosed S)
    (hcont : Continuous f) (hinj : Injective f) (hfeet : ∀ z, f z ∈ S ↔ z ∈ feet)
    (x : Source S (Z:=Z)) :
    (homeomorph S f feet hS hcont hinj hfeet (Quotient.mk _ x)).val = comparison S f x := rfl

end Poincare4D.ActualPhysicalBaseAdjunction.ClosedFeet
