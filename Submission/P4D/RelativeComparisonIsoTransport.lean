import Submission.P4D.Port436
import Submission.P4D.RelativeComparisonContract

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Transport the original strict relative comparison across four actual
simplicial isomorphisms. No Kan or fibration assumptions are introduced.
The given full attaching homotopy is recovered literally, not merely up to
another homotopy. Consumer: original-manifold chart handle comparison. -/
noncomputable section
set_option autoImplicit false
open CategoryTheory

namespace LashofRelativeComparisonIsoTransport
universe u

variable {A₁ A₂ B₁ B₂ A₁' A₂' B₁' B₂' : SSet.{u}}

/-- The inverse square follows from the supplied forward square and actual
isomorphism laws. This helper introduces no inverse-compatibility assumption. -/
theorem inverse_square {A B A' B' : SSet.{u}} (a : A ≅ A') (b : B ≅ B')
    (f : A ⟶ B) (f' : A' ⟶ B') (sq : f ≫ b.hom = a.hom ≫ f') :
    a.inv ≫ f = f' ≫ b.inv := by
  have h : a.inv ≫ f ≫ b.hom = f' := by
    rw [sq, Iso.inv_hom_id_assoc]
  calc
    a.inv ≫ f = (a.inv ≫ f ≫ b.hom) ≫ b.inv := by simp
    _ = f' ≫ b.inv := by rw [h]

/-- Full prescribed relative data transport. The primed comparison is
instantiated by actual proved model-handle theorems in the geometric consumer. -/
theorem transport
    (p : A₁ ⟶ A₂) (q : B₁ ⟶ B₂) (d₁ : A₁ ⟶ B₁) (d₂ : A₂ ⟶ B₂)
    (p' : A₁' ⟶ A₂') (q' : B₁' ⟶ B₂') (d₁' : A₁' ⟶ B₁') (d₂' : A₂' ⟶ B₂')
    (a₁ : A₁ ≅ A₁') (a₂ : A₂ ≅ A₂') (b₁ : B₁ ≅ B₁') (b₂ : B₂ ≅ B₂')
    (sqP : p ≫ a₂.hom = a₁.hom ≫ p')
    (sqQ : q ≫ b₂.hom = b₁.hom ≫ q')
    (sqD₁ : d₁ ≫ b₁.hom = a₁.hom ≫ d₁')
    (sqD₂ : d₂ ≫ b₂.hom = a₂.hom ≫ d₂')
    (comparison' : StrictRelativeComparison p' q' d₁' d₂') :
    StrictRelativeComparison p q d₁ d₂ := by
  intro K f₂ φ₁ h₂
  let f₂' := f₂ ≫ a₂.hom
  let φ₁' := φ₁ ≫ b₁.hom
  let h₂' : SSet.Homotopy (f₂' ≫ d₂') (φ₁' ≫ q') := {
    h := h₂.h ≫ b₂.hom
    h₀ := by
      rw [← Category.assoc,h₂.h₀]
      change (f₂ ≫ d₂) ≫ b₂.hom = (f₂ ≫ a₂.hom) ≫ d₂'
      simpa only [Category.assoc] using congrArg (fun t => f₂ ≫ t) sqD₂
    h₁ := by
      rw [← Category.assoc,h₂.h₁]
      change (φ₁ ≫ q) ≫ b₂.hom = (φ₁ ≫ b₁.hom) ≫ q'
      simpa only [Category.assoc] using congrArg (fun t => φ₁ ≫ t) sqQ
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  obtain ⟨f₁',hf₁',h₁',hh₁'⟩ := comparison' K f₂' φ₁' h₂'
  have invP := inverse_square a₁ a₂ p p' sqP
  have invQ := inverse_square b₁ b₂ q q' sqQ
  have invD₁ := inverse_square a₁ b₁ d₁ d₁' sqD₁
  let f₁ := f₁' ≫ a₁.inv
  have hf₁ : f₁ ≫ p = f₂ := by
    change (f₁' ≫ a₁.inv) ≫ p = f₂
    rw [Category.assoc,invP,← Category.assoc,hf₁']
    simp only [f₂',Category.assoc,Iso.hom_inv_id,Category.comp_id]
  let h₁ : SSet.Homotopy (f₁ ≫ d₁) φ₁ := {
    h := h₁'.h ≫ b₁.inv
    h₀ := by
      rw [← Category.assoc,h₁'.h₀]
      change (f₁' ≫ d₁') ≫ b₁.inv = (f₁' ≫ a₁.inv) ≫ d₁
      simp only [Category.assoc,invD₁]
    h₁ := by
      rw [← Category.assoc,h₁'.h₁]
      change φ₁' ≫ b₁.inv = φ₁
      simp only [φ₁',Category.assoc,Iso.hom_inv_id,Category.comp_id]
    rel := by
      ext n x
      exact (show False from x.1.property).elim }
  refine ⟨f₁,hf₁,h₁,?_⟩
  change (h₁'.h ≫ b₁.inv) ≫ q = h₂.h
  rw [Category.assoc,invQ,← Category.assoc,hh₁']
  change (h₂.h ≫ b₂.hom) ≫ b₂.inv = h₂.h
  simp only [Category.assoc,Iso.hom_inv_id,Category.comp_id]

end LashofRelativeComparisonIsoTransport
#print axioms LashofRelativeComparisonIsoTransport.inverse_square
#print axioms LashofRelativeComparisonIsoTransport.transport
