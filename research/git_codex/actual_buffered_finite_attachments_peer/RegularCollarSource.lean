import ActualNativeSlabProductsSupplier
import DifferentialGeometry.Topology.Attachment.Union

noncomputable section
set_option autoImplicit false
open Set Function Topology

namespace Poincare4D.RegularCollarAttachment
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {X : Type} [TopologicalSpace X] (g : X→ℝ) (a b : ℝ)

abbrev level := {x : X // g x=a}
abbrev times := {t : ℝ // t∈Icc a b}
abbrev collar := level g a × times a b

def face (hab : a≤b) : level g a→collar g a b :=
  fun q => (q,⟨a,le_rfl,hab⟩)
def attaching : level g a→SublevelSpace g a := fun q => ⟨q.val,q.property.le⟩
abbrev source (hab : a≤b) := AdjunctionSpace (face g a b hab) (attaching g a)

/-- The entire product collar and its real energy coordinate. Face identity is
an explicit proved condition on the supplied realization, not a chart convention. -/
structure ProductCollar (hab : a≤b) where
  homeo : collar g a b≃ₜ{x : X // g x∈Icc a b}
  face_value : ∀ q, (homeo (face g a b hab q)).val=q.val
  level_value : ∀ q, g (homeo q).val=q.2.val

/-- Actual source provenance, defined using original lower and product-level
points before any desired whole-source realization is chosen. -/
def sourceTrace (hab : a≤b) (Q : Set X) : Set (source g a b hab) :=
  adjunctionLower (attaching g a) '' {x | x.val∈Q} ∪
    adjunctionCell (face g a b hab) (attaching g a) '' {q | q.1.val∈Q}

/-- A proved realization of the literal source with the full product collar. -/
structure CollarAttachment (hab : a≤b) (C : ProductCollar g a b hab) where
  homeo : source g a b hab≃ₜSublevelSpace g b
  lower_value : ∀x, (homeo (adjunctionLower (attaching g a) x)).val=x.val
  collar_value : ∀q, (homeo (adjunctionCell (face g a b hab) (attaching g a) q)).val=
    (C.homeo q).val

end Poincare4D.RegularCollarAttachment
