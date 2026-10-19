import Poincare4D.FiniteParentTraceHomotopy
import Poincare4D.HomotopicChildAttachment

/-! The actual finite-child attachment is compared with the explicit model
whose child legs are component constants and whose parent legs are the
positive circles of the literal pinched interval. The actual parent projection
and the actual child collar absorption are retained in the endpoint formulas.
This is a homotopy model, not a homeomorphism or a framing comparison. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
namespace Poincare4D.FiniteAttachmentNormalization
open Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteKinkCoreGraph
variable {n : ℕ}

/-- The two normalized legs retain each child index and its positive parent
circle. In particular the disjoint union of children is not made constant. -/
abbrev Model (count : Fin n → ℕ) (childSign : ∀ k, Fin (count k) → Bool) :=
  Span (FiniteChildTraceHomotopy.componentConstants childSign)
    (FiniteParentTraceHomotopy.canonicalMark count)

def pinchedEquiv (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    FiniteKinkParentReplacement.PinchedModel sign count childSign ≃ₕ Model count childSign :=
  (FiniteParentTraceHomotopy.normalizedEquiv sign count childSign).trans
    (HomotopicChildAttachment.traceSpanEquiv childSign
      (FiniteParentTraceHomotopy.canonicalMark count))

theorem pinchedEquiv_child (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (b : FiniteKinkMarkedAttachment.Children childSign) :
    pinchedEquiv sign count childSign
      (cell (FiniteChildrenCollarAbsorption.outerMap childSign)
        (FiniteKinkParentReplacement.pinchedMark sign (FiniteKinkActualChildren.markedParent sign count))
        (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b)) =
      cell (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants childSign) b) := rfl

theorem pinchedEquiv_parent (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (q : PinchedInterval n) :
    pinchedEquiv sign count childSign
      (lower (FiniteChildrenCollarAbsorption.outerMap childSign)
        (FiniteKinkParentReplacement.pinchedMark sign (FiniteKinkActualChildren.markedParent sign count)) q) =
      lower (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count) q := rfl

theorem pinchedEquiv_symm_child (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (b : FiniteKinkMarkedAttachment.Children childSign) :
    (pinchedEquiv sign count childSign).invFun
      (cell (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants childSign) b)) =
      cell (FiniteChildrenCollarAbsorption.outerMap childSign)
        (FiniteKinkParentReplacement.pinchedMark sign (FiniteKinkActualChildren.markedParent sign count))
        (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b) := rfl

theorem pinchedEquiv_symm_parent (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (q : PinchedInterval n) :
    (pinchedEquiv sign count childSign).invFun
      (lower (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count) q) =
      lower (FiniteChildrenCollarAbsorption.outerMap childSign)
        (FiniteKinkParentReplacement.pinchedMark sign (FiniteKinkActualChildren.markedParent sign count)) q := rfl

/-- An actual ordinary attachment, not a replacement defined by the target
model, is the source of this composed homotopy equivalence. -/
def nextEquiv (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    FiniteKinkActualChildren.Next sign count childSign ≃ₕ Model count childSign :=
  (FiniteKinkParentReplacement.nextEquiv sign count childSign).trans
    (pinchedEquiv sign count childSign)

theorem nextEquiv_parent (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (p : FiniteKinkPlumbing.Space sign) :
    nextEquiv sign count childSign (FiniteKinkActualChildren.parentInclusion sign count childSign p) =
      lower (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count) (FiniteKinkParentReplacement.projection sign p) := by
  change pinchedEquiv sign count childSign
    (FiniteKinkParentReplacement.nextEquiv sign count childSign
      (FiniteKinkActualChildren.parentInclusion sign count childSign p)) = _
  rw [FiniteKinkParentReplacement.nextEquiv_parent, pinchedEquiv_parent]

theorem nextEquiv_absorbedChild (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (b : FiniteKinkMarkedAttachment.Children childSign) :
    nextEquiv sign count childSign
      (FiniteKinkMarkedAttachment.childrenInclusion childSign (FiniteKinkActualChildren.attachMap sign count)
        (FiniteChildrenCollarAbsorption.absorption childSign
          (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b))) =
      cell (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants childSign) b) := by
  change pinchedEquiv sign count childSign
    (FiniteKinkParentReplacement.nextEquiv sign count childSign _) = _
  rw [FiniteKinkParentReplacement.nextEquiv_absorbedChild, pinchedEquiv_child]

set_option backward.isDefEq.respectTransparency false in
theorem nextEquiv_symm_parent (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (q : PinchedInterval n) :
    (nextEquiv sign count childSign).invFun
      (lower (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count) q) =
      FiniteKinkActualChildren.parentInclusion sign count childSign (FiniteKinkParentReplacement.inclusion sign q) := by
  change (FiniteKinkParentReplacement.nextEquiv sign count childSign).invFun
    ((pinchedEquiv sign count childSign).invFun _) = _
  rw [pinchedEquiv_symm_parent]
  change FiniteChildrenCylinderComparison.comparison childSign
    (FiniteKinkActualChildren.attachMap sign count)
    ((FiniteKinkParentReplacement.spanEquiv sign (FiniteChildrenCollarAbsorption.outerMap childSign)
      (FiniteKinkActualChildren.markedParent sign count)).invFun _) = _
  rw [FiniteKinkParentReplacement.spanEquiv_symm_parent]
  exact FiniteChildrenCylinderComparison.comparison_parent _ _ _

set_option backward.isDefEq.respectTransparency false in
theorem nextEquiv_symm_child (sign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (b : FiniteKinkMarkedAttachment.Children childSign) :
    (nextEquiv sign count childSign).invFun
      (cell (FiniteChildTraceHomotopy.componentConstants childSign)
        (FiniteParentTraceHomotopy.canonicalMark count)
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants childSign) b)) =
      FiniteKinkMarkedAttachment.childrenInclusion childSign (FiniteKinkActualChildren.attachMap sign count)
        (FiniteChildrenCollarAbsorption.absorption childSign
          (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b)) := by
  change (FiniteKinkParentReplacement.nextEquiv sign count childSign).invFun
    ((pinchedEquiv sign count childSign).invFun _) = _
  rw [pinchedEquiv_symm_child]
  change FiniteChildrenCylinderComparison.comparison childSign
    (FiniteKinkActualChildren.attachMap sign count)
    ((FiniteKinkParentReplacement.spanEquiv sign (FiniteChildrenCollarAbsorption.outerMap childSign)
      (FiniteKinkActualChildren.markedParent sign count)).invFun _) = _
  rw [FiniteKinkParentReplacement.spanEquiv_symm_child]
  exact FiniteChildrenCylinderComparison.comparison_children _ _ _

end Poincare4D.FiniteAttachmentNormalization
