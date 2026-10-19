import Poincare4D.FiniteChildTraceHomotopy
import Poincare4D.HomotopicParentAttachment

/-! Changing the child leg through an actual joint homotopy. This follows by
reversing the genuine double mapping cylinder, changing its parent leg, and
reversing back. Both original spaces are kept pointwise by the two maps. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.HomotopicChildAttachment
open Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
variable {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]

/-- No homotopy equivalence or embedding assumption on either attaching leg. -/
def spanEquiv {i0 i1 : C(A,B)} (H : i0.Homotopy i1) (f : C(A,P)) :
    Span i0 f ≃ₕ Span i1 f :=
  (flipHomeomorph i0 f).toHomotopyEquiv.trans
    ((HomotopicParentAttachment.spanEquiv f H).trans (flipHomeomorph i1 f).symm.toHomotopyEquiv)

theorem spanEquiv_child {i0 i1 : C(A,B)} (H : i0.Homotopy i1) (f : C(A,P)) (b : B) :
    spanEquiv H f (cell i0 f (mappingCylinderOriginal i0 b)) =
      cell i1 f (mappingCylinderOriginal i1 b) := rfl

theorem spanEquiv_parent {i0 i1 : C(A,B)} (H : i0.Homotopy i1) (f : C(A,P)) (p : P) :
    spanEquiv H f (lower i0 f p) = lower i1 f p := rfl

theorem spanEquiv_symm_child {i0 i1 : C(A,B)} (H : i0.Homotopy i1) (f : C(A,P)) (b : B) :
    (spanEquiv H f).invFun (cell i1 f (mappingCylinderOriginal i1 b)) =
      cell i0 f (mappingCylinderOriginal i0 b) := rfl

theorem spanEquiv_symm_parent {i0 i1 : C(A,B)} (H : i0.Homotopy i1) (f : C(A,P)) (p : P) :
    (spanEquiv H f).invFun (lower i1 f p) = lower i0 f p := rfl



variable {ι : Type*} {count : ι → ℕ}

/-- The actual full family child marking is replaced by its proved component
constants, keeping the parent map entirely arbitrary. -/
def traceSpanEquiv (sign : ∀ k, Fin (count k) → Bool)
    (f : C(FiniteKinkMarkedAttachment.Trace count,P)) :
    Span (FiniteChildrenCollarAbsorption.outerMap sign) f ≃ₕ
      Span (FiniteChildTraceHomotopy.componentConstants sign) f :=
  spanEquiv (FiniteChildTraceHomotopy.traceHomotopy sign) f

theorem traceSpanEquiv_child (sign : ∀ k, Fin (count k) → Bool)
    (f : C(FiniteKinkMarkedAttachment.Trace count,P)) (b : FiniteKinkMarkedAttachment.Children sign) :
    traceSpanEquiv sign f (cell (FiniteChildrenCollarAbsorption.outerMap sign) f
      (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap sign) b)) =
      cell (FiniteChildTraceHomotopy.componentConstants sign) f
        (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants sign) b) := rfl

theorem traceSpanEquiv_parent (sign : ∀ k, Fin (count k) → Bool)
    (f : C(FiniteKinkMarkedAttachment.Trace count,P)) (p : P) :
    traceSpanEquiv sign f (lower (FiniteChildrenCollarAbsorption.outerMap sign) f p) =
      lower (FiniteChildTraceHomotopy.componentConstants sign) f p := rfl

theorem traceSpanEquiv_symm_child (sign : ∀ k, Fin (count k) → Bool)
    (f : C(FiniteKinkMarkedAttachment.Trace count,P)) (b : FiniteKinkMarkedAttachment.Children sign) :
    (traceSpanEquiv sign f).invFun (cell (FiniteChildTraceHomotopy.componentConstants sign) f
      (mappingCylinderOriginal (FiniteChildTraceHomotopy.componentConstants sign) b)) =
      cell (FiniteChildrenCollarAbsorption.outerMap sign) f
        (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap sign) b) := rfl

theorem traceSpanEquiv_symm_parent (sign : ∀ k, Fin (count k) → Bool)
    (f : C(FiniteKinkMarkedAttachment.Trace count,P)) (p : P) :
    (traceSpanEquiv sign f).invFun (lower (FiniteChildTraceHomotopy.componentConstants sign) f p) =
      lower (FiniteChildrenCollarAbsorption.outerMap sign) f p := rfl

end Poincare4D.HomotopicChildAttachment
