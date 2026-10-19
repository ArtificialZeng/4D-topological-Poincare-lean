import Poincare4D.ParentSDRReplacement
import Poincare4D.SpanParentHomeomorph
import Poincare4D.FiniteKinkCoreRange
import Poincare4D.FiniteKinkIntervalQuotient
import Poincare4D.FiniteKinkChildrenAttachment
import Poincare4D.FiniteChildrenCylinderComparison

/-! The actual finite-kink parent is replaced, inside the actual child span,
by its concrete pinched interval. Both genuine SDRs and the graph homeomorphism
are consumed, rather than supplied as new recognition assumptions. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.FiniteKinkParentReplacement
open Set Topology ContinuousMap
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
open FiniteKinkCoreGraph
variable {n : ℕ}
variable {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]

def coreMark (sign : Fin n → Bool) (f : C(A,FiniteKinkPlumbing.Space sign)) :
    C(A,CoreImage sign) := (FiniteKinkRetraction.strongDeformationRetractActualCore sign).retraction.comp f

def graphMark (sign : Fin n → Bool) (f : C(A,FiniteKinkPlumbing.Space sign)) :
    C(A,graphSet sign) := (strongDeformationRetractGraph sign).retraction.comp (coreMark sign f)

def projection (sign : Fin n → Bool) : C(FiniteKinkPlumbing.Space sign,PinchedInterval n) :=
  ((intervalQuotientHomeomorph sign).symm : C(graphSet sign,PinchedInterval n)).comp
    ((strongDeformationRetractGraph sign).retraction.comp
      (FiniteKinkRetraction.strongDeformationRetractActualCore sign).retraction)

def inclusion (sign : Fin n → Bool) : C(PinchedInterval n,FiniteKinkPlumbing.Space sign) :=
  (ParentSDRAttachment.inclusion (CoreImage sign)).comp
    ((ParentSDRAttachment.inclusion (graphSet sign)).comp
      (intervalQuotientHomeomorph sign : C(PinchedInterval n,graphSet sign)))

def pinchedMark (sign : Fin n → Bool) (f : C(A,FiniteKinkPlumbing.Space sign)) :
    C(A,PinchedInterval n) := (projection sign).comp f

def spanEquiv (sign : Fin n → Bool) (i : C(A,B)) (f : C(A,FiniteKinkPlumbing.Space sign)) :
    Span i f ≃ₕ Span i (pinchedMark sign f) :=
  ((ParentSDRReplacement.spanEquiv
      (FiniteKinkRetraction.strongDeformationRetractActualCore sign) i f).trans
    (ParentSDRReplacement.spanEquiv (strongDeformationRetractGraph sign) i (coreMark sign f))).trans
      (SpanParentHomeomorph.homeomorph i (graphMark sign f)
        (intervalQuotientHomeomorph sign).symm).toHomotopyEquiv

@[simp] theorem spanEquiv_child (sign : Fin n → Bool) (i : C(A,B))
    (f : C(A,FiniteKinkPlumbing.Space sign)) (b : B) :
    spanEquiv sign i f (cell i f (mappingCylinderOriginal i b))=
      cell i (pinchedMark sign f) (mappingCylinderOriginal i b) := rfl

@[simp] theorem spanEquiv_symm_child (sign : Fin n → Bool) (i : C(A,B))
    (f : C(A,FiniteKinkPlumbing.Space sign)) (b : B) :
    (spanEquiv sign i f).invFun (cell i (pinchedMark sign f) (mappingCylinderOriginal i b))=
      cell i f (mappingCylinderOriginal i b) := rfl

@[simp] theorem spanEquiv_parent (sign : Fin n → Bool) (i : C(A,B))
    (f : C(A,FiniteKinkPlumbing.Space sign)) (p : FiniteKinkPlumbing.Space sign) :
    spanEquiv sign i f (lower i f p)=lower i (pinchedMark sign f) (projection sign p) := rfl

@[simp] theorem spanEquiv_symm_parent (sign : Fin n → Bool) (i : C(A,B))
    (f : C(A,FiniteKinkPlumbing.Space sign)) (q : PinchedInterval n) :
    (spanEquiv sign i f).invFun (lower i (pinchedMark sign f) q)=
      lower i f (inclusion sign q) := rfl

abbrev PinchedModel (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :=
  Span (FiniteChildrenCollarAbsorption.outerMap childSign)
    (pinchedMark parentSign (FiniteKinkActualChildren.markedParent parentSign count))

/-- The genuine ordinary finite-child attachment has this explicit pinched
parent homotopy model. Its actual collar absorption is part of the comparison. -/
def nextEquiv (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) :
    FiniteKinkActualChildren.Next parentSign count childSign ≃ₕ
      PinchedModel parentSign count childSign :=
  (FiniteChildrenCylinderComparison.comparison childSign
      (FiniteKinkActualChildren.attachMap parentSign count)).symm.toHomotopyEquiv.trans
    (spanEquiv parentSign (FiniteChildrenCollarAbsorption.outerMap childSign)
      (FiniteKinkActualChildren.markedParent parentSign count))

set_option backward.isDefEq.respectTransparency false in
theorem nextEquiv_parent (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (p : FiniteKinkPlumbing.Space parentSign) :
    nextEquiv parentSign count childSign
        (FiniteKinkActualChildren.parentInclusion parentSign count childSign p)=
      lower (FiniteChildrenCollarAbsorption.outerMap childSign)
        (pinchedMark parentSign (FiniteKinkActualChildren.markedParent parentSign count))
        (projection parentSign p) := by
  change nextEquiv parentSign count childSign
    (FiniteKinkMarkedAttachment.parentInclusion childSign
      (FiniteKinkActualChildren.attachMap parentSign count) p)=_
  rw [← FiniteChildrenCylinderComparison.comparison_parent]
  change spanEquiv parentSign (FiniteChildrenCollarAbsorption.outerMap childSign)
    (FiniteKinkActualChildren.markedParent parentSign count)
    ((FiniteChildrenCylinderComparison.comparison childSign
        (FiniteKinkActualChildren.attachMap parentSign count)).symm
      ((FiniteChildrenCylinderComparison.comparison childSign
        (FiniteKinkActualChildren.attachMap parentSign count))
        (lower (FiniteChildrenCollarAbsorption.outerMap childSign)
          (FiniteKinkActualChildren.markedParent parentSign count) p)))=_
  rw [Homeomorph.symm_apply_apply]
  exact spanEquiv_parent _ _ _ _

set_option backward.isDefEq.respectTransparency false in
/-- On the child retained by the actual collar absorption, the comparison
keeps the precise original B-coordinate. No identity on the unabsorbed collar
of the ordinary attachment is asserted. -/
theorem nextEquiv_absorbedChild (parentSign : Fin n → Bool) (count : Fin n → ℕ)
    (childSign : ∀ k, Fin (count k) → Bool) (b : FiniteKinkMarkedAttachment.Children childSign) :
    nextEquiv parentSign count childSign
      (FiniteKinkMarkedAttachment.childrenInclusion childSign
        (FiniteKinkActualChildren.attachMap parentSign count)
        (FiniteChildrenCollarAbsorption.absorption childSign
          (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b)))=
      cell (FiniteChildrenCollarAbsorption.outerMap childSign)
        (pinchedMark parentSign (FiniteKinkActualChildren.markedParent parentSign count))
        (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b) := by
  rw [← FiniteChildrenCylinderComparison.comparison_children]
  change spanEquiv parentSign (FiniteChildrenCollarAbsorption.outerMap childSign)
    (FiniteKinkActualChildren.markedParent parentSign count)
    ((FiniteChildrenCylinderComparison.comparison childSign
        (FiniteKinkActualChildren.attachMap parentSign count)).symm
      ((FiniteChildrenCylinderComparison.comparison childSign
        (FiniteKinkActualChildren.attachMap parentSign count))
        (cell (FiniteChildrenCollarAbsorption.outerMap childSign)
          (FiniteKinkActualChildren.markedParent parentSign count)
          (mappingCylinderOriginal (FiniteChildrenCollarAbsorption.outerMap childSign) b))))=_
  rw [Homeomorph.symm_apply_apply]
  exact spanEquiv_child _ _ _ _

end Poincare4D.FiniteKinkParentReplacement
