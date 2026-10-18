import Poincare4D.FiniteChildrenCollarAbsorption
import Poincare4D.ActualAttachmentCylinderComparison

/-! Ordinary finite-child attachment is genuinely homeomorphic to attachment
through the actual mapping cylinder of its whole child marking. The parent
is fixed pointwise. No connectivity or homotopy equivalence of either leg
is assumed or inferred. -/
noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 2048
namespace Poincare4D.FiniteChildrenCylinderComparison
open Set Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open FiniteKinkMarkedAttachment (Trace Children childMark parentMark)
variable {ι P:Type*} [Finite ι] [TopologicalSpace P] {count:ι→ℕ}

def freeEnd (sign:∀k,Fin (count k)→Bool):
    C(Trace count,MappingCylinder (FiniteChildrenCollarAbsorption.outerMap sign)):=
  (mappingCylinderProduct (FiniteChildrenCollarAbsorption.outerMap sign)).comp
    ⟨fun a=>(a,1),continuous_id.prodMk continuous_const⟩

abbrev CylinderSpace (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P)):=
  AdjunctionSpace (freeEnd sign) (parentMark f)

instance instTopologicalSpaceCylinderSpace (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P)):
    TopologicalSpace (CylinderSpace sign f):=
  inferInstanceAs (TopologicalSpace (Quot (adjunctionRel (freeEnd sign) (parentMark f))))

def comparison (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P)):
    CylinderSpace sign f≃ₜFiniteKinkMarkedAttachment.Space sign f:=
  ActualAttachmentCylinderComparison.markedAdjunctionHomeomorph (freeEnd sign) (childMark sign)
    (parentMark f) (FiniteChildrenCollarAbsorption.absorption sign)
    (FiniteChildrenCollarAbsorption.absorption_free_end sign)

theorem comparison_children (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P))
    (b:MappingCylinder (FiniteChildrenCollarAbsorption.outerMap sign)):
    comparison sign f (adjunctionCell (freeEnd sign) (parentMark f) b)=
      FiniteKinkMarkedAttachment.childrenInclusion sign f (FiniteChildrenCollarAbsorption.absorption sign b):=
  ActualAttachmentCylinderComparison.markedAdjunctionHomeomorph_cell _ _ _ _ _ b

theorem comparison_parent (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P)) (x:P):
    comparison sign f (adjunctionLower (i:=freeEnd sign) (parentMark f) x)=
      FiniteKinkMarkedAttachment.parentInclusion sign f x:=
  ActualAttachmentCylinderComparison.markedAdjunctionHomeomorph_lower _ _ _ _ _ x

theorem comparison_free_end (sign:∀k,Fin (count k)→Bool)
    (f:∀k,C(FiniteKinkPorts.OuterTorus (count k),P)) (a:Trace count):
    comparison sign f (adjunctionCell (freeEnd sign) (parentMark f) (freeEnd sign a))=
      FiniteKinkMarkedAttachment.childrenInclusion sign f (childMark sign a):=by
  rw [comparison_children]
  exact congrArg (FiniteKinkMarkedAttachment.childrenInclusion sign f)
    (FiniteChildrenCollarAbsorption.absorption_free_end sign a)
end Poincare4D.FiniteChildrenCylinderComparison
