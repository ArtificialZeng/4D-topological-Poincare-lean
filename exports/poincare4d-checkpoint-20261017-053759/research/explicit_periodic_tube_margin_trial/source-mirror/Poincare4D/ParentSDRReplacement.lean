import Poincare4D.ParentSDRAttachment
import Poincare4D.HomotopicParentAttachment

/-! Actual parent replacement by a strong deformation retract, with no
restriction that the original attaching map already lands in the retract. -/
noncomputable section
set_option autoImplicit false
namespace Poincare4D.ParentSDRReplacement
open Set Topology ContinuousMap
open DifferentialGeometry.Topology.Homotopy
open DifferentialGeometry.Topology MappingCylinderHomotopy DoubleCylinderHomotopyEquiv
variable {A B P : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace P]
variable {G : Set P}

def marking (D : StrongDeformationRetract G) (f : C(A,P)) : C(A,G) :=
  D.retraction.comp f

def attachingHomotopy (D : StrongDeformationRetract G) (f : C(A,P)) :
    f.Homotopy ((ParentSDRAttachment.inclusion G).comp (marking D f)) :=
  D.homotopy.toHomotopy.compContinuousMap f

/-- Move the attaching map by the actual SDR homotopy, then descend the
seam-fixed retract. No equivalence of either attaching leg is required. -/
def spanEquiv (D : StrongDeformationRetract G) (i : C(A,B)) (f : C(A,P)) :
    Span i f ≃ₕ Span i (marking D f) :=
  (HomotopicParentAttachment.spanEquiv i (attachingHomotopy D f)).trans
    (ParentSDRAttachment.spanEquiv D i (marking D f))

@[simp] theorem spanEquiv_child (D : StrongDeformationRetract G) (i : C(A,B))
    (f : C(A,P)) (b : B) :
    spanEquiv D i f (cell i f (mappingCylinderOriginal i b))=
      cell i (marking D f) (mappingCylinderOriginal i b) := rfl

@[simp] theorem spanEquiv_symm_child (D : StrongDeformationRetract G) (i : C(A,B))
    (f : C(A,P)) (b : B) :
    (spanEquiv D i f).invFun (cell i (marking D f) (mappingCylinderOriginal i b))=
      cell i f (mappingCylinderOriginal i b) := rfl

@[simp] theorem spanEquiv_parent (D : StrongDeformationRetract G) (i : C(A,B))
    (f : C(A,P)) (p : P) :
    spanEquiv D i f (lower i f p)=lower i (marking D f) (D.retraction p) := rfl

@[simp] theorem spanEquiv_symm_parent (D : StrongDeformationRetract G) (i : C(A,B))
    (f : C(A,P)) (g : G) :
    (spanEquiv D i f).invFun (lower i (marking D f) g)=
      lower i f (ParentSDRAttachment.inclusion G g) := rfl

end Poincare4D.ParentSDRReplacement
