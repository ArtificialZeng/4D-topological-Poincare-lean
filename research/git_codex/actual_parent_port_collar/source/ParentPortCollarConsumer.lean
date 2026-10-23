import ParentPortCollarMain
import ParentPortInputResident

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualParentPortCollar
open Set Metric Topology Function ContinuousMap unitInterval
open GlobalSelfPlumbing CoreFramedTubeBridge

/-- A noncentral normal point lies in the actual open collar strip; this uses
one genuine parent port and the entire original attaching-map identity. -/
theorem one_port_collar_resident :
    ∃ c : C(FiniteKinkPorts.OuterTorus 1 × I,FiniteKinkPlumbing.Space (fun _ : Fin 1=>false)),
      IsClosedEmbedding c ∧
      (∀ a,c (a,0)=explicitAttachMap (fun _ : Fin 1=>false) (fun _=>1) 0 a) ∧
      IsOpen (c '' {p | ‖(p.1.2:Plane)‖<normalRadius ∧ (p.2:ℝ)<1}) ∧
      0<‖((noncentralParameter 1).2:Plane)‖ ∧
      c (noncentralParameter 1,0)∈
        c '' {p | ‖(p.1.2:Plane)‖<normalRadius ∧ (p.2:ℝ)<1} := by
  refine ⟨parentCollar (fun _ : Fin 1=>false) 1 0,
    isClosedEmbedding_parentCollar _ _ _,parentCollar_zero _ _ _,
    isOpen_parentCollar_strip _ _ _ 1,(noncentralParameter_strict 1).1,?_⟩
  exact ⟨(noncentralParameter 1,0),⟨(noncentralParameter_strict 1).2,by norm_num⟩,rfl⟩

#print axioms one_port_collar_resident
end Poincare4D.ActualParentPortCollar
