import KinkyBlockCylinderBoundary

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualKinkyBlockMappingCylinder
open Set Metric Topology Function ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open ActualReembeddingContract
variable {n : ℕ}

theorem localAxes_port_iff (negative : Bool) (a : GlobalSelfPlumbing.Ports) :
    GlobalSelfPlumbing.localPorts negative a ∈ GlobalPlumbingCore.localAxes negative ↔
      (a.2.2 : Plane) = 0 := by
  rcases a with ⟨b,z,w⟩
  have hz : (z : Plane) ≠ 0 := by
    intro h
    have hn := mem_sphere_zero_iff_norm.mp z.property
    rw [h,norm_zero] at hn
    norm_num [portRadius] at hn
  change (KinkyPlumbing.closedRealization negative (by norm_num)
    (GlobalSelfPlumbing.localPorts negative (b,z,w))).1 = 0 ∨
    (KinkyPlumbing.closedRealization negative (by norm_num)
    (GlobalSelfPlumbing.localPorts negative (b,z,w))).2 = 0 ↔ _
  rw [GlobalPlumbingCore.localPorts_realization]
  cases b <;> simp [KinkyPlumbing.signedSwap_apply,hz]

theorem coreSet_eq_quotientSet (sign : Fin n → Bool) :
    range (FiniteKinkCore.coreDisk sign) =
      MarkedAdjunctionBoundary.quotientSet (FiniteKinkPlumbing.localPorts sign)
        FiniteKinkPorts.outsidePort (FiniteKinkRetraction.localAxes sign)
        (FiniteKinkRetraction.outsideZero n) := by
  rw [FiniteKinkRetraction.range_coreDisk]
  exact union_comm _ _

theorem local_mem_core_iff (sign : Fin n → Bool) (k : Fin n)
    (p : GlobalSelfPlumbing.LocalPatch (sign k)) :
    FiniteKinkPlumbing.localInclusion sign k p ∈ range (FiniteKinkCore.coreDisk sign) ↔
      p ∈ GlobalPlumbingCore.localAxes (sign k) := by
  rw [coreSet_eq_quotientSet]
  exact MarkedAdjunctionBoundary.cell_mem_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) (FiniteKinkRetraction.localAxes sign)
    (FiniteKinkRetraction.outsideZero n) {a | (a.2.2 : Plane) = 0}
    (fun a => localAxes_port_iff (sign a.1.1) (a.1.2,a.2)) (fun _ => Iff.rfl) ⟨k,p⟩

theorem outside_mem_core_iff (sign : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion sign p ∈ range (FiniteKinkCore.coreDisk sign) ↔
      (p.2 : Plane) = 0 := by
  rw [coreSet_eq_quotientSet]
  exact MarkedAdjunctionBoundary.lower_mem_iff (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPlumbing.injective_localPorts sign)
    (FiniteKinkPorts.injective_outsidePort n) (FiniteKinkRetraction.localAxes sign)
    (FiniteKinkRetraction.outsideZero n) {a | (a.2.2 : Plane) = 0}
    (fun a => localAxes_port_iff (sign a.1.1) (a.1.2,a.2)) (fun _ => Iff.rfl) p

end Poincare4D.ActualKinkyBlockMappingCylinder
