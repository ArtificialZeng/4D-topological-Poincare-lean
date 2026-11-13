import ActualLocalCylinder

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.BlockSpineConstruction
open Set Metric Topology ContinuousMap unitInterval
open DifferentialGeometry.Topology
open GlobalSelfPlumbing (Plane normalRadius portRadius)
open PlacementContract
variable {n : ℕ}

 def traceZero : Set (FiniteKinkPorts.Trace n) := {a | (a.2.2 : Plane) = 0}

 theorem localPorts_axes_iff (s : Fin n → Bool) (a : FiniteKinkPorts.Trace n) :
    FiniteKinkPlumbing.localPorts s a ∈ FiniteKinkRetraction.localAxes s ↔ a ∈ traceZero := by
  change (_ = 0 ∨ _ = 0) ↔ _
  dsimp only [FiniteKinkPlumbing.localPorts]
  rw [GlobalPlumbingCore.localPorts_realization]
  have hz : (a.2.1 : Plane) ≠ 0 := by
    intro h
    have hh := mem_sphere_zero_iff_norm.mp a.2.1.2
    rw [h,norm_zero] at hh
    norm_num [portRadius] at hh
  rcases a with ⟨⟨k,b⟩,z,w⟩
  cases b <;> simp [traceZero, KinkyPlumbing.signedSwap_apply, hz]

 theorem outsidePort_zero_iff (a : FiniteKinkPorts.Trace n) :
    FiniteKinkPorts.outsidePort a ∈ FiniteKinkRetraction.outsideZero n ↔ a ∈ traceZero := Iff.rfl

 theorem local_core_iff (s : Fin n → Bool) (p : FiniteKinkPlumbing.LocalPatches s) :
    FiniteKinkPlumbing.localsInclusion s p ∈ ActualCore s ↔ p ∈ FiniteKinkRetraction.localAxes s := by
  change _ ∈ range (FiniteKinkCore.coreDisk s) ↔ _
  rw [FiniteKinkRetraction.range_coreDisk, FiniteKinkRetraction.coreSet, union_comm]
  change _ ∈ MarkedAdjunctionBoundary.quotientSet (FiniteKinkPlumbing.localPorts s)
    FiniteKinkPorts.outsidePort (FiniteKinkRetraction.localAxes s) (FiniteKinkRetraction.outsideZero n) ↔ _
  exact MarkedAdjunctionBoundary.cell_mem_iff _ _ (FiniteKinkPlumbing.injective_localPorts s)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceZero (localPorts_axes_iff s) outsidePort_zero_iff p

 theorem outside_core_iff (s : Fin n → Bool) (p : FiniteKinkPorts.Outside n) :
    FiniteKinkPlumbing.outsideInclusion s p ∈ ActualCore s ↔ (p.2 : Plane) = 0 := by
  change _ ∈ range (FiniteKinkCore.coreDisk s) ↔ _
  rw [FiniteKinkRetraction.range_coreDisk, FiniteKinkRetraction.coreSet, union_comm]
  change _ ∈ MarkedAdjunctionBoundary.quotientSet (FiniteKinkPlumbing.localPorts s)
    FiniteKinkPorts.outsidePort (FiniteKinkRetraction.localAxes s) (FiniteKinkRetraction.outsideZero n) ↔ _
  exact MarkedAdjunctionBoundary.lower_mem_iff _ _ (FiniteKinkPlumbing.injective_localPorts s)
    (FiniteKinkPorts.injective_outsidePort n) _ _ traceZero (localPorts_axes_iff s) outsidePort_zero_iff p

end Poincare4D.BlockSpineConstruction
