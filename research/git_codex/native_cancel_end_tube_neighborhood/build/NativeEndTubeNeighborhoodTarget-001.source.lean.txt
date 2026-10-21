import Mathlib.Dynamics.Flow
import Mathlib.Topology.Maps.Proper.Basic
import Mathlib.Topology.Instances.Real.Lemmas

noncomputable section
set_option autoImplicit false
universe u
open Set Topology
namespace Poincare4D.NativeCancelEndTubeNeighborhood

/-- The only inputs are an actual continuous flow, closed A, an invariant
set S disjoint from A, and a finite time radius. No orbit-clearance or
successful-neighborhood certificate is supplied. -/
def compactTimeAvoidanceTarget : Prop :=
  ∀ (X : Type u) [TopologicalSpace X] (Φ : Flow ℝ X) (A S : Set X),
    IsClosed A → Disjoint S A → (∀ t : ℝ, MapsTo (Φ t) S S) →
    ∀ L : ℝ, 0≤L → ∃ O : Set X, IsOpen O ∧ S⊆O ∧
      ∀ y∈O, ∀ t∈Icc (-L) L, Φ t y∉A

#print compactTimeAvoidanceTarget
end Poincare4D.NativeCancelEndTubeNeighborhood
