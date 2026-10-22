import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

noncomputable section
set_option autoImplicit false
open Set Topology
namespace Poincare4D.ActualConvexJetControl

/-- The actual convex combination of two derivative endomorphisms. -/
def convexJet {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (F G : V →L[ℝ] V) (t : ℝ) : V →L[ℝ] V := (1-t) • F + t • G

/-- Compact common jets supply UNIFORM invertibility for every interpolation
parameter, on a genuine open room. No successful interpolation rank is an input. -/
def uniformConvexJetTarget : Prop :=
  ∀ (Z V : Type) [TopologicalSpace Z] [NormedAddCommGroup V]
    [NormedSpace ℝ V] [CompleteSpace V]
    (F G : Z → (V →L[ℝ] V)) (K : Set Z),
    Continuous F → Continuous G → IsCompact K →
    (∀ z ∈ K, F z = G z) → (∀ z ∈ K, (F z).IsInvertible) →
    ∃ U : Set Z, IsOpen U ∧ K ⊆ U ∧
      ∀ z ∈ U, ∀ t ∈ Icc (0:ℝ) 1, (convexJet (F z) (G z) t).IsInvertible

end Poincare4D.ActualConvexJetControl
#print axioms Poincare4D.ActualConvexJetControl.uniformConvexJetTarget
