import ActualFullLevelSmoothStructure
import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualDETLevelComponent
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary

variable {P : Type} [TopologicalSpace P]

/-- The inherited-topology component in the literal original level. It has no
regularity or desired manifold evidence in its point set. -/
abbrev LevelComponent (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (c : ℝ) (v₀ : FullLevel U g c) := connectedComponent v₀

section Native
variable [ChartedSpace Euclidean4 P]
attribute [local instance] CappedBoundary.cappedChartedSpace

/-- The connected four-dimensional ambient needed before a DET application.
Goodness, sphere placement, duals and disks are separate obligations. -/
def ComponentEnvironment (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (c : ℝ) (v₀ : FullLevel U g c) : Prop :=
  PathConnectedSpace (LevelComponent U g c v₀) ∧
  T2Space (LevelComponent U g c v₀) ∧
  SecondCountableTopology (LevelComponent U g c v₀) ∧
  ∃ cs : ChartedSpace (EuclideanHalfSpace 4) (LevelComponent U g c v₀),
    let _ := cs
    IsManifold (𝓡∂ 4) ∞ (LevelComponent U g c v₀) ∧
    ContMDiff (𝓡∂ 4) nativeModel ∞
      (fun x : LevelComponent U g c v₀ => x.val.val) ∧
    ∀ x : LevelComponent U g c v₀, (𝓡∂ 4).IsBoundaryPoint x ↔
      x.val.val ∈ range (bottom (U : Set P)) ∪ range (top (U : Set P))
end Native

/-- Frozen raw original-data target. No component openness, desired chart,
simple-connectivity or disk-embedding premise is accepted. -/
def actualDETComponentTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] [SecondCountableTopology P]
    (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ),
    let _ := CappedBoundary.cappedChartedSpace (E := Euclidean4) U
    ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g → ∀ c : ℝ,
    (∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt nativeModel g w.val) →
    (∀ p : P, g (bottom (U : Set P) p) = c →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : P => g (bottom (U : Set P) x)) p) →
    (∀ p : U, g (top (U : Set P) p) = c →
      ¬DifferentialGeometry.Topology.Morse.IsCriticalPointAt 𝓘(ℝ,Euclidean4)
        (fun x : U => g (top (U : Set P) x)) p) →
    ∀ v₀ : FullLevel U g c, ComponentEnvironment U g c v₀

end Poincare4D.ActualDETLevelComponent
