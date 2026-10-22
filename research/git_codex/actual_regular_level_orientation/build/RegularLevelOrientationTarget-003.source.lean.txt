import ActualLevelTangentIdentification
import ActualStaticSlabField
import DifferentialGeometry.Topology.Manifold.SmoothOrientation

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualRegularLevelOrientation
open ProperCobordism NativeComparisonTransport ActualRegularMiddleLevelBoundary
open ActualRegularMiddleLevelSmooth DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Manifold

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- O-W: the literal native open capped cylinder, oriented from the original P. -/
def actualCappedOrientationTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P],
    DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4 →
    ∀ U : Opens P, Nonempty (SmoothOrientation nativeModel (CappedCylinder (U : Set P)))

/-- O-X: SAME existing full-level atlas, original compact sublevels and end regularity. -/
def actualRegularLevelOrientationTarget : Prop :=
  ∀ (P : Type) [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ,Euclidean4) ∞ P],
    DifferentialGeometry.ManifoldOrientation 𝓘(ℝ,Euclidean4) P 4 →
    ∀ (U : Opens P) (g : CappedCylinder (U : Set P) → ℝ)
    (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
    (hsub : ∀ t : ℝ, IsCompact {x : CappedCylinder (U : Set P) | g x ≤ t})
    (c : ℝ)
    (hrI : ∀ w : FullLevel U g c, nativeModel.IsInteriorPoint w.val →
      ¬IsCriticalPointAt nativeModel g w.val)
    (hrB : ∀ p : P, g (bottom (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : P => g (bottom (U : Set P) x)) p)
    (hrT : ∀ p : U, g (top (U : Set P) p) = c →
      ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) (fun x : U => g (top (U : Set P) x)) p),
    let _ := actualFullLevelSmoothChartedSpace U g hg c hrI hrB hrT
    let _ := actualFullLevel_isManifold U g hg c hrI hrB hrT
    Nonempty (DifferentialGeometry.ManifoldOrientation (𝓡∂ 4) (FullLevel U g c) 4)

end Poincare4D.ActualRegularLevelOrientation
