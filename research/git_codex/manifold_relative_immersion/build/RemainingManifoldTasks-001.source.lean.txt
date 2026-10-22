import ManifoldRelativeConsumer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeImmersion
open CoreReembedding.WhitneyGeneralPosition

/-! OPEN DAG NODES, not axioms or theorems. None is assumed by the proved
local consumers. These definitions name the exact remaining analytic work.
The frozen full raw target has NOT been proved in this packet. -/

/-- OPEN: construct Euclidean four-dimensional partial diffeomorphisms from
actual halfspace atlas charts at genuine interior points, including the
explicit real linear identification with Ambient=complex×complex. -/
def nativeInteriorChartTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (x : X), JFour.IsInteriorPoint x →
    ∃ e : PartialDiffeomorph JFour ICoord X Ambient ∞, x∈e.source

/-- OPEN: choose and execute finite smoothing replacements from RAW data.
The new working image must remain genuinely interior for subsequent rank
repair. The finite native SOURCE cover is proved separately in this packet;
future chart-range preservation and the finite analytic induction are open. -/
def finiteManifoldSmoothingTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ→X) (_hδ : Continuous δ) (S N U : Set ℂ)
    (_hS : IsCompact S) (_hN : IsCompact N) (_hU : IsOpen U) (_hNU : N⊆U) (_hUS : U⊆S)
    (_hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)),
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U

/-- OPEN: finite immersion induction on a now smooth manifold-valued map.
The bad rank locus must first be shown compact inside U; new local repairs
must retain all previously immersed compact cores and future chart ranges. -/
def finiteManifoldImmersionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ→X) (_hδ : ContMDiff IPlane JFour ∞ δ) (S U : Set ℂ)
    (_hS : IsCompact S) (_hU : IsOpen U) (_hUS : U⊆S)
    (_himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)),
    ∃ d : ℂ→X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧ RelativeReplacement δ d U

end Poincare4D.ManifoldRelativeImmersion
