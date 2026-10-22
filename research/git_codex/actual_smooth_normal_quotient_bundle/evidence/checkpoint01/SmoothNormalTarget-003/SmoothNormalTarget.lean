import NormalBundleConsumers
import NormalOverlap
import Mathlib.Geometry.Manifold.VectorBundle.Basic

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Metric Bundle Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSmoothNormalQuotientBundle
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion ActualImmersionNormalFrame
open ActualNormalQuotientBundle
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- An ACTUAL open regular neighbourhood, with the original map and native derivative. -/
structure RegularRoom (d : ℂ → X) (S : Set ℂ) where
  omega : Opens ℂ
  contains : S ⊆ omega
  injective_derivative : ∀ z ∈ omega, Injective (mfderiv IPlane JFour d z)
  native_interior : ∀ z ∈ omega, JFour.IsInteriorPoint (d z)

/-- The smooth mixin is on the previously proved honest quotient topology and its
actual derivative-coordinate atlas, over the genuine OPEN source manifold. -/
structure SmoothQuotientData (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) where
  room : RegularRoom d S
  charts : ∀ z : room.omega, ImmersionChart d z
  smooth :
    letI : ChartedSpace ℂ (room.omega : Set ℂ) := inferInstanceAs (ChartedSpace ℂ room.omega)
    letI := normalFiberBundle hd (room.omega : Set ℂ) charts
    letI := normalVectorBundle hd (room.omega : Set ℂ) charts
    ContMDiffVectorBundle ∞ ℂ (NormalFiber d (room.omega : Set ℂ)) IPlane

/-- Frozen CP1+CP2 RAW target: no regular room, atlas, bundle or smooth overlap input. -/
def actualSmoothNormalQuotientTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (hd : ContMDiff IPlane JFour ∞ d) (S : Set ℂ) (_hS : IsCompact S)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z)), Nonempty (SmoothQuotientData d hd S)
end Poincare4D.ActualSmoothNormalQuotientBundle
