import ContinuousSelfTransversalityConsumer
import NativeInteriorCharts
import DifferentialGeometry.Topology.Manifold.Coincidences
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualDoublePointNormalForm
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ManifoldRelativeCompletion

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Actual native derivatives, transported along the given equalities into the SAME fibre. -/
def nativeDifference (f g : ℂ → X) (x y : ℂ) (q : X)
    (hx : f x = q) (hy : g y = q) : Ambient →L[ℝ] TangentSpace JFour q :=
  (((tangentTransport hx).toContinuousLinearMap.comp (mfderiv IPlane JFour f x)).comp
      (ContinuousLinearMap.fst ℝ ℂ ℂ)) -
  (((tangentTransport hy).toContinuousLinearMap.comp (mfderiv IPlane JFour g y)).comp
      (ContinuousLinearMap.snd ℝ ℂ ℂ))

/-- A genuine ambient smooth chart simultaneously straightening the two ORIGINAL parametrizations.
The common disk radius is part of the output; no input chart or branch reparametrization is allowed. -/
structure DoublePointNormalForm (f g : ℂ → X) (x y : ℂ) (q : X) where
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  center_mem : q ∈ chart.source
  center_eq : chart q = 0
  radius : ℝ
  radius_pos : 0 < radius
  left_mem : ∀ u ∈ ball (0 : ℂ) radius, f (x+u) ∈ chart.source
  right_mem : ∀ v ∈ ball (0 : ℂ) radius, g (y+v) ∈ chart.source
  left_axis : ∀ u ∈ ball (0 : ℂ) radius, chart (f (x+u)) = (u,0)
  right_axis : ∀ v ∈ ball (0 : ℂ) radius, chart (g (y+v)) = (0,v)
  left_target : ∀ u ∈ ball (0 : ℂ) radius, (u,0) ∈ chart.target
  right_target : ∀ v ∈ ball (0 : ℂ) radius, (0,v) ∈ chart.target
  left_inverse : ∀ u ∈ ball (0 : ℂ) radius, chart.symm (u,0) = f (x+u)
  right_inverse : ∀ v ∈ ball (0 : ℂ) radius, chart.symm (0,v) = g (y+v)
  left_embedding : IsEmbedding (fun u : ball (0 : ℂ) radius => f (x+u.val))
  right_embedding : IsEmbedding (fun v : ball (0 : ℂ) radius => g (y+v.val))
  intersection : (fun u => f (x+u)) '' ball (0 : ℂ) radius ∩
    (fun v => g (y+v)) '' ball (0 : ℂ) radius = {q}

/-- Frozen original raw target: surjectivity is native, at the actual common image point. -/
def doublePointTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (f g : ℂ → X) (_hf : ContMDiff IPlane JFour ∞ f)
    (_hg : ContMDiff IPlane JFour ∞ g) (x y : ℂ) (q : X)
    (hx : f x = q) (hy : g y = q) (_hint : JFour.IsInteriorPoint q)
    (_htrans : Surjective (nativeDifference f g x y q hx hy)),
    Nonempty (DoublePointNormalForm f g x y q)

end Poincare4D.ActualDoublePointNormalForm
