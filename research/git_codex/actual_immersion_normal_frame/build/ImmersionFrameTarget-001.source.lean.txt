import DoublePointNormalForm
import ExplicitNormalBasis
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionNormalFrame
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualImmersionSelfPairs ActualMorseSphereNormalFraming

/-- A FIXED real plane identification, independent of the disk, point and chart. -/
def normalComplexEquiv : NormalPlane ≃L[ℝ] ℂ :=
  ContinuousLinearEquiv.ofFinrankEq (by simp [NormalPlane])

/-- The two fixed vertical columns in the chart's actual complex normal factor. -/
def verticalColumn (i : Fin 2) : Ambient :=
  (0,normalComplexEquiv ((EuclideanSpace.basisFun (Fin 2) ℝ) i))

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The LITERAL native tangent quotient, by the original disk derivative. -/
abbrev DiskNormalQuotient (d : ℂ → X) (z : ℂ) :=
  TangentSpace JFour (d z) ⧸ (mfderiv IPlane JFour d z).range

/-- Complex-source specialization of the continuous-normal-frame record:
actual continuous tangent-bundle lifts, and a basis in each literal normal quotient.
The index is u in ball0r, the original source point is x+u. No topology on the
whole quotient bundle, global frame, or prescribed boundary extension is asserted. -/
structure ComplexContinuousNormalFrameOn (d : ℂ → X) (x : ℂ) (r : ℝ) where
  injective_derivative : ∀ u ∈ ball (0 : ℂ) r, Injective (mfderiv IPlane JFour d (x+u))
  vector : (u : ball (0 : ℂ) r) → Fin 2 → TangentSpace JFour (d (x+u.val))
  continuous_vector : ∀ i, Continuous (fun u : ball (0 : ℂ) r =>
    (⟨d (x+u.val),vector u i⟩ : TangentBundle JFour X))
  basis : ∀ u : ball (0 : ℂ) r, Module.Basis (Fin 2) ℝ (DiskNormalQuotient d (x+u.val))
  basis_eq : ∀ u i, basis u i = Submodule.Quotient.mk (vector u i)

/-- Exact local ambient tube/straightening for the original source translation. -/
structure ImmersionChart (d : ℂ → X) (x : ℂ) where
  chart : PartialDiffeomorph JFour ICoord X Ambient ∞
  center_mem : d x ∈ chart.source
  center_eq : chart (d x) = 0
  radius : ℝ
  radius_pos : 0 < radius
  source_mem : ∀ u ∈ ball (0 : ℂ) radius, d (x+u) ∈ chart.source
  axis : ∀ u ∈ ball (0 : ℂ) radius, chart (d (x+u)) = (u,0)
  target_mem : ∀ u ∈ ball (0 : ℂ) radius, (u,0) ∈ chart.target
  inverse_axis : ∀ u ∈ ball (0 : ℂ) radius, chart.symm (u,0) = d (x+u)
  interior_on : ∀ u ∈ ball (0 : ℂ) radius, JFour.IsInteriorPoint (d (x+u))

/-- The frame vectors are PRECISELY inverse-chart derivatives of the fixed columns,
transported only along the proved equality of their actual base points. -/
structure ImmersionNormalFrame (d : ℂ → X) (x : ℂ) extends ImmersionChart d x where
  frame : ComplexContinuousNormalFrameOn d x radius
  frame_formula : ∀ (u : ball (0 : ℂ) radius) (i : Fin 2), frame.vector u i =
    tangentTransport (inverse_axis u u.2)
      (mfderiv ICoord JFour chart.symm (u.val,0) (verticalColumn i))

/-- Frozen raw target: injectivity and native interiority alone, no complement or chart input. -/
def immersionNormalFrameTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d) (x : ℂ)
    (_himm : Injective (mfderiv IPlane JFour d x)) (_hint : JFour.IsInteriorPoint (d x)),
    Nonempty (ImmersionNormalFrame d x)
end Poincare4D.ActualImmersionNormalFrame
