import OriginalSameCapCanonicalTarget
import NormalTransitionConsumer
import IntegerFramingConsumers
import IncomingMarkedChartConsumer

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Bundle Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualNormalQuotientBundle ActualNormalTransition
open ActualWhitneyBoundaryFraming ActualWhitneyCircle

abbrev disk : Set ℂ := closedBall (0:ℂ) 1

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal chart-derived column, transported TO the actual original cap value. -/
def markedColumn (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (hb : ∀ u : Circle, cap (u:ℂ) = c.toPartialEquiv ((u:ℂ),β))
    (u : Circle) (i : Fin 2) : TangentSpace JFour (cap (u:ℂ)) :=
  tangentTransport (hb u).symm
    (mfderiv ICoord JFour c.toPartialEquiv ((u:ℂ),β) (0,Complex.basisOneI i))

/-- The independently fixed marked chart frame, including the genuine native
quotient topology. Neither a global-free-frame choice nor a Whitney assertion. -/
structure MarkedBoundaryFrame (cap : ℂ → X)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ) where
  boundary_eq : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β)
  split : ∀ u : Circle, (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (cap (u:ℂ))
  split_actual : ∀ (u : Circle) (p : ℂ × ℂ),
    split u p = tangentTransport (boundary_eq u).symm
      (mfderiv ICoord JFour c.toPartialEquiv ((u:ℂ),β) p)
  horizontal : ∀ (u : Circle) (v : ℂ),
    split u (v,0)=mfderiv IPlane JFour cap (u:ℂ) v
  normal_basis : ∀ u : Circle, Module.Basis (Fin 2) ℝ (DiskNormalQuotient cap (u:ℂ))
  normal_basis_actual : ∀ (u : Circle) (i : Fin 2),
    normal_basis u i = Submodule.Quotient.mk (markedColumn cap c β boundary_eq u i)
  continuous_column : ∀ i : Fin 2, Continuous (fun u : Circle =>
    (⟨cap (u:ℂ),markedColumn cap c β boundary_eq u i⟩ : TangentBundle JFour X))
  sigma : ActualBoundarySection cap disk (Homeomorph.refl _)
  sigma_value : ∀ u : Circle,
    sigma.value u = Submodule.Quotient.mk (markedColumn cap c β boundary_eq u 0)

/-- Genuine structural helper. Original application MUST internally supply
actual collar and chart membership; no successful normal section is an input. -/
def markedBoundaryFrameTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (cap : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (β : ℂ) (a : ℝ) (_ha : 0 < a)
    (_hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (_hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source),
    Nonempty (MarkedBoundaryFrame cap c β)

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedBoundaryFrameTarget
