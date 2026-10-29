import MarkedChartSplittingCore
import MarkedQuotientBasisAlgebra

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualOriginalSameCapBoundaryFrame
open Set Function Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualNormalTransition

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- Literal normal quotient basis from the marked derivative and standard real
complex basis. It does not originate from the global free frame. -/
def markedQuotientBasis (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (a : ℝ) (ha : 0<a)
    (hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source) (u : Circle) :
    Module.Basis (Fin 2) ℝ (DiskNormalQuotient cap (u:ℂ)) :=
  literalNormalBasis (V := EuclideanSpace ℝ (Fin 4))
    (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
    (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from markedChartSplit cap c β hsource u)
    (markedChartSplit_horizontal cap hd c β a ha hcol hsource u)

#check markedQuotientBasis

omit [T2Space X] [IsManifold JFour ∞ X] in
theorem markedQuotientBasis_actual (cap : ℂ → X) (hd : ContMDiff IPlane JFour ∞ cap)
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞) (β : ℂ)
    (a : ℝ) (ha : 0<a)
    (hcol : ∀ z : ℂ, |‖z‖-1|<a → cap z=c.toPartialEquiv (z,β))
    (hsource : ∀ u : Circle, ((u:ℂ),β)∈c.source)
    (hb : ∀ u : Circle, cap (u:ℂ)=c.toPartialEquiv ((u:ℂ),β)) (u : Circle) (i : Fin 2) :
    markedQuotientBasis cap hd c β a ha hcol hsource u i =
      Submodule.Quotient.mk (markedColumn cap c β hb u i) := by
  calc
    markedQuotientBasis cap hd c β a ha hcol hsource u i =
        Submodule.Quotient.mk (markedChartSplit cap c β hsource u (0,Complex.basisOneI i)) :=
      literalNormalBasis_apply (V := EuclideanSpace ℝ (Fin 4))
        (show ℂ →L[ℝ] EuclideanSpace ℝ (Fin 4) from mfderiv IPlane JFour cap (u:ℂ))
        (show (ℂ × ℂ) ≃L[ℝ] EuclideanSpace ℝ (Fin 4) from markedChartSplit cap c β hsource u)
        (markedChartSplit_horizontal cap hd c β a ha hcol hsource u) i
    _ = Submodule.Quotient.mk (markedColumn cap c β hb u i) :=
      congrArg (fun t : TangentSpace JFour (cap (u:ℂ)) =>
        (Submodule.Quotient.mk t : DiskNormalQuotient cap (u:ℂ)))
        (markedChartSplit_actual cap c β hb hsource u (0,Complex.basisOneI i))

end Poincare4D.ActualOriginalSameCapBoundaryFrame
#print axioms Poincare4D.ActualOriginalSameCapBoundaryFrame.markedQuotientBasis_actual
