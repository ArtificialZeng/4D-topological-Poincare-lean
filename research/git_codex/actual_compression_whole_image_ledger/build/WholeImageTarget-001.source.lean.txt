import CapSignClosedMain
import RetainedTorusTarget

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionWholeImage
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionCapSign
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Actual positive source frames and actual native derivative columns at the
literal paired points. No matrix or orientation success is supplied. -/
def SignedPair {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X] (S : CellBoundary 3 → X)
    (p : CellBoundary 3) : Prop :=
  ∃ u w u' w' : E2,
    positiveFrame p u w ∧ positiveFrame (capReflect p) u' w' ∧
    S (capReflect p)=S p ∧
    mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) u'=mfderiv 𝓘(ℝ,E2) JFour S p u ∧
    mfderiv 𝓘(ℝ,E2) JFour S (capReflect p) w'= -(mfderiv 𝓘(ℝ,E2) JFour S p w) ∧
    ∀ B : Matrix (Fin 4) (Fin 2) ℝ,
      ActualIntersectionSign.localSign
        (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S (capReflect p)) u' w') B =
      -ActualIntersectionSign.localSign (frameMatrix (mfderiv 𝓘(ℝ,E2) JFour S p) u w) B

/-- Exact original-data next consumer for Freedman Lemma4.2. EVERY point of the
same sphere is accounted for; outside the actual marked chart every incidence
is paired with actual opposite coefficients. Intersections INSIDE that chart,
transverse perturbation, pi1 labels and full algebraic duality remain unproved. -/
def actualWholeImageTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε ∨
          ∃ z : ℂ × ℂ, z∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ∧
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv z) ∧
        (∀ p, p∈lowerCore ε → SignedPair
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ p, roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p ∉
            (ieMarkedChart T v hT j).target →
          ∃ q, q∈lowerCore ε ∧ (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧
            SignedPair (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) q)

end Poincare4D.ActualCompressionWholeImage
