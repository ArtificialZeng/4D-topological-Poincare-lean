import CapPairingCompletionCharts
import RoundedCompressionMain

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualCompressionCapPairing
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- The literal reflection of the existing source sphere across its equator. -/
def capReflect (p : CellBoundary 3) : CellBoundary 3 :=
  ⟨!₂[p.val 0, p.val 1, -p.val 2], by
    apply (pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero).mp
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simpa [Real.norm_eq_abs, sq_abs, CompressionSphere.sx,
      CompressionSphere.sy, CompressionSphere.sh] using CompressionSphere.sphere_eq p⟩

/-- Full closed original lower/upper cap cores, where the actual phase bump vanishes.
The normal-radius boundary is included. -/
def lowerCore (ε : ℝ) : Set (CellBoundary 3) :=
  {p | CompressionSphere.sh p ≤ -1/2 ∧
    ‖CompressionSphere.capCoord p‖ ≤ 1-ε/2}
def upperCore (ε : ℝ) : Set (CellBoundary 3) :=
  {p | 1/2 ≤ CompressionSphere.sh p ∧
    ‖CompressionSphere.capCoord p‖ ≤ 1-ε/2}

/-- Exact original-data pairing, not a successful paired-intersection assumption.
Smoothness and immersion refer to the SAME actual rounded sphere. No claim that
the complementary collar intersections or their oriented signs are settled. -/
def actualCapPairingTarget : Prop :=
  Continuous capReflect ∧ Function.Involutive capReflect ∧
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ : ℝ), 0<δ → δ<Real.pi →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1, Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ, |‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ↔ capReflect p∈upperCore ε) ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε → capReflect p≠p ∧
          CompressionSphere.capCoord (capReflect p)=CompressionSphere.capCoord p ∧
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            d (CompressionSphere.capCoord p) ∧
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell (capReflect p)=
            d (CompressionSphere.capCoord p))

end Poincare4D.ActualCompressionCapPairing
