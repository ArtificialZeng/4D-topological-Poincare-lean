import IncomingJointCollarCore
import CompressionSphere
import CanonicalCellSphere

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualIncomingJointCollar
open Set Metric Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualIncomingImmersedCap
open DifferentialGeometry.Topology (CellBoundary)

/-- ONE globally defined formula, not the earlier piecewise continuous sphere.
The profiles must still be genuinely constructed and their immersion proved. -/
def roundedCompressionMap {X:Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c:PartialDiffeomorph ICoord JFour Ambient X ∞)
    (d:ℂ→X) (ε:ℝ) (β:Circle) (θ ell:ℝ→ℝ) (p:CellBoundary 3) : X :=
  jointCap c d ε β (θ (CompressionSphere.sh p),
    ell (CompressionSphere.sh p) • CompressionSphere.sxy p)

/-- Precise NEXT target, UNPROVED in this packet. No successful profiles,
smooth sphere, derivative matching, framing or cap separation are raw inputs.
The old C0 seam equations are deliberately not asserted to become smooth.
Only a narrower genuinely rounded central cylinder is retained pointwise. -/
def actualRoundedCompressionSphereTarget : Prop :=
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ:ℝ), 0<δ → δ<Real.pi →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        (∀ z∈closedBall (0:ℂ) 1,Injective (mfderiv IPlane JFour d z)) ∧
        (∀ z:ℂ,|‖z‖-1|<ε → d z=(ieMarkedChart T v hT j).toPartialEquiv (z,(β:ℂ))) ∧
        0<a ∧ a<b ∧ b<1/2 ∧
        ContDiff ℝ ∞ θ ∧ ContDiff ℝ ∞ ell ∧ (∀ h,0<ell h) ∧
        (∀ h,h≤-b → θ h=δ) ∧ (∀ h,b≤h → θ h=2*Real.pi-δ) ∧
        (∀ h,|h|<b → 0<deriv θ h) ∧
        θ (-a)<2*δ ∧ 2*Real.pi-2*δ<θ a ∧
        (∀ h,b≤|h| → ell h=2/Real.sqrt 3) ∧
        (∀ h,|h|≤a → ell h=(Real.sqrt (1-h^2))⁻¹) ∧
        (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤b →
          |‖ell (CompressionSphere.sh p) • CompressionSphere.sxy p‖-1|<ε/4) ∧
        ContMDiff (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ p:CellBoundary 3,CompressionSphere.sh p≤-b →
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p:CellBoundary 3,b≤CompressionSphere.sh p →
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            jointCap (ieMarkedChart T v hT j) d ε β (2*Real.pi-δ,CompressionSphere.capCoord p)) ∧
        (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤a →
          roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            (ieMarkedChart T v hT j).toPartialEquiv
              ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))
end Poincare4D.ActualIncomingJointCollar
