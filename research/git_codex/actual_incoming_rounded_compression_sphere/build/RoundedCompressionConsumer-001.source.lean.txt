import RoundedCompressionMain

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

theorem original_rounded_compression_expanded_raw_consumer :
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
              ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p)))) := by
  exact actualRoundedCompressionSphereTarget_holds
end Poincare4D.ActualIncomingJointCollar
#print axioms Poincare4D.ActualIncomingJointCollar.original_rounded_compression_expanded_raw_consumer
