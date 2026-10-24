import ControlledRounding
import CompressionNullDiagnostic

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar ActualCompressionCapPairing ActualCompressionCapSign
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageMeridian ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming

/-- Two actual real lifts of the torus angle. They agree on the middle
plateau after taking phase, but differ in the upper cap's radial transition. -/
def twoLiftCompressionMap {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (c : PartialDiffeomorph ICoord JFour (ℂ × ℂ) X ∞)
    (d : ℂ→X) (ε : ℝ) (β : Circle) (θ ell : ℝ→ℝ) (p : CellBoundary 3) : X :=
  if CompressionSphere.sh p ≤ 0 then
    roundedCompressionMap c d ε β θ ell p
  else roundedCompressionMap c d ε β (fun h=>θ h-2*Real.pi) ell p

/-- Original input only; upper cap uses the small negative lift -delta.
This is the intended branch repair, not yet a full dual/Whitney theorem. -/
def actualTwoLiftCompressionTarget : Prop :=
  ∀ (T:LevelTree) (hT:CoreCassonTarget.NoTerminalVertices T) (v:Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j:Fin (T.kinkCount 1 v)) (β:Circle) (δ ρ:ℝ), 0<δ → δ<Real.pi → 0<ρ →
      ∃ (d:ℂ→ieSet T v) (ε a b:ℝ) (θ ell:ℝ→ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧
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
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p:CellBoundary 3,Injective (mfderiv (𝓘(ℝ,EuclideanSpace ℝ (Fin 2))) JFour
          (twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (∀ p:CellBoundary 3,CompressionSphere.sh p≤-b →
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            jointCap (ieMarkedChart T v hT j) d ε β (δ,CompressionSphere.capCoord p)) ∧
        (∀ p:CellBoundary 3,b≤CompressionSphere.sh p →
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            jointCap (ieMarkedChart T v hT j) d ε β (-δ,CompressionSphere.capCoord p)) ∧
        (∀ p:CellBoundary 3,|CompressionSphere.sh p|≤a →
          twoLiftCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
            (ieMarkedChart T v hT j).toPartialEquiv
              ((CompressionSphere.cylDir p:ℂ),(β:ℂ)*phase (θ (CompressionSphere.sh p))))

theorem exactRaw (h : actualTwoLiftCompressionTarget) : actualTwoLiftCompressionTarget := h
end Poincare4D.ActualPhaseLiftCompression
