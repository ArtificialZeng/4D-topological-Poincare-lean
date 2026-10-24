import WholeImageTarget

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

/-- Original rounded sphere producer with arbitrarily small positive collar
control. The original filling is obtained once, then only its allowed width is
shrunk. No actual successful immersion or neighborhood control is a premise. -/
def controlledRoundedTarget : Prop :=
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

/-- Same whole-image/sign consumer, with explicit coordinates in BOTH the
requested thin annulus and the original chart source annulus. -/
def controlledWholeImageTarget : Prop :=
  ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (v : Vertex T 1),
    letI := lChartedSpace (ieFamily T v)
    letI := lIsManifold (ieFamily T v)
    ∀ (j : Fin (T.kinkCount 1 v)) (β : Circle) (δ ρ : ℝ), 0<δ → δ<Real.pi → 0<ρ →
      ∃ (d : ℂ → ieSet T v) (ε a b : ℝ) (θ ell : ℝ → ℝ),
        0<ε ∧ ε<TorusNeighborhood.collarWidth/2 ∧ ε<ρ ∧ 0<a ∧ a<b ∧ b<1/2 ∧
        ContMDiff IPlane JFour ∞ d ∧
        ContMDiff 𝓘(ℝ,E2) JFour ∞
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) ∧
        (∀ p, Injective (mfderiv 𝓘(ℝ,E2) JFour
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p)) ∧
        (lowerCore ε).Nonempty ∧ (upperCore ε).Nonempty ∧
        (∀ p, p∈lowerCore ε ∪ upperCore ε ∨
          ∃ z : ℂ × ℂ, z∈NativeImmersedCap.annulus ρ ∧
            z∈NativeImmersedCap.annulus (TorusNeighborhood.collarWidth/2) ∧
            roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p=
              (ieMarkedChart T v hT j).toPartialEquiv z) ∧
        (∀ p, p∈lowerCore ε → SignedPair
          (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) p) ∧
        (∀ p, roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell p ∉
            ((ieMarkedChart T v hT j).toPartialEquiv '' NativeImmersedCap.annulus ρ) →
          ∃ q, q∈lowerCore ε ∧ (p=q ∨ p=capReflect q) ∧ capReflect q≠q ∧
            SignedPair (roundedCompressionMap (ieMarkedChart T v hT j) d ε β θ ell) q)


theorem controlledExactRaw (h : controlledWholeImageTarget) : controlledWholeImageTarget := h
end Poincare4D.ActualCompressionWholeImage
