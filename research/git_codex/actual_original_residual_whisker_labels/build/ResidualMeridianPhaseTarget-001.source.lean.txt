import OriginalResidualWhiskerTarget
import ResidualMeridianLatitude

noncomputable section
set_option autoImplicit false
open Set Metric Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualOriginalResidualWhiskerLabels
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualPhaseLiftCompression ActualIncomingJointCollar ActualRoundedCompressionProfiles
open ActualTwoCapCompressionSphere
open DifferentialGeometry.Topology (CellBoundary)

/-- The real phase lift of the actual same-chart central latitude connector. -/
def residualMeridianPhaseTarget : Prop :=
  ∀ (κ δ a b : ℝ), 0<κ → κ<1/4 → fixedProfileFacts κ δ a b →
    ∀ α : Circle,
      let ρ := fun h : ℝ => radialProfile a b h * Real.sqrt (1-h^2)
      let B := fun h : ℝ => phaseBump κ (ρ h • (α:ℂ))
      let hstar := Real.sqrt (1-((Real.sqrt 3/2)*(1-κ/2))^2)
      ∃ Φ : C(ℝ,ℝ),
        (∀ h, Φ h = if h≤0 then phaseClock δ b h * B h
          else (phaseClock δ b h-2*Real.pi)*B h+2*Real.pi) ∧
        Φ (-hstar)=0 ∧ Φ hstar=2*Real.pi ∧
        ∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (i : Vertex T 1),
          letI := lChartedSpace (ieFamily T i)
          letI := lIsManifold (ieFamily T i)
          ∀ (k : Fin (T.kinkCount 1 i)) (β : Circle) (d : ℂ → ieSet T i)
            (p : CellBoundary 3),
            |CompressionSphere.sh p|≤hstar →
            CompressionSphere.sxy p=Real.sqrt (1-(CompressionSphere.sh p)^2) • (α:ℂ) →
            twoLiftCompressionMap (ieMarkedChart T i hT k) d κ β
                (phaseClock δ b) (radialProfile a b) p =
              (ieMarkedChart T i hT k)
                (ρ (CompressionSphere.sh p) • (α:ℂ),
                  (β:ℂ)*phase (Φ (CompressionSphere.sh p)))

end Poincare4D.ActualOriginalResidualWhiskerLabels
#print axioms Poincare4D.ActualOriginalResidualWhiskerLabels.residualMeridianPhaseTarget
