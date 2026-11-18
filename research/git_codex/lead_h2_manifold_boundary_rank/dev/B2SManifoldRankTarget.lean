import B2SBoundaryRank
import RelativeWhitneyFilling
import CompactParameterTube
import DifferentialGeometry.Topology.Manifold.PartialDiffeomorph

open Set Function Filter Metric
open scoped Manifold ContDiff Topology

namespace Poincare4D.B2S.ManifoldRank

/-- Boundary preparation on the original arbitrary target and the original disk. -/
def BoundaryRankTarget : Prop :=
  ∀ (L : Type) [TopologicalSpace L] [ChartedSpace E4 L]
    [IsManifold 𝓘(ℝ,E4) ∞ L] [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : Set ℂ), IsOpen R → sphere (0 : ℂ) 1 ⊆ R →
    ∃ (G : ℂ → L) (U C : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ G ∧
      IsOpen U ∧ sphere (0 : ℂ) 1 ⊆ U ∧ U ⊆ R ∧
      IsCompact C ∧ C ⊆ R ∧
      (∀ z : Circle, G z.val = D.F z.val) ∧
      (∀ z ∉ C, G =ᶠ[𝓝 z] D.F) ∧
      G '' closedBall (0 : ℂ) 1 ⊆ D.V ∧
      G '' U ⊆ D.V \ D.A ∧
      (∀ z ∈ U, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) G z))

end Poincare4D.B2S.ManifoldRank
