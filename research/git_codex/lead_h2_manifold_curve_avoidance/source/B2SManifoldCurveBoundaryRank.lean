import B2SManifoldCurveAvoidance
import B2SManifoldBoundaryRank

noncomputable section
open Set Function Filter Metric Topology
open scoped ContDiff Manifold

namespace Poincare4D.B2S

/-- Apply the original boundary-rank supplier, then clear the same disk track.
The new map retains full rank on a common open neighbourhood of the circle. -/
theorem exists_manifold_disk_avoiding_with_boundary_rank
    {L : Type} [TopologicalSpace L] [ChartedSpace E4 L] [IsManifold 𝓘(ℝ,E4) ∞ L]
    [T2Space L] [SecondCountableTopology L]
    (D : DiskInput L) (R : Set ℂ) (hR : IsOpen R) (hCircle : sphere 0 1 ⊆ R) :
    ∃ (g : ℂ → L) (N C : Set ℂ),
      ContMDiff 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) ∞ g ∧
      IsOpen N ∧ sphere 0 1 ⊆ N ∧ N ⊆ R ∧
      IsCompact C ∧ C ⊆ R ∪ ball 0 1 ∧
      (∀ z ∉ C, g =ᶠ[𝓝 z] D.F) ∧
      (∀ z : Circle, g z.val = D.F z.val) ∧
      g '' closedBall 0 1 ⊆ D.V \ D.A ∧ g '' N ⊆ D.V \ D.A ∧
      (∀ z ∈ N, Injective (mfderiv 𝓘(ℝ,ℂ) 𝓘(ℝ,E4) g z)) := by
  obtain ⟨f,U,B,hf,hU,hsU,hUR,hB,hBR,hb,hfFixed,hTrack,hUT,hRank⟩ :=
    ManifoldRank.boundaryRankTarget_holds L D R hR hCircle
  obtain ⟨g,C,O,hg,hC,hCD,hgFixed,hgb,hGood,hO,hsO,hEq,hDeriv⟩ :=
    manifold_disk_curve_avoidance D f hf hTrack hb
  refine ⟨g,U ∩ O,B ∪ C,hg,hU.inter hO,fun _ hz => ⟨hsU hz,hsO hz⟩,
    inter_subset_left.trans hUR,hB.union hC,union_subset_union hBR hCD,
    ?_,hgb,hGood,?_,?_⟩
  · intro z hz
    exact (hgFixed z (fun hc => hz (Or.inr hc))).trans (hfFixed z (fun hb => hz (Or.inl hb)))
  · rintro _ ⟨z,hz,rfl⟩
    rw [hEq hz.2]
    exact hUT (mem_image_of_mem f hz.1)
  · intro z hz
    rw [hDeriv z hz.2]
    exact hRank z hz.1

end Poincare4D.B2S
