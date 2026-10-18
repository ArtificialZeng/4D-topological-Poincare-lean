import LocalExponentialArc
import ManifoldArcEuclideanCoordinates

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open Set Function Metric Topology Filter Manifold
open scoped ContDiff Manifold Topology
namespace Poincare4D.ManifoldArcRealization.Noncompact
open Poincare4D.CleanArcRealization

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {H : Type*} [TopologicalSpace H]
variable {I : ModelWithCorners ℝ E H} [I.Boundaryless]
variable {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]

/-- The compact arc chart in the same complex coordinates as the actual
Euclidean endpoint-matching theorem. -/
theorem exists_whole_complex_arc_chart
    (hdim : Module.finrank ℝ E=4)
    (g : DifferentialGeometry.SmoothRiemannianMetric I M)
    (γ : ℝ → M) (hγ : ContMDiff 𝓘(ℝ,ℝ) I ∞ γ)
    (hreg : ∀ t∈Icc (0:ℝ) 1,Function.Injective (mfderiv 𝓘(ℝ,ℝ) I γ t))
    (hinj : InjOn γ (Icc (0:ℝ) 1)) :
    ∃ A : PartialDiffeomorph 𝓘(ℝ,FourSpace) I FourSpace M ∞,
      (∀ t : ℝ,A (axis t)=γ t) ∧
      (∀ t∈Icc (0:ℝ) 1,axis t∈A.source) := by
  obtain ⟨D,δ,hδ,haxis,hbox⟩ := exists_whole_local_manifold_arc_chart hdim g γ hγ hreg hinj
  refine ⟨arcSplit.toPartialDiffeomorph.trans D,?_,?_⟩
  · intro t
    change D (arcSplit (axis t))=γ t
    rw [arcSplit_axis,haxis]
  · intro t ht
    change axis t∈Set.univ ∩ arcSplit ⁻¹' D.source
    exact ⟨mem_univ _,by simpa only [mem_preimage,arcSplit_axis] using hbox t ht 0 (by simp [hδ.le])⟩


end Poincare4D.ManifoldArcRealization.Noncompact
