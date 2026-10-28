import NativeComplementaryDifferenceCore

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualOriginalIsolatedMixedPlumbing
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open CoreReembedding.WhitneyGeneralPosition ManifoldRelativeImmersion
open ActualDoublePointNormalForm ActualDoublePointPlumbing
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {f g : ℂ → X} {x y : ℂ} {q : X}

omit [IsManifold JFour ∞ X] in
/-- Compact images of the FULL physical source remainders exclude all other
branches from a genuine neighborhood of the actual mixed intersection. -/
theorem mixed_branch_isolation (hf : Continuous f) (hg : Continuous g)
    (S K : Set ℂ) (hS : IsCompact S) (hK : IsCompact K)
    (C : DoublePointNormalForm f g x y q)
    (hleft : ∀ z∈S, f z=q → z=x) (hright : ∀ z∈K, g z=q → z=y) :
    ∃ N : Set X, IsOpen N ∧ q∈N ∧ N⊆C.chart.source ∧
      (∀ z∈S, f z∈N → z∈ball x C.radius) ∧
      (∀ z∈K, g z∈N → z∈ball y C.radius) := by
  let A := f '' (S\ball x C.radius)
  let B := g '' (K\ball y C.radius)
  have hA : IsClosed A := ((hS.diff isOpen_ball).image hf).isClosed
  have hB : IsClosed B := ((hK.diff isOpen_ball).image hg).isClosed
  have hqA : q∉A := by
    rintro ⟨z,hz,heq⟩
    apply hz.2
    rw [hleft z hz.1 heq]
    exact mem_ball_self C.radius_pos
  have hqB : q∉B := by
    rintro ⟨z,hz,heq⟩
    apply hz.2
    rw [hright z hz.1 heq]
    exact mem_ball_self C.radius_pos
  let N := C.chart.source ∩ (A∪B)ᶜ
  refine ⟨N,C.chart.open_source.inter (hA.union hB).isOpen_compl,
    ⟨C.center_mem,fun h => h.elim hqA hqB⟩,inter_subset_left,?_,?_⟩
  · intro z hz hzN
    by_contra hn
    exact hzN.2 (Or.inl ⟨z,⟨hz,hn⟩,rfl⟩)
  · intro z hz hzN
    by_contra hn
    exact hzN.2 (Or.inr ⟨z,⟨hz,hn⟩,rfl⟩)

end Poincare4D.ActualOriginalIsolatedMixedPlumbing
#print axioms Poincare4D.ActualOriginalIsolatedMixedPlumbing.mixed_branch_isolation
