import ActualOriginalHighLevelResidents

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualOriginalBoundedPaths
open ProperCobordism OriginalCountableMorseDecomposition ActualOriginalLevelResidents
open NativeComparisonTransport DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- A genuine path in the original W from any actual point to the original
cap-Euclidean origin, with a finite upper height bound for the SAME returned
realization's function. The path and bound are produced before any strip. -/
theorem exists_bounded_original_seed_path (R R' : OriginalRealization U)
    (p : CappedCylinder (U:Set P)) :
    ∃ B : ℝ, ∃ γ : Path p (top (U:Set P) (originalTopSeed R)),
      ∀ t, R'.function (γ t)<B := by
  let : SimplyConnectedSpace (CappedCylinder (U:Set P)) := R.simply_connected
  let γ : Path p (top (U:Set P) (originalTopSeed R)) :=
    Classical.choice (PathConnectedSpace.joined p _)
  have hc : IsCompact (range (fun t => R'.function (γ t))) :=
    isCompact_range (R'.data.smooth.continuous.comp γ.continuous)
  obtain ⟨B,hB⟩ := hc.bddAbove
  refine ⟨B+1,γ,fun t => ?_⟩
  have := hB ⟨t,rfl⟩
  linarith

/-- Produce a cofinal ORIGINAL regular cut strictly above the entire real
seed path and an arbitrary requested threshold. This is a pre-strip
producer; endpoint regularity is not whole-window physical regularity. -/
theorem exists_original_seed_path_regular_cut (R R' : OriginalRealization U)
    (htop : R'.top_function=R.top_function)
    (p : CappedCylinder (U:Set P)) (c : ℝ) :
    ∃ n : ℕ, c<R'.inputs.level n ∧
      (∃ γ : Path p (top (U:Set P) (originalTopSeed R)),
        ∀ t,R'.function (γ t)<R'.inputs.level n) ∧
      R'.function (top (U:Set P) (originalTopSeed R))=R.top_function (originalTopSeed R) ∧
      (∀ x,R'.function x=R'.inputs.level n →
        ¬IsCriticalPointAt nativeModel R'.function x) ∧
      (∀ x,R'.bottom_function x=R'.inputs.level n →
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.bottom_function x) ∧
      (∀ x,R'.top_function x=R'.inputs.level n →
        ¬IsCriticalPointAt 𝓘(ℝ,Euclidean4) R'.top_function x) := by
  obtain ⟨B,γ,hγ⟩ := exists_bounded_original_seed_path R R' p
  obtain ⟨n,hn⟩ := R'.inputs.cofinal (max c B)
  have hc : c<R'.inputs.level n := (le_max_left _ _).trans_lt hn
  have hB : B<R'.inputs.level n := (le_max_right _ _).trans_lt hn
  refine ⟨n,hc,⟨γ,fun t => (hγ t).trans hB⟩,?_,?_,?_,?_⟩
  · rw [R'.top_baseline,htop]
  · intro x hx
    exact R'.inputs.regular n x ⟨hx.ge,hx.le.trans (R'.inputs.lower n).le⟩
  · intro x hx
    exact R'.inputs.bottom_regular n x ⟨hx.ge,hx.le.trans (R'.inputs.lower n).le⟩
  · intro x hx
    exact R'.inputs.top_regular n x ⟨hx.ge,hx.le.trans (R'.inputs.lower n).le⟩

end Poincare4D.ActualOriginalBoundedPaths
