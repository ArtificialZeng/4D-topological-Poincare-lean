import H1I2Components
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The accepted trace retraction gives actual ambient and stratum paths. -/
theorem stratRetract_component_paths {T K : Set (W U)} (h : StratRetract U T K) :
    ∃ r : T → W U, Continuous r ∧ (∀ x, r x ∈ K) ∧
      (∀ x : T, JoinedIn T x.val (r x)) ∧
      (∀ (s : Side) (x : T), x.val ∈ sideSet U s →
        JoinedIn (T ∩ sideSet U s) x.val (r x)) := by
  obtain ⟨hKT, H, hzero, hstay, hone, hfix, hbottom, htop⟩ := h
  let r : T → W U := fun x => H (1, x)
  have hr : Continuous r := H.continuous.comp (continuous_const.prodMk continuous_id)
  refine ⟨r, hr, hone, ?_, ?_⟩
  · intro x
    let γ : Path x.val (r x) :=
      ⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        hzero x, rfl⟩
    exact ⟨γ, fun t => hstay t x⟩
  · intro s x hx
    let γ : Path x.val (r x) :=
      ⟨⟨fun t => H (t, x), H.continuous.comp (continuous_id.prodMk continuous_const)⟩,
        hzero x, rfl⟩
    refine ⟨γ, ?_⟩
    intro t
    refine ⟨hstay t x, ?_⟩
    cases s with
    | bottom => exact hbottom t x hx
    | top => exact htop t x hx
end Poincare4D.H1.Handle.H1I2
