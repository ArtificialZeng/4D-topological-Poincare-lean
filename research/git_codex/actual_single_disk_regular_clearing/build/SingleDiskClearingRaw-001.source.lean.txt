import SingleDiskClearingMain

noncomputable section
set_option autoImplicit false
set_option linter.unusedVariables false
set_option backward.isDefEq.respectTransparency false
open Set Filter Metric Topology
open scoped ContDiff Manifold
namespace Poincare4D.ActualSingleDiskRegularClearing
open ManifoldArcRealization.FiniteFamilyDiskClearing

/-- One actual disk in the genuine boundaryless four-dimensional working
manifold. Initial smoothness, immersion and properness are taken from Position.
No successful clearing, homotopy or moved map is supplied as an input. -/
theorem actual_single_disk_regular_clearing :
  ∀ {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {H' M : Type*} [TopologicalSpace H'] [TopologicalSpace M] [T2Space M]
    [ChartedSpace H' M] (J : ModelWithCorners ℝ V H') [J.Boundaryless]
    [IsManifold J ∞ M] [CompactlyCoherentSpace M]
    {H N : Type*} [TopologicalSpace H] [TopologicalSpace N] [T2Space N]
    [ChartedSpace H N] (I : ModelWithCorners ℝ ℂ H),
    Module.finrank ℝ V = 4 →
    ∀ (metric : DifferentialGeometry.SmoothRiemannianMetric J M)
      (δ : ℂ → M), ContinuousOn δ (closedBall (0 : ℂ) 1) →
    ∀ E : Set ℂ, E.Finite → ContMDiffOn 𝓘(ℝ,ℂ) J ∞ δ Eᶜ →
    (∀ z, ‖z‖ ≤ 1 → z ∉ E → Function.Injective (mfderiv 𝓘(ℝ,ℂ) J δ z)) →
    (∀ z, ‖z‖ ≤ 1 → z ∉ E → ∀ w, ‖w‖ ≤ 1 → δ w = δ z → w = z) →
    ∀ q : ℂ, ‖q‖ = 1 → q ∉ E →
    ∀ f : C(N,M), Position (I:=I) (J:=J) f δ E q →
    ∀ P : Set N, P ⊆ f ⁻¹' (δ '' sphere (0 : ℂ) 1) →
    ∃ g : C(N,M), Position (I:=I) (J:=J) g δ E q ∧
      Disjoint (range g) (δ '' ball (0 : ℂ) 1) ∧
      Nonempty (f.HomotopyRel g P) ∧ (∀ x ∈ P, g x = f x) ∧
      BoundaryAgreement f g (fun _ : Unit => δ) ∧
      RegularStep (I:=I) (J:=J) P f g
 := singleDiskRegularClearingTarget_holds

end Poincare4D.ActualSingleDiskRegularClearing

#print axioms Poincare4D.ActualSingleDiskRegularClearing.actual_single_disk_regular_clearing
