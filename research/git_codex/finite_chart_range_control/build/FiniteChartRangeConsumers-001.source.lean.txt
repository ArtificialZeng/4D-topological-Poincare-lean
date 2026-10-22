import FiniteChartRangeControl

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
open CoreReembedding.WhitneyGeneralPosition
open Poincare4D.ManifoldRelativeImmersion
variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]

/-- The exact frozen compact/finite margin contract. -/
theorem exactMarginConsumer : finiteChartMarginTarget (X:=X) := finiteChartMarginTarget_holds
/-- The exact frozen actual path/paste preservation contract. -/
theorem exactPreservationConsumer : finiteChartPreservationTarget (X:=X) :=
  chartPath_preserves_finite_constraints

/-- The literal requested margin, without the extra whole-B clause. -/
theorem exact_requested_margin
    {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (hδ : Continuous δ) (B : Set ℂ) (hB : IsCompact B)
    (hchart : MapsTo δ B e.source) (A : ι → Set ℂ) (O : ι → Set X)
    (hA : ∀ i, IsCompact (A i)) (hO : ∀ i, IsOpen (O i))
    (hAO : ∀ i, MapsTo δ (A i) (O i)) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ i z, z ∈ A i ∩ B → ∀ y : Ambient,
      ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O i := by
  obtain ⟨ε,hε,_,H⟩ := exists_finite_chart_margin e δ hδ B hB hchart A O hA hO hAO
  exact ⟨ε,hε,H⟩

/-- Direct finite-induction consumer with actual FUTURE partial chart sources,
not a certificate claiming that those future ranges survive. -/
theorem preserve_future_chart_sources
    {ι : Type*} [Fintype ι]
    (e : PartialDiffeomorph JFour ICoord X Ambient ∞)
    (future : ι → PartialDiffeomorph JFour ICoord X Ambient ∞)
    (δ : ℂ → X) (hδ : Continuous δ) (B : Set ℂ) (hB : IsCompact B)
    (hchart : MapsTo δ B e.source) (A : ι → Set ℂ)
    (hA : ∀ i, IsCompact (A i)) (hfuture : ∀ i, MapsTo δ (A i) (future i).source) :
    ∃ ε : ℝ, 0 < ε ∧
    ∀ (c g : ℂ → Ambient) (V : Set ℂ) (_hV : IsOpen V) (_hVB : V ⊆ B)
      (_heq : EqOn c (e ∘ δ) V) (_hsmall : ∀ z ∈ V, ‖g z-c z‖ < ε),
      (∀ t z, z ∈ V → coordinateSegment c g (t,z) ∈ e.target) ∧
      (∀ (t : unitInterval) i,
        MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (future i).source) ∧
      ∀ i, MapsTo (chartPaste e δ g V) (A i) (future i).source :=
  chartPath_preserves_finite_constraints e δ hδ B hB hchart A
    (fun i => (future i).source) hA (fun i => (future i).open_source) hfuture

#print axioms exists_finite_chart_margin
#print axioms chartPath_preserves_finite_constraints
#print axioms exact_requested_margin
#print axioms preserve_future_chart_sources
#print preserve_future_chart_sources

end Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl
