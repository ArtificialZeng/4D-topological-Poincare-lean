import H1I2EndpointCollars
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport
variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Actual negative-time collar axes are smooth, injective, exterior at positive
parameter, and preserve each side stratum. This is a seed-construction ingredient. -/
theorem collar_axis {X : Set (W U)} (N : NeatFrontier U X)
    {R : Set (W U)} {ε : ℝ} (C : HCLevelCollars N R ε)
    (w : W U) (hw : w ∈ R) (hlevel : N.ρ w = N.c) :
    ∃ γ : ℝ → W U,
      γ 0 = w ∧ ContMDiffOn 𝓘(ℝ) nativeModel ∞ γ (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo (-ε) ε, N.ρ (γ t) = N.c-t) ∧
      InjOn γ (Ioo (-ε) ε) ∧
      (∀ t ∈ Ioo 0 ε, γ t ∉ X) ∧
      ∀ t ∈ Ioo (-ε) ε, ∀ s : Side,
        (γ t ∈ sideSet U s ↔ w ∈ sideSet U s) := by
  let γ : ℝ → W U := fun t => C.fflow (w,-t)
  have hneg : ∀ t ∈ Ioo (-ε) ε, -t ∈ Ioo (-ε) ε := by
    intro t ht; constructor <;> linarith [ht.1,ht.2]
  have hmaps : MapsTo (fun t:ℝ => (w,-t)) (Ioo (-ε) ε) (R ×ˢ Ioo (-ε) ε) :=
    fun t ht => ⟨hw,hneg t ht⟩
  have hpair : ContMDiff 𝓘(ℝ) (nativeModel.prod 𝓘(ℝ)) ∞ (fun t:ℝ => (w,-t)) :=
    contMDiff_const.prodMk (contDiff_neg.contMDiff)
  have hsmooth : ContMDiffOn 𝓘(ℝ) nativeModel ∞ γ (Ioo (-ε) ε) :=
    C.fflow_smooth.comp hpair.contMDiffOn hmaps
  have hρ : ∀ t ∈ Ioo (-ε) ε, N.ρ (γ t) = N.c-t := by
    intro t ht
    simpa only [γ, hlevel, sub_eq_add_neg] using C.fflow_level w hw (-t) (hneg t ht)
  refine ⟨γ, ?_, hsmooth, hρ, ?_, ?_, ?_⟩
  · simpa only [γ, neg_zero] using C.fflow_zero w hw
  · intro t ht s hs heq
    have hh := congrArg N.ρ heq
    rw [hρ t ht,hρ s hs] at hh
    linarith
  · intro t ht
    exact collar_negative_exterior N C hw hlevel (by constructor <;> linarith [ht.1,ht.2]) (by linarith [ht.1])
  · intro t ht s
    exact C.fflow_strata w hw (-t) (hneg t ht) s
end Poincare4D.H1.Handle.H1I2.ARCTransport
