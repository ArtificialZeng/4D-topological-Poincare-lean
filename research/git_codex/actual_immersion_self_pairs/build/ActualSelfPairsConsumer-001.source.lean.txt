import ActualSelfPairsFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualImmersionSelfPairs
open ManifoldRelativeImmersion

theorem exact_uniform_raw_consumer : uniformSeparationTarget := uniformSeparationTarget_holds
theorem exact_compact_raw_consumer : compactSelfPairsTarget := compactSelfPairsTarget_holds
theorem exact_transverse_raw_consumer : finiteTransverseSelfPairsTarget := finiteTransverseSelfPairsTarget_holds
theorem exact_original_raw_consumer : originalRawConsumerTarget := originalRawConsumerTarget_holds

/-- Explicit original input/output consumer, checked separately from the target
abbreviation. No self-transversality is needed for the actual immersion,
uniform separation or compactness; only the final finite-pair clause uses it. -/
theorem original_map_actual_self_pair_geometry
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) (hδ : Continuous δ) (S N U : Set ℂ)
    (hS : IsCompact S) (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z)) :
    ∃ d : ℂ → X, ContMDiff IPlane JFour ∞ d ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour d z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (d z)) ∧ RelativeReplacement δ d U ∧
      (∃ ε : ℝ, 0<ε ∧ ∀ x∈S, ∀ y∈S, dist x y<ε → d x=d y → x=y) ∧
      IsCompact (selfPairs d S) ∧
      (NativeSelfTransverse d S → (selfPairs d S).Finite ∧ ActualPairInvolution d S ∧
        (doublePointImages d S).Finite) :=
  originalRawConsumerTarget_holds X δ hδ S N U hS hN hU hNU hUS hsmooth himm hinterior

#print axioms exact_uniform_raw_consumer
#print axioms exact_compact_raw_consumer
#print axioms exact_transverse_raw_consumer
#print axioms exact_original_raw_consumer
#print axioms original_map_actual_self_pair_geometry
end Poincare4D.ActualImmersionSelfPairs
