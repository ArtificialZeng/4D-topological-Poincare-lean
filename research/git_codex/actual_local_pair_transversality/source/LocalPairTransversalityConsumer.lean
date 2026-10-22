import LocalPairPerturbation

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualLocalPairTransversality
open ManifoldRelativeImmersion ManifoldRelativeCompletion
open CoreReembedding.WhitneyGeneralPosition ActualImmersionSelfPairs

theorem exact_expanded_raw_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (U : Set ℂ) (_hU : IsOpen U) (x y : ℂ) (_hx : x∈U)
    (_hne : x≠y) (_hxy : d x=d y) (_hint : JFour.IsInteriorPoint (d x)),
    let e := nativeInteriorChart (d x)
    ∃ (ρ : ℂ → ℝ) (V : Set (ℂ × ℂ)) (η : ℝ),
      ContMDiff IPlane 𝓘(ℝ) ∞ ρ ∧ HasCompactSupport ρ ∧
      (∀ z, ρ z∈Icc (0 : ℝ) 1) ∧ tsupport ρ⊆U∩d ⁻¹' e.source ∧
      IsOpen V ∧ (x,y)∈V ∧
      (∀ p∈V, ρ p.1=1 ∧ ρ p.2=0 ∧ d p.1∈e.source ∧ d p.2∈e.source) ∧
      0<η ∧
      ContMDiffOn (ICoord.prod IPlane) JFour ∞
        (fun q : Ambient × ℂ => e.patchMap d (fun z => e (d z)-ρ z • q.1) q.2)
        (ball 0 η ×ˢ univ) ∧
      ∀ ε>0, ∃ (v : Ambient) (β : ℂ → X), ‖v‖<min ε η ∧
        β=e.patchMap d (fun z => e (d z)-ρ z • v) ∧
        ContMDiff IPlane JFour ∞ β ∧ RelativeReplacement d β U ∧
        (∀ z, d z∈e.source → β z∈e.source ∧
          e (β z)=e (d z)-ρ z • v ∧ ‖e (β z)-e (d z)‖<ε) ∧
        NativePairSurjectiveOn β V ∧ NativePairComplementaryOn β V :=
  localPairTransversalityTarget_holds

/-- Explicit adapter to the preceding exact native-transversality interface.
Coverage of all pairs is a separate finite/global obligation, not asserted by
the local perturbation theorem. -/
theorem nativeSelfTransverse_of_covered_pair_region
    {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]
    (β : ℂ → X) (V : Set (ℂ × ℂ)) (A : Set ℂ)
    (hc : NativePairComplementaryOn β V)
    (hcover : ∀ x∈A, ∀ y∈A, x≠y → β x=β y → (x,y)∈V) :
    NativeSelfTransverse β A := by
  intro x hx y hy hne h
  have hcomp := hc (x,y) (hcover x hx y hy hne h) h
  exact hcomp.2.2

#print axioms exact_expanded_raw_consumer
#print axioms nativeSelfTransverse_of_covered_pair_region
end Poincare4D.ActualLocalPairTransversality
