import FiniteTripleConsumer
import ContinuousSelfTransversality

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteSelfTransversality

/-- The ORIGINAL continuous-map consumer. The genuine smooth approximation,
relative immersion, finite self-transversality and no-triple producers are
composed. The protected subset retains the original map's injectivity. This
does not claim framing, prescribed corners, embedded disks, or DET. -/
theorem original_continuous_map_finite_general_position
    (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) (hδ : Continuous δ) (S N U : Set ℂ)
    (hS : IsCompact S) (hN : IsCompact N) (hU : IsOpen U) (hNU : N⊆U) (hUS : U⊆S)
    (hsmooth : ∀ z,z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (himm : ∀ z∈S,z∉U → Injective (mfderiv IPlane JFour δ z))
    (hint : ∀ z∈S,JFour.IsInteriorPoint (δ z)) (hprotected : InjOn δ (S \ U)) :
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S,Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S,JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β S ∧ RelativeReplacement δ β U ∧
      (∀ x∈S,∀ y∈S,∀ z∈S,x≠y → x≠z → y≠z → ¬(β x=β y ∧ β x=β z)) ∧
      (selfPairs β S).Finite ∧ ActualPairInvolution β S ∧ (doublePointImages β S).Finite := by
  obtain ⟨d,hd,hdimm,hdint,hrep,hdtrans,_hfinite,_hswap,_himages⟩ :=
    continuousSelfTransversalityTarget_holds X δ hδ S N U hS hN hU hNU hUS
      hsmooth himm hint hprotected
  have hdprotected : InjOn d (S \ U) := by
    obtain ⟨_hd,C,_hC,hCU,hg,_H,_hend,_hfix⟩ := hrep
    intro x hx y hy heq
    have hx' : d x=δ x := (hg x (fun hc=>hx.2 (hCU hc))).self_of_nhds
    have hy' : d y=δ y := (hg y (fun hc=>hy.2 (hCU hc))).self_of_nhds
    exact hprotected hx hy (hx'.symm.trans (heq.trans hy'))
  obtain ⟨β,hβ,hβimm,hβint,hβtrans,hβrep,hβno,hβfinite,hβswap,hβimages⟩ :=
    original_three_distinct_preimages_absent X d hd S U hS hU hdimm hdint hdtrans hdprotected
  refine ⟨β,hβ,hβimm,hβint,hβtrans,?_,hβno,hβfinite,hβswap,hβimages⟩
  simpa only [union_self] using relativeReplacement_trans hδ hrep hβrep

#print axioms original_continuous_map_finite_general_position
end Poincare4D.ActualFiniteTripleExclusion
