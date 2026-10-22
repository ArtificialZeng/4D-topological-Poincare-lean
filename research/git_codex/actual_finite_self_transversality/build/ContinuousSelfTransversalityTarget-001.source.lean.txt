import FiniteSelfTransversalityConsumer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs

/-- Full ORIGINAL continuous-map analytic input, with genuine protected-set
injectivity. No supplied smooth immersion, genericity, chart, cover, margin,
rank-preserving parameter or successful relative replacement is an input. -/
def continuousSelfTransversalityTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (δ : ℂ → X) (_hδ : Continuous δ) (S N U : Set ℂ)
    (_hS : IsCompact S) (_hN : IsCompact N) (_hU : IsOpen U) (_hNU : N⊆U) (_hUS : U⊆S)
    (_hsmooth : ∀ z, z∉N → ContMDiffAt IPlane JFour ∞ δ z)
    (_himm : ∀ z∈S, z∉U → Injective (mfderiv IPlane JFour δ z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (δ z))
    (_hprotected : InjOn δ (S \ U)),
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement δ β U ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite

end Poincare4D.ActualFiniteSelfTransversality
