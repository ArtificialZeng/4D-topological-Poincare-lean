import FiniteSelfTransversalityFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs

theorem exact_original_expanded_consumer :
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (_hS : IsCompact S) (_hU : IsOpen U)
    (_himm : ∀ z∈S, Injective (mfderiv IPlane JFour d z))
    (_hinterior : ∀ z∈S, JFour.IsInteriorPoint (d z))
    (_hprotected : InjOn d (S \ U)),
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S, JFour.IsInteriorPoint (β z)) ∧ RelativeReplacement d β U ∧
      NativeSelfTransverse β S ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite :=
  finiteSelfTransversalityTarget_holds

#print axioms exact_original_expanded_consumer
end Poincare4D.ActualFiniteSelfTransversality
