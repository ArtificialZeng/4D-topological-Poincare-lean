import ActualSelfPairsConsumer
import RelativePairCoverConsumer

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteSelfTransversality
open ManifoldRelativeImmersion ActualImmersionSelfPairs

/-- RAW finite global relative self-transversality for the original actual
rank-two map. Protected compact-source injectivity is honest input; a
successful perturbation, chart family, rank certificate, cover, separation
radius or transverse pair region is not input. No triples/framing/DET claim. -/
def finiteSelfTransversalityTarget : Prop :=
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
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite

end Poincare4D.ActualFiniteSelfTransversality
