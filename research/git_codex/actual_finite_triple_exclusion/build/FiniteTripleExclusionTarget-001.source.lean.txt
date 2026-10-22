import LocalTripleFinal
import FiniteSelfTransversalityFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteTripleExclusion
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualLocalTripleExclusion

/-- Actual ordered threefold coincidences, with all three source points distinct. -/
def selfTriples {X : Type} (d : ℂ → X) (S : Set ℂ) : Set Triple :=
  {q | q.1 ∈ S ∧ q.2.1 ∈ S ∧ q.2.2 ∈ S ∧
    q.1 ≠ q.2.1 ∧ q.1 ≠ q.2.2 ∧ q.2.1 ≠ q.2.2 ∧
    d q.1 = d q.2.1 ∧ d q.1 = d q.2.2}

/-- The original finite-source geometric general-position step. Every target
condition concerns the same actual map and native four-dimensional manifold.
Neither a successful finite cover nor a perturbation certificate is input. -/
def finiteTripleExclusionTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (_hS : IsCompact S) (_hU : IsOpen U)
    (_himm : ∀ z ∈ S, Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z ∈ S, JFour.IsInteriorPoint (d z))
    (_htrans : NativeSelfTransverse d S) (_hprotected : InjOn d (S \ U)),
    ∃ β : ℂ → X, ContMDiff IPlane JFour ∞ β ∧
      (∀ z ∈ S, Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z ∈ S, JFour.IsInteriorPoint (β z)) ∧
      NativeSelfTransverse β S ∧ RelativeReplacement d β U ∧
      selfTriples β S = ∅ ∧ (selfPairs β S).Finite ∧
      ActualPairInvolution β S ∧ (doublePointImages β S).Finite

end Poincare4D.ActualFiniteTripleExclusion
