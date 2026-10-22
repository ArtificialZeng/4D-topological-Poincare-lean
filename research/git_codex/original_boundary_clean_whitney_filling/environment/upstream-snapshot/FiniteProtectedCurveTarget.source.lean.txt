import ProtectedCurveConsumer
import FiniteTripleExclusionFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualFiniteProtectedCurveAvoidance
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualFiniteTripleExclusion

/-- ORIGINAL finite protected curves; the whole master/cover/parameters and
curve-clean replacement are outputs. Curves need not be injective or have
finite fibres. All conditions concern the SAME original native4 target. -/
def finiteProtectedCurveAvoidanceTarget : Prop :=
  ∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (d : ℂ → X) (_hd : ContMDiff IPlane JFour ∞ d)
    (S U : Set ℂ) (_hS : IsCompact S) (_hU : IsOpen U)
    (_himm : ∀ z∈S,Injective (mfderiv IPlane JFour d z))
    (_hint : ∀ z∈S,JFour.IsInteriorPoint (d z))
    (_htrans : NativeSelfTransverse d S) (_hno : selfTriples d S=∅)
    (_hprotected : InjOn d (S \ U))
    (m : ℕ) (c : Fin m → ℝ → ℂ) (_hc : ∀ i,ContDiff ℝ ∞ (c i))
    (_hcurve : ∀ i,MapsTo (c i) (Icc (0:ℝ) 1) (S \ U)),
    ∃ β : ℂ → X,ContMDiff IPlane JFour ∞ β ∧
      (∀ z∈S,Injective (mfderiv IPlane JFour β z)) ∧
      (∀ z∈S,JFour.IsInteriorPoint (β z)) ∧ NativeSelfTransverse β S ∧
      selfTriples β S=∅ ∧ RelativeReplacement d β U ∧
      (∀ i,∀ t∈Icc (0:ℝ) 1, ∀ z∈S,β (c i t)=β z → c i t=z) ∧
      (selfPairs β S).Finite ∧ ActualPairInvolution β S ∧ (doublePointImages β S).Finite

end Poincare4D.ActualFiniteProtectedCurveAvoidance
