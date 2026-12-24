import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step1_W2ZeroFiveClosure5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! The trade input is the prepared cap-free strict-wall source after extremal
elimination. The conclusion retains the exact radial control and collar,
without requiring a finite-stage surgery-plan certificate. -/
set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold BigOperators Classical

/-- Local trade of a marked bad critical point, allowing new good criticals.
No new bad points are introduced; every remaining bad point is a surviving
original bad point with its original index. The support radius is uniform. -/
def W2WallTrappedTradeMove5D (k : Fin 6) (d : ℝ) : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S.toBoundedSpread →
    W2CapFreeSlabs5D S → W2LocalDistinctCriticalHeights5D S →
    HasControlledEndPaths5D S.toBoundedSpread 1 →
    ∀ p : CappedInterior U, IsCriticalPt 5 (S.F_self ∘ Subtype.val) p → S.critIdx p = k →
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T)
      (K : Set (CappedInterior U)),
      IsCompact K ∧ (∀ x ∈ K, |S.r_sm x.1-S.r_sm p.1| ≤ d) ∧
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ W2LocalDistinctCriticalHeights5D T ∧
      (∀ x ∉ K, T.F_self x.1 = S.F_self x.1 ∧ T.X_self.toFun x = S.X_self.toFun x) ∧
      W2No05 T.toBoundedSpread ∧
      (∀ x : CappedInterior U, IsCriticalPt 5 (T.F_self ∘ Subtype.val) x →
        ((T.critIdx x).1 = 1 ∨ (T.critIdx x).1 = 4) →
        IsCriticalPt 5 (S.F_self ∘ Subtype.val) x ∧ S.critIdx x = T.critIdx x) ∧
      (¬ IsCriticalPt 5 (T.F_self ∘ Subtype.val) p ∨
        ((T.critIdx p).1 ≠ 1 ∧ (T.critIdx p).1 ≠ 4))

/-- Direct prepared-source trade. Only the two non-middle indices have
been removed from this already controlled no-extremum Morse structure. -/
def W2WallTrappedOneFourTrade5D : Prop :=
  ∀ {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
    [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P] [ContractibleSpace P]
    {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
    {δ : ControlRadius}
    (S : WallTrappedSelfIndexedStructure hU D eU δ) (C : CappedBoundaryCollarData5D S),
    (∀ t : HalfLine, δ t ≤ 1 / 8) → W2No05 S.toBoundedSpread →
    W2CapFreeSlabs5D S → W2LocalDistinctCriticalHeights5D S →
    HasControlledEndPaths5D S.toBoundedSpread 1 →
    ∃ (T : WallTrappedSelfIndexedStructure hU D eU δ) (_ : CappedBoundaryCollarData5D T),
      T.Wctrl = S.Wctrl ∧ T.r_sm = S.r_sm ∧ T.slabCut = S.slabCut ∧
      T.δ_wall = S.δ_wall ∧ W2Pure23 T.toBoundedSpread

end Poincare4DModern.Outer
