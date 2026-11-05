import NativeHitExchangeCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualNativeTubeRoleSymmetry
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- Only the exact physical-hit matching leaf is supplied here. The signed
GLOBAL nativeTubeRoleSymmetryTarget is still unproved and not exported as proof. -/
theorem actual_native_hit_exchange : nativeHitExchangeTarget := nativeHitExchangeTarget_holds

/-- Entire exact leaf raw type, including complete physical meetings and signed sums. -/
theorem actual_native_hit_exchange_literal :
∀ (X : Type) [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (r s : ℝ) (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
    (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
    (a : NormalBall r) (b : NormalBall s),
    ∃E : nativeHits O T Q S a b ≃ nativeHits Q S O T b a,
      (∀z,sliceMap Q S b (E z).val=sliceMap O T a z.val) ∧
      (∀z,sliceMap O T a (E.symm z).val=sliceMap Q S b z.val) ∧
      (Finite (nativeHits O T Q S a b) ↔ Finite (nativeHits Q S O T b a)) ∧
      ∀w : nativeHits O T Q S a b → ℤ,
        (∑ᶠ z : nativeHits O T Q S a b,w z)=
          ∑ᶠ z : nativeHits Q S O T b a,w (E.symm z) := actual_native_hit_exchange

#print axioms actual_native_hit_exchange
#print axioms actual_native_hit_exchange_literal
end Poincare4D.ActualNativeTubeRoleSymmetry
