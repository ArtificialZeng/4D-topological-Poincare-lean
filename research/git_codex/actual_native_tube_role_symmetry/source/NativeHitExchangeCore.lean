import NativeTubeRoleSymmetryTarget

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


variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {r s : ℝ} (O : Opens X) (T : NormalSphereProduct r ≃ₘ⟮NormalProductModel,JFour⟯ O)
  (Q : Opens X) (S : NormalSphereProduct s ≃ₘ⟮NormalProductModel,JFour⟯ Q)
  (a : NormalBall r) (b : NormalBall s)

-- Actual embedded original metric-source normal slice is injective.
omit [IsManifold JFour ∞ X] in
theorem sliceMap_injective : Injective (sliceMap O T a) :=
  (normalSlice_closedEmbedding O T a).injective.comp cellSphereDiffeomorph.symm.injective

/-- The unique opposite source parameter of the SAME physical meeting.
Existence is exactly the full hit predicate; uniqueness comes from actual tube embedding. -/
def exchangedHit (z : nativeHits O T Q S a b) : nativeHits Q S O T b a := by
  have hz : ∃w,sliceMap Q S b w=sliceMap O T a z.val := z.property
  refine ⟨Classical.choose hz,?_⟩
  exact ⟨z.val,(Classical.choose_spec hz).symm⟩

theorem exchangedHit_point (z : nativeHits O T Q S a b) :
    sliceMap Q S b (exchangedHit O T Q S a b z).val=sliceMap O T a z.val :=
  Classical.choose_spec z.property

/-- Both source hit sets carry the identical complete physical intersection;
no truncation, transversality, count/sign or normal-compatibility success is input. -/
def actualHitExchange : nativeHits O T Q S a b ≃ nativeHits Q S O T b a where
  toFun := exchangedHit O T Q S a b
  invFun := exchangedHit Q S O T b a
  left_inv z := by
    apply Subtype.ext
    apply sliceMap_injective O T a
    exact (exchangedHit_point Q S O T b a (exchangedHit O T Q S a b z)).trans
      (exchangedHit_point O T Q S a b z)
  right_inv z := by
    apply Subtype.ext
    apply sliceMap_injective Q S b
    exact (exchangedHit_point O T Q S a b (exchangedHit Q S O T b a z)).trans
      (exchangedHit_point Q S O T b a z)

/-- Finite hit sets and arbitrary signed sums transport through the real source
exchange. This supplies the combinatorial leaf only, not the global degree/unit theorem. -/
theorem nativeHitExchangeTarget_holds : nativeHitExchangeTarget := by
  intro X _ _ _ _ r s O T Q S a b
  let E := actualHitExchange O T Q S a b
  refine ⟨E,exchangedHit_point O T Q S a b,exchangedHit_point Q S O T b a,?_,?_⟩
  · constructor
    · intro h
      let _ := h
      exact Finite.of_equiv (nativeHits O T Q S a b) E
    · intro h
      let _ := h
      exact Finite.of_equiv (nativeHits Q S O T b a) E.symm
  · intro w
    apply finsum_eq_of_bijective E E.bijective
    intro z
    rw [E.symm_apply_apply]

#print axioms sliceMap_injective
#print axioms exchangedHit
#print axioms exchangedHit_point
#print axioms actualHitExchange
#print axioms nativeHitExchangeTarget_holds
end Poincare4D.ActualNativeTubeRoleSymmetry
