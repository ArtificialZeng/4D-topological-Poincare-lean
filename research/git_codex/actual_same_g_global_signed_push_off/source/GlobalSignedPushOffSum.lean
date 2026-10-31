import GlobalSignedPushOffHits

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalSignedPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualTriangularPlumbingIsotopy ActualSameGGlobalPushOff ActualSameGPushOffNativeSign

variable {X : Type} [TopologicalSpace X] [T2Space X]
  [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
  {cap : ℂ → X} {P : IsolatedDoublePointPacket cap unitDisk}
  {G : CompatiblePlumbingData cap unitDisk P}

/-- All literal source hits have nonzero actual native determinant. -/
theorem hitNativeOperator_nonzero (δ : ℂ) (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (hL : ∀ i, LinearMap.det (leftNativeOperator G i δ (N i).left_mem (N i).left_eq) ≠ 0)
    (hR : ∀ i, LinearMap.det (rightNativeOperator G i δ (N i).right_mem (N i).right_eq) ≠ 0) :
    ∀ q, LinearMap.det (hitNativeOperator G δ N e q) ≠ 0 := by
  intro q
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective q
  cases b
  · rw [hitNativeOperator_left δ N e i (N i).left_mem (N i).left_eq]
    exact hL i
  · rw [hitNativeOperator_right δ N e i (N i).right_mem (N i).right_eq]
    exact hR i

/-- Read actual shifted operator signs through the unique inverse label. -/
theorem hitNativeSign_of_native_signs (δ : ℂ) (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (hL : ∀ i, nativeSign (leftNativeOperator G i δ (N i).left_mem (N i).left_eq) =
      originalNativeTag G i)
    (hR : ∀ i, nativeSign (rightNativeOperator G i δ (N i).right_mem (N i).right_eq) =
      originalNativeTag G i) :
    ∀ q, nativeSign (hitNativeOperator G δ N e q) = originalNativeTag G (e.symm q).1 := by
  intro q
  obtain ⟨⟨i,b⟩,rfl⟩ := e.surjective q
  cases b
  · rw [hitNativeOperator_left δ N e i (N i).left_mem (N i).left_eq]
    simpa only [Equiv.symm_apply_apply] using hL i
  · rw [hitNativeOperator_right δ N e i (N i).right_mem (N i).right_eq]
    simpa only [Equiv.symm_apply_apply] using hR i

/-- Reindex the REAL finite intersection set through its proved equivalence,
then sum the actual determinant signs. This also proves the empty case. -/
theorem globalHitNativeSum_of_signs (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0)
    (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (hS : ∀ q, nativeSign (hitNativeOperator G δ N e q) = originalNativeTag G (e.symm q).1) :
    globalHitNativeSum D δ hd hn N e =
      (letI : Fintype P.representatives := P.representatives_finite.fintype
       2 * ∑ i : P.representatives, originalNativeTag G i) := by
  classical
  let : Fintype P.representatives := P.representatives_finite.fintype
  let : Fintype (globalSourceHits G δ) := (D.source_finite δ hd hn).fintype
  change (∑ q : globalSourceHits G δ, nativeSign (hitNativeOperator G δ N e q)) =
    2 * ∑ i : P.representatives, originalNativeTag G i
  calc
    _ = ∑ a : P.representatives × Bool, nativeSign (hitNativeOperator G δ N e (e a)) :=
      (e.sum_comp _).symm
    _ = ∑ a : P.representatives × Bool, originalNativeTag G a.1 := by
      apply Finset.sum_congr rfl
      intro a _
      simpa only [Equiv.symm_apply_apply] using hS (e a)
    _ = 2 * ∑ i : P.representatives, originalNativeTag G i := by
      simp [Fintype.sum_prod_type,Finset.sum_add_distrib,two_mul]

end Poincare4D.ActualSameGGlobalSignedPushOff
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_nonzero
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeSign_of_native_signs
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.globalHitNativeSum_of_signs
