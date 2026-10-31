import GlobalSignedPushOffTarget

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

/-- The label map lands in the literal whole-source intersection set using
the actual global range theorem; no presumed finite model is substituted. -/
def sourceHitMap (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0)
    (a : P.representatives × Bool) : globalSourceHits G δ :=
  ⟨indexedSourcePair G δ a,by rw [D.source_pairs δ hd hn]; exact mem_range_self a⟩

theorem sourceHitMap_injective (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) :
    Injective (sourceHitMap D δ hd hn) := by
  intro a b h
  exact D.source_pairs_injective δ hd hn (congrArg Subtype.val h)

theorem sourceHitMap_surjective (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) :
    Surjective (sourceHitMap D δ hd hn) := by
  intro q
  have hq : q.val ∈ range (indexedSourcePair G δ) := by
    rw [← D.source_pairs δ hd hn]
    exact q.property
  obtain ⟨a,ha⟩ := hq
  exact ⟨a,Subtype.ext ha⟩

/-- Its inverse is the unique real source-pair label, also for empty sets. -/
def sourceHitEquiv (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) :
    (P.representatives × Bool) ≃ globalSourceHits G δ :=
  Equiv.ofBijective (sourceHitMap D δ hd hn)
    ⟨sourceHitMap_injective D δ hd hn,sourceHitMap_surjective D δ hd hn⟩

theorem sourceHitEquiv_val (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) (a : P.representatives × Bool) :
    (sourceHitEquiv D δ hd hn a).val = indexedSourcePair G δ a := rfl

theorem sourceHitEquiv_inverse (D : SameGGlobalPushOffData G) (δ : ℂ)
    (hd : δ ∈ ball (0 : ℂ) D.epsilon) (hn : δ ≠ 0) (q : globalSourceHits G δ) :
    q.val = indexedSourcePair G δ ((sourceHitEquiv D δ hd hn).symm q) := by
  exact (congrArg Subtype.val ((sourceHitEquiv D δ hd hn).apply_symm_apply q)).symm

/-- Membership and physical-equality proofs are propositions, so the actual
operator does not depend on which witnesses identify the SAME intersection. -/
theorem hitNativeOperator_left (δ : ℂ) (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (i : P.representatives) (hz : leftBase G i δ ∈ unitDisk)
    (he : leftPush G i δ (leftOffset G i δ) = cap (leftBase G i δ)) :
    hitNativeOperator G δ N e (e (i,false)) = leftNativeOperator G i δ hz he := by
  simp only [hitNativeOperator, Equiv.symm_apply_apply]
  rfl

theorem hitNativeOperator_right (δ : ℂ) (N : ∀ i, NativePushOperators G i δ)
    (e : (P.representatives × Bool) ≃ globalSourceHits G δ)
    (i : P.representatives) (hz : rightBase G i δ ∈ unitDisk)
    (he : rightPush G i δ (rightOffset G i δ) = cap (rightBase G i δ)) :
    hitNativeOperator G δ N e (e (i,true)) = rightNativeOperator G i δ hz he := by
  simp only [hitNativeOperator, Equiv.symm_apply_apply]
  rfl

end Poincare4D.ActualSameGGlobalSignedPushOff
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.sourceHitEquiv_inverse
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_left
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.hitNativeOperator_right
