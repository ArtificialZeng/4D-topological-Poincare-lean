import GlobalSignedPushOffBounds
import GlobalSignedPushOffSum

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualSameGGlobalSignedPushOff
open Set Function Metric Topology
open scoped Manifold ContDiff BigOperators
open ManifoldRelativeImmersion ActualImmersionNormalFrame ActualImmersionSelfPairs
open ActualGlobalPlumbingCompatibility OriginalRawGenericWhitneyFilling
open ActualTriangularPlumbingIsotopy ActualSameGGlobalPushOff ActualSameGPushOffNativeSign

/-- Actual shifted-derivative supplier, internally supplied numeric bounds,
and the proven whole-source hit bijection. No sign/sum success hypothesis. -/
theorem globalSignedPushOffFromDataTarget_holds : globalSignedPushOffFromDataTarget := by
  intro X _ _ _ _ cap hdCap P G hfree oX D δ hd hn
  have hNative := fun i : P.representatives =>
    actual_same_g_push_native_sign X cap hdCap P G hfree oX i δ
      (nativePushBounds_of_global D δ hd hn i)
  choose N hLN hRN hLS hRS using hNative
  let e := sourceHitEquiv D δ hd hn
  have hSigns : ∀ q, nativeSign (hitNativeOperator G δ N e q) =
      originalNativeTag G (e.symm q).1 :=
    hitNativeSign_of_native_signs δ N e hLS hRS
  exact ⟨{
    operators := N
    left_det_nonzero := hLN
    right_det_nonzero := hRN
    left_sign := hLS
    right_sign := hRS
    hitEquiv := e
    hit_equiv_val := sourceHitEquiv_val D δ hd hn
    inverse_hit_source := sourceHitEquiv_inverse D δ hd hn
    hit_left := hitNativeOperator_left δ N e
    hit_right := hitNativeOperator_right δ N e
    hit_det_nonzero := hitNativeOperator_nonzero δ N e hLN hRN
    hit_sign := hSigns
    total := globalHitNativeSum_of_signs D δ hd hn N e hSigns }⟩

/-- The actual global packet is also supplied internally. The final theorem
only retains the real smooth cap, SAME free-map identity, and ambient
orientation inputs; it does not assume positive free framing or Euler zero. -/
theorem sameGGlobalSignedPushOffTarget_holds : sameGGlobalSignedPushOffTarget := by
  intro X _ _ _ _ cap hdCap P G hfree oX
  obtain ⟨D⟩ := sameGGlobalPushOffTarget_holds X cap unitDisk
    (isCompact_closedBall (0 : ℂ) 1) P G
  exact ⟨D,globalSignedPushOffFromDataTarget_holds X cap hdCap P G hfree oX D⟩

end Poincare4D.ActualSameGGlobalSignedPushOff
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.globalSignedPushOffFromDataTarget_holds
#print axioms Poincare4D.ActualSameGGlobalSignedPushOff.sameGGlobalSignedPushOffTarget_holds
