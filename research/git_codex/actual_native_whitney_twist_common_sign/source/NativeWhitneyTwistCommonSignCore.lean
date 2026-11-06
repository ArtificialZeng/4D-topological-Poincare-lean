import NativeWhitneyTwistOldAxisSignCore
import NativeWhitneyTwistRelativeCoordinatesCore
import IntegerCommonOrientationCore
import TwoSignModel

noncomputable section
set_option autoImplicit false
open Set Function Bundle Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistCommonSign
open ActualBoundaryTwistStrip (Four)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistModel lowerTwistBaseline)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear)
open ActualNativeWhitneyTwistRelativeCoordinates
  (lowerTwistRelativePatchInterior nativeWhitneyTwistRelativeCoordinatesTarget_holds)
open ActualIntegerFrequencyTwistPatch (multiPatch)
open ActualIntegerFrequencyQuotient (multiReading multiReading_surjective)
open ActualIntegerCommonOrientation (multiPatch_anchor multiReading_anchor)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualIntegerFramingObstruction (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualFramingCoordinateNaturality (orientationSign real_det_formula)
open ActualTwoSignTransitionOrientation (orientationSign_constant)
open ClosedBoundaryTwistPatch (rectangle straightBaseline)

theorem nativeWhitneyTwistCommonSignTarget_holds : nativeWhitneyTwistCommonSignTarget := by
  intro hTransition X _ _ _ _ β hβ Ψ B r V sphereSheet forbidden χ hχ hr hBox hBaseline
  obtain ⟨zOld,A,hAxis⟩ := nativeWhitneyTwistOldAxisSignTarget_holds X β hβ Ψ B r hr hBox hBaseline
  let middle : ball (1/2 : ℝ) r := ⟨1/2,mem_ball_self hr⟩
  let commonSign := orientationSign (A middle)
  have hSigns : ∀ t, orientationSign (A t) = commonSign := fun t => hAxis.2.2.2 t middle
  have hSignCase : commonSign = 1 ∨ commonSign = -1 := by
    unfold commonSign orientationSign
    split_ifs <;> simp
  refine ⟨zOld,A,commonSign,hAxis,hSignCase,hSigns,?_⟩
  intro δ m G β'
  obtain ⟨B',hExtClosed,hExtGerm,hMatch⟩ :=
    nativeWhitneyTwistRelativeCoordinatesTarget_holds X β hβ Ψ r δ V sphereSheet forbidden m G B χ hχ
  obtain ⟨z,L,hZ,hL,hInv,hRead⟩ := hTransition X β Ψ r V sphereSheet forbidden δ m hBox G B'
  have hHalf : 0 < δ / 2 := by linarith [G.fit.pos]
  have hTime : lowerTwistSignTime δ ∈ ball (1/2 : ℝ) r := by
    rw [mem_ball,Real.dist_eq,lowerTwistSignTime,
      show 1/2-δ/2-1/2 = -(δ/2) by ring,abs_neg,abs_of_pos hHalf]
    linarith [G.fit.scale_le_room]
  let t : ball (1/2 : ℝ) r := ⟨lowerTwistSignTime δ,hTime⟩
  have hZEq : z lowerTwistSignAnchor = zOld t := by
    apply Subtype.ext
    rw [hZ,hAxis.1]
    change lowerTwistOriginalSource (1/2+δ*((0:ℝ)-1/2),δ*0) =
      lowerTwistOriginalSource (lowerTwistSignTime δ,0)
    apply congrArg lowerTwistOriginalSource
    apply Prod.ext
    · simp [lowerTwistSignTime]
      ring
    · simp
  have hOut : (zOld t).val ∉ lowerTwistRelativePatchInterior δ := by
    rw [←hZEq]
    rintro ⟨q,hq,he⟩
    have hqEq : q = lowerTwistSignAnchor.val :=
      G.fit.source_left_inv.injective (he.trans (hZ lowerTwistSignAnchor))
    exact (ne_of_gt hq.1) (congrArg Prod.fst hqEq)
  have hPatch : multiPatch m lowerTwistSignAnchor.val = straightBaseline lowerTwistSignAnchor.val :=
    multiPatch_anchor m
  let x := lowerTwistBaseline t.val 0
  have hX : lowerTwistFitAffine δ (straightBaseline lowerTwistSignAnchor.val) = x := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp [lowerTwistFitAffine,lowerTwistSignAnchor,straightBaseline,x,t,lowerTwistBaseline,lowerTwistSignTime]
    ring
  let old (w : Four) : TangentSpace JFour (β (zOld t)) :=
    tangentSpaceCast JFour (Ψ x) (β (zOld t))
      (mfderiv LowerTwistModel JFour Ψ x (lowerTwistFitLinear w))
  have hNewRead (w : Four) :
      (diskTrivialization B' ⟨zOld t,Submodule.Quotient.mk
        (tangentSpaceCast JFour (β (zOld t)) (β' (zOld t)) (δ • old w))⟩).2 =
      L lowerTwistSignAnchor (multiReading 0 (0,0) w) := by
    have hh := hRead lowerTwistSignAnchor w
    dsimp only at hh
    rw [hPatch,hX,hZEq] at hh
    change _ = L lowerTwistSignAnchor (multiReading m (0,0) w) at hh
    rw [multiReading_anchor] at hh
    have hVector :
        tangentSpaceCast JFour (Ψ x) (β' (zOld t))
            (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) w)) =
          tangentSpaceCast JFour (β (zOld t)) (β' (zOld t)) (δ • old w) := by
      change (mfderiv LowerTwistModel JFour Ψ x) (δ • lowerTwistFitLinear w) =
        δ • (mfderiv LowerTwistModel JFour Ψ x) (lowerTwistFitLinear w)
      exact (mfderiv LowerTwistModel JFour Ψ x).map_smul δ (lowerTwistFitLinear w)
    exact (congrArg (fun v : TangentSpace JFour (β' (zOld t)) =>
        (diskTrivialization B' ⟨zOld t,Submodule.Quotient.mk v⟩).2) hVector).symm.trans hh
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  have hzτ : zOld t ∈ τ.baseSet := by rw [hτ]; trivial
  have hOldScaled (w : Four) :
      (τ ⟨zOld t,Submodule.Quotient.mk (δ • old w)⟩).2 =
        δ • A t (multiReading 0 (0,0) w) := by
    rw [←Trivialization.linearEquivAt_apply (R:=ℝ) τ (zOld t) hzτ]
    change τ.linearEquivAt ℝ (zOld t) hzτ
      ((mfderiv IPlane JFour β (zOld t)).range.mkQ (δ • old w)) = _
    rw [map_smul,map_smul,Trivialization.linearEquivAt_apply]
    exact congrArg (fun v : ℂ => δ • v) (hAxis.2.2.1 t w)
  have hScale (u : ℂ) : L lowerTwistSignAnchor u = δ • A t u := by
    obtain ⟨w,hw⟩ := multiReading_surjective 0 (0,0) (by simp) u
    have hh := (hNewRead w).symm.trans ((hMatch (zOld t) hOut (δ • old w)).symm.trans (hOldScaled w))
    simpa only [hw] using hh
  have hDet : LinearMap.det (L lowerTwistSignAnchor : ℂ →ₗ[ℝ] ℂ) =
      δ^2 * LinearMap.det (A t : ℂ →ₗ[ℝ] ℂ) := by
    rw [real_det_formula,real_det_formula,hScale 1,hScale Complex.I]
    simp only [Complex.real_smul,Complex.mul_re,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,
      zero_mul,sub_zero,add_zero]
    ring
  have hAnchorSign : orientationSign (L lowerTwistSignAnchor) = orientationSign (A t) := by
    simp only [orientationSign,hDet,mul_pos_iff_of_pos_left (pow_pos G.fit.pos 2)]
  refine ⟨B',z,L,t,hExtClosed,hExtGerm,hMatch,hZ,hL,hInv,hRead,rfl,hZEq,hScale,?_⟩
  intro q
  exact (orientationSign_constant L hL q lowerTwistSignAnchor).trans (hAnchorSign.trans (hSigns t))

end Poincare4D.ActualNativeWhitneyTwistCommonSign

#print axioms Poincare4D.ActualNativeWhitneyTwistCommonSign.nativeWhitneyTwistCommonSignTarget_holds
