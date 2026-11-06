import NativeWhitneyTwistRectangleBaselineTarget
import NativeWhitneyTwistOldAxisSignCore
import FrequencyGeometry

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology Filter Bundle
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistRectangleBaseline
open ActualBoundaryTwistStrip (Plane)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart
  (LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitSource lowerTwistFitAffine lowerTwistFitLinear lowerTwistFitClosed)
open ActualNativeWhitneyTwistRelativeCoordinates
  (lowerTwistRelativeModelInterior lowerTwistRelativePatchInterior)
open ActualNativeWhitneyTwistPatchIndex (lowerTwistPatchFrontierBase)
open ActualNativeWhitneyTwistCommonSign (oldTwistBaselineDomain nativeWhitneyOldBaselineNormalRead)
open ActualIntegerFrequencyTwistPatch (multiPatch multi_fixed_germs)
open ActualIntegerFrequencyQuotient (multiReading)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualIntegerFramingObstruction
  (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear Punctured)
open ActualTwistWholeBoundaryIndex (planeOf planeOf_mem)
open ClosedBoundaryTwistPatch (straightBaseline e1)
open RectangleRadialExcision (rectangle)

theorem nativeWhitneyTwistRectangleBaselineTarget_holds : nativeWhitneyTwistRectangleBaselineTarget := by
  intro X _ _ _ _ β hβ Ψ B r δ V sphereSheet forbidden m G hBox hBaseline
  have hδ := G.fit.pos
  have hr : 0 < r := hδ.trans_le G.fit.scale_le_room
  have hδ3 : δ * 3 ≤ r := by
    have hp : ((1/2,3) : Plane) ∈ lowerTwistFitClosed := by
      norm_num [lowerTwistFitClosed]
    have hMem : δ * 3 ∈ closedBall (0 : ℝ) r := (G.fit.fit_baseline hp).2.1
    rwa [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg hδ.le (by norm_num))] at hMem
  obtain ⟨z,A,hz,hA,hRead,hSheet⟩ :=
    nativeWhitneyOldBaselineNormalRead β hβ Ψ B r hr hBox hBaseline
  let fit (p : ℂ) : Plane := (1/2+δ*(p.re-1/2),δ*p.im)
  have hFit (p : rectangle) : fit p.val ∈ oldTwistBaselineDomain r := by
    have hp : planeOf p.val ∈ ClosedBoundaryTwistPatch.rectangle := (planeOf_mem _).mpr p.property
    have hu₀ : 0 ≤ p.val.re := hp.1.1
    have hu₁ : p.val.re ≤ 1 := hp.1.2
    have hv₀ : 0 ≤ p.val.im := hp.2.1
    have hv₂ : p.val.im ≤ 2 := hp.2.2
    have hLow := mul_le_mul_of_nonneg_left (show -(1/2 : ℝ) ≤ p.val.re - 1/2 by linarith) hδ.le
    have hHigh := mul_le_mul_of_nonneg_left (show p.val.re - 1/2 ≤ 1/2 by linarith) hδ.le
    have hMax := mul_le_mul_of_nonneg_left hv₂ hδ.le
    have hNonneg := mul_nonneg hδ.le hv₀
    refine ⟨⟨?_,?_⟩,hNonneg⟩
    · change 1/2 + δ*(p.val.re-1/2) ∈ ball (1/2 : ℝ) r
      rw [mem_ball,Real.dist_eq,add_sub_cancel_left,abs_lt]
      constructor <;> linarith
    · change δ*p.val.im ∈ ball (0 : ℝ) r
      rw [mem_ball,Real.dist_eq,sub_zero,abs_of_nonneg hNonneg]
      linarith
  let T (p : rectangle) : oldTwistBaselineDomain r := ⟨fit p.val,hFit p⟩
  have hFitCont : Continuous fit :=
    (continuous_const.add (continuous_const.mul (Complex.continuous_re.sub continuous_const))).prodMk
      (continuous_const.mul Complex.continuous_im)
  have hT : Continuous T := (hFitCont.comp continuous_subtype_val).subtype_mk _
  let n : ℂ := multiReading 0 (0,0) e1
  have hNonzero (p : rectangle) : A (T p) n ≠ 0 := by
    have h := hSheet (T p)
    change (diskTrivialization B ⟨z (T p),Submodule.Quotient.mk
      (tangentSpaceCast JFour _ _ (mfderiv LowerTwistModel JFour Ψ _
        (lowerTwistFitLinear e1)))⟩).2 ≠ 0 at h
    exact (hRead (T p) e1) ▸ h
  have hVal : Continuous (fun p : rectangle => A (T p) n) :=
    hA.comp (hT.prodMk (continuous_const : Continuous (fun _ : rectangle => n)))
  have hScaled : Continuous (fun p : rectangle => δ • A (T p) n) :=
    hVal.const_smul δ
  let oldRead : C(rectangle,Punctured) :=
    ⟨fun p => ⟨δ • A (T p) n,smul_ne_zero (ne_of_gt hδ) (hNonzero p)⟩,
      hScaled.subtype_mk _⟩
  let zOld (p : rectangle) := z (T p)
  have hZOld (p : rectangle) : (zOld p).val = lowerTwistFitSource δ (planeOf p.val) :=
    hz (T p)
  have hX (p : rectangle) :
      lowerTwistFitAffine δ (straightBaseline (planeOf p.val)) =
        lowerTwistBaseline (T p).val.1 (T p).val.2 := by
    apply Prod.ext <;> apply Prod.ext <;>
      simp [lowerTwistFitAffine,straightBaseline,planeOf,lowerTwistBaseline,T,fit]
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  have hOldRead (p : rectangle) :
      let x := lowerTwistFitAffine δ (straightBaseline (planeOf p.val))
      let v := tangentSpaceCast JFour (Ψ x) (β (zOld p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1))
      (oldRead p).val = (τ ⟨zOld p,Submodule.Quotient.mk v⟩).2 := by
    dsimp only
    rw [hX p]
    let x := lowerTwistBaseline (T p).val.1 (T p).val.2
    let v := tangentSpaceCast JFour (Ψ x) (β (zOld p))
      (mfderiv LowerTwistModel JFour Ψ x (lowerTwistFitLinear e1))
    have hVector :
        tangentSpaceCast JFour (Ψ x) (β (zOld p))
            (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1)) =
          δ • v := by
      change (mfderiv LowerTwistModel JFour Ψ x) (δ • lowerTwistFitLinear e1) =
        δ • (mfderiv LowerTwistModel JFour Ψ x) (lowerTwistFitLinear e1)
      exact (mfderiv LowerTwistModel JFour Ψ x).map_smul δ (lowerTwistFitLinear e1)
    change δ • A (T p) n =
      (τ ⟨zOld p,Submodule.Quotient.mk (tangentSpaceCast JFour (Ψ x) (β (zOld p))
        (mfderiv LowerTwistModel JFour Ψ x ((δ • lowerTwistFitLinear) e1)))⟩).2
    rw [hVector]
    have hzτ : zOld p ∈ τ.baseSet := by rw [hτ]; trivial
    rw [←Trivialization.linearEquivAt_apply (R:=ℝ) τ (zOld p) hzτ]
    change _ = τ.linearEquivAt ℝ (zOld p) hzτ
      ((mfderiv IPlane JFour β (zOld p)).range.mkQ (δ • v))
    rw [map_smul,map_smul,Trivialization.linearEquivAt_apply]
    exact congrArg (fun y : ℂ => δ • y) (hRead (T p) e1).symm
  refine ⟨zOld,oldRead,hZOld,hOldRead,?_⟩
  intro β' B' zNew hZNew hMatch newRead hNewRead p hSide
  let O : Set Plane := {q | q.1 < 1/4 ∨ 3/4 < q.1 ∨ 1 < q.2}
  have hOpen : IsOpen O :=
    (isOpen_lt continuous_fst continuous_const).union
      ((isOpen_lt continuous_const continuous_fst).union (isOpen_lt continuous_const continuous_snd))
  have hpO : planeOf p.val ∈ O := by
    change p.val.re < 1/4 ∨ 3/4 < p.val.re ∨ 1 < p.val.im
    rcases hSide with h | h | h
    · left; rw [h]; norm_num
    · right; left; rw [h]; norm_num
    · right; right; rw [h]; norm_num
  have hFlat : multiPatch m =ᶠ[𝓝 (planeOf p.val)] straightBaseline := by
    filter_upwards [hOpen.mem_nhds hpO] with q hq
    exact multi_fixed_germs m hq
  let k := lowerTwistBaselineInclusion p
  have hSame : zNew (lowerTwistPatchFrontierBase p) = zOld k := by
    apply Subtype.ext
    calc
      (zNew (lowerTwistPatchFrontierBase p)).val = lowerTwistFitSource δ (planeOf p.val) :=
        hZNew (lowerTwistPatchFrontierBase p)
      _ = (zOld k).val := (hZOld k).symm
  have hOut : (zOld k).val ∉ lowerTwistRelativePatchInterior δ := by
    rintro ⟨q,hq,heq⟩
    have hqEq : q = planeOf p.val :=
      G.fit.source_left_inv.injective (heq.trans (hZOld k))
    subst q
    rcases hSide with h | h | h <;>
      simp [lowerTwistRelativeModelInterior,planeOf,h] at hq
  refine ⟨hFlat,hSame,?_⟩
  apply Subtype.ext
  have hn := hNewRead p
  dsimp only at hn
  rw [hFlat.eq_of_nhds,hSame] at hn
  have ho := hOldRead k
  dsimp only at ho
  exact hn.trans ((hMatch (zOld k) hOut _).symm.trans ho.symm)

end Poincare4D.ActualNativeWhitneyTwistRectangleBaseline
#print axioms Poincare4D.ActualNativeWhitneyTwistRectangleBaseline.nativeWhitneyTwistRectangleBaselineTarget_holds
