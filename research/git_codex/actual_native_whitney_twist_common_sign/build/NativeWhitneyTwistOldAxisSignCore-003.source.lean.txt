import NativeWhitneyTwistCommonSignTarget
import BaselineGeometry
import IntegerFrequencyFinal
import IntegerFrequencyQuotientMain
import RealLinearNormalForm

noncomputable section
set_option autoImplicit false
open Set Function Bundle Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyTwistCommonSign
open ActualBoundaryTwistStrip (Plane Four)
open WholeWhitneyCollar (planeModel)
open ActualCollarImmersionBridge (planeCoordinates)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualNativeWhitneyLowerTwistChart (LowerTwistSource LowerTwistModel lowerTwistBaseline lowerTwistSheetVector)
open ActualNativeWhitneyLowerTwistIsolation (lowerTwistOriginalSource)
open ActualNativeWhitneyLowerTwistFit (lowerTwistFitLinear)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualNormalQuotientBundle (NativePullback NormalTotal nativeQuotient_continuous)
open ActualIntegerFramingObstruction (diskTrivialization diskTrivialization_baseSet diskTrivialization_linear)
open ActualIntegerFrequencyTwistPatch (multiPatch integerFrequencyPatchTarget_holds)
open ActualIntegerFrequencyQuotient (multiReading multiRightInverse multiReading_kernel multi_right_inverse)
open ActualFramingCoordinateNaturality (orientationSign real_det_formula)
open ActualOldBaselineNormalReading (baselineLinear baselineLinear_apply baseline_fderiv e1_not_baseline_range)
open ClosedBoundaryTwistPatch (e1)

private theorem axis_orientation_constant {r : ℝ}
    (A : ball (1/2 : ℝ) r → ℂ ≃L[ℝ] ℂ)
    (hA : Continuous (fun p : (ball (1/2 : ℝ) r : Set ℝ) × ℂ => A p.1 p.2)) :
    ∀ t s, orientationSign (A t) = orientationSign (A s) := by
  let d : (ball (1/2 : ℝ) r : Set ℝ) → ℝ := fun t => LinearMap.det (A t : ℂ →ₗ[ℝ] ℂ)
  have h1 : Continuous (fun t : ball (1/2 : ℝ) r => A t 1) :=
    hA.comp (continuous_id.prodMk continuous_const)
  have hI : Continuous (fun t : ball (1/2 : ℝ) r => A t Complex.I) :=
    hA.comp (continuous_id.prodMk continuous_const)
  have hd : Continuous d := by
    unfold d
    simp_rw [real_det_formula]
    exact ((Complex.continuous_re.comp h1).mul (Complex.continuous_im.comp hI)).sub
      ((Complex.continuous_re.comp hI).mul (Complex.continuous_im.comp h1))
  have hNZ (t : ball (1/2 : ℝ) r) : d t ≠ 0 := (A t).toLinearEquiv.isUnit_det'.ne_zero
  let _ : PreconnectedSpace (ball (1/2 : ℝ) r) :=
    Subtype.preconnectedSpace (convex_ball (1/2 : ℝ) r).isPreconnected
  have hPos (t s : ball (1/2 : ℝ) r) (ht : 0 < d t) : 0 < d s := by
    by_contra! hs
    obtain ⟨u,_,h0⟩ :=
      isPreconnected_univ.intermediate_value (mem_univ s) (mem_univ t) hd.continuousOn ⟨hs,ht.le⟩
    exact hNZ u h0
  intro t s
  change (if 0 < d t then (1 : ℤ) else -1) = if 0 < d s then 1 else -1
  simp only [show 0 < d t ↔ 0 < d s from ⟨hPos t s,hPos s t⟩]

/-- The actual open old source, retaining all inward points of the baseline. -/
def oldTwistBaselineDomain (r : ℝ) : Set Plane :=
  (ball (1/2 : ℝ) r ×ˢ ball (0 : ℝ) r) ∩ {p | 0 ≤ p.2}

/-- Actual old normal coordinates on the complete local baseline, with
the sheet-direction class nonzero at every retained source point. -/
theorem nativeWhitneyOldBaselineNormalRead
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    (β : ℂ → X) (hβ : ContMDiff IPlane JFour ∞ β)
    (Ψ : PartialDiffeomorph LowerTwistModel JFour LowerTwistSource X ∞)
    (B : SmoothNormalCoordinateData β hβ complexLens) (r : ℝ)
    (hr : 0 < r) (hBox : ActualNativeWhitneyLowerTwistIsolation.lowerTwistClosedBox r ⊆ Ψ.source)
    (hBaseline : ∀ t ∈ closedBall (1/2 : ℝ) r, ∀ s ∈ closedBall (0 : ℝ) r,
      (lowerTwistOriginalSource (t,s) ∈ complexLens ↔ 0 ≤ s) ∧
      Ψ (lowerTwistBaseline t s) = β (lowerTwistOriginalSource (t,s))) :
    ∃ (z : oldTwistBaselineDomain r → complexLens)
      (A : oldTwistBaselineDomain r → ℂ ≃L[ℝ] ℂ),
      (∀ q, (z q).val = lowerTwistOriginalSource q.val) ∧
      Continuous (fun p : oldTwistBaselineDomain r × ℂ => A p.1 p.2) ∧
      (∀ q w,
        let x := lowerTwistBaseline q.val.1 q.val.2
        let v := tangentSpaceCast JFour (Ψ x) (β (z q))
          (mfderiv LowerTwistModel JFour Ψ x (lowerTwistFitLinear w))
        (diskTrivialization B ⟨z q,Submodule.Quotient.mk v⟩).2 = A q (multiReading 0 (0,0) w)) ∧
      ∀ q,
        let x := lowerTwistBaseline q.val.1 q.val.2
        let v := tangentSpaceCast JFour (Ψ x) (β (z q))
          (mfderiv LowerTwistModel JFour Ψ x lowerTwistSheetVector)
        (diskTrivialization B ⟨z q,Submodule.Quotient.mk v⟩).2 ≠ 0 := by
  let F := lowerTwistOriginalSource
  let z (t : oldTwistBaselineDomain r) : complexLens :=
    ⟨F t.val, (hBaseline t.val.1 (ball_subset_closedBall t.property.1.1)
      t.val.2 (ball_subset_closedBall t.property.1.2)).1.mpr t.property.2⟩
  let x (t : oldTwistBaselineDomain r) : LowerTwistSource := lowerTwistBaseline t.val.1 t.val.2
  have hx (t : oldTwistBaselineDomain r) : x t ∈ Ψ.source := by
    apply hBox
    exact ⟨⟨ball_subset_closedBall t.property.1.1,mem_closedBall_self hr.le⟩,
      ball_subset_closedBall t.property.1.2,mem_closedBall_self hr.le⟩
  have hBase (t : oldTwistBaselineDomain r) : Ψ (x t) = β (z t) :=
    (hBaseline t.val.1 (ball_subset_closedBall t.property.1.1)
      t.val.2 (ball_subset_closedBall t.property.1.2)).2
  let P (t : oldTwistBaselineDomain r) : Four →L[ℝ] TangentSpace JFour (β (z t)) :=
    (tangentSpaceCast JFour (Ψ (x t)) (β (z t))).toContinuousLinearMap.comp
      ((mfderiv LowerTwistModel JFour Ψ (x t)).comp lowerTwistFitLinear)
  have hΨ : Ψ.toOpenPartialHomeomorph.MDifferentiable LowerTwistModel JFour :=
    ⟨Ψ.contMDiffOn.mdifferentiableOn (by simp),Ψ.symm.contMDiffOn.mdifferentiableOn (by simp)⟩
  have hLin : Bijective lowerTwistFitLinear :=
    ⟨ActualNativeWhitneyLowerTwistFit.lowerTwistFitLinear_injective,
      fun w => ⟨![w.1.1,w.1.2,w.2.1,w.2.2],rfl⟩⟩
  have hP (t : oldTwistBaselineDomain r) : Bijective (P t) :=
    (tangentSpaceCast JFour _ _).bijective.comp ((hΨ.mfderiv_bijective (hx t)).comp hLin)
  let J : Plane →L[ℝ] LowerTwistSource := lowerTwistFitLinear.comp baselineLinear
  have hJ (q : Plane) : J q = lowerTwistBaseline q.1 q.2 := by
    change lowerTwistFitLinear (baselineLinear q) = _
    rw [baselineLinear_apply]
    rfl
  have hRange (t : oldTwistBaselineDomain r) :
      (mfderiv IPlane JFour β (z t)).range = ((P t).comp baselineLinear).range := by
    let q : Plane := t.val
    have hq : q ∈ ball (1/2 : ℝ) r ×ˢ ball (0 : ℝ) r := t.property.1
    have hGerm : β ∘ F =ᶠ[𝓝 q] Ψ ∘ J := by
      filter_upwards [(isOpen_ball.prod isOpen_ball).mem_nhds hq] with p hp
      exact (hBaseline p.1 (ball_subset_closedBall hp.1) p.2 (ball_subset_closedBall hp.2)).2.symm.trans
        (congrArg Ψ (hJ p).symm)
    have hFAt : HasMFDerivAt planeModel IPlane F q planeCoordinates.symm.toContinuousLinearMap :=
      planeCoordinates.symm.toContinuousLinearMap.hasFDerivAt.hasMFDerivAt
    have hJAt : HasMFDerivAt planeModel LowerTwistModel J q J :=
      J.hasFDerivAt.hasMFDerivAt
    have hJq : J q = x t := hJ q
    have hDΨ : MDifferentiableAt LowerTwistModel JFour Ψ (J q) :=
      Ψ.mdifferentiableAt (by simp) (hJq.symm ▸ hx t)
    have hDβ := mfderiv_comp q (hβ.contMDiffAt.mdifferentiableAt (by simp)) hFAt.mdifferentiableAt
    have hDJ := mfderiv_comp q hDΨ hJAt.mdifferentiableAt
    have hDer := hDβ.symm.trans (hGerm.mfderiv_eq.trans hDJ)
    rw [hFAt.mfderiv,hJAt.mfderiv,hJq] at hDer
    have hEval (w : Plane) :
        mfderiv IPlane JFour β (z t) (planeCoordinates.symm w) =
          P t (baselineLinear w) :=
      congrArg (fun D : Plane →L[ℝ] TangentSpace JFour (β (z t)) => D w) hDer
    ext w
    constructor
    · rintro ⟨y,rfl⟩
      obtain ⟨v,rfl⟩ := planeCoordinates.symm.surjective y
      exact ⟨v,(hEval v).symm⟩
    · rintro ⟨v,rfl⟩
      exact ⟨planeCoordinates.symm v,hEval v⟩
  let τ := diskTrivialization B
  have hτ : τ.baseSet = univ := diskTrivialization_baseSet B
  let _ : τ.IsLinear ℝ := diskTrivialization_linear B
  let C (t : oldTwistBaselineDomain r) := τ.linearEquivAt ℝ (z t) (by rw [hτ]; trivial)
  let n (t : oldTwistBaselineDomain r) : Four →L[ℝ] ℂ :=
    ((C t).toLinearMap.comp
      (((mfderiv IPlane JFour β (z t)).range.mkQ).comp (P t).toLinearMap)).toContinuousLinearMap
  have hn (t : oldTwistBaselineDomain r) (w : Four) :
      n t w = (τ (⟨z t,Submodule.Quotient.mk (P t w)⟩ : NormalTotal β complexLens)).2 :=
    Trivialization.linearEquivAt_apply (R:=ℝ) τ (z t) (by rw [hτ]; trivial) _
  have hnSurj (t : oldTwistBaselineDomain r) : Surjective (n t) :=
    (C t).surjective.comp ((Submodule.mkQ_surjective _).comp (hP t).2)
  have hnKer (t : oldTwistBaselineDomain r) : (n t).ker = (multiReading 0 (0,0)).ker := by
    rw [multiReading_kernel 0 (0,0) (by simp),integerFrequencyPatchTarget_holds.1.1,baseline_fderiv]
    ext w
    change C t (Submodule.Quotient.mk (P t w)) = 0 ↔ w ∈ baselineLinear.range
    rw [← map_zero (C t),(C t).injective.eq_iff,Submodule.Quotient.mk_eq_zero]
    change P t w ∈ (mfderiv IPlane JFour β (z t)).range ↔ _
    rw [hRange]
    constructor
    · rintro ⟨a,ha⟩
      exact ⟨a,(hP t).1 ha⟩
    · rintro ⟨a,rfl⟩
      exact ⟨a,rfl⟩
  have hRight (w : ℂ) : multiReading 0 (0,0) (multiRightInverse 0 (0,0) w) = w :=
    DFunLike.congr_fun (multi_right_inverse 0 (0,0) (by simp)) w
  let A (t : oldTwistBaselineDomain r) : ℂ →L[ℝ] ℂ := (n t).comp (multiRightInverse 0 (0,0))
  have hFactor (t : oldTwistBaselineDomain r) (w : Four) : n t w = A t (multiReading 0 (0,0) w) := by
    have hk : w - multiRightInverse 0 (0,0) (multiReading 0 (0,0) w) ∈ (multiReading 0 (0,0)).ker := by
      change multiReading 0 (0,0) (w - multiRightInverse 0 (0,0) (multiReading 0 (0,0) w)) = 0
      rw [map_sub,hRight,sub_self]
    rw [← hnKer] at hk
    change n t (w - multiRightInverse 0 (0,0) (multiReading 0 (0,0) w)) = 0 at hk
    rw [map_sub] at hk
    exact sub_eq_zero.mp hk
  have hABij (t : oldTwistBaselineDomain r) : Bijective (A t) := by
    constructor
    · apply (A t).toLinearMap.ker_eq_bot.mp
      ext w
      change A t w = 0 ↔ w = 0
      constructor
      · intro h
        have hk : multiRightInverse 0 (0,0) w ∈ (n t).ker := h
        rw [hnKer] at hk
        change multiReading 0 (0,0) (multiRightInverse 0 (0,0) w) = 0 at hk
        rwa [hRight] at hk
      · intro h
        simp [h]
    · intro w
      obtain ⟨v,hv⟩ := hnSurj t w
      exact ⟨multiReading 0 (0,0) v,(hFactor t v).symm.trans hv⟩
  let L (t : oldTwistBaselineDomain r) : ℂ ≃L[ℝ] ℂ :=
    (LinearEquiv.ofBijective (A t).toLinearMap (hABij t)).toContinuousLinearEquiv
  have hTime : Continuous (fun t : oldTwistBaselineDomain r => t.val) := continuous_subtype_val
  have hBaseCont : Continuous z :=
    (planeCoordinates.symm.continuous.comp hTime).subtype_mk _
  have hxCont : Continuous x := (J.continuous.comp hTime).congr (fun t => hJ t.val)
  let inp : (oldTwistBaselineDomain r) × Four → TangentBundle LowerTwistModel LowerTwistSource :=
    fun p => ⟨x p.1,lowerTwistFitLinear p.2⟩
  have hInp : Continuous inp := by
    have hPair := (hxCont.comp continuous_fst).prodMk (lowerTwistFitLinear.continuous.comp continuous_snd)
    convert! (tangentBundleModelSpaceHomeomorph LowerTwistModel).symm.continuous.comp hPair using 1
  have hTan : Continuous (fun p => tangentMap LowerTwistModel JFour Ψ (inp p)) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    have hs := Ψ.contMDiffOn.contMDiffAt (Ψ.open_source.mem_nhds (hx p.1))
    exact (hs.continuousAt_tangentMap (by simp)).comp hInp.continuousAt
  have hNative : Continuous (fun p : (oldTwistBaselineDomain r) × Four =>
      (⟨z p.1,P p.1 p.2⟩ : NativePullback β complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding (EuclideanSpace ℝ (Fin 4))
      (TangentSpace JFour) (fun w : complexLens => β w)).continuous_iff.mpr
    refine (hBaseCont.comp continuous_fst).prodMk ?_
    apply hTan.congr
    intro p
    change (⟨Ψ (x p.1),mfderiv LowerTwistModel JFour Ψ (x p.1)
        (lowerTwistFitLinear p.2)⟩ : TangentBundle JFour X) = ⟨β (z p.1),P p.1 p.2⟩
    rw [hBase]
    rfl
  have hQuot := (nativeQuotient_continuous β complexLens).comp hNative
  have hValue : Continuous (fun p : (oldTwistBaselineDomain r) × Four => n p.1 p.2) := by
    have h := (τ.continuousOn.comp_continuous hQuot
      (fun p => τ.mem_source.mpr (by rw [hτ]; trivial))).snd
    exact h.congr (fun p => (hn p.1 p.2).symm)
  have hL : Continuous (fun p : (oldTwistBaselineDomain r) × ℂ => L p.1 p.2) :=
    hValue.comp (continuous_fst.prodMk ((multiRightInverse 0 (0,0)).continuous.comp continuous_snd))
  have hSheetModel : multiReading 0 (0,0) e1 ≠ 0 := by
    intro h
    have hMem : e1 ∈ (multiReading 0 (0,0)).ker := h
    rw [multiReading_kernel 0 (0,0) (by simp),integerFrequencyPatchTarget_holds.1.1,baseline_fderiv] at hMem
    exact e1_not_baseline_range hMem
  refine ⟨z,L,fun _ => rfl,hL,fun t w => (hn t w).symm.trans (hFactor t w),?_⟩
  intro t
  change (τ (⟨z t,Submodule.Quotient.mk (P t e1)⟩ : NormalTotal β complexLens)).2 ≠ 0
  intro h
  have hN : n t e1 = 0 := (hn t e1).trans h
  rw [hFactor] at hN
  exact hSheetModel ((L t).injective (hN.trans (map_zero (L t)).symm))

theorem nativeWhitneyTwistOldAxisSignTarget_holds : nativeWhitneyTwistOldAxisSignTarget := by
  intro X _ _ _ _ β hβ Ψ B r hr hBox hBaseline
  obtain ⟨z,L,hz,hL,hRead,_⟩ := nativeWhitneyOldBaselineNormalRead β hβ Ψ B r hr hBox hBaseline
  let ι (t : ball (1/2 : ℝ) r) : oldTwistBaselineDomain r :=
    ⟨(t.val,0),⟨⟨t.property,mem_ball_self hr⟩,by exact le_rfl (a := (0 : ℝ))⟩⟩
  have hι : Continuous ι := (continuous_subtype_val.prodMk continuous_const).subtype_mk _
  have hAxis : Continuous (fun p : (ball (1/2 : ℝ) r : Set ℝ) × ℂ => L (ι p.1) p.2) :=
    hL.comp ((hι.comp continuous_fst).prodMk continuous_snd)
  exact ⟨z ∘ ι,L ∘ ι,fun t => hz (ι t),hAxis,fun t => hRead (ι t),axis_orientation_constant _ hAxis⟩

end Poincare4D.ActualNativeWhitneyTwistCommonSign
#print axioms Poincare4D.ActualNativeWhitneyTwistCommonSign.nativeWhitneyTwistOldAxisSignTarget_holds
