import NativeWhitneySmoothSpliceTransportTarget
import NativeWhitneySignedSmoothSpliceFromPairCore
import NativeWhitneyTwistCorrectPrescribedMain
import NativeWhitneyLensSeamCoordinatesCore
import BoundaryEdgeCurves

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology Bundle
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneySmoothSpliceTransport
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane lens diam upper)
open ActualOpenEdgeWhitney (VFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyLowerTwistFit
  (lowerTwistFitClosed lowerTwistFitSource)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualSupport)
open ActualNativeWhitneyLensSeamCoordinates (seamEdgeChart nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualWholeWhitneyBoundarySection
  (Frontier complexLens frontierBase lowerFrontier upperFrontier native_cast_continuous)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal NativePullback nativeQuotient_continuous)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceSource signedSpliceNative originalSmoothSplice smoothSpliceFixedRegion
    originalFrontierSpliceHomotopy)
open ActualNativeWhitneySignedSmoothSpliceFromPair (nativeWhitneySignedSmoothSpliceFromPairTarget_holds)
open ActualNativeWhitneyTwistCorrectPrescribed (nativeWhitneyTwistCorrectPrescribedTarget_holds)

theorem nativeWhitneySmoothSpliceTransportTarget_holds :
    nativeWhitneySmoothSpliceTransportTarget := by
  intro X ι _ _ _ _ S g R E i j D C v hOriginal
  obtain ⟨hEdges,hSmooth,hCentral,hNative,_,hNonzero,hEnds,hRelative⟩ := hOriginal
  unfold correctedSmoothSpliceProperty
  intro d H
  have hFront (p : Frontier) : (frontierBase p).val ∈ planeCoordinates ⁻¹' frontier lens := by
    change planeCoordinates (planeCoordinates.symm p.val) ∈ frontier lens
    rw [planeCoordinates.apply_symm_apply]
    exact p.property
  have hBase (p : Frontier) : d (frontierBase p) = D.β (frontierBase p) :=
    C.twist.whole_frontier_fixed 1 (hFront p)
  let fit := C.twist.fit
  have hScale : C.δ * 3 ≤ C.r := by
    have hp : ((1/2,3) : Plane) ∈ lowerTwistFitClosed := by norm_num [lowerTwistFitClosed]
    have hMem : C.δ * 3 ∈ closedBall (0 : ℝ) C.r := (fit.fit_baseline hp).2.1
    rwa [mem_closedBall,Real.dist_eq,sub_zero,abs_of_nonneg (mul_nonneg fit.pos.le (by norm_num))] at hMem
  have hRadius : C.r ≤ 1/16 := C.r_eq.trans_le (min_le_right _ _)
  have hSupport (p : Frontier) (hp : (frontierBase p).val ∈ lowerTwistActualSupport C.δ) :
      ∃ a : unitInterval, p = lowerFrontier a ∧ a.val ∈ Icc (47/96 : ℝ) (49/96) := by
    obtain ⟨⟨u,w⟩,hq,hqRead⟩ := hp
    have hqDom := fit.support_in_domain hq
    have hqFront : lowerTwistFitSource C.δ (u,w) ∈ planeCoordinates ⁻¹' frontier lens :=
      hqRead.symm ▸ hFront p
    have hw : w = 0 := (fit.source_side (u,w) hqDom).2.1.mp hqFront
    subst w
    let t : ℝ := 1/2+C.δ*(u-1/2)
    have hu : u ∈ Icc (1/4 : ℝ) (3/4) := hq.1
    have hLower := mul_le_mul_of_nonneg_left (show -(1/4 : ℝ) ≤ u-1/2 by linarith [hu.1]) fit.pos.le
    have hUpper := mul_le_mul_of_nonneg_left (show u-1/2 ≤ (1/4 : ℝ) by linarith [hu.2]) fit.pos.le
    have ht : t ∈ Icc (47/96 : ℝ) (49/96) := by
      constructor <;> dsimp only [t] <;> linarith
    let a : unitInterval := ⟨t,⟨by linarith [ht.1],by linarith [ht.2]⟩⟩
    have hLowerRead : seamEdgeChart false (t,0) = diam t :=
      (nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t
    have hFitRead : lowerTwistFitSource C.δ (u,0) = planeCoordinates.symm (diam t) := by
      change planeCoordinates.symm (seamEdgeChart false (t,C.δ*0)) = _
      simpa only [mul_zero] using congrArg (fun q : Plane => planeCoordinates.symm q) hLowerRead
    have hSourceRead : planeCoordinates.symm (diam t) = planeCoordinates.symm p.val :=
      hFitRead.symm.trans hqRead
    exact ⟨a,Subtype.ext (planeCoordinates.symm.injective hSourceRead.symm),ht⟩
  let Y := unitInterval × Frontier
  have hNative' : Continuous (fun q : Y =>
      (⟨d (frontierBase q.2),H q.1 q.2⟩ : TangentBundle JFour X)) :=
    native_cast_continuous (fun q : Y => D.β (frontierBase q.2)) (fun q : Y => d (frontierBase q.2))
      (fun q => (hBase q.2).symm) (fun q => originalFrontierSpliceHomotopy D v q.1 q.2) hNative
  have hBaseContinuous : Continuous frontierBase :=
    (planeCoordinates.symm.continuous.comp continuous_subtype_val).subtype_mk _
  have hPull : Continuous (fun q : Y =>
      (⟨frontierBase q.2,H q.1 q.2⟩ : NativePullback d complexLens)) := by
    apply (inducing_pullbackTotalSpaceEmbedding VFour (TangentSpace JFour)
      (fun z : complexLens => d z)).continuous_iff.mpr
    exact (hBaseContinuous.comp continuous_snd).prodMk hNative'
  have hQuotient' : Continuous (fun q : Y =>
      (⟨frontierBase q.2,Submodule.Quotient.mk (H q.1 q.2)⟩ : NormalTotal d complexLens)) :=
    (nativeQuotient_continuous d complexLens).comp hPull
  have hStart (p : Frontier) :
      (⟨frontierBase p,Submodule.Quotient.mk (H 0 p)⟩ : NormalTotal d complexLens) =
        ⟨frontierBase p,C.extension (frontierBase p)⟩ := by
    simpa only [H,correctedSpliceLift,(hEnds p).1] using (C.extension_frontier p).symm
  have hFixed (s t : unitInterval) (ht : t.val ∈ smoothSpliceFixedRegion D.η) :
      H s (lowerFrontier t) = H 0 (lowerFrontier t) ∧
        H s (upperFrontier t) = H 0 (upperFrontier t) := by
    exact ⟨(hRelative s t ht).1.trans (hEnds (lowerFrontier t)).1.symm,
      (hRelative s t ht).2.trans (hEnds (upperFrontier t)).1.symm⟩
  have hSupportFixed (s : unitInterval) (p : Frontier)
      (hp : (frontierBase p).val ∈ lowerTwistActualSupport C.δ) : H s p = H 0 p := by
    obtain ⟨a,ha,hTime⟩ := hSupport p hp
    rw [ha]
    exact (hFixed s a (hCentral hTime)).1
  have hNonzero' (s : unitInterval) (p : Frontier) :
      (Submodule.Quotient.mk (H s p) : DiskNormalQuotient d (frontierBase p)) ≠ 0 := by
    by_cases hp : (frontierBase p).val ∈ lowerTwistActualSupport C.δ
    · have hFiber := (Bundle.TotalSpace.mk_injective (frontierBase p)) (hStart p)
      rw [hSupportFixed s p hp,hFiber]
      exact C.extension_nonzero _
    · intro hZero
      let z : ℂ := (frontierBase p).val
      let F' : ℂ →L[ℝ] VFour := mfderiv IPlane JFour d z
      let F : ℂ →L[ℝ] VFour := mfderiv IPlane JFour D.β z
      have hDEq : F' = (tangentSpaceCast JFour (D.β z) (d z)).toContinuousLinearMap.comp F :=
        (C.twist.exterior_germ z hp).mfderiv_eq
      have hDeriv : F' = F := by
        apply ContinuousLinearMap.ext
        intro w
        exact DFunLike.congr_fun hDEq w
      have hMem : (H s p : VFour) ∈ F'.range := (Submodule.Quotient.mk_eq_zero _).mp hZero
      change (originalFrontierSpliceHomotopy D v s p : VFour) ∈ F'.range at hMem
      rw [hDeriv] at hMem
      exact hNonzero s p ((Submodule.Quotient.mk_eq_zero _).mpr hMem)
  have hEnd (t : unitInterval) :
      H 1 (lowerFrontier t) = originalSmoothSplice D false t.val ∧
        H 1 (upperFrontier t) = originalSmoothSplice D true t.val :=
    ⟨(hEnds (lowerFrontier t)).2.trans (hEdges t).1,
      (hEnds (upperFrontier t)).2.trans (hEdges t).2⟩
  let edge (side : Bool) : unitInterval → Frontier := if side then upperFrontier else lowerFrontier
  have hAxis (side : Bool) (t : unitInterval) :
      signedSpliceSource side t.val = (frontierBase (edge side t)).val := by
    cases side
    · change planeCoordinates.symm (seamEdgeChart false (t.val,0)) = planeCoordinates.symm (diam t.val)
      rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t.val]
      simp
    · change planeCoordinates.symm (seamEdgeChart true (t.val,0)) = planeCoordinates.symm (upper t.val)
      rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t.val]
      simp
  have hAxisCont (side : Bool) : Continuous (signedSpliceSource side) :=
    planeCoordinates.symm.continuous.comp
      ((nativeWhitneyLensSeamCoordinatesTarget_holds.1 side).1.continuous.comp
        (continuous_id.prodMk continuous_const))
  have hEdgeGerm (side : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (d ∘ signedSpliceSource side) =ᶠ[𝓝 t] (D.β ∘ signedSpliceSource side) := by
    by_cases hInterior : t ∈ Ioo (0 : ℝ) 1
    · filter_upwards [isOpen_Ioo.mem_nhds hInterior] with s hs
      let a : unitInterval := ⟨s,Ioo_subset_Icc_self hs⟩
      change d (signedSpliceSource side a.val) = D.β (signedSpliceSource side a.val)
      rw [hAxis side a]
      exact hBase (edge side a)
    · have hOutside : signedSpliceSource side t ∉ lowerTwistActualSupport C.δ := by
        intro hInside
        let a : unitInterval := ⟨t,ht⟩
        have hSupportAt : (frontierBase (edge side a)).val ∈ lowerTwistActualSupport C.δ :=
          (hAxis side a) ▸ hInside
        obtain ⟨b,hRead,hBounds⟩ := hSupport (edge side a) hSupportAt
        have hTime : t = b.val := by
          cases side <;> exact congrArg (fun p : Frontier => p.val.1) hRead
        exact hInterior ⟨by linarith [hBounds.1],by linarith [hBounds.2]⟩
      exact (C.twist.exterior_germ _ hOutside).comp_tendsto (hAxisCont side).continuousAt.tendsto
  have hEndSmooth (side : Bool) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ContMDiffAt 𝓘(ℝ,ℝ) JFour.tangent ∞
        (signedSpliceNative d side (originalSmoothSplice D side)) t := by
    apply (hSmooth side t ht).congr_of_eventuallyEq
    filter_upwards [hEdgeGerm side t ht] with s hs
    change d (signedSpliceSource side s) = D.β (signedSpliceSource side s) at hs
    change (⟨d (signedSpliceSource side s),originalSmoothSplice D side s⟩ :
      TangentBundle JFour X) = ⟨D.β (signedSpliceSource side s),originalSmoothSplice D side s⟩
    rw [hs]
  exact ⟨hBase,hNative',hQuotient',hNonzero',hStart,hEnd,hEndSmooth,hFixed,hSupportFixed⟩

theorem nativeWhitneySmoothSpliceTransportFromPairTarget_holds :
    nativeWhitneySmoothSpliceTransportFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨D,hZero,hOne,hBlend,v,hOriginal⟩ := nativeWhitneySignedSmoothSpliceFromPairTarget_holds
    X ι oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨C⟩ := nativeWhitneyTwistCorrectPrescribedTarget_holds X ι S g R E i j D
  exact ⟨D,C,hZero,hOne,hBlend,v,hOriginal,
    nativeWhitneySmoothSpliceTransportTarget_holds X ι S g R E i j D C v hOriginal⟩

end Poincare4D.ActualNativeWhitneySmoothSpliceTransport
#print axioms Poincare4D.ActualNativeWhitneySmoothSpliceTransport.nativeWhitneySmoothSpliceTransportTarget_holds
#print axioms Poincare4D.ActualNativeWhitneySmoothSpliceTransport.nativeWhitneySmoothSpliceTransportFromPairTarget_holds
