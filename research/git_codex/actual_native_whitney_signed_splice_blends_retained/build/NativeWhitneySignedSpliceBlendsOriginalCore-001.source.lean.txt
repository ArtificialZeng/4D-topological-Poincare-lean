import NativeWhitneySignedSpliceBlendsRetainedTarget
import NativeWhitneyOriginalEndpointSignsCore
import NativeWhitneyLowerOverlapQuotientCore
import NativeWhitneyUpperOverlapBlendCore
import NativeWhitneySignedEdgePasteCore
import NativeWhitneyLowerLiftContinuityCore
import NativeWhitneyMiddleLiftContinuityCore
import NativeWhitneySignedFrontierLoopCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained
open ManifoldRelativeImmersion (IPlane JFour)
open WholeWhitneyCollar (Plane diam upper)
open ActualOpenEdgeWhitney (VFour)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyOriginalPairCollar (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyPureCornerDiskGerm (PureCornerDiskGerm originalPureCornerOverlap)
open ActualNativeWhitneyLensSeamCoordinates
  (seamEdgeChart seamTime nativeWhitneyLensSeamCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalEndpointSigns
  (nativeWhitneyOriginalEndpointSignsTarget_holds nativeLowerEndpointCoefficient nativeUpperEndpointCoefficient)
open ActualNativeWhitneyLowerOverlapQuotient (nativeWhitneyLowerOverlapQuotientTarget_holds)
open ActualNativeWhitneyUpperOverlapBlend (nativeWhitneyUpperOverlapBlendTarget_holds)
open ActualNativeWhitneySignedEdgePaste
  (signedEdgeCorner signedEdgeConvex signedEdgePaste signedEdgePasteStart signedEdgePasteFinish
    nativeWhitneySignedEdgePasteTarget_holds)
open ActualNativeWhitneyLowerLiftContinuity (nativeWhitneyMiddleLowerLiftContinuityTarget_holds)
open ActualNativeWhitneyMiddleLiftContinuity (nativeWhitneyMiddleUpperLiftContinuityTarget_holds)
open ActualNativeWhitneySignedFrontierLoop (nativeWhitneySignedFrontierLoopTarget_holds)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (frontierBase lowerFrontier upperFrontier)

private theorem sign_ne_zero {s : ℝ} (h : s = 1 ∨ s = -1) : s ≠ 0 := by
  rcases h with h|h <;> simp [h]

private theorem lower_positive_blend {B : Submodule ℝ VFour} {v m : VFour}
    {a σ r : ℝ} (h : B.mkQ v = a • B.mkQ m) (hm : B.mkQ m ≠ 0)
    (hPos : 0 < σ * a) (hr : r ∈ Icc (0 : ℝ) 1) :
    B.mkQ (signedEdgeConvex r (σ • v) ((1 : ℝ) • m)) ≠ 0 := by
  have hp : 0 < (1-r) * (σ*a) + r := by
    rcases hr.1.eq_or_lt with he|he
    · rw [←he]
      simpa using hPos
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr hr.2) hPos.le) he
  have hQ : B.mkQ (signedEdgeConvex r (σ • v) ((1 : ℝ) • m)) =
      ((1-r) * (σ*a) + r) • B.mkQ m := by
    simp only [signedEdgeConvex,one_smul,map_add,map_smul,h,smul_smul,add_smul,mul_assoc]
  rw [hQ]
  exact smul_ne_zero hp.ne' hm

private theorem splice_left_cut_in_overlap (η : ℝ) (hη : 0 < η) :
    Icc (signedEdgePasteStart η) (signedEdgePasteFinish η) ⊆ originalPureCornerOverlap false η := by
  intro t ht
  have hLeft := ht.1
  have hRight := ht.2
  unfold signedEdgePasteStart originalJetLower originalPureLeftEnd at hLeft
  unfold signedEdgePasteFinish originalJetLower originalPureLeftEnd at hRight
  change originalJetLower η < t ∧ t < originalPureLeftEnd η
  unfold originalJetLower originalPureLeftEnd
  exact ⟨by linarith,by linarith⟩

private theorem splice_right_cut_in_overlap (η : ℝ) (hη : 0 < η) :
    Icc (1-signedEdgePasteFinish η) (1-signedEdgePasteStart η) ⊆ originalPureCornerOverlap true η := by
  intro t ht
  have hLeft := ht.1
  have hRight := ht.2
  unfold signedEdgePasteFinish originalJetLower originalPureLeftEnd at hLeft
  unfold signedEdgePasteStart originalJetLower originalPureLeftEnd at hRight
  change originalPureRightStart η < t ∧ t < originalJetUpper η
  unfold originalPureRightStart originalJetUpper
  exact ⟨by linarith,by linarith⟩

/-- Strengthen the original construction at the point where all four signed
segments are proved, retaining those proofs together with the same splice. -/
theorem nativeWhitneyOriginalSignedBoundaryWithBlendsTarget_holds :
    nativeWhitneyOriginalSignedBoundaryWithBlendsTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ Γ Δ G₀ G₁ β hβ P Q η δ e ΦS ΦD WS WD US UD
    ρS ρD l u νS νD χ hχ B hμ hI hJ hΓ0 hΓ1 hΓ hΔ hS hg hRankS hRankD
    hη hηmax hδ hl hu hDom heS heT hA0 hA1 hAxes0 hAxes1 hPS0 hPS1 hPD0 hPD1
    hES0 hES1 hED0 hED1 hChartS hChartD hReg H₀ H₁ hJetS hJetD hCleanS hCleanD
  let M := Ioo (originalJetLower η) (originalJetUpper η)
  have hBand : M ⊆ Ioo l u := by
    intro t ht
    have htL := ht.1
    have htU := ht.2
    unfold originalJetLower at htL
    unfold originalJetUpper at htU
    exact ⟨by linarith,by linarith⟩
  have hBandEdge : M ⊆ Ioo (η/2) (1-η/2) := by
    intro t ht
    have htL := ht.1
    have htU := ht.2
    unfold originalJetLower at htL
    unfold originalJetUpper at htU
    exact ⟨by linarith,by linarith⟩
  obtain ⟨s₀,s₁,ε,hs₀,hs₁,hε,hSign0,hSign1⟩ :=
    nativeWhitneyOriginalEndpointSignsTarget_holds X ι oX S g R E i j μ Γ Δ G₀ G₁
      β Q η δ e ΦS ΦD WS WD US UD ρS ρD l u νD
      hμ hI hJ hΓ0 hΓ1 hΓ hΔ hS hg hRankS hRankD hη hBand hDom heS heT
      hA0 hA1 hAxes0 hAxes1 hPD0 hPD1 hChartS hChartD hJetD
  let FS : ℝ → ℂ := fun t => planeCoordinates.symm (seamEdgeChart false (t,0))
  let FD : ℝ → ℂ := fun t => planeCoordinates.symm (seamEdgeChart true (t,0))
  let BS : ℝ → Submodule ℝ VFour := fun t => (mfderiv IPlane JFour β (FS t)).range
  let BD : ℝ → Submodule ℝ VFour := fun t => (mfderiv IPlane JFour β (FD t)).range
  let γ := e ∘ Γ
  let mS : ℝ → VFour := fun t =>
    mfderiv TubeModel JFour ΦS (γ t,0) (Complex.I * fderiv ℝ γ t (1 : ℝ),0)
  let mD : ℝ → VFour := fun t =>
    mfderiv TubeModel JFour ΦD (Δ t,0) (0,Complex.I * νD t)
  have hLiftS := nativeWhitneyMiddleLowerLiftContinuityTarget_holds X β S Γ e ΦS
    H₀ H₁ P νS WS US ρS l u η δ hS hRankS heS hΓ hDom
    hη hδ hl hu hChartS hReg hJetS hCleanS
  have hLiftD := nativeWhitneyMiddleUpperLiftContinuityTarget_holds X β g R
    H₀ H₁ Q Δ νD ΦD WD UD ρD l u η δ hη hl hu hDom hChartD hJetD hCleanD
  have hmS : ∀ t ∈ M, (BS t).mkQ (mS t) ≠ 0 := by
    intro t ht
    exact (hLiftS.2.1 t ht).2.2.2.2.2.2.2
  have hmD : ∀ t ∈ M, (BD t).mkQ (mD t) ≠ 0 := by
    intro t ht hz
    let Lg : Submodule ℝ VFour := (mfderiv IPlane JFour g (Δ t)).range
    have hOut : (BD t).mkQ (mD t) ∉ Lg.map (BD t).mkQ := (hLiftD.2.1 t ht).2.2
    apply hOut
    rw [hz]
    exact Submodule.zero_mem _
  have hRatio := nativeWhitneyLowerOverlapQuotientTarget_holds X S g R Γ Δ G₀ G₁
    β P η δ e ΦS WS US ρS l u νS hS hg hRankS heS hΓ hDom hδ
    hBandEdge hBand hChartS hReg hJetS hCleanS
  have hBlendS {rev : Bool} (G : OriginalPairCornerData S g R Γ Δ rev) (σ : ℝ)
      (hPure : PureCornerDiskGerm G β P false η)
      (hPos : ∀ t ∈ originalPureCornerOverlap rev η,
        0 < σ * nativeLowerEndpointCoefficient G e ΦS t) :
      ∀ t ∈ originalPureCornerOverlap rev η, ∀ r ∈ Icc (0 : ℝ) 1,
        (BS t).mkQ (signedEdgeConvex r (σ • signedEdgeCorner G false t) ((1 : ℝ) • mS t)) ≠ 0 := by
    intro t ht r hr
    have h := hRatio rev G hPure t ht
    have hQ : (BS t).mkQ (signedEdgeCorner G false t) =
        nativeLowerEndpointCoefficient G e ΦS t • (BS t).mkQ (mS t) := h.2.2.1
    exact lower_positive_blend hQ h.2.1 (hPos t ht) hr
  have hBlendD {rev : Bool} (G : OriginalPairCornerData S g R Γ Δ rev) (σ : ℝ)
      (hPure : PureCornerDiskGerm G β Q true η)
      (hPos : ∀ t ∈ originalPureCornerOverlap rev η,
        0 < ε * (σ * nativeUpperEndpointCoefficient G ΦD νD t)) :
      ∀ t ∈ originalPureCornerOverlap rev η, ∀ r ∈ Icc (0 : ℝ) 1,
        (BD t).mkQ (signedEdgeConvex r (σ • signedEdgeCorner G true t) (ε • mD t)) ≠ 0 := by
    intro t ht r hr
    let N : VFour →L[ℝ] ℂ := (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
      (mfderiv JFour TubeModel ΦD.symm (β (FD t)))
    obtain ⟨_,hTest,_,_,_,hBl⟩ :=
      nativeWhitneyUpperOverlapBlendTarget_holds X S g R Γ Δ rev G β Q η ΦD νD
        hCleanD hPure t ht
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hβQ,hQP,_⟩ := hPure t ht
    have hBase : β (FD t) = originalPairCornerMap S g Γ Δ rev G.chart (0,seamTime rev t) :=
      hβQ.trans hQP
    have hEq : (N (signedEdgeCorner G true t) / νD t).im =
        nativeUpperEndpointCoefficient G ΦD νD t := by
      exact congrArg (fun x : X =>
        (((mfderiv JFour TubeModel ΦD.symm x (signedEdgeCorner G true t)).2) / νD t).im) hBase
    let F : VFour →L[ℝ] ℝ := (ActualNativeWhitneyUpperOverlapBlend.upperOverlapTest (νD t)).comp N
    have hEval : F (signedEdgeCorner G true t) = (N (signedEdgeCorner G true t) / νD t).im :=
      hTest (signedEdgeCorner G true t)
    refine (hBl σ ε hε ?_ r hr).2.2
    change 0 < ε * F (σ • signedEdgeCorner G true t)
    rw [map_smul,hEval,hEq]
    exact hPos t ht
  have hBlendS₀ := hBlendS G₀ s₀ hPS0 (fun t ht => (hSign0 t ht).1)
  have hBlendS₁ := hBlendS G₁ s₁ hPS1 (fun t ht => (hSign1 t ht).1)
  have hBlendD₀ := hBlendD G₀ s₀ hPD0 (fun t ht => (hSign0 t ht).2)
  have hBlendD₁ := hBlendD G₁ s₁ hPD1 (fun t ht => (hSign1 t ht).2)
  have hEdgeS := nativeWhitneySignedEdgePasteTarget_holds X S g R Γ Δ G₀ G₁ β false η
    s₀ 1 s₁ mS hη hηmax (sign_ne_zero hs₀) one_ne_zero (sign_ne_zero hs₁)
    hES0 hES1 hLiftS.1 hmS hBlendS₀ hBlendS₁
  have hEdgeD := nativeWhitneySignedEdgePasteTarget_holds X S g R Γ Δ G₀ G₁ β true η
    s₀ ε s₁ mD hη hηmax (sign_ne_zero hs₀) (sign_ne_zero hε) (sign_ne_zero hs₁)
    hED0 hED1 hLiftD.1 hmD hBlendD₀ hBlendD₁
  let vS := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ false t)
    (fun t => (1 : ℝ) • mS t) (fun t => s₁ • signedEdgeCorner G₁ false t)
  let vD := signedEdgePaste η (fun t => s₀ • signedEdgeCorner G₀ true t)
    (fun t => ε • mD t) (fun t => s₁ • signedEdgeCorner G₁ true t)
  obtain ⟨hcS,hS0,hS1,_,_,_,_,_,hnS⟩ := hEdgeS
  obtain ⟨hcD,hD0,hD1,_,_,_,_,_,hnD⟩ := hEdgeD
  have hFS (t : unitInterval) : FS t.val = (frontierBase (lowerFrontier t)).val := by
    change planeCoordinates.symm (seamEdgeChart false (t.val,0)) =
      planeCoordinates.symm (diam t.val)
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 false).2.2 t.val]
    rfl
  have hFD (t : unitInterval) : FD t.val = (frontierBase (upperFrontier t)).val := by
    change planeCoordinates.symm (seamEdgeChart true (t.val,0)) =
      planeCoordinates.symm (upper t.val)
    rw [(nativeWhitneyLensSeamCoordinatesTarget_holds.1 true).2.2 t.val]
    rfl
  let lower : ∀ t : unitInterval, TangentSpace JFour (β (frontierBase (lowerFrontier t))) :=
    fun t => vS t.val
  let upperLift : ∀ t : unitInterval, TangentSpace JFour (β (frontierBase (upperFrontier t))) :=
    fun t => vD t.val
  let L : unitInterval → TangentBundle JFour X :=
    fun t => ⟨β (frontierBase (lowerFrontier t)),lower t⟩
  let U : unitInterval → TangentBundle JFour X :=
    fun t => ⟨β (frontierBase (upperFrontier t)),upperLift t⟩
  have hL : Continuous L := by
    have h : Continuous (fun t : unitInterval =>
        (⟨β (FS t.val),vS t.val⟩ : TangentBundle JFour X)) :=
      continuousOn_iff_continuous_domRestrict.mp hcS
    convert h using 1
    funext t
    change (⟨β (frontierBase (lowerFrontier t)),vS t.val⟩ : TangentBundle JFour X) =
      ⟨β (FS t.val),vS t.val⟩
    rw [hFS]
  have hU : Continuous U := by
    have h : Continuous (fun t : unitInterval =>
        (⟨β (FD t.val),vD t.val⟩ : TangentBundle JFour X)) :=
      continuousOn_iff_continuous_domRestrict.mp hcD
    convert h using 1
    funext t
    change (⟨β (frontierBase (upperFrontier t)),vD t.val⟩ : TangentBundle JFour X) =
      ⟨β (FD t.val),vD t.val⟩
    rw [hFD]
  have hPoint0 : (frontierBase (lowerFrontier 0)).val =
      (frontierBase (upperFrontier 0)).val := by
    change planeCoordinates.symm (diam 0) = planeCoordinates.symm (upper 0)
    exact congrArg planeCoordinates.symm (by simp [WholeWhitneyCollar.diam,upper])
  have hPoint1 : (frontierBase (lowerFrontier 1)).val =
      (frontierBase (upperFrontier 1)).val := by
    change planeCoordinates.symm (diam 1) = planeCoordinates.symm (upper 1)
    exact congrArg planeCoordinates.symm (by simp [WholeWhitneyCollar.diam,upper])
  have h0 : L 0 = U 0 := by
    change (⟨β (frontierBase (lowerFrontier 0)),vS 0⟩ : TangentBundle JFour X) =
      ⟨β (frontierBase (upperFrontier 0)),vD 0⟩
    exact congrArg₂ (fun (x : X) (v : VFour) => (⟨x,v⟩ : TangentBundle JFour X))
      (congrArg β hPoint0) (hS0.trans hD0.symm)
  have h1 : L 1 = U 1 := by
    change (⟨β (frontierBase (lowerFrontier 1)),vS 1⟩ : TangentBundle JFour X) =
      ⟨β (frontierBase (upperFrontier 1)),vD 1⟩
    exact congrArg₂ (fun (x : X) (v : VFour) => (⟨x,v⟩ : TangentBundle JFour X))
      (congrArg β hPoint1) (hS1.trans hD1.symm)
  have hnL : ∀ t, (Submodule.Quotient.mk (lower t) :
      ActualImmersionNormalFrame.DiskNormalQuotient β (frontierBase (lowerFrontier t))) ≠ 0 := by
    intro t
    let nz (x : ℂ) : Prop :=
      let D : ℂ →L[ℝ] VFour := mfderiv IPlane JFour β x
      D.range.mkQ (vS t.val) ≠ 0
    have h : nz (FS t.val) := hnS t.val t.property
    exact (hFS t) ▸ h
  have hnU : ∀ t, (Submodule.Quotient.mk (upperLift t) :
      ActualImmersionNormalFrame.DiskNormalQuotient β (frontierBase (upperFrontier t))) ≠ 0 := by
    intro t
    let nz (x : ℂ) : Prop :=
      let D : ℂ →L[ℝ] VFour := mfderiv IPlane JFour β x
      D.range.mkQ (vD t.val) ≠ 0
    have h : nz (FD t.val) := hnD t.val t.property
    exact (hFD t) ▸ h
  obtain ⟨v,c,loop,unitLoop,hv,hQ,hn,hRead,hc,_,hLoop⟩ :=
    nativeWhitneySignedFrontierLoopTarget_holds X β hβ B χ hχ lower upperLift
      hL hU h0 h1 hnL hnU
  refine ⟨s₀,s₁,ε,hs₀,hs₁,hε,v,c,loop,unitLoop,hv,hQ,hn,hRead,hc,hLoop,?_⟩
  intro side
  cases side
  · exact ⟨fun t ht => hBlendS₀ t (splice_left_cut_in_overlap η hη ht),
      fun t ht => hBlendS₁ t (splice_right_cut_in_overlap η hη ht)⟩
  · exact ⟨fun t ht => hBlendD₀ t (splice_left_cut_in_overlap η hη ht),
      fun t ht => hBlendD₁ t (splice_right_cut_in_overlap η hη ht)⟩

end Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained
#print axioms Poincare4D.ActualNativeWhitneySignedSpliceBlendsRetained.nativeWhitneyOriginalSignedBoundaryWithBlendsTarget_holds
