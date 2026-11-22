import H3ActualLowerAxis

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open Poincare4D.ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime seamCornerHomeo seamEdgeChart)
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalNativeUpper
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)

namespace Poincare4D.H3.OriginalNativeLens

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
    [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
    {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
    {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
    {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
    {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
    {C : BPairCertificate B first second χd χa ud vd ua va}

def OriginalLowerSeamRead
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H : Plane → T.N i 7) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) (T.N i 7) ∞ := Tubes.descending.chart
  let P := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) rev NC.data.chart
  ∀ t ∈ originalPureCornerOverlap rev η,
    let z : Plane := (t,0)
    let s := seamTime rev t
    let c : VFour := originalNativeCornerColumn NC.data (s,0)
    let β : Submodule ℝ VFour := (mfderiv planeModel JFour H z).range
    let v := fderiv ℝ (descCurve C) t 1
    let push : (ℂ × ℂ) →L[ℝ] VFour := mfderiv TubeModel JFour Φ (descCurve C t,0)
    let m := push (Complex.I * v,0)
    let a := (((mfderiv JFour TubeModel Φ.symm (H z)) c).1 / v).im
    H =ᶠ[𝓝 z] P ∘ (seamCornerHomeo rev).symm ∧ H z = P (s,0) ∧
    0 < realDet (fderiv ℝ (χd.e ∘ N.descSource.chart) (s : ℂ)) ∧
    a = ((fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ) Complex.I) / v).im ∧
    (if rev then a < 0 else 0 < a) ∧ a ≠ 0 ∧
    β.mkQ m ≠ 0 ∧ β.mkQ c = a • β.mkQ m

private theorem original_lower_seam_of_read
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H S : Plane → T.N i 7)
    {δ : ℝ} {ν : ℝ → ℂ} (hη : 0 < η) (hηs : η ≤ 1/64) (hδ : 0 < δ)
    (hRad : letI := (T.Nsmooth i 7).charts; 8*η ≤ NC.data.radius)
    (hRd : descCurve C '' trim 0 ⊆ ball (0 : ℂ) V.rd)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) V.rd)
    (hRead : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      PhysicalEdgeQuotientRead (B.d k) χd (descCurve C) ν Tubes.descending.chart H S false η)
    (hPure : letI := (T.Nsmooth i 7).charts;
      let P := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) rev NC.data.chart
      EqOn S (nativeCornerEdgeRead P rev false)
        (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
          else edgeBand (η/2) (originalPureLeftEnd η) δ)) :
    OriginalLowerSeamRead N V Tubes NC H := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  let Φ := Tubes.descending.chart
  let P₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) rev NC.data.chart
  intro t ht z s c β v push m a
  obtain ⟨hMid,_,hSpos,hSsmall,_,htI⟩ := lower_pure_overlap_parameters rev hη hηs ht
  obtain ⟨hGerm,hBase,hTgt,_,_,_,_,_,hVel,_,_,_,_,_,_,_,_,hNonzero,_,_,_,_⟩ := hRead t hMid
  have hG : H =ᶠ[𝓝 z] S := hGerm
  obtain ⟨hCorner,hCoord⟩ := lower_pure_overlap_germ S P₀ rev hη hηs hδ hRad NC.data.radius_small hPure ht
  have hWholeGerm := hG.trans hCorner
  have hPt : H z = P₀ (s,0) := hWholeGerm.eq_of_nhds.trans (congrArg P₀ hCoord)
  have hRadius : 4*η < N.model.radius := by linarith [NC.radius_le]
  have hs : s ∈ Icc (0 : ℝ) (4*η) := ⟨hSpos.le,hSsmall.le⟩
  have hBall : s ∈ ball (0 : ℝ) NC.data.radius := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hSpos]
    linarith
  have hSrcCorner : polydisk NC.data.radius ⊆ N.model.chart.source := by
    intro q hq
    exact N.model.square_mem q.1 (ball_subset_ball NC.radius_le hq.1)
      q.2 (ball_subset_ball NC.radius_le hq.2)
  obtain ⟨hSInj,hPositive,hV₁,hV₂,hPos,hAxis⟩ :=
    original_lower_axis_sign N (show 4*η ≤ 1 by linarith) hRadius hRd Ad s hs
  have hTime : outward rev s = t := by
    cases rev
    · rfl
    · change 1-(1-t) = t
      ring
  rw [hTime] at hPos hAxis
  let u := fderiv ℝ (sourceMap (descCurve C) rev) (s : ℂ) Complex.I
  have hc : c = mfderiv IPlane JFour (sheetRead (B.d k) χd) (descCurve C t) u :=
    (native_corner_column_original_direction NC hSrcCorner hBall).trans (hAxis Complex.I)
  have htTube : t ∈ Ioo Tubes.lower Tubes.upper := by
    have hLo := hMid.1
    have hHi := hMid.2
    unfold originalJetLower at hLo
    unfold originalJetUpper at hHi
    exact ⟨by linarith [Tubes.lower_lt],by linarith [Tubes.upper_gt]⟩
  have hZ := (Tubes.supported htTube).2.1
  obtain ⟨_,_,hPush,_⟩ := sheet_tube_actual_derivative Tubes.descending hZ
  have hExt := Tubes.descending.extension.agrees_near_disk
    (ball_subset_closedBall (Tubes.descending.base_in_disk hZ))
  have hExtD : mfderiv IPlane JFour Tubes.descending.extension.map (descCurve C t) =
      mfderiv IPlane JFour (sheetRead (B.d k) χd) (descCurve C t) := hExt.mfderiv_eq
  have hCpush : c = push (u,0) := hc.trans
    ((congrArg (fun D : ℂ →L[ℝ] VFour => D u) hExtD).symm.trans (hPush u))
  have hSrc : (descCurve C t,0) ∈ Φ.source := by
    rw [Tubes.descending.source_eq]
    exact ⟨hZ,mem_ball_self Tubes.descending.radius_pos⟩
  have hAxisValue : Φ (descCurve C t,0) = H z := (Tubes.descending.axis _ hZ).1.trans hBase.symm
  let read : VFour →L[ℝ] (ℂ × ℂ) := mfderiv JFour TubeModel Φ.symm (H z)
  have hInv : (Φ.symm ∘ Φ) =ᶠ[𝓝 (descCurve C t,0)] id := by
    filter_upwards [Φ.open_source.mem_nhds hSrc] with y hy
    exact Φ.left_inv hy
  have hInverse (y : ℂ × ℂ) : read (push y) = y := by
    have h := mfderiv_comp_apply_of_eq (descCurve C t,0)
      (Φ.symm.mdifferentiableAt (by simp) hTgt)
      (Φ.mdifferentiableAt (by simp) hSrc) hAxisValue y
    have he : mfderiv TubeModel TubeModel (Φ.symm ∘ Φ) (descCurve C t,0) =
        mfderiv TubeModel TubeModel (id : ℂ × ℂ → ℂ × ℂ) (descCurve C t,0) := hInv.mfderiv_eq
    rw [he,mfderiv_id] at h
    exact h.symm
  have hCoefficient : a = (u/v).im := by
    change ((read c).1/v).im = _
    rw [hCpush,hInverse]
  have hSigned : 0 < outwardTimeSign rev * a := hCoefficient.symm ▸ hPos
  have hSign : if rev then a < 0 else 0 < a := by
    cases rev
    · simpa [outwardTimeSign] using hSigned
    · simpa [outwardTimeSign] using hSigned
  have hANe : a ≠ 0 := fun h => (ne_of_gt hSigned) (by rw [h,mul_zero])
  have hVNe : v ≠ 0 := curve_regular C.descending htI
  let b := (u/v).re
  have hu : b • v + a • (Complex.I*v) = u := by
    rw [hCoefficient, Complex.real_smul, Complex.real_smul]
    calc
      _ = ((↑((u/v).re) : ℂ) + ↑((u/v).im) * Complex.I) * v := by dsimp [b]; ring
      _ = u := by rw [Complex.re_add_im,div_mul_cancel₀ _ hVNe]
  let dh : Plane →L[ℝ] VFour := mfderiv planeModel JFour H z
  have hLong : dh (1,0) = push (v,0) := hVel
  have hSum : c = b • dh (1,0) + a • m := by
    rw [hCpush,hLong]
    change push (u,0) = b • push (v,0) + a • push (Complex.I*v,0)
    rw [←map_smul,←map_smul,←map_add]
    exact congrArg push (Prod.ext hu.symm (by simp))
  have hZero : β.mkQ (dh (1,0)) = 0 :=
    (Submodule.Quotient.mk_eq_zero β).mpr ⟨(1,0),rfl⟩
  have hScalar : β.mkQ c = a • β.mkQ m := by
    rw [hSum,map_add,map_smul,map_smul,hZero,smul_zero,zero_add]
  exact ⟨hWholeGerm,hPt,hPositive,hCoefficient,hSign,hANe,hNonzero,hScalar⟩

/-- The original admitted lower edge has positive old-corner coefficient at
the first seam and negative coefficient at the reversed second seam. The
same physical H, tube and lower strip appear in both conclusions. -/
theorem original_pasted_lower_seam_sign
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
    (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
    (hH : FourPatchCollar Q Tubes H)
    (hRd : descCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.rd)
    (Ad : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.d k) χd) Q.rooms.rd) :
    OriginalLowerSeamRead N₀ Q.rooms Tubes Q.left H ∧ OriginalLowerSeamRead N₁ Q.rooms Tubes Q.right H := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  obtain ⟨w,L,A,νL,νA,hw,hwη,hEL,hEA,jL,jA,hLower,hUpper,hReverse⟩ :=
    original_pasted_collar_tangent_quotient Q Tubes H hH
  exact ⟨original_lower_seam_of_read N₀ Q.rooms Tubes Q.left H L
      Q.η_pos Q.η_small hw Q.left_wide hRd Ad hLower jL.left_pure,
    original_lower_seam_of_read N₁ Q.rooms Tubes Q.right H L
      Q.η_pos Q.η_small hw Q.right_wide hRd Ad hLower jL.right_pure⟩

end Poincare4D.H3.OriginalNativeLens
