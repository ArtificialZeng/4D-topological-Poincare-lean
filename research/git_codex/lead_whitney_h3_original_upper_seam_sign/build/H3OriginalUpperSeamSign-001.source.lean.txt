import H3UpperStripJet
import NativeWhitneyUpperGaugeBlockAlgebra

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (IPlane JFour)
open Poincare4D.WholeWhitneyCollar (Plane planeModel)
open Poincare4D.ActualOpenEdgeWhitney (VFour)
open Poincare4D.ActualFramingCoordinateNaturality
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar
open Poincare4D.ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneySmoothInwardGerm (nativeStripInwardField)
open Poincare4D.ActualNativeWhitneyPureCornerDiskGerm (originalPureCornerOverlap)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamTime seamScale seamEdgeChart)
open Poincare4D.ActualNativeWhitneyUpperGaugeBlock (upper_gauge_block_det)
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

/-- Source coordinate order for the ascending tube transition: ascending,
then descending. The actual old ambient corner had the opposite order. -/
def upperSeamSwap : Four →L[ℝ] Four :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).prod (ContinuousLinearMap.fst ℝ ℂ ℂ)

def originalUpperTransition {X : Type} [TopologicalSpace X]
    [ChartedSpace (EuclideanHalfSpace 4) X]
    (old : PartialDiffeomorph IFour JFour Four X ∞)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (x : X) (s : ℝ) : Four →L[ℝ] Four :=
  (mfderiv JFour TubeModel Φ.symm x).comp
    ((mfderiv IFour JFour old (0,(s : ℂ))).comp upperSeamSwap)

def originalUpperNormalBlock (W : Four →L[ℝ] Four) : ℂ →L[ℝ] ℂ :=
  (ContinuousLinearMap.snd ℝ ℂ ℂ).comp
    (W.comp ((0 : ℂ →L[ℝ] ℂ).prod (ContinuousLinearMap.id ℝ ℂ)))

theorem original_upper_signed_local_determinant
    (W : Four →L[ℝ] Four) (A : ℂ →L[ℝ] ℂ) (hW : Injective W) (hA : Injective A)
    (hHor : ∀ w, W (w,0) = (A w,0)) (hPos : 0 < LinearMap.det A.toLinearMap) {scaleInv : ℝ}
    (hScaleInv : 0 < scaleInv) :
    let L := originalUpperNormalBlock W
    let a := (L Complex.I / (scaleInv • L 1)).im
    Injective L ∧ LinearMap.det W.toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det L.toLinearMap ∧
    a = LinearMap.det W.toLinearMap /
      (LinearMap.det A.toLinearMap * (scaleInv * Complex.normSq (L 1))) ∧ a ≠ 0 ∧
    ((0 < a ↔ 0 < LinearMap.det W.toLinearMap) ∧
      (a < 0 ↔ LinearMap.det W.toLinearMap < 0)) := by
  let L := originalUpperNormalBlock W
  have hLRead (u : ℂ) : L u = (W (0,u)).2 := rfl
  have hWDet := upper_gauge_block_det W A L hHor (fun u => (hLRead u).symm)
  let EA := LinearEquiv.ofInjectiveEndo A.toLinearMap hA
  have hLInj : Injective L := by
    intro u v huv
    let p := EA.symm ((W (0,u)).1-(W (0,v)).1)
    have hp : A p = (W (0,u)).1-(W (0,v)).1 := EA.apply_symm_apply _
    have he : W (p,0) + W (0,v) = W (0,u) := by
      rw [hHor]
      apply Prod.ext
      · change A p + (W (0,v)).1 = (W (0,u)).1
        rw [hp,sub_add_cancel]
      · change (0 : ℂ) + (W (0,v)).2 = (W (0,u)).2
        rw [zero_add,←hLRead,←hLRead,huv]
    have h : (p,0) + (0,v) = (0,u) := hW ((W.map_add _ _).trans he)
    exact (congrArg Prod.snd h).symm.trans (zero_add v)
  let EL := (LinearEquiv.ofInjectiveEndo L.toLinearMap hLInj).toContinuousLinearEquiv
  have h1 : L 1 ≠ 0 := first_column_ne_zero EL
  have hScaleInv₀ : (scaleInv : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hScaleInv.ne'
  have hc : (L Complex.I / (scaleInv • L 1)).im = (L Complex.I / L 1).im / scaleInv := by
    rw [Complex.real_smul,show L Complex.I / ((scaleInv : ℂ) * L 1) =
      ((scaleInv : ℂ)⁻¹) * (L Complex.I / L 1) by field_simp [hScaleInv₀,h1]]
    rw [← Complex.ofReal_inv,Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im,zero_mul,add_zero]
    ring
  have hD := normalized_imag_eq_det_div EL
  change (L Complex.I / L 1).im = LinearMap.det L.toLinearMap / Complex.normSq (L 1) at hD
  have hn : 0 < Complex.normSq (L 1) := Complex.normSq_pos.mpr h1
  have hd : 0 < LinearMap.det A.toLinearMap * (scaleInv * Complex.normSq (L 1)) :=
    mul_pos hPos (mul_pos hScaleInv hn)
  have hFormula : (L Complex.I / (scaleInv • L 1)).im =
      LinearMap.det W.toLinearMap / (LinearMap.det A.toLinearMap * (scaleInv * Complex.normSq (L 1))) := by
    rw [hc,hD,hWDet]
    field_simp [hPos.ne',hScaleInv.ne',hn.ne']
  have hw : LinearMap.det W.toLinearMap ≠ 0 := by
    rw [hWDet]
    exact mul_ne_zero hPos.ne' (real_det_ne_zero EL)
  have hNegative : LinearMap.det W.toLinearMap /
      (LinearMap.det A.toLinearMap * (scaleInv * Complex.normSq (L 1))) < 0 ↔ 
      LinearMap.det W.toLinearMap < 0 := by
    rw [←neg_pos,←neg_div,div_pos_iff_of_pos_right hd,neg_pos]
  exact ⟨hLInj,hWDet,hFormula,hFormula ▸ div_ne_zero hw hd.ne',
    hFormula ▸ ⟨div_pos_iff_of_pos_right hd,hNegative⟩⟩

def OriginalUpperSeamRead
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H : Plane → T.N i 7) (ν : ℝ → ℂ) : Prop :=
  letI := (T.Nsmooth i 7).charts
  letI := (T.Nsmooth i 7).manifold
  let Φ := Tubes.ascending.chart
  let P := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) rev NC.data.chart
  ∀ t ∈ originalPureCornerOverlap rev η,
    let z := seamEdgeChart true (t,0)
    let s := seamTime rev t
    let W := originalUpperTransition N.model.chart Φ (H z) s
    let A := fderiv ℝ (χa.e ∘ N.ascSource.chart) (s : ℂ)
    let L := originalUpperNormalBlock W
    let read := mfderiv JFour TubeModel Φ.symm (H z)
    let c := originalNativeCornerColumn NC.data (0,s)
    let a := ((read c).2 / ν t).im
    let scaleInv := (seamScale rev t)⁻¹
    H z = P (0,s) ∧ H z = N.model.chart (0,(s : ℂ)) ∧
    (0,(s : ℂ)) ∈ N.model.chart.source ∧ H z ∈ Φ.target ∧
    0 < LinearMap.det A.toLinearMap ∧ (∀ w, W (w,0) = (A w,0)) ∧
    (read c).2 = L Complex.I ∧ ν t = scaleInv • L 1 ∧
    (read (mfderiv planeModel JFour H z (lensInward true))).2 = ν t ∧
    Injective L ∧ LinearMap.det W.toLinearMap = LinearMap.det A.toLinearMap * LinearMap.det L.toLinearMap ∧
    a = LinearMap.det W.toLinearMap /
      (LinearMap.det A.toLinearMap * (scaleInv * Complex.normSq (L 1))) ∧ a ≠ 0 ∧
    ((0 < a ↔ 0 < LinearMap.det W.toLinearMap) ∧
      (a < 0 ↔ LinearMap.det W.toLinearMap < 0))

private theorem original_upper_seam_of_read
    {rev : Bool} {G : ActualGerms C rev} (N : ActualCorner C rev G)
    {η : ℝ} (V : OriginalRooms C (η/4)) (Tubes : OriginalTubes V)
    (NC : ActualNativeCorner N V.ra) (H S : Plane → T.N i 7)
    {ν : ℝ → ℂ} (hη : 0 < η) (hηs : η ≤ 1/64)
    (hRad : letI := (T.Nsmooth i 7).charts; 8*η ≤ NC.data.radius)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) V.ra)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) V.ra)
    (hRead : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true η)
    (hField : letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
      let P := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) rev NC.data.chart
      EqOn ν (fun t => (seamScale rev t)⁻¹ •
        nativeStripInwardField Tubes.ascending.chart P true (seamTime rev t))
        (ball (if rev then 1-4*η else 4*η) ((η/2)/2))) :
    OriginalUpperSeamRead N V Tubes NC H ν := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  let Φ := Tubes.ascending.chart
  let P₀ := originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
    (descPath C) (ascCurve C) rev NC.data.chart
  intro t ht z s W A L read c a scaleInv
  obtain ⟨hMid,_,hSpos,hSsmall,hScale,_⟩ := lower_pure_overlap_parameters rev hη hηs ht
  obtain ⟨_,hBase,hTgt,_,_,_,_,_,_,_,_,_,hInward,_,_,_,_,_,_,_,_,_⟩ := hRead t hMid
  have hRadius : 4*η < N.model.radius := by linarith [NC.radius_le]
  have hs : s ∈ Icc (0 : ℝ) (4*η) := ⟨hSpos.le,hSsmall.le⟩
  have hBall : s ∈ ball (0 : ℝ) NC.data.radius := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hSpos]
    linarith
  have hSrcCorner : polydisk NC.data.radius ⊆ N.model.chart.source := by
    intro q hq
    exact N.model.square_mem q.1 (ball_subset_ball NC.radius_le hq.1)
      q.2 (ball_subset_ball NC.radius_le hq.2)
  have hR' : C.ascending.curve '' trim 0 ⊆ ball (0 : ℂ) V.ra := by
    rintro _ ⟨u,hu,rfl⟩
    have hu' : u ∈ Icc (0 : ℝ) 1 := by simpa [trim] using hu
    have hr : 1-u ∈ trim 0 := by simpa [trim] using reverse_mem u hu'
    exact hRa ⟨1-u,hr,by simp [ascCurve]⟩
  obtain ⟨hAInj,hPositive,_,_,_,hAxis⟩ :=
    original_ascending_axis_sign N (show 4*η ≤ 1 by linarith) hRadius hR' Aa s hs
  have hTime : outward (!rev) s = 1-t := by
    cases rev
    · rfl
    · rfl
  have hSrcS : (s : ℂ) ∈ ball (0 : ℂ) N.model.radius := by
    rw [mem_ball,dist_zero_right,Complex.norm_real,Real.norm_of_nonneg hs.1]
    exact hSsmall.trans hRadius
  have hPt : H z = N.model.chart (0,(s : ℂ)) := by
    rw [N.model.asc_axis _ hSrcS]
    change H z = sheetRead (B.a j) χa (sourceMap C.ascending.curve (!rev) (s : ℂ))
    rw [show sourceMap C.ascending.curve (!rev) (s : ℂ) = ascCurve C t by
      simp [sourceMap,hTime,ascCurve]]
    exact hBase
  have hBallSquare : (0,s) ∈ ball (0 : ℝ) NC.data.radius ×ˢ ball (0 : ℝ) NC.data.radius :=
    ⟨mem_ball_self NC.data.radius_pos,hBall⟩
  have hDom := hSrcCorner (real_square_to_polydisk hBallSquare)
  have hP : H z = P₀ (0,s) := hPt.trans (NC.map_eq hBallSquare).symm
  have hC : c = mfderiv IFour JFour N.model.chart (0,(s : ℂ)) (Complex.I,0) :=
    native_corner_column_original_real_direction NC hSrcCorner hBallSquare
  have hNormal : (read c).2 = L Complex.I := by rw [hC]; rfl
  have hAeq : A = fderiv ℝ (sourceMap C.ascending.curve (!rev)) (s : ℂ) := by
    exact congrArg (fun f : ℂ → ℂ => fderiv ℝ f (s : ℂ)) (lower_corner_source_chart_exact N.ascSource)
  rw [hTime] at hAxis
  have htTube : t ∈ Ioo Tubes.lower Tubes.upper := by
    have hLo := hMid.1
    have hHi := hMid.2
    unfold originalJetLower at hLo
    unfold originalJetUpper at hHi
    exact ⟨by linarith [Tubes.lower_lt],by linarith [Tubes.upper_gt]⟩
  have hZ := (Tubes.supported htTube).2.2
  let push : (ℂ × ℂ) →L[ℝ] VFour := mfderiv TubeModel JFour Φ (ascCurve C t,0)
  obtain ⟨_,_,hPush,_⟩ := sheet_tube_actual_derivative Tubes.ascending hZ
  have hExt := Tubes.ascending.extension.agrees_near_disk
    (ball_subset_closedBall (Tubes.ascending.base_in_disk hZ))
  have hExtD : mfderiv IPlane JFour Tubes.ascending.extension.map (ascCurve C t) =
      mfderiv IPlane JFour (sheetRead (B.a j) χa) (ascCurve C t) := hExt.mfderiv_eq
  have hSrc : (ascCurve C t,0) ∈ Φ.source := by
    rw [Tubes.ascending.source_eq]
    exact ⟨hZ,mem_ball_self Tubes.ascending.radius_pos⟩
  have hAxisValue : Φ (ascCurve C t,0) = H z := (Tubes.ascending.axis _ hZ).1.trans hBase.symm
  have hInv : (Φ.symm ∘ Φ) =ᶠ[𝓝 (ascCurve C t,0)] id := by
    filter_upwards [Φ.open_source.mem_nhds hSrc] with y hy
    exact Φ.left_inv hy
  have hInverse (y : ℂ × ℂ) : read (push y) = y := by
    have h := mfderiv_comp_apply_of_eq (ascCurve C t,0)
      (Φ.symm.mdifferentiableAt (by simp) hTgt) (Φ.mdifferentiableAt (by simp) hSrc) hAxisValue y
    have he : mfderiv TubeModel TubeModel (Φ.symm ∘ Φ) (ascCurve C t,0) =
        mfderiv TubeModel TubeModel (id : ℂ × ℂ → ℂ × ℂ) (ascCurve C t,0) := hInv.mfderiv_eq
    rw [he,mfderiv_id] at h
    exact h.symm
  have hHor (w : ℂ) : W (w,0) = (A w,0) := by
    change read (mfderiv IFour JFour N.model.chart (0,(s : ℂ)) (0,w)) = _
    have hF : mfderiv IPlane JFour (sheetRead (B.a j) χa) (ascCurve C t) (A w) = push (A w,0) :=
      ((congrArg (fun D : ℂ →L[ℝ] VFour => D (A w)) hExtD).symm.trans (hPush (A w)))
    rw [hAxis,←hAeq]
    change read (mfderiv IPlane JFour (sheetRead (B.a j) χa) (ascCurve C t) (A w)) = _
    rw [hF,hInverse]
  have hW : Injective W := by
    have hOld := ((N.model.chart.isLocalDiffeomorphAt IFour JFour ∞ hDom).isInvertible_mfderiv
      (by simp)).injective
    have hNew := ((Φ.symm.isLocalDiffeomorphAt JFour TubeModel ∞ hTgt).isInvertible_mfderiv
      (by simp)).injective
    intro x y he
    have hh := hOld (hNew he)
    exact Prod.ext (congrArg Prod.snd hh) (congrArg Prod.fst hh)
  have htField : t ∈ ball (if rev then 1-4*η else 4*η) ((η/2)/2) := by
    rw [mem_ball,Real.dist_eq,abs_lt]
    cases rev
    · change 4*η-(η/2)/4 < t ∧ t < 4*η-(η/2)/8 at ht
      constructor <;> simp only [Bool.false_eq_true,ite_false] <;> linarith [ht.1,ht.2]
    · change 1-4*η+(η/2)/8 < t ∧ t < 1-4*η+(η/2)/4 at ht
      constructor <;> simp only [ite_true] <;> linarith [ht.1,ht.2]
  have hJetC := (original_upper_strip_normal NC Φ hSrcCorner hBall (hPt ▸ hTgt)).2
  have hSecond : (W (-1,0)).2 = 0 := by rw [hHor]
  have hRaw : (read (mfderiv IFour JFour N.model.chart (0,(s : ℂ)) (1,-1))).2 = L 1 := by
    change (W (-1,1)).2 = L 1
    have hSum : ((-1,1) : Four) = (0,1)+(-1,0) := by simp
    rw [hSum,W.map_add]
    change (W (0,1)).2 + (W (-1,0)).2 = L 1
    rw [hSecond,add_zero]
    rfl
  have hJet : ν t = scaleInv • L 1 := by
    have hy := hField htField
    change ν t = scaleInv • nativeStripInwardField Φ P₀ true s at hy
    rw [hJetC,←hPt] at hy
    exact hy.trans (congrArg (fun u : ℂ => scaleInv • u) hRaw)
  have hscaleInv : 0 < scaleInv := inv_pos.mpr hScale
  have hDet := original_upper_signed_local_determinant W A hW (hAeq.symm ▸ hAInj) hHor hPositive hscaleInv
  have hCoeff : a = (L Complex.I / (scaleInv • L 1)).im := by
    change ((read c).2 / ν t).im = _
    rw [hNormal,hJet]
  refine ⟨hP,hPt,hDom,hTgt,hPositive,hHor,hNormal,hJet,hInward,?_⟩
  rw [hCoeff]
  exact hDet

/-- Both upper pure seams of the same original pasted collar. The common jet
is the one from the actual collar packet, for the unaltered ascending sheet. -/
theorem original_pasted_upper_seam_sign
    {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
    {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}
    (Q : CornerPair N₀ N₁) (Tubes : OriginalTubes Q.rooms) (H : Plane → T.N i 7)
    (hH : FourPatchCollar Q Tubes H)
    (hRa : ascCurve C '' trim 0 ⊆ ball (0 : ℂ) Q.rooms.ra)
    (Aa : letI := (T.Nsmooth i 7).charts; DiskAdmission (sheetRead (B.a j) χa) Q.rooms.ra) :
    ∃ (S : Plane → T.N i 7) (ν : ℝ → ℂ),
      (letI := (T.Nsmooth i 7).charts; letI := (T.Nsmooth i 7).manifold;
       PhysicalEdgeQuotientRead (B.a j) χa (ascCurve C) ν Tubes.ascending.chart H S true Q.η) ∧
      OriginalUpperSeamRead N₀ Q.rooms Tubes Q.left H ν ∧
      OriginalUpperSeamRead N₁ Q.rooms Tubes Q.right H ν := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨w,L,S,νL,ν,hw,hwη,hEL,hEA,jL,jA,hLower,hUpper,hReverse⟩ :=
    original_pasted_collar_tangent_quotient Q Tubes H hH
  exact ⟨S,ν,hUpper,
    original_upper_seam_of_read N₀ Q.rooms Tubes Q.left H S
      Q.η_pos Q.η_small Q.left_wide hRa Aa hUpper jA.left_germ,
    original_upper_seam_of_read N₁ Q.rooms Tubes Q.right H S
      Q.η_pos Q.η_small Q.right_wide hRa Aa hUpper jA.right_germ⟩

end Poincare4D.H3.OriginalNativeLens
