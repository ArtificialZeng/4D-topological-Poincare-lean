import H3NativeUpperEdgeRaw

noncomputable section
open Set Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open Poincare4D.ManifoldRelativeImmersion (JFour)
open Poincare4D.ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap originalPairSmallSquare_subset)
open Poincare4D.ActualNativeWhitneyOriginalPairCollarJets
open Poincare4D.ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open Poincare4D.ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open Poincare4D.ActualNativeWhitneyCompleteEdgeStrip (EdgeRegularOn edgeBand)
open Poincare4D.ActualNativeWhitneyCollarPaste (nativeCornerPatch nativeEdgePatch)
open Poincare4D.ActualNativeWhitneyLensSeamCoordinates (seamCornerHomeo)
open Poincare4D.WholeWhitneyCollar (Plane upper planeModel)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner
open Poincare4D.H3.OriginalMiddleEdge
open Poincare4D.H3.OriginalNativeLens

namespace Poincare4D.H3.OriginalNativeUpper

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}
  {C : BPairCertificate B first second χd χa ud vd ua va}
  {G₀ : ActualGerms C false} {G₁ : ActualGerms C true}
  {N₀ : ActualCorner C false G₀} {N₁ : ActualCorner C true G₁}

/-- The ascending tube's original selected sheet, captured by the same
closed disk that occurs in both native corner charts. -/
theorem ascending_tube_disk_read (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms) :
    letI := (T.Nsmooth i 7).charts
    letI := (T.Nsmooth i 7).manifold
    nativeMiddleArcChartProperty F.ascending.chart F.ascending.base Q.rooms.U_a
      (sheetRead (B.a j) χa '' closedBall 0 Q.rooms.ra)
      F.ascending.radius F.lower F.upper F.ascending.extension.map
      (ascCurve C) (sheetRead (B.a j) χa ∘ ascCurve C) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨hr,hW,hS,hT,hAxis,hγ,hInj,hRank,hRead⟩ := F.a_read
  refine ⟨hr,hW,hS,hT,?_,hγ,hInj,hRank,?_⟩
  · intro z hz
    exact (Q.rooms.a_room.captures_closed _ (hT (F.ascending.chart.map_source hz))).symm.trans
      (hAxis z hz)
  · intro t ht
    obtain ⟨htW,ha,hInv,hd,hOverlap⟩ := hRead t ht
    obtain ⟨hOpen,hsmooth,hMap,hz,hTarget,hKernel⟩ := hOverlap
    refine ⟨htW,ha,hInv,hd,hOpen,hsmooth,?_,hz,hTarget,hKernel⟩
    intro z hz'
    have hzr := F.ascending.base_in_disk hz'
    rw [F.ascending.extension.agrees_on_disk (ball_subset_closedBall hzr)]
    exact ⟨z,ball_subset_closedBall hzr,rfl⟩

theorem realSquare_on_patch {rev : Bool} {G : ActualGerms C rev}
    {N : ActualCorner C rev G} {ra η : ℝ} (D : ActualNativeCorner N ra)
    (hη : letI := (T.Nsmooth i 7).charts; η ≤ D.data.radius) :
    letI := (T.Nsmooth i 7).charts
    EqOn (originalRealSquare N ∘ (seamCornerHomeo rev).symm)
      (originalPairCornerMap (descSheet B k) (sheetRead (B.a j) χa)
        (descPath C) (ascCurve C) rev D.data.chart ∘ (seamCornerHomeo rev).symm)
      (nativeCornerPatch rev η) := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  rintro _ ⟨p,hp,rfl⟩
  simpa only [Function.comp_apply, Homeomorph.symm_apply_apply, originalRealSquare] using
    (D.map_eq (originalPairSmallSquare_subset hη hp)).symm

/-- The genuine upper full-edge strip on the chosen physical lens. Setting
the native disk-side flag uses the ascending axis as longitudinal, and the
descending axis only in the corresponding inward corner read. -/
theorem upper_edge_jet_from_original_tube (Q : CornerPair N₀ N₁) (F : OriginalTubes Q.rooms) :
    UpperEdgeJet Q F := by
  let : ChartedSpace (EuclideanHalfSpace 4) (T.N i 7) := (T.Nsmooth i 7).charts
  let : IsManifold JFour ∞ (T.N i 7) := (T.Nsmooth i 7).manifold
  obtain ⟨r,strip,ν,hr,hReg,hJet,hMatch⟩ :=
    nativeWhitneyOriginalPairEdgeJetTarget_holds (T.N i 7) Q.left.data Q.right.data
      true Q.η Q.η_pos Q.η_small Q.left_wide Q.right_wide
      F.ascending.chart F.ascending.base Q.rooms.U_a F.ascending.radius F.lower F.upper
      F.ascending.extension.map (ascCurve C) (ascending_tube_disk_read Q F) F.lower_lt F.upper_gt
  refine ⟨r,strip,ν,hr,hReg,hJet,?_,?_⟩
  · intro t ht
    let Φ := F.ascending.chart
    let K := fun p : Plane => Φ.symm (strip p)
    have hp : (t,0) ∈ edgeBand (originalJetLower Q.η) (originalJetUpper Q.η) r :=
      ⟨ht,neg_lt_zero.mpr hr,hr⟩
    have hb : edgeBand (originalJetLower Q.η) (originalJetUpper Q.η) r ⊆
        edgeBand (Q.η/2) (1-Q.η/2) r := by
      apply Poincare4D.ActualNativeWhitneyOriginalPairCollar.originalPairEdgeBand_subset
      · unfold originalJetLower
        linarith [Q.η_pos]
      · unfold originalJetUpper
        linarith [Q.η_pos]
      · rfl
    have hK : ContMDiffOn planeModel TubeModel ∞ K
        (edgeBand (originalJetLower Q.η) (originalJetUpper Q.η) r) :=
      Φ.symm.contMDiffOn.comp (hReg.smooth.mono hb) (fun p hp' => (hJet.target_and_sheet p hp').1)
    have hOpen : IsOpen (edgeBand (originalJetLower Q.η) (originalJetUpper Q.η) r) :=
      isOpen_Ioo.prod isOpen_Ioo
    have hAtK := hK.contMDiffAt (hOpen.mem_nhds hp)
    have hFirst : ContMDiffAt planeModel 𝓘(ℝ,ℂ) ∞ (Prod.fst ∘ K) (t,0) :=
      contMDiff_fst.contMDiffAt.comp (t,0) hAtK
    have hSecond : ContMDiffAt planeModel 𝓘(ℝ,ℂ) ∞ (Prod.snd ∘ K) (t,0) :=
      contMDiff_snd.contMDiffAt.comp (t,0) hAtK
    have hD : DifferentiableAt ℝ K (t,0) :=
      (hFirst.contDiffAt.differentiableAt (by simp)).prodMk
        (hSecond.contDiffAt.differentiableAt (by simp))
    have hAt : upperLensChart.symm (upper t) = (t,0) :=
      (congrArg upperLensChart.symm (upper_chart_read t)).symm.trans
        (upperLensChart.symm_apply_apply (t,0))
    have hi : HasFDerivAt upperLensChart.symm (upperChartLinear t) (upper t) :=
      upper_chart_derivative (upper t)
    have hOuter : HasFDerivAt K (fderiv ℝ K (t,0)) (upperLensChart.symm (upper t)) :=
      hAt.symm ▸ hD.hasFDerivAt
    have hComp := hOuter.comp (upper t) hi
    have hAxis := hJet.axis_and_jet t ht
    change K (upperLensChart.symm (upper t)) = _ ∧
      (fderiv ℝ (K ∘ upperLensChart.symm) (upper t) (0,-1)).2 = ν t ∧ ν t ≠ 0
    refine ⟨hAt ▸ hAxis.1, ?_, hJet.normal_ne_zero t⟩
    rw [hComp.fderiv, ContinuousLinearMap.comp_apply, upper_chart_inward]
    exact hAxis.2
  · intro w hw hwr hwη
    obtain ⟨hLeft,hRight⟩ := hMatch w hw hwr hwη
    have hL : Q.η ≤ Q.left.data.radius := by linarith [Q.η_pos,Q.left_wide]
    have hR : Q.η ≤ Q.right.data.radius := by linarith [Q.η_pos,Q.right_wide]
    exact ⟨((realSquare_on_patch Q.left hL).mono inter_subset_left).trans hLeft,
      ((realSquare_on_patch Q.right hR).mono inter_subset_left).trans hRight⟩

end Poincare4D.H3.OriginalNativeUpper
