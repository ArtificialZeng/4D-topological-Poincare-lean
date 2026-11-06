import NativeWhitneyCornerBranchSmoothGermsTarget

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms
open WholeWhitneyCollar (Plane)
open ManifoldRelativeImmersion (JFour)
open ActualSmoothMorseNormalProducts (E2)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyOriginalPairCollar
  (originalPairCornerAlpha originalPairCornerBeta originalPairCornerMap)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn)
open ActualNativeWhitneyLensSeamCoordinates (seamTime seamToStrip seamEdgeChart)
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyEndpointGermCover (EndpointCornerDiskGerm originalPureEndpointBranch)
open ActualNativeWhitneySignedEdgePaste (signedEdgePasteFinish signedEdgeCorner)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceSource signedSpliceNative originalSpliceLeft originalSpliceRight)
open MixedCornerFrame (quarterTurn)

theorem nativeWhitneyCornerBranchSmoothGermTarget_holds :
    nativeWhitneyCornerBranchSmoothGermTarget := by
  intro X _ _ _ _ S g R Γ Δ rev side G β η σ hCorner q H t ht
  have hPoint := hCorner.2 t ht
  have hRoom : q t ∈ ball (0 : ℝ) G.radius ×ˢ ball (0 : ℝ) G.radius := hPoint.2.2.1
  have hPlaneGerm :
      (β ∘ planeCoordinates.symm ∘ seamEdgeChart side) =ᶠ[𝓝 (t,0)]
        H ∘ nativeStripCoords side ∘ seamToStrip rev := hPoint.2.2.2.2.2.1
  have hAxis : Continuous (fun s : ℝ => (s,(0 : ℝ))) := continuous_id.prodMk continuous_const
  have hBaseGerm : (fun s => β (signedSpliceSource side s)) =ᶠ[𝓝 t] (fun s => H (q s)) := by
    filter_upwards [hPlaneGerm.comp_tendsto hAxis.continuousAt.tendsto] with s hs
    have hRead : nativeStripCoords side (seamToStrip rev (s,0)) = q s := by
      cases side <;> simp [q,nativeStripCoords,seamToStrip]
    change β (signedSpliceSource side s) = H (nativeStripCoords side (seamToStrip rev (s,0))) at hs
    exact hs.trans (congrArg H hRead)
  let α := originalPairCornerAlpha S Γ rev G.chart
  let γ := originalPairCornerBeta g Δ rev G.chart
  let coord : ℝ → E2 × E2 := fun s => (γ (q s).2,α (q s).1)
  let velocity : ℝ → E2 × E2 := fun s => (0,σ • quarterTurn (fderiv ℝ α (q s).1 (1 : ℝ)))
  have hTime : ContDiff ℝ ∞ (seamTime rev) := by
    cases rev
    · exact contDiff_id
    · exact contDiff_const.sub contDiff_id
  have hQ : ContDiff ℝ ∞ q := by
    cases side
    · exact hTime.prodMk contDiff_const
    · exact contDiff_const.prodMk hTime
  have hFirst := contDiff_fst.contDiffAt.comp t hQ.contDiffAt
  have hSecond := contDiff_snd.contDiffAt.comp t hQ.contDiffAt
  have hα : ContDiffAt ℝ ∞ α (q t).1 := G.alpha_smooth.contDiffAt (isOpen_ball.mem_nhds hRoom.1)
  have hγ : ContDiffAt ℝ ∞ γ (q t).2 := G.beta_smooth.contDiffAt (isOpen_ball.mem_nhds hRoom.2)
  have hCoord : ContDiffAt ℝ ∞ coord t :=
    (ContDiffAt.comp (g := γ) (f := Prod.snd ∘ q) t hγ hSecond).prodMk
      (ContDiffAt.comp (g := α) (f := Prod.fst ∘ q) t hα hFirst)
  have hDerivative : ContDiffOn ℝ ∞ (fun s => fderiv ℝ α s (1 : ℝ)) (ball (0 : ℝ) G.radius) :=
    (G.alpha_smooth.fderiv_of_isOpen isOpen_ball (by simp)).clm_apply contDiffOn_const
  have hQuarter := quarterTurn.contDiff.contDiffAt.comp t
    ((hDerivative.contDiffAt (isOpen_ball.mem_nhds hRoom.1)).comp t hFirst)
  have hSigned : ContDiffAt ℝ ∞ (fun s => σ • quarterTurn (fderiv ℝ α (q s).1 (1 : ℝ))) t :=
    (contDiffAt_const : ContDiffAt ℝ ∞ (fun _ : ℝ => σ) t).smul hQuarter
  have hVelocity : ContDiffAt ℝ ∞ velocity t := contDiffAt_const.prodMk hSigned
  let inp : ℝ → TangentBundle CornerModel (E2 × E2) := fun s => ⟨coord s,velocity s⟩
  have hInput : ContMDiffAt 𝓘(ℝ,ℝ) CornerModel.tangent ∞ inp t :=
    (contMDiff_tangentBundleModelSpaceHomeomorph_symm (I := CornerModel) (n := ∞)).contMDiffAt.comp t
      (hCoord.prodMk hVelocity).contMDiffAt
  have hMem : (inp t).proj ∈ G.chart.target := by
    change coord t ∈ G.chart.target
    have hRead : G.chart (H (q t)) = coord t := (G.read (q t) hRoom).2
    rw [← hRead]
    exact G.chart.map_source (G.read (q t) hRoom).1
  have hInv := G.chart.symm.contMDiffOn.contMDiffAt (G.chart.open_target.mem_nhds hMem)
  have hTangent := (hInv.contMDiffAt_tangentMap (X := inp t) (m := ∞) (by simp)).comp t hInput
  refine ⟨hBaseGerm,hTangent.congr_of_eventuallyEq ?_⟩
  filter_upwards [hBaseGerm] with s hs
  let w : TangentSpace CornerModel (coord s) := (0,quarterTurn (fderiv ℝ α (q s).1 (1 : ℝ)))
  have hVelocityEq : (velocity s : TangentSpace CornerModel (coord s)) = σ • w := by
    change (0,σ • quarterTurn (fderiv ℝ α (q s).1 (1 : ℝ))) = (σ • (0 : E2),_)
    rw [smul_zero]
  let L := mfderiv CornerModel JFour G.chart.symm (coord s)
  have hLinear : L (velocity s) = σ • signedEdgeCorner G side s :=
    (congrArg L hVelocityEq).trans (L.map_smul σ w)
  change (⟨β (signedSpliceSource side s),σ • signedEdgeCorner G side s⟩ : TangentBundle JFour X) =
    ⟨H (q s),L (velocity s)⟩
  rw [hs,hLinear]

theorem nativeWhitneyProtectedCornerBranchSmoothGermsTarget_holds :
    nativeWhitneyProtectedCornerBranchSmoothGermsTarget := by
  intro X ι _ _ _ _ S g R E i j D hLeft hRight b
  have hBP : b < originalPureLeftEnd D.η := by
    dsimp [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd]
    linarith [D.etaPos]
  have hB1 : b ≤ 1 := by
    unfold originalPureLeftEnd at hBP
    linarith [D.etaSmall]
  have hRB : originalPureRightStart D.η < 1-b := by
    dsimp [b,signedEdgePasteFinish,originalJetLower,originalPureLeftEnd,originalPureRightStart]
    linarith [D.etaPos]
  constructor
  · intro side t ht
    have hPure : t ∈ originalPureEndpointBranch false D.η :=
      ⟨⟨ht.1,ht.2.trans hB1⟩,ht.2.trans_lt hBP⟩
    exact (nativeWhitneyCornerBranchSmoothGermTarget_holds X S g R D.Γ D.Δ false side
      D.G₀ D.β D.η D.s₀ (hLeft side) t hPure).2
  · intro side t ht
    have hPure : t ∈ originalPureEndpointBranch true D.η :=
      ⟨⟨(sub_nonneg.mpr hB1).trans ht.1,ht.2⟩,hRB.trans_le ht.1⟩
    exact (nativeWhitneyCornerBranchSmoothGermTarget_holds X S g R D.Γ D.Δ true side
      D.G₁ D.β D.η D.s₁ (hRight side) t hPure).2

end Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms
#print axioms Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms.nativeWhitneyCornerBranchSmoothGermTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyCornerBranchSmoothGerms.nativeWhitneyProtectedCornerBranchSmoothGermsTarget_holds
