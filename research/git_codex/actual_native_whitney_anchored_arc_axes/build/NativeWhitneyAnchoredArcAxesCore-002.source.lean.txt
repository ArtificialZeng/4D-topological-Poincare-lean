import NativeWhitneyAnchoredArcAxesLiteral
import NativeWhitneyAnchoredPairDiskCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyAnchoredArcAxes
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualSmoothMorseNormalProducts (E2)
open ActualNativeStartData (sphereComplexCoordinates)
open ActualNativeWhitneyCornerTubeInwardJet (CornerModel)
open ActualNativeWhitneyLensSeamCoordinates (seamTime)
open ActualNativeWhitneyOriginalPairCollar (originalPairCornerMap)
open ActualNativeWhitneyAnchoredPairDisk (nativeWhitneyAnchoredPairDiskTarget_holds)

/-- The canonical chart reads the original arc source by its whole physical
fiber and then differentiates that same open axis germ. -/
theorem nativeWhitneySelectedAnchoredArcAxesTarget_holds :
    nativeWhitneySelectedAnchoredArcAxesTarget := by
  intro X ι _ _ _ _ S g R E i Γ Δ rev G hS hg hAnchor hΔInside hΓfiber hΔfiber
    t ht hs p y κ c u v
  let s := seamTime rev t
  let H := originalPairCornerMap S g Γ Δ rev c
  have hTime : seamTime rev s = t := by cases rev <;> simp [s,seamTime]
  have hSBase : H (s,0) = S (Γ t) :=
    (G.edges s hs).1.trans (congrArg (S ∘ Γ) hTime)
  have hGBase : H (0,s) = g (Δ t) :=
    (G.edges s hs).2.trans (congrArg (g ∘ Δ) hTime)
  have hZero : (0 : ℝ) ∈ ball 0 G.radius := mem_ball_self G.radius_pos
  have hSSrc : S (Γ t) ∈ c.source := hSBase ▸ (G.read (s,0) ⟨hs,hZero⟩).1
  have hGSrc : g (Δ t) ∈ c.source := hGBase ▸ (G.read (0,s) ⟨hZero,hs⟩).1
  have hDinside : Δ t ∈ closedBall (0 : ℂ) R := ball_subset_closedBall (hΔInside t ht)
  have hGRead : c (g (Δ t)) = (u,0) :=
    Prod.ext rfl ((G.axes _ hGSrc).2.mp ⟨Δ t,hDinside,rfl⟩)
  have hSRead : c (S (Γ t)) = (0,v) :=
    Prod.ext ((G.axes _ hSSrc).1.mp ⟨Γ t,rfl⟩) rfl
  have huT : (u,0) ∈ c.target := hGRead ▸ c.map_source hGSrc
  have hvT : (0,v) ∈ c.target := hSRead ▸ c.map_source hSSrc
  have hGInv : c.symm (u,0) = g (Δ t) :=
    (congrArg (fun w => c.symm w) hGRead).symm.trans (c.left_inv hGSrc)
  have hSInv : c.symm (0,v) = S (Γ t) :=
    (congrArg (fun w => c.symm w) hSRead).symm.trans (c.left_inv hSSrc)
  obtain ⟨_c₀,r,_hSrc,_hCenter,_hSubS,_hSubT,_hSame,_hSameInv,_hr,hTarget,hDisk,hSphere,_⟩ :=
    hAnchor
  have hu : u ∈ ball (0 : E2) r := by
    have h := huT
    rw [hTarget] at h
    exact h.1
  have hv : v ∈ ball (0 : E2) r := by
    have h := hvT
    rw [hTarget] at h
    exact h.2
  have hGActual : Δ t = y + sphereComplexCoordinates u :=
    (hΔfiber t ht _ (hDisk u hu).1 ((hDisk u hu).2.2.2.2.symm.trans hGInv)).symm
  have hκt : κ p + v ∈ κ.target := (hSphere v hv).1
  have hSActual : Γ t = κ.symm (κ p + v) :=
    (hΓfiber t ht _ ((hSphere v hv).2.2.2.2.symm.trans hSInv)).symm
  have hκs : Γ t ∈ κ.source := hSActual.symm ▸ κ.map_target hκt
  have hκread : κ (Γ t) = κ p + v :=
    (congrArg (fun q => κ q) hSActual).trans (κ.right_inv hκt)
  let a : E2 → ℂ := fun w => y + sphereComplexCoordinates w
  let shift : E2 → E2 := fun w => κ p + w
  let b : E2 → CellBoundary 3 := κ.symm ∘ shift
  let L : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inl ℝ E2 E2
  let M : E2 →L[ℝ] E2 × E2 := ContinuousLinearMap.inr ℝ E2 E2
  have haBase : a u = Δ t := hGActual.symm
  have hbBase : b v = Γ t := hSActual.symm
  have haSm : ContMDiff 𝓘(ℝ,E2) IPlane ∞ a :=
    (contDiff_const.add sphereComplexCoordinates.contDiff).contMDiff
  have hshSm : ContMDiff 𝓘(ℝ,E2) 𝓘(ℝ,E2) ∞ shift :=
    (contDiff_const.add contDiff_id).contMDiff
  have hκD : MDifferentiableAt 𝓘(ℝ,E2) SphereModel κ.symm (shift v) :=
    κ.symm.mdifferentiableAt (by simp) hκt
  have hbD : MDifferentiableAt 𝓘(ℝ,E2) SphereModel b v :=
    hκD.comp v (hshSm.mdifferentiableAt (by simp))
  have hDa : mfderiv 𝓘(ℝ,E2) IPlane a u = sphereComplexCoordinates.toContinuousLinearMap := by
    rw [mfderiv_eq_fderiv]
    exact (sphereComplexCoordinates.hasFDerivAt.const_add y).fderiv
  have hDshift : mfderiv 𝓘(ℝ,E2) 𝓘(ℝ,E2) shift v = ContinuousLinearMap.id ℝ E2 := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id v).const_add (κ p)).fderiv
  have hDb : mfderiv 𝓘(ℝ,E2) SphereModel b v =
      mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p + v) := by
    change mfderiv 𝓘(ℝ,E2) SphereModel (κ.symm ∘ shift) v = _
    rw [mfderiv_comp v hκD (hshSm.mdifferentiableAt (by simp)),hDshift]
    apply ContinuousLinearMap.ext
    intro w
    rfl
  have hLD : MDifferentiableAt 𝓘(ℝ,E2) CornerModel L u :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel L u L from L.hasFDerivAt.hasMFDerivAt).mdifferentiableAt
  have hMD : MDifferentiableAt 𝓘(ℝ,E2) CornerModel M v :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel M v M from M.hasFDerivAt.hasMFDerivAt).mdifferentiableAt
  have hcDL : MDifferentiableAt CornerModel JFour c.symm (L u) :=
    c.symm.mdifferentiableAt (by simp) huT
  have hcDM : MDifferentiableAt CornerModel JFour c.symm (M v) :=
    c.symm.mdifferentiableAt (by simp) hvT
  have hL' : mfderiv 𝓘(ℝ,E2) CornerModel L u = L :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel L u L from L.hasFDerivAt.hasMFDerivAt).mfderiv
  have hM' : mfderiv 𝓘(ℝ,E2) CornerModel M v = M :=
    (show HasMFDerivAt 𝓘(ℝ,E2) CornerModel M v M from M.hasFDerivAt.hasMFDerivAt).mfderiv
  have hDiskGerm : (c.symm ∘ L) =ᶠ[𝓝 u] (g ∘ a) := by
    filter_upwards [isOpen_ball.mem_nhds hu] with w hw
    exact (hDisk w hw).2.2.2.2
  have hSphereGerm : (c.symm ∘ M) =ᶠ[𝓝 v] (S ∘ b) := by
    filter_upwards [isOpen_ball.mem_nhds hv] with w hw
    exact (hSphere w hw).2.2.2.2
  have hDiffDisk : mfderiv 𝓘(ℝ,E2) JFour (c.symm ∘ L) u =
      mfderiv 𝓘(ℝ,E2) JFour (g ∘ a) u := hDiskGerm.mfderiv_eq
  have hDiffSphere : mfderiv 𝓘(ℝ,E2) JFour (c.symm ∘ M) v =
      mfderiv 𝓘(ℝ,E2) JFour (S ∘ b) v := hSphereGerm.mfderiv_eq
  let K : E2 ≃L[ℝ] E2 :=
    (κ.symm.isLocalDiffeomorphAt 𝓘(ℝ,E2) SphereModel ∞ hκt).mfderivToContinuousLinearEquiv
      (by simp)
  have hK : K.toContinuousLinearMap = mfderiv 𝓘(ℝ,E2) SphereModel κ.symm (κ p + v) := rfl
  refine ⟨hGSrc,hSSrc,hGRead,hSRead,huT,hvT,hGInv,hSInv,hGActual,hκt,hSActual,
    hκs,hκread,?_,K,hK,?_⟩
  · intro w
    have hLeft := mfderiv_comp_apply u hcDL hLD w
    have hRight := mfderiv_comp_apply u (hg.mdifferentiableAt (by simp))
      (haSm.mdifferentiableAt (by simp)) w
    rw [hL'] at hLeft
    rw [hDa,haBase] at hRight
    exact hLeft.symm.trans ((DFunLike.congr_fun hDiffDisk w).trans hRight)
  · intro w
    have hLeft := mfderiv_comp_apply v hcDM hMD w
    have hRight := mfderiv_comp_apply v (hS.mdifferentiableAt (by simp)) hbD w
    rw [hM'] at hLeft
    rw [hDb,hbBase,←hK] at hRight
    exact hLeft.symm.trans ((DFunLike.congr_fun hDiffSphere w).trans hRight)

/-- Both exact chart reads apply to the same anchored original clean pair. -/
theorem nativeWhitneyOriginalAnchoredArcAxesTarget_holds :
    nativeWhitneyOriginalAnchoredArcAxesTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,V,hOriginal⟩ :=
    nativeWhitneyAnchoredPairDiskTarget_holds X ι S g R E i j
      hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hGeometry⟩ := hOriginal
  obtain ⟨hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,
    hFilling⟩ := hBands
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ := hFilling
  obtain ⟨d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,hKW,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,
    hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere,hLeftS,hRightS,hLeftD,hRightD⟩ := hDouble
  have hAxes₀ := nativeWhitneySelectedAnchoredArcAxesTarget_holds X ι S g R E i Γ Δ false G₀
    hS hG hAnchor₀ hΔinside hΓfiber hΔfiber
  have hAxes₁ := nativeWhitneySelectedAnchoredArcAxesTarget_holds X ι S g R E j Γ Δ true G₁
    hS hG hAnchor₁ hΔinside hΓfiber hΔfiber
  exact ⟨Γ,Δ,e,G₀,G₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hδ,hδη,hl,hu,hI,heSrc,heTgt,
    hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,
    d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,K,β,hK,hKF,hKW,hβValues,
    hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,
    hβRead,hPacket,J,hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere,
    hLeftS,hRightS,hLeftD,hRightD,hAxes₀,hAxes₁⟩

end Poincare4D.ActualNativeWhitneyAnchoredArcAxes
#print axioms Poincare4D.ActualNativeWhitneyAnchoredArcAxes.nativeWhitneySelectedAnchoredArcAxesTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyAnchoredArcAxes.nativeWhitneyOriginalAnchoredArcAxesTarget_holds
