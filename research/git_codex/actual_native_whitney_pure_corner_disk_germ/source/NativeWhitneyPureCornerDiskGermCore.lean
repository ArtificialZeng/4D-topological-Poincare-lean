import NativeWhitneyPureCornerDiskGermLiteral
import NativeWhitneyOriginalPairEdgeClassesCore
import NativeWhitneyOriginalCornerColumnCore
import NativeWhitneyOriginalCornerColumnSheet
import NativeWhitneyLensSeamCoordinatesCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (CellBoundary)

namespace Poincare4D.ActualNativeWhitneyPureCornerDiskGerm
open WholeWhitneyCollar (Plane planeModel)
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyOriginalPairCollar
  (OriginalPairCornerData originalPairCornerMap)
open ActualNativeWhitneyOriginalPairCollarJets
  (originalJetLower originalJetUpper originalPureLeftEnd originalPureRightStart)
open ActualNativeWhitneyCompleteEdgeStrip (edgeBand)
open ActualNativeWhitneyOriginalPairEdgeClasses
  (CleanOriginalEdgeClasses nativeWhitneyOriginalPairEdgeClassesTarget_holds)
open ActualNativeWhitneyOriginalCornerColumn (originalNativeCornerColumn
  nativeWhitneyOriginalCornerColumnTarget_holds nativeWhitneyOriginalCornerSheetColumnTarget_holds)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneySmoothInwardGerm (nativeStripCoords)
open ActualNativeWhitneyCornerEdgeEqOn (nativeCornerEdgeRead)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualOpenEdgeWhitney (VFour)

private theorem pure_corner_interval (rev : Bool) {η t : ℝ}
    (_hη : 0 < η) (hηmax : η ≤ 1/8) (ht : t ∈ originalPureCornerOverlap rev η) :
    t ∈ Ioo (originalJetLower η) (originalJetUpper η) ∧
    (if rev then t ∈ Ioo (originalPureRightStart η) (1-η/2)
      else t ∈ Ioo (η/2) (originalPureLeftEnd η)) ∧
    seamTime rev t ∈ Ioo 0 (8*η) ∧ 0 < seamScale rev t ∧ t ∈ Icc (0 : ℝ) 1 := by
  cases rev
  · have h := ht
    change 4*η-(η/2)/4 < t ∧ t < 4*η-(η/2)/8 at h
    change (_ < t ∧ t < _) ∧ (η/2 < t ∧ t < _) ∧
      (0 < t ∧ t < 8*η) ∧ 0 < 1-t ∧ (0 ≤ t ∧ t ≤ 1)
    unfold originalJetLower originalJetUpper originalPureLeftEnd
    exact ⟨⟨h.1,by linarith [h.2]⟩,⟨by linarith [h.1],h.2⟩,
      ⟨by linarith [h.1],by linarith [h.2]⟩,by linarith [h.2],
      ⟨by linarith [h.1],by linarith [h.2]⟩⟩
  · have h := ht
    change 1-4*η+(η/2)/8 < t ∧ t < 1-4*η+(η/2)/4 at h
    change (_ < t ∧ t < _) ∧ (_ < t ∧ t < 1-η/2) ∧
      (0 < 1-t ∧ 1-t < 8*η) ∧ 0 < 1-(1-t) ∧ (0 ≤ t ∧ t ≤ 1)
    unfold originalJetLower originalJetUpper originalPureRightStart
    exact ⟨⟨by linarith [h.1],h.2⟩,⟨h.1,by linarith [h.2]⟩,
      ⟨by linarith [h.2],by linarith [h.1]⟩,by linarith [h.1],
      ⟨by linarith [h.1],by linarith [h.2]⟩⟩

private theorem strip_coordinate_derivative (side : Bool) (p : Plane) :
    MDifferentiableAt planeModel planeModel (nativeStripCoords side) p ∧
      Bijective (mfderiv planeModel planeModel (nativeStripCoords side) p) := by
  let a : Plane →L[ℝ] ℝ := ContinuousLinearMap.fst ℝ ℝ ℝ
  let b : Plane →L[ℝ] ℝ := ContinuousLinearMap.snd ℝ ℝ ℝ
  let L : Plane →L[ℝ] Plane := if side then b.prod (a-b) else (a-b).prod b
  have hL : nativeStripCoords side = L := by
    funext q
    cases side <;> rfl
  rw [hL]
  have hD : mfderiv planeModel planeModel L p = L := by
    rw [mfderiv_eq_fderiv]
    exact L.hasFDerivAt.fderiv
  have hSmooth : ContMDiff planeModel planeModel ∞ L := L.contDiff.contMDiff
  refine ⟨hSmooth.mdifferentiableAt (by simp),?_⟩
  rw [hD]
  constructor
  · intro q r h
    cases side
    · change (q.1-q.2,q.2) = (r.1-r.2,r.2) at h
      have h₁ := congrArg Prod.fst h
      have h₂ := congrArg Prod.snd h
      exact Prod.ext (by linarith) h₂
    · change (q.2,q.1-q.2) = (r.2,r.1-r.2) at h
      have h₁ := congrArg Prod.snd h
      have h₂ := congrArg Prod.fst h
      exact Prod.ext (by linarith) h₂
  · intro q
    cases side
    · refine ⟨(q.1+q.2,q.2),?_⟩
      change (q.1+q.2-q.2,q.2) = q
      exact Prod.ext (add_sub_cancel_right _ _) rfl
    · refine ⟨(q.2+q.1,q.1),?_⟩
      change (q.1,q.2+q.1-q.1) = q
      exact Prod.ext rfl (add_sub_cancel_right _ _)

private theorem pure_corner_on_clean
    {X : Type} [TopologicalSpace X] [T2Space X]
    [ChartedSpace (EuclideanHalfSpace 4) X] [IsManifold JFour ∞ X]
    {S : CellBoundary 3 → X} {g : ℂ → X} {R : ℝ}
    {Γ : ℝ → CellBoundary 3} {Δ : ℝ → ℂ} {rev : Bool}
    (C : OriginalPairCornerData S g R Γ Δ rev)
    (β : ℂ → X) (P : Plane → X) (side : Bool) (η δ : ℝ)
    (Φ : PartialDiffeomorph TubeModel JFour (ℂ × ℂ) X ∞)
    (sheet : Set X) (d : ℂ → X) (γ ν : ℝ → ℂ)
    (hS : ContMDiff SphereModel JFour ∞ S) (hG : ContMDiff IPlane JFour ∞ g)
    (hSR : ∀ z, Injective (mfderiv SphereModel JFour S z))
    (hΔ : ∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R)
    (hη : 0 < η) (hηmax : η ≤ 1/8) (hRadius : 8*η ≤ C.radius) (hδ : 0 < δ)
    (hPure : EqOn P (nativeCornerEdgeRead (originalPairCornerMap S g Γ Δ rev C.chart) rev side)
      (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
        else edgeBand (η/2) (originalPureLeftEnd η) δ))
    (hClean : CleanOriginalEdgeClasses β P side η Φ sheet d γ ν) :
    PureCornerDiskGerm C β P side η := by
  intro t ht z F H M τ p
  dsimp only
  let B : Submodule ℝ VFour := (mfderiv IPlane JFour β (F z)).range
  let v : VFour := originalNativeCornerColumn C p
  obtain ⟨hCentral,hPureTime,hτ,hScale,ht01⟩ := pure_corner_interval rev hη hηmax ht
  have hτBall : τ ∈ ball (0 : ℝ) C.radius := by
    rw [mem_ball,Real.dist_eq,sub_zero,abs_of_pos hτ.1]
    exact hτ.2.trans_le hRadius
  have h0Ball : (0 : ℝ) ∈ ball 0 C.radius := mem_ball_self C.radius_pos
  have hp : p ∈ ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius := by
    cases side
    · exact ⟨hτBall,h0Ball⟩
    · exact ⟨h0Ball,hτBall⟩
  let hSeam := nativeWhitneyLensSeamCoordinatesTarget_holds.2 rev
  have hMp : M z = p := by
    change nativeStripCoords side (seamToStrip rev (t,0)) = p
    rw [hSeam.2.1 t]
    cases side <;> simp [nativeStripCoords,p,τ]
  have hRoom : z ∈ seamRoom rev side C.radius := by
    refine ⟨hScale,?_⟩
    change M z ∈ ball (0 : ℝ) C.radius ×ˢ ball (0 : ℝ) C.radius
    rwa [hMp]
  obtain ⟨hRoomOpen,_,_,hRoomRead,hRoomAxis⟩ := hSeam.2.2.2 side C.radius C.radius_small
  have hPhysical : (seamCornerHomeo rev).symm (seamEdgeChart side z) = p := hRoomAxis t hRoom
  have hPureOpen : IsOpen (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
      else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
    cases rev <;> exact isOpen_Ioo.prod isOpen_Ioo
  have hzPure : z ∈ (if rev then edgeBand (originalPureRightStart η) (1-η/2) δ
      else edgeBand (η/2) (originalPureLeftEnd η) δ) := by
    cases rev <;> exact ⟨hPureTime,neg_lt_zero.mpr hδ,hδ⟩
  have hPureGerm : P =ᶠ[𝓝 z] H ∘ M := by
    filter_upwards [hPureOpen.mem_nhds hzPure,hRoomOpen.mem_nhds hRoom] with q hq hqRoom
    exact (hPure hq).trans (congrArg H (hRoomRead q hqRoom))
  obtain ⟨hβP,hβPoint,_,_,_,hB,_⟩ := hClean t hCentral
  have hβGerm : (β ∘ F) =ᶠ[𝓝 z] H ∘ M := hβP.trans hPureGerm
  have hPPoint : P z = H p := hPureGerm.eq_of_nhds.trans (congrArg H hMp)
  have hTime : seamTime rev τ = t := by cases rev <;> simp [τ,seamTime]
  have hAxis : H p = (if side then g (Δ t) else S (Γ t)) := by
    cases side
    · change H (τ,0) = S (Γ t)
      exact (C.edges τ hτBall).1.trans (congrArg (S ∘ Γ) hTime)
    · change H (0,τ) = g (Δ t)
      exact (C.edges τ hτBall).2.trans (congrArg (g ∘ Δ) hTime)
  obtain ⟨E,hESrc,_,hE,_⟩ := hSeam.1
  have hz : z ∈ E.source := by rw [hESrc]; exact hScale
  let E' := (E.isLocalDiffeomorphAt planeModel planeModel ∞ hz).mfderivToContinuousLinearEquiv
    (by simp)
  have hSeamD : MDifferentiableAt planeModel planeModel (seamToStrip rev) z := by
    rw [←hE]
    exact E.mdifferentiableAt (by simp) hz
  have hSeamBij : Bijective (mfderiv planeModel planeModel (seamToStrip rev) z) := by
    rw [←hE]
    exact E'.bijective
  obtain ⟨hStripD,hStripBij⟩ := strip_coordinate_derivative side (seamToStrip rev z)
  have hMD : MDifferentiableAt planeModel planeModel M z := hStripD.comp z hSeamD
  have hMBij : Bijective (mfderiv planeModel planeModel M z) := by
    change Bijective (mfderiv planeModel planeModel (nativeStripCoords side ∘ seamToStrip rev) z)
    rw [mfderiv_comp z hStripD hSeamD]
    exact hStripBij.comp hSeamBij
  have hHAt := (C.smooth.contMDiffAt ((isOpen_ball.prod isOpen_ball).mem_nhds hp)).mdifferentiableAt
    (by simp)
  have hDP : mfderiv planeModel JFour P z =
      (mfderiv planeModel JFour H p).comp (mfderiv planeModel planeModel M z) := by
    have hHAt' : MDifferentiableAt planeModel JFour H (M z) := by rw [hMp]; exact hHAt
    have hSame : mfderiv planeModel JFour P z = mfderiv planeModel JFour (H ∘ M) z :=
      hPureGerm.mfderiv_eq
    have hChain := mfderiv_comp z hHAt' hMD
    rw [hMp] at hChain
    exact hSame.trans hChain
  have hPRange : (mfderiv planeModel JFour P z).range =
      (mfderiv planeModel JFour H p).range := by
    rw [hDP]
    apply SetLike.coe_injective
    change Set.range ((mfderiv planeModel JFour H p).comp
      (mfderiv planeModel planeModel M z)) = Set.range (mfderiv planeModel JFour H p)
    exact hMBij.surjective.range_comp _
  have hB' : B = (mfderiv planeModel JFour H p).range := hB.trans hPRange
  have hCol := (nativeWhitneyOriginalCornerColumnTarget_holds X S g R Γ Δ rev C).2 p hp
  have hQ : B.mkQ v ≠ 0 := by
    intro hv
    have hv' : v ∈ B := (Submodule.Quotient.mk_eq_zero B).mp hv
    have hRange : v ∈ (mfderiv planeModel JFour H p).range := hB' ▸ hv'
    exact hCol.2.2 ((Submodule.Quotient.mk_eq_zero _).mpr hRange)
  have hSheet := nativeWhitneyOriginalCornerSheetColumnTarget_holds X S g R Γ Δ rev C
    hS hG hSR τ hτBall
  refine ⟨hCentral,hPureTime,hτ,hScale,inv_pos.mpr hScale,hp,hMp,hPhysical,
    hPureGerm,hβGerm,hβPoint,hPPoint,hAxis,hMBij,hDP,hB',hQ,?_⟩
  cases side
  · change B.mkQ v ∈ ((mfderiv SphereModel JFour S (Γ t)).range).map B.mkQ
    have hv : v ∈ (mfderiv SphereModel JFour S (Γ t)).range := by
      have h := hSheet.1
      rw [hTime] at h
      exact h
    exact Submodule.mem_map.mpr ⟨v,hv,rfl⟩
  · change v ∉ (mfderiv IPlane JFour g (Δ t)).range
    have hin : Δ (seamTime rev τ) ∈ ball (0 : ℂ) R := by rw [hTime]; exact hΔ t ht01
    have h := hSheet.2 hin
    rw [hTime] at h
    exact h

/-- Both literal original corner reads are transported into the selected clean quotient. -/
theorem nativeWhitneySelectedPureCornerDiskGermTarget_holds :
    nativeWhitneySelectedPureCornerDiskGermTarget := by
  intro X _ _ _ _ S g R Γ Δ G₀ G₁ β P side η δ Φ sheet d γ ν hS hG hSR hΔ
    hη hηmax hRadius₀ hRadius₁ hδ H₀ H₁ hJet hClean
  exact ⟨pure_corner_on_clean G₀ β P side η δ Φ sheet d γ ν
    hS hG hSR hΔ hη hηmax hRadius₀ hδ hJet.left_pure hClean,
    pure_corner_on_clean G₁ β P side η δ Φ sheet d γ ν
    hS hG hSR hΔ hη hηmax hRadius₁ hδ hJet.right_pure hClean⟩

/-- Every actual original pair supplies all four pure-corner derivative comparisons. -/
theorem nativeWhitneyOriginalPureCornerDiskGermTarget_holds :
    nativeWhitneyOriginalPureCornerDiskGermTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,V,hOriginal⟩ :=
    nativeWhitneyOriginalPairEdgeClassesTarget_holds X ι S g R E i j
      hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,he,hNull,hHalves,hGeometry⟩ := hOriginal
  obtain ⟨hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,
    hFilling⟩ := hBands
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ := hFilling
  obtain ⟨d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,hKW,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,
    hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere⟩ := hDouble
  obtain ⟨hLeftS,hRightS⟩ := nativeWhitneySelectedPureCornerDiskGermTarget_holds X S g R Γ Δ
    G₀ G₁ β P false η δ ΦS (range S) (S ∘ eS.symm) (eS ∘ Γ) νS hS hG hSR hΔinside
    hη hηsmall hη₀ hη₁ hδ hJetS hClassesS
  obtain ⟨hLeftD,hRightD⟩ := nativeWhitneySelectedPureCornerDiskGermTarget_holds X S g R Γ Δ
    G₀ G₁ β Q true η δ ΦD (g '' closedBall (0 : ℂ) R) g Δ νD hS hG hSR hΔinside
    hη hηsmall hη₀ hη₁ hδ hJetD hClassesD
  exact ⟨Γ,Δ,e,G₀,G₁,η,H,V,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,he,hNull,hHalves,
    hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVCompact,hHS,hHR,hHClosed,hHEmbed,hHRead,
    hC₀,hC₁,δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hδ,hδη,hl,hu,hI,
    heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,χ,D,F,F',
    hχ,hDE,hF,hF'I,hF'Front,d,W,hdS,hdI,hdR,hWO,hWF,hWV,hdH,hdEmbed,hdHalf,hdRead,
    K,β,hK,hKF,hKW,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hβClean,hβPairs,
    hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,hJEnds,hJI,hJFix,hClassesS,hClassesD,hSphere,
    hLeftS,hRightS,hLeftD,hRightD⟩

end Poincare4D.ActualNativeWhitneyPureCornerDiskGerm
#print axioms Poincare4D.ActualNativeWhitneyPureCornerDiskGerm.nativeWhitneySelectedPureCornerDiskGermTarget_holds
#print axioms Poincare4D.ActualNativeWhitneyPureCornerDiskGerm.nativeWhitneyOriginalPureCornerDiskGermTarget_holds
