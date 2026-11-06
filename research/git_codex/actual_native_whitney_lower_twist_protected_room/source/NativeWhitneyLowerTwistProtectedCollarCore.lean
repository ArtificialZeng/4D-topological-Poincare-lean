import NativeWhitneyLowerTwistProtectedRoomLiteral
import NativeWhitneyCornerAxisAnchorCore
import NativeWhitneyOriginalPairCollarJetsEdge
import NativeWhitneyMiddleEdgeRoomsCore
import NativeWhitneyMiddleArcDataCore
import NativeWhitneyCollarPasteCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval
open DifferentialGeometry.Topology (CellBoundary loopCircle)

namespace Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
open ManifoldRelativeImmersion (IPlane JFour)
open ActualFixedSheetTransverseStep (SphereModel)
open ActualNativeWhitneyOriginalPairCollarJets
  (OriginalPairEdgeJetRead originalJetLower originalJetUpper nativeWhitneyOriginalPairEdgeJetTarget_holds)
open ActualNativeWhitneyCornerTubeInwardJet (TubeModel)
open ActualNativeWhitneyMiddleArcData (nativeMiddleArcChartProperty)
open ActualOpenEdgeWhitney (VFour)
open WholeWhitneyCollar (Plane lens planeModel sourceCornerHomeoZero sourceCornerHomeoOne)
open ActualNativeWhitneyMiddleEdgeRooms (nativeWhitneyMiddleEdgeRoomsTarget_holds)
open ActualNativeWhitneyMiddleArcData (nativeWhitneyMiddleArcDataTarget_holds)
open ActualNativeWhitneyLensSeamCoordinates
open ActualNativeWhitneyCompleteEdgeStrip
open ActualNativeWhitneyCollarPaste
open ActualNativeWhitneyOriginalPairCollar
  (originalPairSmallSquare_subset originalPairCornerMap
    originalPairEdgeBand_subset)

open ActualNativeWhitneyCornerAxisAnchor (nativeWhitneyCornerAxisAnchorTarget_holds)

/-- Port of the accepted anchored collar construction that retains both actual
whole-sheet protections from the very same selected middle charts. -/
theorem nativeWhitneyProtectedAnchoredPairCollarTarget_holds :
    nativeWhitneyProtectedAnchoredPairCollarTarget := by
  intro X ι _ _ _ _ S g R E i j hR hS hG hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨Γ,Δ,hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinj,hΓsm,hΔsm,_hΓreg,_hΔreg,hAvoid,
    hInjA,hInjB,hCross,hA,hB,hvA,hvB,e,he,hFirst,hSecond,_hRange,_hLeft,_hRight,
    _hLeftSm,_hRightSm,_hLeftReg,_hRightReg,hNull,_h0,_h1,_hLI0,_hLI1,hC₀,hC₁⟩ := hPair
  obtain ⟨G₀,hAnchor₀⟩ := nativeWhitneyCornerAxisAnchorTarget_holds X ι S g R E i
    Γ Δ false hS hG hC₀
  obtain ⟨G₁,hAnchor₁⟩ := nativeWhitneyCornerAxisAnchorTarget_holds X ι S g R E j
    Γ Δ true hS hG hC₁
  let H₀ := originalPairCornerMap S g Γ Δ false G₀.chart
  let H₁ := originalPairCornerMap S g Γ Δ true G₁.chart
  let η := min G₀.radius G₁.radius / 8
  have hη : 0 < η := div_pos (lt_min G₀.radius_pos G₁.radius_pos) (by norm_num)
  have hη₀ : 8*η ≤ G₀.radius := by
    dsimp [η]
    linarith [min_le_left G₀.radius G₁.radius]
  have hη₁ : 8*η ≤ G₁.radius := by
    dsimp [η]
    linarith [min_le_right G₀.radius G₁.radius]
  have hηmax : η ≤ 1/64 := by linarith [G₀.radius_small]
  have hηsmall : η ≤ 1/8 := by linarith
  have hηr₀ : η ≤ G₀.radius := by linarith
  have hηr₁ : η ≤ G₁.radius := by linarith
  let τ := η/4
  have hτ : 0 < τ := by dsimp [τ]; linarith
  have hτsmall : τ < 1/2 := by dsimp [τ]; linarith
  have hΓ : Continuous Γ := continuous_induced_rng.2 hΓsm.continuous
  have hΔ : Continuous Δ := hΔsm.continuous
  have hΔinside : ∀ t ∈ Icc (0 : ℝ) 1, Δ t ∈ ball (0 : ℂ) R :=
    fun t ht => (hAvoid t ht).2.1
  have hΓfiber (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (q : CellBoundary 3)
      (h : S q = S (Γ t)) : q = Γ t := by
    by_contra hne
    exact (hAvoid t ht).1 (Or.inl ⟨(Γ t,q),⟨Ne.symm hne,h.symm⟩,rfl⟩)
  have hΔfiber (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : ℂ)
      (hy : y ∈ closedBall (0 : ℂ) R) (h : g y = g (Δ t)) : y = Δ t := by
    by_contra hne
    let x : closedBall (0 : ℂ) R := ⟨Δ t,ball_subset_closedBall (hΔinside t ht)⟩
    let u : closedBall (0 : ℂ) R := ⟨y,hy⟩
    have hxu : x ≠ u := fun hEq => hne (congrArg Subtype.val hEq).symm
    exact (hAvoid t ht).2.2 ⟨x,Or.inl ⟨(x,u),⟨hxu,h.symm⟩,rfl⟩,rfl⟩
  have hRooms := nativeWhitneyMiddleEdgeRoomsTarget_holds X ι S g R E i j Γ Δ
    hS.continuous hG.continuous hΓ hΔ hFiniteS hFiniteG hΓ0 hΓ1 hΔ0 hΔ1 hΓinj hΔinj
    hAvoid τ hτ hτsmall
  obtain ⟨U,V,_hU,_hV,_hUV,_hInU,_hInV,hSepU,hSepV,_hClU,_hClV,
    eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,heSrc,heTgt,hl,hu,hI,hSChart,hDChart,hTubeSep⟩ :=
    nativeWhitneyMiddleArcDataTarget_holds X S g R τ Γ Δ hR hτ hτsmall
      hS hG hSR hSI hGR hGI hΓ hΔ hΓinj hΔinj hA hB hΔinside
      (fun t ht => ⟨hvA t ht,hvB t ht⟩) hRooms
  have hProtection : lowerTwistWholeSheetProtection S g R ΦS ΦD :=
    ⟨hSepU.mono_left hSChart.2.2.2.1,hSepV.mono_left hDChart.2.2.2.1⟩
  obtain ⟨rS,P,νS,hrS,hP,hJetS,hPS⟩ := nativeWhitneyOriginalPairEdgeJetTarget_holds X G₀ G₁ false η hη hηmax hη₀ hη₁
    ΦS WS U ρS l u (S ∘ eS.symm) (eS ∘ Γ) hSChart hl hu
  obtain ⟨rD,Q,νD,hrD,hQ,hJetD,hQD⟩ := nativeWhitneyOriginalPairEdgeJetTarget_holds X G₀ G₁ true η hη hηmax hη₀ hη₁
    ΦD WD V ρD l u g Δ hDChart hl hu
  let δ := min (min rS rD) (η/8)
  have hδ : 0 < δ := lt_min (lt_min hrS hrD) (div_pos hη (by norm_num))
  have hδS : δ ≤ rS := (min_le_left _ _).trans (min_le_left _ _)
  have hδD : δ ≤ rD := (min_le_left _ _).trans (min_le_right _ _)
  have hδη : δ ≤ η/8 := min_le_right _ _
  have hPsub : nativeEdgeStrip η δ ⊆ edgeBand (η/2) (1-η/2) rS :=
    originalPairEdgeBand_subset le_rfl le_rfl hδS
  have hQsub : nativeEdgeStrip η δ ⊆ edgeBand (η/2) (1-η/2) rD :=
    originalPairEdgeBand_subset le_rfl le_rfl hδD
  obtain ⟨hEq₀S,hEq₁S⟩ := hPS δ hδ hδS hδη
  obtain ⟨hEq₀D,hEq₁D⟩ := hQD δ hδ hδD hδη
  have hCornerEdges (t : ℝ) (ht : t ∈ Ioo (-η) η) :
      H₀ (t,0) = S (Γ t) ∧ H₀ (0,t) = g (Δ t) ∧
      H₁ (t,0) = S (Γ (1-t)) ∧ H₁ (0,t) = g (Δ (1-t)) := by
    have hball : t ∈ ball (0 : ℝ) η := by
      rw [mem_ball,Real.dist_eq,sub_zero,abs_lt]
      exact ht
    have hE₀ := G₀.edges t (ball_subset_ball hηr₀ hball)
    have hE₁ := G₁.edges t (ball_subset_ball hηr₁ hball)
    exact ⟨hE₀.1,hE₀.2,hE₁.1,hE₁.2⟩
  obtain ⟨F,_hFOpen,_hFFront,hFS,hFR,hF₀,hF₁,hFLeft,hFRight,hFEdge,
    V',hVOpen,hVFront,hVComp,hVSub,hVClosed,hVEmbed⟩ :=
    nativeWhitneyCollarPasteTarget_holds X η δ (S ∘ Γ) (g ∘ Δ) H₀ H₁ P Q
      hη hηsmall hδ hδη hInjA hInjB hCross
      (G₀.smooth.mono (originalPairSmallSquare_subset hηr₀))
      (G₁.smooth.mono (originalPairSmallSquare_subset hηr₁))
      (hP.smooth.mono hPsub) (hQ.smooth.mono hQsub)
      (fun _ hz => G₀.rank_interior (originalPairSmallSquare_subset hηr₀ hz))
      (fun _ hz => G₁.rank_interior (originalPairSmallSquare_subset hηr₁ hz))
      (fun z hz => hP.regular z (hPsub hz)) (fun z hz => hQ.regular z (hQsub hz))
      hCornerEdges (fun z hz => ⟨hP.axis z hz,hQ.axis z hz⟩)
      hEq₀S hEq₀D hEq₁S hEq₁D
  have hV' := subset_closure.trans hVSub
  exact ⟨Γ,Δ,e,G₀,G₁,η,F,V',hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,
    (fun t => ⟨hFirst t,hSecond t⟩),hη,hηsmall,hη₀,hη₁,hVOpen,hVFront,hVComp,hFS.mono hV',
    (fun z hz => hFR z (hV' hz)),hVClosed,hVEmbed,hFEdge,hF₀,hF₁,
    δ,P,Q,νS,νD,U,V,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,
    hSChart,hDChart,
    ⟨hP.smooth.mono hPsub, fun z hz => hP.regular z (hPsub hz), hP.axis⟩,
    ⟨hQ.smooth.mono hQsub, fun z hz => hQ.regular z (hQsub hz), hQ.axis⟩,
    hFLeft,hFRight,hJetS.mono_width hδS,hJetD.mono_width hδD,hProtection⟩

end Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom
#print axioms Poincare4D.ActualNativeWhitneyLowerTwistProtectedRoom.nativeWhitneyProtectedAnchoredPairCollarTarget_holds
