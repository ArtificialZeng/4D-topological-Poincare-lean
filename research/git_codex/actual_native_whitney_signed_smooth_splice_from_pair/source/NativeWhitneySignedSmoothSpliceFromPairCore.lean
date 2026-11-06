import NativeWhitneySignedSmoothSpliceFromPairTarget
import NativeWhitneyCornerBranchSmoothGermsCore
import NativeWhitneyLowerMiddleSmoothGermCore
import NativeWhitneyUpperMiddleSmoothGermCore
import NativeWhitneySmoothBoundarySpliceCore
import NativeWhitneySignedSpliceBlendsOriginalCore
import NativeWhitneyLowerTwistProtectedRoomCore
import NativeWhitneySignedBoundaryWindingCore
import NativeWhitneyEndpointGermCoverCore
import NativeWhitneyCleanFreeThickeningCore
import NativeWhitneySameFreeCoordinatesCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalQuotientBundle (RegularRoom roomCharts)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualImmersedNormalThickening (frameColumn)
open ActualNativeWhitneyEndpointGermCover (nativeWhitneySelectedEndpointGermCoverTarget_holds)
open ActualNativeWhitneyAnchoredArcAxes (nativeWhitneySelectedAnchoredArcAxesTarget_holds)
open ActualNativeWhitneyLowerTwistProtectedRoom (nativeWhitneyProtectedAnchoredPairDiskTarget_holds)
open ActualNativeWhitneySignedBoundaryWinding (nativeWhitneySignedBoundaryWindingTarget_holds)
open ActualNativeWhitneyOriginalSignedBoundaryFromPair (OriginalSignedBoundaryFromPairData)
open ActualNativeWhitneyCleanFreeThickening (nativeWhitneyCleanFreeThickeningTarget_holds)
open ActualNativeWhitneySameFreeCoordinates (nativeWhitneySameFreeCoordinatesTarget_holds)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open WhitneyBoundaryCircle (firstHalf secondHalf)

open ActualNativeWhitneySignedSpliceBlendsRetained (nativeWhitneyOriginalSignedBoundaryWithBlendsTarget_holds)
open ActualNativeWhitneyCornerBranchSmoothGerms (nativeWhitneyProtectedCornerBranchSmoothGermsTarget_holds)
open ActualNativeWhitneyLowerMiddleSmoothGerm (nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds)
open ActualNativeWhitneyUpperMiddleSmoothGerm (nativeWhitneyProtectedUpperMiddleSmoothGermTarget_holds)
open ActualNativeWhitneySmoothBoundarySplice
  (signedSpliceBlendNonzero signedSpliceBranchGerms originalSpliceLeft originalSpliceMiddle
    originalSpliceRight nativeWhitneySmoothBoundarySpliceTarget_holds)

/-- Replay the selected construction of the protected signed boundary up to
its actual endpoint certificates, then retain those certificates with the
same disk when invoking the relative splice. -/
theorem nativeWhitneySignedSmoothSpliceFromPairTarget_holds :
    nativeWhitneySignedSmoothSpliceFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,_V,hOriginal⟩ :=
    nativeWhitneyProtectedAnchoredPairDiskTarget_holds X ι S g R E i j
      hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,hΓfiber,hΔfiber,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hGeometry⟩ := hOriginal
  obtain ⟨hη,hηsmall,hη₀,hη₁,_,_,_,_,_,_,_,_,hC₀,hC₁,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,hδη,hl,hu,hI,heSrc,heTgt,hTubeSep,hSChart,hDChart,hP,hQ,hHP,hHQ,hJetS,hJetD,hWholeSheet,
    hFilling⟩ := hBands
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ := hFilling
  obtain ⟨_d,_W,_,_,_,_,_,_,_,_,_,_,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,_,hβValues,hβH,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,
    hJEnds,hJI,hJFix,hClassesS,hClassesD,_,hLeftS,hRightS,hLeftD,hRightD,hTwist⟩ := hDouble
  have hAxes₀ := nativeWhitneySelectedAnchoredArcAxesTarget_holds X ι S g R E i Γ Δ false G₀
    hS hg hAnchor₀ hΔinside hΓfiber hΔfiber
  have hAxes₁ := nativeWhitneySelectedAnchoredArcAxesTarget_holds X ι S g R E j Γ Δ true G₁
    hS hg hAnchor₁ hΔinside hΓfiber hΔfiber
  obtain ⟨hEndS₀,hEndS₁⟩ := nativeWhitneySelectedEndpointGermCoverTarget_holds
    X S g R Γ Δ G₀ G₁ β H P K false η δ ΦS (range S) (eS ∘ Γ) νS
      hη hηsmall hη₀ hη₁ hδ hβS hK hKF hβH hC₀ hC₁ hHP hJetS
  obtain ⟨hEndD₀,hEndD₁⟩ := nativeWhitneySelectedEndpointGermCoverTarget_holds
    X S g R Γ Δ G₀ G₁ β H Q K true η δ ΦD (g '' closedBall (0 : ℂ) R) Δ νD
      hη hηsmall hη₀ hη₁ hδ hβS hK hKF hβH hC₀ hC₁ hHQ hJetD
  obtain ⟨packet,hPacketInterior⟩ := hPacket
  have hReadH (z) (hz : z ∈ K) : β (planeCoordinates.symm z) = H z := (hβValues z hz).2
  have hEmbedH : IsEmbedding (fun z : K => H z.val) := by
    have hEq : (fun z : K => β (planeCoordinates.symm z.val)) = fun z : K => H z.val := by
      funext z
      exact hReadH z.val z.property
    rw [← hEq]
    exact hβClosed.isEmbedding
  obtain ⟨Ω,hΩ,hΩT,hΩRank,w,hw,r,hr,N,hNSmooth,hNInterior,hNZero,hNJet,_,hNLocal,_,_,_,_,_⟩ :=
    nativeWhitneyCleanFreeThickeningTarget_holds X χ β H K
      (fun t => e (firstHalf t)) (fun t => e (secondHalf t)) packet
      hχ hβS hβI hβR hK hKF hEmbedH hReadH
      (fun t => (hβHalf t).1) (fun t => (hβHalf t).2) hPacketInterior
  let Ω' : Opens ℂ := ⟨Ω,hΩ⟩
  have hΩInterior : ∀ z ∈ Ω', JFour.IsInteriorPoint (β z) := fun z _ => hβI z
  have hJet (z : ℂ) (hz : z ∈ Ω') :
      ∃ b : Module.Basis (Fin 2) ℝ (DiskNormalQuotient β z),
        (∀ k, b k = (Submodule.Quotient.mk (w k z) : DiskNormalQuotient β z)) ∧
        ∃ L : (ℂ × ℂ) ≃L[ℝ] TangentSpace JFour (β z),
          mfderiv (IPlane.prod IPlane) JFour N (z,0) = L.toContinuousLinearMap ∧
          ∀ q : ℂ, L (0,q) = frameColumn (fun k => w k z) q := by
    obtain ⟨b,hb,L,hL,_,hVert⟩ := hNJet z hz
    exact ⟨b,hb,L,hL,hVert⟩
  obtain ⟨b,hb,hs,hCoordinates⟩ := nativeWhitneySameFreeCoordinatesTarget_holds X β hβS
    Ω' w N hΩT hΩRank hΩInterior hw hNZero hJet
  let room : RegularRoom β complexLens := ⟨Ω',hΩT,hΩRank,hΩInterior⟩
  let B : SmoothNormalCoordinateData β hβS complexLens := ⟨room,roomCharts hβS room,w,hw,b,hb,hs⟩
  obtain ⟨_,_,_,_,_,_,_,_,_,hVertical,_⟩ := hCoordinates
  obtain ⟨s₀,s₁,ε,hs₀,hs₁,hε,v,c,loop,unitLoop,hNative,hQuot,hNonzero,hLiteral,hCoord,hLoop,hBlends⟩ :=
    nativeWhitneyOriginalSignedBoundaryWithBlendsTarget_holds X ι oX S g R E i j μ Γ Δ G₀ G₁ β hβS P Q η δ eS ΦS ΦD WS WD US UD
      ρS ρD l u νS νD χ hχ B hμ hi hj hΓ0 hΓ1 hΓinj hΔinside hS hg hSR hGR
      hη hηsmall hδ hl hu hI heSrc heTgt hAnchor₀ hAnchor₁ hAxes₀ hAxes₁
      hLeftS hRightS hLeftD hRightD hEndS₀ hEndS₁ hEndD₀ hEndD₁ hSChart hDChart hP
      hJetS hJetD hClassesS hClassesD
  obtain ⟨fixedBoundary,wind,hExactBoundary,hWindingValue,hExt⟩ :=
    nativeWhitneySignedBoundaryWindingTarget_holds X β hβS B χ hχ v c loop unitLoop
      hQuot hNonzero hCoord hLoop
  let original : OriginalSignedBoundaryFromPairData S g R E i j := {
    Γ := Γ
    Δ := Δ
    edge := e
    G₀ := G₀
    G₁ := G₁
    η := η
    H := H
    K := K
    sphereZero := hΓ0
    sphereOne := hΓ1
    capZero := hΔ0
    capOne := hΔ1
    edgeEmbedding := he
    edgeNullhomotopic := hNull
    edgeReads := hHalves
    χ := χ
    comparison := hχ
    D := D
    F := F
    F' := F'
    fillingBoundary := hDE
    fillingRead := hF
    fillingInterior := hF'I
    fillingFrontier := hF'Front
    β := β
    smooth := hβS
    interiorImage := hβI
    rank := hβR
    compactK := hK
    frontierK := hKF
    protectedRead := hReadH
    protectedEmbedding := hβClosed
    selfTransverse := hβT
    noTriples := hβTriple
    cleanFrontier := hβClean
    finitePairs := hβPairs
    involution := hβInv
    finiteImages := hβImages
    pairsInterior := hβFeet
    packet := packet
    packetInterior := hPacketInterior
    boundaryRead := hβRead
    homotopy := J
    homotopyRead := hJEnds
    homotopyInterior := hJI
    homotopyFixed := hJFix
    B := B
    radius := r
    thickening := N
    radiusPos := hr
    tubeSmooth := hNSmooth
    tubeInterior := hNInterior
    tubeZero := hNZero
    tubeLocal := hNLocal
    tubeVertical := hVertical
    eS := eS
    ΦS := ΦS
    ΦD := ΦD
    νD := νD
    s₀ := s₀
    s₁ := s₁
    ε := ε
    signZero := hs₀
    signOne := hs₁
    signCap := hε
    lift := v
    c := c
    loop := loop
    unitLoop := unitLoop
    nativeContinuous := hNative
    quotientContinuous := hQuot
    quotientNonzero := hNonzero
    literalEdges := hLiteral
    coordinateRead := hCoord
    loopRead := hLoop }
  let protectedDisk : ProtectedOriginalSignedBoundaryData S g R E i j := {
    toOriginalSignedBoundaryFromPairData := original
    P := P
    Q := Q
    δ := δ
    νS := νS
    WS := WS
    WD := WD
    US := US
    UD := UD
    ρS := ρS
    ρD := ρD
    l := l
    u := u
    etaPos := hη
    etaSmall := hηsmall
    deltaPos := hδ
    deltaSmall := hδη
    lowerTime := hl
    upperTime := hu
    middleTime := hI
    sphereChartSource := heSrc
    sphereChartTarget := heTgt
    tubeDisjoint := hTubeSep
    lowerChart := hSChart
    upperChart := hDChart
    lowerRegular := hP
    upperRegular := hQ
    lowerCollar := hHP
    upperCollar := hHQ
    lowerJet := hJetS
    upperJet := hJetD
    wholeSheetProtection := hWholeSheet
    twistRoom := hTwist
    boundarySection := fixedBoundary
    winding := wind
    exactBoundary := hExactBoundary
    windingValue := hWindingValue
    extensionIff := hExt }
  have hEndpointZero : ∀ side : Bool,
      ActualNativeWhitneyEndpointGermCover.EndpointCornerDiskGerm
        protectedDisk.G₀ protectedDisk.β side protectedDisk.η := by
    intro side
    cases side
    · exact hEndS₀
    · exact hEndD₀
  have hEndpointOne : ∀ side : Bool,
      ActualNativeWhitneyEndpointGermCover.EndpointCornerDiskGerm
        protectedDisk.G₁ protectedDisk.β side protectedDisk.η := by
    intro side
    cases side
    · exact hEndS₁
    · exact hEndD₁
  have hBlend : ∀ side : Bool, signedSpliceBlendNonzero protectedDisk.β side protectedDisk.η
      (originalSpliceLeft protectedDisk side) (originalSpliceMiddle protectedDisk side)
      (originalSpliceRight protectedDisk side) := by
    intro side
    cases side
    · exact hBlends false
    · exact hBlends true
  obtain ⟨hLeft,hRight⟩ := nativeWhitneyProtectedCornerBranchSmoothGermsTarget_holds
    X ι S g R E i j protectedDisk hEndpointZero hEndpointOne
  have hGerms : ∀ side : Bool, signedSpliceBranchGerms protectedDisk.β side protectedDisk.η
      (originalSpliceLeft protectedDisk side) (originalSpliceMiddle protectedDisk side)
      (originalSpliceRight protectedDisk side) := by
    intro side
    unfold signedSpliceBranchGerms
    refine ⟨hLeft side,?_,hRight side⟩
    cases side
    · exact (nativeWhitneyProtectedLowerMiddleSmoothGermTarget_holds X ι S g R E i j protectedDisk).2.2
    · exact (nativeWhitneyProtectedUpperMiddleSmoothGermTarget_holds X ι S g R E i j protectedDisk).2.2
  exact ⟨protectedDisk,hEndpointZero,hEndpointOne,hBlend,
    nativeWhitneySmoothBoundarySpliceTarget_holds X ι S g R E i j protectedDisk hBlend hGerms⟩

end Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
#print axioms Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair.nativeWhitneySignedSmoothSpliceFromPairTarget_holds
