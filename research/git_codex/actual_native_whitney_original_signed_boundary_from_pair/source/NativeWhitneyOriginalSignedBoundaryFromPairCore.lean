import NativeWhitneyOriginalSignedBoundaryFromPairLiteral
import NativeWhitneyEndpointGermCoverCore
import NativeWhitneyCleanFreeThickeningCore
import NativeWhitneySameFreeCoordinatesCore
import NativeWhitneyOriginalSignedBoundaryCore

noncomputable section
set_option autoImplicit false
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualNativeWhitneyOriginalSignedBoundaryFromPair
open ManifoldRelativeImmersion (IPlane JFour)
open ActualCollarImmersionBridge (planeCoordinates)
open ActualWholeWhitneyBoundarySection (complexLens)
open ActualSmoothNormalQuotientBundle (RegularRoom roomCharts)
open ActualSmoothNormalTrivialization (SmoothNormalCoordinateData)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualImmersedNormalThickening (frameColumn)
open ActualNativeWhitneyEndpointGermCover (nativeWhitneyOriginalEndpointGermCoverTarget_holds)
open ActualNativeWhitneyCleanFreeThickening (nativeWhitneyCleanFreeThickeningTarget_holds)
open ActualNativeWhitneySameFreeCoordinates (nativeWhitneySameFreeCoordinatesTarget_holds)
open ActualNativeWhitneyOriginalSignedBoundary (nativeWhitneyOriginalSignedBoundaryTarget)
open WhitneyBoundaryCircle (firstHalf secondHalf)

/-- Assemble the retained original disk, its free normal coordinates, and the
selected signed boundary on that very disk. -/
theorem nativeWhitneyOriginalSignedBoundaryFromPairTarget_of_selected
    (hSelected : nativeWhitneyOriginalSignedBoundaryTarget) :
    nativeWhitneyOriginalSignedBoundaryFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair hμ hi hj
  obtain ⟨Γ,Δ,e,G₀,G₁,η,H,_V,hOriginal⟩ :=
    nativeWhitneyOriginalEndpointGermCoverTarget_holds X ι S g R E i j
      hR hS hg hSR hSI hGR hGI hFiniteS hFiniteG hPair
  obtain ⟨hΓ0,hΓ1,hΔ0,hΔ1,hΓinj,hΔinside,_,_,hAnchor₀,hAnchor₁,he,hNull,hHalves,
    hGeometry⟩ := hOriginal
  obtain ⟨hη,hηsmall,_,_,_,_,_,_,_,_,_,_,_,_,hMiddle⟩ := hGeometry
  obtain ⟨δ,P,Q,νS,νD,US,UD,eS,ΦS,ΦD,WS,WD,ρS,ρD,l,u,hBands⟩ := hMiddle
  obtain ⟨hδ,_,hl,hu,hI,heSrc,heTgt,_,hSChart,hDChart,hP,_,_,_,hJetS,hJetD,
    hFilling⟩ := hBands
  obtain ⟨χ,D,F,F',hχ,hDE,hF,hF'I,hF'Front,hImmersion⟩ := hFilling
  obtain ⟨_d,_W,_,_,_,_,_,_,_,_,_,_,hProtection⟩ := hImmersion
  obtain ⟨K,β,hK,hKF,_,hβValues,_,hβClosed,hβS,hβI,hβR,hβT,hβTriple,hDouble⟩ := hProtection
  obtain ⟨hβClean,hβPairs,hβInv,hβImages,hβFeet,hβHalf,hβRead,hPacket,J,
    hJEnds,hJI,hJFix,hClassesS,hClassesD,_,hLeftS,hRightS,hLeftD,hRightD,hAxes₀,hAxes₁,
    hEndS₀,hEndS₁,hEndD₀,hEndD₁⟩ := hDouble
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
  obtain ⟨s₀,s₁,ε,hs₀,hs₁,hε,v,c,loop,unitLoop,hNative,hQuot,hNonzero,hLiteral,hCoord,hLoop⟩ :=
    hSelected X ι oX S g R E i j μ Γ Δ G₀ G₁ β hβS P Q η δ eS ΦS ΦD WS WD US UD
      ρS ρD l u νS νD χ hχ B hμ hi hj hΓ0 hΓ1 hΓinj hΔinside hS hg hSR hGR
      hη hηsmall hδ hl hu hI heSrc heTgt hAnchor₀ hAnchor₁ hAxes₀ hAxes₁
      hLeftS hRightS hLeftD hRightD hEndS₀ hEndS₁ hEndD₀ hEndD₁ hSChart hDChart hP
      hJetS hJetD hClassesS hClassesD
  exact ⟨{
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
    loopRead := hLoop }⟩

theorem nativeWhitneyOriginalSignedBoundaryFromPairTarget_holds :
    nativeWhitneyOriginalSignedBoundaryFromPairTarget :=
  nativeWhitneyOriginalSignedBoundaryFromPairTarget_of_selected
    ActualNativeWhitneyOriginalSignedBoundary.nativeWhitneyOriginalSignedBoundaryTarget_holds

#print axioms nativeWhitneyOriginalSignedBoundaryFromPairTarget_of_selected
#print axioms nativeWhitneyOriginalSignedBoundaryFromPairTarget_holds
end Poincare4D.ActualNativeWhitneyOriginalSignedBoundaryFromPair
