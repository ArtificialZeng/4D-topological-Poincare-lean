import NativePipingOriginalSourceRetentionLiteral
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
import NativeWhitneySmoothSpliceTransportCore
import NativeWhitneySpliceTerminalExtensionCore
import NativeWhitneySpliceTerminalTubeCore
import NativeWhitneyTerminalTubeAfterReplacementCore
import NativeWhitneyCapClosedCellsCore
import NativeWhitneyCapPuncturedSourceCore
import NativeWhitneyTwistSphereReadRetainedCore
import NativeWhitneyAddedMixedCellFamilyCore
import NativeWhitneyCapRelativeSupportCore
import NativeWhitneyCapPerturbSupportCore
import NativeWhitneyCapUniquePairsCore
import ActualSelfPairsFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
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

/-- Replay the original selected construction and carry the literal cap
source and full fibers to the same selected disk and its original splice. -/
theorem nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_holds :
    nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget := by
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
  exact ⟨protectedDisk,hΔinside,hΔfiber,hEndpointZero,hEndpointOne,hBlend,
    nativeWhitneySmoothBoundarySpliceTarget_holds X ι S g R E i j protectedDisk hBlend hGerms⟩

end Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair
#print axioms Poincare4D.ActualNativeWhitneySignedSmoothSpliceFromPair.nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_holds

namespace Poincare4D.ActualNativeWhitneyFramedReplacementFromPair
open ActualWholeWhitneyBoundarySection (Frontier complexLens frontierBase)
open ActualImmersionNormalFrame (DiskNormalQuotient)
open ActualNormalQuotientBundle (NormalTotal)
open ActualNativeWhitneySmoothSpliceTransport
  (correctedSpliceDisk nativeWhitneySmoothSpliceTransportTarget_holds)
open ActualNativeWhitneySpliceTerminalExtension (nativeWhitneySpliceTerminalExtensionTarget_holds)
open ActualNativeWhitneySpliceTerminalTube (nativeWhitneyContinuousFrameFrontierTubeTarget_holds)
open ActualNativeWhitneyTerminalTubeProtected (terminalTubeFirstRead)
open ActualNativeWhitneyTerminalTubeAfterReplacement (nativeWhitneyTerminalTubeAfterReplacementTarget_holds)
open ActualNativeWhitneyCapClosedCells (nativeWhitneyCapClosedCellsTarget_holds)
open ActualNativeWhitneyCapPuncturedSource (nativeWhitneyCapPuncturedSourceTarget_holds)
open ActualNativeWhitneyAddedClosedMixedCell (correctedMixedDisk)
open ActualOriginalFiniteMixedPlumbing (mixedCell)
open ActualNativeWhitneySignedSmoothSpliceFromPair (nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_holds)
open ActualNativeWhitneyTwistSphereReadRetained (nativeWhitneyTwistSphereReadRetainedTarget_holds)
open ActualNativeWhitneyTwistNewHitTransverse (nativeWhitneyTwistNewHitTransverseTarget_holds)
open ActualNativeWhitneyAddedMixedCellFamily (nativeWhitneyAddedMixedCellFamilyTarget_holds)
open ActualNativeWhitneyCapRelativeSupport (nativeWhitneyCapRelativeSupportTarget_holds)
open ActualNativeWhitneyCapPerturbSupport (nativeWhitneyCapPerturbSupportTarget_holds)
open ActualNativeWhitneyCapUniquePairs (nativeWhitneyCapUniquePairsTarget_holds)
open ActualImmersionSelfPairs (selfPairs finiteTransverseSelfPairsTarget_holds)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyFramedReplacementFromPairSourceRetainedTarget_holds :
    nativeWhitneyFramedReplacementFromPairSourceRetainedTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨D,hΔinside,hΔfiber,hEnd₀,hEnd₁,hBlend,v,hOriginal⟩ := nativeWhitneySignedSmoothSpliceFromPairSourceRetainedTarget_holds
    X ι oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨C,hSphere⟩ := nativeWhitneyTwistSphereReadRetainedTarget_holds X ι S g R E i j D
  have hTransport := nativeWhitneySmoothSpliceTransportTarget_holds X ι S g R E i j D C v hOriginal
  have hTerminal := nativeWhitneySpliceTerminalExtensionTarget_holds X ι S g R E i j D C v hTransport
  have hGeom := nativeWhitneyTwistNewHitTransverseTarget_holds X ι S g R E i j D C hS hSr hSphere
  obtain ⟨s,h,V,P,hFinite,hInjective,_,_,hPairwise,hQ,hQDisj⟩ :=
    nativeWhitneyAddedMixedCellFamilyTarget_holds X ι S g R E i j D C hS hSr hg.continuous hSf hGeom
  let d := correctedMixedDisk C
  let Q := ⋃ q, mixedCell (P q).plumbing
  let cap := g '' closedBall (0 : ℂ) R
  have hQCap : Disjoint Q (d '' frontier complexLens ∪ cap) :=
    hQDisj.mono_right (fun _ hz => hz.elim Or.inl (fun hcap => Or.inr (Or.inl hcap)))
  obtain ⟨U,hU,hUJ,hUavoid,_⟩ :=
    nativeWhitneyCapRelativeSupportTarget_holds X ι S g R E i j D C hEnd₀ hEnd₁
  obtain ⟨U₀,U₁,U₂,_,_,_,hU₁,_,_,_,hU₁U₂,_,hU₂Avoid,_,_,hKO,hO,hOLens,hOProt,_,_,hOCell⟩ :=
    nativeWhitneyCapPerturbSupportTarget_holds X ι S g R E i j D C s h V P
      hg.continuous hQ hQCap U hU hUJ (fun z hz => (hUavoid z hz).2)
  let O := interior complexLens \ closure U₀
  have hOI : closure O ⊆ interior complexLens := by
    intro z hz
    by_contra hn
    have hf : z ∈ frontier complexLens := ⟨subset_closure (hOLens hz),hn⟩
    exact disjoint_left.mp hOProt hz (Or.inl hf)
  have hClosureAvoid (z : ℂ) (hz : z ∈ closure U₁ ∩ interior complexLens) : d z ∉ cap :=
    hU₂Avoid ⟨subset_closure (hU₁U₂ hz.1),hz.2⟩
  have hClosedSupport : MapsTo d (closure O) Qᶜ :=
    fun z hz => disjoint_left.mp hOCell ⟨z,hz,rfl⟩
  obtain ⟨β,hβ,hRank,hInterior,hSelf,hTrip,hClean,hRel,hEq,hβQ,hβH,hβCells,hHit,
      hPlane,hCompl,hCrossings,hRim,hDouble,hUnique⟩ :=
    nativeWhitneyCapUniquePairsTarget_holds X ι S g R E i j D C hR hg hgf
      s h V P U₁ O hU₁ hO hKO hOI hClosureAvoid hQ hClosedSupport
  have hLens : IsCompact complexLens :=
    planeCoordinates.toHomeomorph.isCompact_preimage.mpr isCompact_lens
  have hOCompact : IsCompact (closure O) :=
    hLens.of_isClosed_subset isClosed_closure (hOI.trans interior_subset)
  obtain ⟨_,hSelfPairs,_,hSelfDouble⟩ :=
    finiteTransverseSelfPairsTarget_holds X β hβ complexLens hLens hRank hInterior hSelf
  have hFeet := (hSelfPairs.image Prod.fst).union (hSelfPairs.image Prod.snd)
  have hPairInterior (p : ℂ × ℂ) (hp : p ∈ selfPairs β complexLens) :
      p.1 ∈ interior complexLens ∧ p.2 ∈ interior complexLens := by
    rcases hp with ⟨hp₁,hp₂,hne,he⟩
    constructor
    · by_contra hn
      exact hne (hClean p.1 ⟨subset_closure hp₁,hn⟩ p.2 hp₂ he)
    · by_contra hn
      exact hne ((hClean p.2 ⟨subset_closure hp₂,hn⟩ p.1 hp₁ he.symm).symm)
  have hFeetInterior : (Prod.fst '' selfPairs β complexLens) ∪
      (Prod.snd '' selfPairs β complexLens) ⊆ interior complexLens := by
    rintro _ (⟨p,hp,rfl⟩ | ⟨p,hp,rfl⟩)
    · exact (hPairInterior p hp).1
    · exact (hPairInterior p hp).2
  have hFrontierOff (z : ℂ) (hz : z ∈ frontier complexLens) : z ∈ (closure O)ᶜ :=
    fun hc => disjoint_left.mp hOProt hc (Or.inl hz)
  have hGerm (z : ℂ) (hz : z ∈ frontier complexLens) : β =ᶠ[𝓝 z] d := by
    filter_upwards [isClosed_closure.isOpen_compl.mem_nhds (hFrontierOff z hz)] with y hy using hEq hy
  have hOriginalFrontier : EqOn β D.β (frontier complexLens) := by
    intro z hz
    have hJ : z ∈ planeCoordinates ⁻¹' frontier lens := by
      change z ∈ planeCoordinates.toHomeomorph ⁻¹' frontier lens
      rw [planeCoordinates.toHomeomorph.preimage_frontier lens]
      exact hz
    exact (hEq (hFrontierOff z hz)).trans (C.twist.whole_frontier_fixed 1 hJ)
  obtain ⟨N⟩ := nativeWhitneyCapClosedCellsTarget_holds X β g R Q hβ hg hQ hCrossings
    (fun z hz => hInterior z (interior_subset hz)) hCompl (by
      intro z hz y hy he
      have hu := hUnique z hz y hy he
      exact ⟨hu.1,hu.2.2 z hz y hy he,hu.2.1,
        hβQ (subset_closure (hHit z hz ⟨y,hy,he.symm⟩))⟩)
  have hPunctured := nativeWhitneyCapPuncturedSourceTarget_holds X β g R Q N
  obtain ⟨loop,hLoopRead,hLoopHomotopy,hWinding,boundary,w,hBoundaryRead,hw,hWNonzero,hWBoundary,
    hWFrontier,F,hFirst,hPositive,hFrameFrontier⟩ := hTerminal
  obtain ⟨Pₜ⟩ := nativeWhitneyContinuousFrameFrontierTubeTarget_holds X ι S g R E i j D C w F
  have hPRead : terminalTubeFirstRead v Pₜ := by
    intro p
    let z := frontierBase p
    exact (congrArg (fun n : DiskNormalQuotient (correctedSpliceDisk C) z =>
      (⟨z,n⟩ : NormalTotal (correctedSpliceDisk C) complexLens))
        (Pₜ.vertical_exact z 1)).trans (hFrameFrontier p)
  have hQFrontier : Disjoint Q (correctedSpliceDisk C '' frontier complexLens) :=
    hQDisj.mono_right (fun _ hz => Or.inl hz)
  have hTransfer := nativeWhitneyTerminalTubeAfterReplacementTarget_holds
    X ι S g R E i j D C v w F Pₜ β O Q hPRead hQ hQFrontier hOCompact hOI hβ hEq hClean
  refine ⟨D,C,hΔinside,hΔfiber,hSphere,hGeom,hEnd₀,hEnd₁,hBlend,v,hOriginal,hTransport,
    s,h,V,P,hFinite,hInjective,hPairwise,hQ,hQDisj,
    O,β,hO,hOCompact,hOI,hRel,hEq,hGerm,hOriginalFrontier,hβ,hRank,hInterior,hSelf,hTrip,
    hSelfPairs,hSelfDouble,hFeet,hFeetInterior,hClean,hβQ,hβH,hHit,hβCells,
    hPlane,hCompl,hCrossings,hRim,hDouble,?_,N,hPunctured,
    loop,hLoopRead,hLoopHomotopy,hWinding,boundary,w,hBoundaryRead,hw,hWNonzero,hWBoundary,
    hWFrontier,F,Pₜ,hFirst,hPositive,hFrameFrontier,hPRead,hTransfer⟩
  intro z hz y hy he
  have hu := hUnique z hz y hy he
  exact ⟨hu.1,hu.2.1,hu.2.2 z hz y hy he⟩

end Poincare4D.ActualNativeWhitneyFramedReplacementFromPair
#print axioms Poincare4D.ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyFramedReplacementFromPairSourceRetainedTarget_holds
