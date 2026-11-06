import NativeWhitneyFramedReplacementFromPairLiteral
import NativeWhitneySmoothSpliceTransportCore
import NativeWhitneySpliceTerminalExtensionCore
import NativeWhitneySpliceTerminalTubeCore
import NativeWhitneyTerminalTubeAfterReplacementCore
import NativeWhitneyCapClosedCellsCore
import NativeWhitneyCapPuncturedSourceCore
import NativeWhitneySignedSmoothSpliceFromPairCore
import NativeWhitneyTwistSphereReadRetainedCore
import NativeWhitneyAddedMixedCellFamilyCore
import NativeWhitneyCapRelativeSupportCore
import NativeWhitneyCapPerturbSupportCore
import NativeWhitneyCapUniquePairsCore
import ActualSelfPairsFinal

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology
open scoped Manifold ContDiff unitInterval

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
open ActualNativeWhitneySignedSmoothSpliceFromPair (nativeWhitneySignedSmoothSpliceFromPairTarget_holds)
open ActualNativeWhitneyTwistSphereReadRetained (nativeWhitneyTwistSphereReadRetainedTarget_holds)
open ActualNativeWhitneyTwistNewHitTransverse (nativeWhitneyTwistNewHitTransverseTarget_holds)
open ActualNativeWhitneyAddedMixedCellFamily (nativeWhitneyAddedMixedCellFamilyTarget_holds)
open ActualNativeWhitneyCapRelativeSupport (nativeWhitneyCapRelativeSupportTarget_holds)
open ActualNativeWhitneyCapPerturbSupport (nativeWhitneyCapPerturbSupportTarget_holds)
open ActualNativeWhitneyCapUniquePairs (nativeWhitneyCapUniquePairsTarget_holds)
open ActualImmersionSelfPairs (selfPairs finiteTransverseSelfPairsTarget_holds)
open WholeWhitneyCollar (lens)
open ActualCollarImmersionBridge (planeCoordinates isCompact_lens)

theorem nativeWhitneyFramedReplacementFromPairTarget_holds :
    nativeWhitneyFramedReplacementFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hPair hμ hi hj
  obtain ⟨D,hEnd₀,hEnd₁,hBlend,v,hOriginal⟩ := nativeWhitneySignedSmoothSpliceFromPairTarget_holds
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
  refine ⟨D,C,hSphere,hGeom,hEnd₀,hEnd₁,hBlend,v,hOriginal,hTransport,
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
#print axioms Poincare4D.ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyFramedReplacementFromPairTarget_holds
