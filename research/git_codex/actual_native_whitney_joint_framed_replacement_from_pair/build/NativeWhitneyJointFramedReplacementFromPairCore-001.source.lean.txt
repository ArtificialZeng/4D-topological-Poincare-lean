import NativeWhitneyJointFramedReplacementFromPairLiteral
import NativePipingOriginalSourceRetentionCore
import NativeWhitneyJointPerturbSupportCore
import NativeWhitneyJointCapLedgerCore
import NativeWhitneyJointCapUniqueCore

noncomputable section
set_option autoImplicit false
open Set Function Filter Metric Topology TopologicalSpace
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

theorem nativeWhitneyJointFramedReplacementFromPairTarget_holds :
    nativeWhitneyJointFramedReplacementFromPairTarget := by
  intro X ι _ _ _ _ oX S g R E i j μ hR hS hg hSr hSi hgr hgi hSf hgf hFiniteExpanded hPair hμ hi hj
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
  obtain ⟨U₀,U₁,U₂,_,_,_,hU₁,_,_,_,hU₁U₂,_,_,_,_,hKO,hO,hOLens,hOProt,
      _,_,hOCell,hOI,hU₂Joint,hAnnulus⟩ :=
    ActualNativeWhitneyJointPerturbSupport.nativeWhitneyJointPerturbSupportTarget_holds
      X ι S g R E i j D C s h V P hg hQ hQCap hEnd₀ hEnd₁
  let O := interior complexLens \ closure U₀
  have hClosureJoint (z : ℂ) (hz : z ∈ closure U₁ ∩ interior complexLens) :
      d z ∉ cap ∧
        (d z ∈ range S → z ∈ range (fun q : ActualIntegerFrequencyTwistPatch.addedSource C.m =>
          ActualNativeWhitneyLowerTwistFit.lowerTwistFitSource C.δ q.val)) :=
    hU₂Joint z ⟨subset_closure (hU₁U₂ hz.1),hz.2⟩
  have hClosedSupport : MapsTo d (closure O) Qᶜ :=
    fun z hz => disjoint_left.mp hOCell ⟨z,hz,rfl⟩
  obtain ⟨β₁,hLedger₁,hCells₁⟩ :=
    ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapLedgerTarget_holds
      X ι S g R E i j D C hR hS hg hFiniteExpanded hgf
      s h V P U₁ O hU₁ hO hKO hOI hClosureJoint hAnnulus hQ hClosedSupport
  obtain ⟨O',β,_hO',_hO'Compact,hO'Bound,_hRelativeSecond,_hSecondAvoid,
      hLedger,hβCells,hβH,hHit',_hSpherePreimage,_hSphereGerms,hWhitneyUnique⟩ :=
    ActualNativeWhitneyJointGeneralPosition.nativeWhitneyJointCapUniqueTarget_holds
      X ι S g R E i j D C hR hS hg hgf s h V P U₁ O β₁
      hO hKO hOI hQ hLedger₁ hCells₁
  obtain ⟨hβ,hRank,hInterior,hSelf,hTrip,hClean,hRel,hEq,hβQ,_hStrongHit,
      hPlane,hCompl,hCrossings,hRim,hDouble,hCapUnique,_hNativeSphere,_hNativeCap,
      hSphereFinite,hNoTriple⟩ := hLedger
  have hHit (z : ℂ) (hz : z ∈ interior complexLens) (hc : β z ∈ cap) : z ∈ O :=
    (hO'Bound (subset_closure (hHit' z hz hc))).1.1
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
      have hu := hCapUnique z hz y hy he
      exact ⟨hu.1,hWhitneyUnique z hz y hy he,hu.2,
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
    hPlane,hCompl,hCrossings,hRim,hDouble,?_,hSphereFinite,hNoTriple,N,hPunctured,
    loop,hLoopRead,hLoopHomotopy,hWinding,boundary,w,hBoundaryRead,hw,hWNonzero,hWBoundary,
    hWFrontier,F,Pₜ,hFirst,hPositive,hFrameFrontier,hPRead,hTransfer⟩
  intro z hz y hy he
  have hu := hCapUnique z hz y hy he
  exact ⟨hu.1,hu.2,hWhitneyUnique z hz y hy he⟩

end Poincare4D.ActualNativeWhitneyFramedReplacementFromPair
#print axioms Poincare4D.ActualNativeWhitneyFramedReplacementFromPair.nativeWhitneyJointFramedReplacementFromPairTarget_holds
