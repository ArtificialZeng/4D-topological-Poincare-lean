import OriginalQtProtectedCapFingerTarget
import OriginalQtProtectedCapFingerComplementary
import OriginalRelativeLensGeometryCore
import NativePipingRelativeArcTransportCore
import NativeWhitneyCapFingerSignedDoublesCore

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option linter.style.haveILetI false
open Set Function Filter Metric Topology Manifold
open scoped ContDiff Manifold Topology

namespace Poincare4D.ActualOriginalQtProtectedCapFinger
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas ThreeStageSmoothAtlas.Incoming
open ActualOriginalC3TransverseAssembly
open ActualTruncatedThirdCoreIncidence (t₁)
open ActualOriginalImmersionCapPair (OriginalImmersionWitness)
open ActualOriginalTorusCompactIncidence (unitTorus)
open ActualWholeWhitneyBoundarySection (complexLens)
open ManifoldRelativeImmersion (IPlane JFour)
open DifferentialGeometry.Topology (CellBoundary)
open ActualFixedSheetTransverseStep (SphereModel)
open CleanArcRealization (axis)
open ActualImmersionSelfPairs (selfPairs tangentTransport doublePointImages NativeSelfTransverse)
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualNativeWhitneySignedBoundaryProtectedRoom (ProtectedOriginalSignedBoundaryData)
open ActualNativeWhitneyTwistCorrectPrescribed (CorrectedOriginalWhitneyData)
open ActualNativeWhitneyGlobalIntegerTwist (lowerTwistActualDisk)
open ActualNativeWhitneyOriginalPairCollarJets (originalJetLower originalJetUpper)
open ActualNativeWhitneyPipingCellAvoidance (pipingArcAvoidanceRead)
open ActualNativeChartMixedCoefficient (nativeChartPlaneCoefficient complexSheetMatrix)
open ActualFiniteTripleExclusion (selfTriples)
open CoreReembedding

/-- The actual protected cap finger on the same original data and transported lens. -/
theorem originalQtProtectedCapFingerTarget_holds : originalQtProtectedCapFingerTarget := by
  classical
  intro T hT w
  let v := (T.children 1 w).1
  let j := (T.children 1 w).2
  letI := lChartedSpace (ieFamily T v)
  letI := lIsManifold (ieFamily T v)
  let R := (1+t₁)*FiniteKinkPorts.outerRadius (T.kinkCount 2 w)
  let K := closedBall (0 : ℂ) R
  let Qt := (ieMarkedChart T v hT j).toPartialEquiv '' unitTorus
  dsimp only
  intro F g hWitness ι S s₀ E iPair jPair D C β O p y t₀ Favoid γ Q A
    hMixed hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
    hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
      P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
      hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
      hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
      AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,
      hB₁S,hB₁Rank,hRoom₁,hFront,hSelf,hMixedEq,hProtected,hCapGerm⟩ :=
    ActualOriginalRelativeLensGeometry.originalRelativeLensGeometryTarget_holds
      T hT w F g hWitness S s₀ β (lowerTwistActualDisk D.β C.Ψ C.δ C.m) O γ Q A
      hO hOC hOI hEq hβS hRank hQC hUnit hβ hγ hSQ hASafe hAxis hInterior hFiber hCapHit
  obtain ⟨U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁⟩ := hRoom₁
  refine ⟨hW,hQtCap,hQtSphere,qT,hq,hqRange,a,b,δ,ha,hab,hb,hδ,hEnd,hRoom,hRoomC,hRoomD,
    P,Φ,H,hPC,hPRoom,hPEnd,hΦ,hΦI,hΦ0,hFix,hMaps,hFirst,hH,hHI,hH0,hFormula,hIFormula,
    hConjugate,hPhysicalC,hPhysicalD,hOutside,hGerms,hEndFixed,hFinal,Csrc,B,hCDef,hC,hCInt,
    hB,hBS,hB0,hBOn,hBOff,hBOutside,hBFibre,hBGerm,hBEnds,hBArc,hBQt,hQtC,hOpen,
    AQt,hAQt,hA₁Source,hAQSource,hAQTarget,hAQ,hAQInv,hAQSafe,hAQAxis,
    hB₁S,hB₁Rank,U,hU,hCU,hUC,hUI,hOU,hOUC,hOUI,hEq₁,
    hFront,hSelf,hMixedEq,hProtected,hCapGerm,?_⟩
  have hArc₁ := ActualNativePipingRelativeArcTransport.nativePipingRelativeArcTransportTarget_holds
    (ieSet T v) ι S g R E iPair jPair D β (B 1) p y t₀ Favoid γ (H 1)
    hArc hB₁S (hBOn 1) (hBArc 1)
    (fun z x hx => hBFibre 1 z x (Or.inl (Or.inl hx))) hCapGerm
  have hβp : β p = g y := by
    rcases hArc with ⟨h₀,_,_,_,_,_,_,_,_,_,_,_,hHit,rest⟩
    exact h₀ ▸ hHit
  have hGerm : (B 1) =ᶠ[𝓝 p] β := hCapGerm p ⟨y,ball_subset_closedBall hy,hβp.symm⟩
  have hTrans₁ := complementary_of_cap_hit_germ (g := g) (p := p) (y := y) hGerm hTrans
  have hMixed₁ : {q : ℂ × ℂ | q.1 ∈ interior complexLens ∧ q.2 ∈ K ∧
      B 1 q.1 = g q.2}.Finite := by
    rw [hMixedEq]
    exact hMixed
  obtain ⟨_,_,_,hgS,hgRank,hgInterior,_,_⟩ := hWitness
  have hgRankK : ∀ x ∈ K, Injective (mfderiv IPlane JFour g x) := hgRank
  obtain ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer⟩ :=
    ActualNativeWhitneyCapFingerSignedDoubles.nativeWhitneyCapFingerSignedDoublesTarget_holds
      (ieSet T v) ι S g R E iPair jPair D C (B 1) (O ∪ U)
      hOUI hEq₁ hB₁S hgS hB₁Rank hgRankK (fun x _ => hgInterior x) hMixed₁
      p y t₀ Favoid γ hp hy hExit hDifferent ht₀ hArc₁ hyUnique hExitUnique hTrans₁
      (Q ∪ Qt) AQt (hSQ.trans subset_union_left) hAQSafe (fun t ht => ⟨(hAQAxis t ht).1,(hAQAxis t ht).2.1⟩)
  refine ⟨aCap,bCap,BCap,RsrcCap,rCap,hrCap,Pmove,G,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,
    habCap,haFront,hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRankG,hMove,hFinalG,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer,?_,?_,?_⟩
  · exact hMixedFinal.trans (congrArg (fun Z : Set (ℂ × ℂ) => Z \ {(p,y)}) hMixedEq)
  · have hQtValue (t : ℝ) (x : ℂ) (q : ieSet T v) (hq : q ∈ Qt) : G t x = q ↔ g x = q := by
      by_cases hx : x ∈ Pmove
      · have hNewNe : G t x ≠ q := fun he =>
          Set.disjoint_left.mp (hQ t).1 ⟨x,hx,he⟩ (Or.inr hq)
        have hOldNe : g x ≠ q := by
          intro he
          exact Set.disjoint_left.mp (hQ 0).1
            ⟨x,hx,(congrFun hZero x).trans he⟩ (Or.inr hq)
        exact iff_of_false hNewNe hOldNe
      · rw [hFixed t hx]
    intro t
    constructor
    · ext x
      constructor
      · rintro ⟨hx,hqx⟩
        refine ⟨hx,?_⟩
        change g x ∈ Qt
        rw [(hQtValue t x (G t x) hqx).mp rfl]
        exact hqx
      · rintro ⟨hx,hqx⟩
        refine ⟨hx,?_⟩
        change G t x ∈ Qt
        rw [(hQtValue t x (g x) hqx).mpr rfl]
        exact hqx
    · ext q
      constructor
      · rintro ⟨⟨x,hx,he⟩,hq⟩
        exact ⟨⟨x,hx,(hQtValue t x q hq).mp he⟩,hq⟩
      · rintro ⟨⟨x,hx,he⟩,hq⟩
        exact ⟨⟨x,hx,(hQtValue t x q hq).mpr he⟩,hq⟩
  · intro t z hz
    exact hQGerm t z (Or.inr hz)

end Poincare4D.ActualOriginalQtProtectedCapFinger

#print axioms Poincare4D.ActualOriginalQtProtectedCapFinger.originalQtProtectedCapFingerTarget_holds
