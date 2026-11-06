import NativeWhitneyCapFingerSignedDoublesGeometry
import NativeWhitneyCapFingerDoubleLedgerCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles
open ManifoldRelativeImmersion (IPlane JFour)

theorem nativeWhitneyCapFingerSignedDoublesTarget_holds : nativeWhitneyCapFingerSignedDoublesTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O
  dsimp only
  intro hO hβRead hβ hg hβRank hgRank hgInterior hMixed p y t₀ Favoid γ
    hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans Q A hSQ hAQ hAxis
  obtain ⟨a,b,B,Rsrc,r,hr,Pmove,H,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,hab,haFront,
    hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples⟩ :=
    ActualNativeWhitneyCapFingerDoubleLedger.nativeWhitneyCapFingerDoubleLedgerTarget_holds
      X ι S g R E i j D C β O hO hβRead hβ hg hβRank hgRank hgInterior hMixed
      p y t₀ Favoid γ hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      Q A hSQ hAQ hAxis
  have hSlice : ContMDiff IPlane JFour ∞ (H 1) :=
    hSmooth.comp (contMDiff_const.prodMk contMDiff_id)
  obtain ⟨hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns⟩ :=
    signedDoubles_of_fingerRead g (H 1) a b B Rsrc r hr Pmove hSlice hab hRadius hBall hTube
      hMoveSource (hFixed 1) (hMove 1) hExitRead hFPlus hFMinus hEPlus hEMinus
  have hTransfer := nativeSelfTransverse_of_finger_ledger g (H 1) (closedBall (0 : ℂ) R) Pmove _
    a b B hClean hStart hExitRead hMoveCompact hMoveSource (hFixed 1) hPairs hNew
  exact ⟨a,b,B,Rsrc,r,hr,Pmove,H,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,hab,haFront,
    hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,
    huPlus,huMinus,hvPlus,hvMinus,huu,huvPP,huvPM,huvMP,huvMM,hvv,hqq,
    hFPlus,hEPlus,hFMinus,hEMinus,hFiberPlus,hFiberMinus,hPairs,hImages,
    hPairsDisjoint,hImagesDisjoint,hTriples,hPairsFinite,hImagesFinite,hNoTriples,
    hqPlus,hqMinus,hReadPlus,hReadMinus,hNew,hSigns,hTransfer⟩

end Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles

#print axioms Poincare4D.ActualNativeWhitneyCapFingerSignedDoubles.nativeWhitneyCapFingerSignedDoublesTarget_holds
