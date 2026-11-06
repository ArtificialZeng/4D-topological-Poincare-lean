import NativeWhitneyCapFingerDoubleLedgerGeometry
import NativeWhitneySelectedCapFingerCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Metric
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger

theorem nativeWhitneyCapFingerDoubleLedgerTarget_holds : nativeWhitneyCapFingerDoubleLedgerTarget := by
  intro X ι _ _ _ _ S g R E i j D C β O
  dsimp only
  intro hO hβRead hβ hg hβRank hgRank hgInterior hMixed p y t₀ Favoid γ
    hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans Q A hSQ hAQ hAxis
  obtain ⟨a,b,B,Rsrc,r,hr,Pmove,H,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,hab,haFront,
    hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm⟩ :=
    ActualNativeWhitneySelectedCapFinger.nativeWhitneySelectedCapFingerTarget_holds
      X ι S g R E i j D C β O hO hβRead hβ hg hβRank hgRank hgInterior hMixed
      p y t₀ Favoid γ hp hy hExit hDifferent ht₀ hArc hyUnique hExitUnique hTrans
      Q A hSQ hAQ hAxis
  have hLedger := doubleLedger_of_fingerRead g (H 1) β (closedBall (0 : ℂ) R)
    ActualWholeWhitneyBoundarySection.complexLens Q a b B Rsrc r hr Pmove
    (haBall.trans ball_subset_closedBall) (hbBall.trans ball_subset_closedBall)
    hab hClean hStart hExitRead hRadius hBall hTube hMoveSet hMoveSource
    (hFixed 1) (fun x hx => (hMove 1 x hx).2) hFinal hLens (hQ 1).1
  exact ⟨a,b,B,Rsrc,r,hr,Pmove,H,ha₀,hb₀,haCenter,hbCenter,haBall,hbBall,hab,haFront,
    hBA,hAxisB,hClean,hStart,hExitRead,hLensRead,hRsrc,hRadius,hrOne,hBall,hTube,
    hMoveSet,hMoveCompact,hMoveSource,hSmooth,hZero,hFixed,hRank,hMove,hFinal,hLens,
    hMixedFinal,hQ,hSphere,hQGerm,hFrontGerm,hRimGerm,hLedger⟩

end Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger

#print axioms Poincare4D.ActualNativeWhitneyCapFingerDoubleLedger.nativeWhitneyCapFingerDoubleLedgerTarget_holds
