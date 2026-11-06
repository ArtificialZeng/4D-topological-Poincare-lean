import RepairedWhiskerLiteral
import TrackedWhisker

noncomputable section
set_option autoImplicit false
open Topology unitInterval

namespace Poincare4D.ActualOriginalRepairedSphereLedger
open WhiskeredWhitney
open ActualOriginalResidualGroupLabels (retainedUnitWhiskers trackedWhiskerSlice actual_tracked_whisker)
universe u v w j

theorem actual_repaired_whisker : repairedWhiskerTarget.{u,v,w,j} := by
  intro A B X ι _ _ _ _ _ S S' f E E' hValues qUnit y0 hu hu' H hEnds hFixedBase hFixedFeet L hL
  have hBase (t : unitInterval) : H (t,qUnit) = f y0 := (hFixedBase t).trans hu
  have hStart : S = trackedWhiskerSlice H 0 :=
    ContinuousMap.ext fun a => (hEnds a).1.symm
  have hEnd : S' = trackedWhiskerSlice H 1 :=
    ContinuousMap.ext fun a => (hEnds a).2.symm
  subst S
  subst S'
  intro i p q
  have hSameFoot (a : A) (b : B) (hPair : (a,b) = (E i).val)
      (hHitNew : trackedWhiskerSlice H 1 a = f b) (pNew : Path qUnit a) (qNew : Path y0 b) :
      L i = whiskeredIntersectionLabel (retainedUnitWhiskers (trackedWhiskerSlice H 1) f qUnit y0 hu')
        hHitNew pNew qNew := by
    have ha : a = (E i).val.1 := congrArg Prod.fst hPair
    have hb : b = (E i).val.2 := congrArg Prod.snd hPair
    subst a
    subst b
    let aTrack : C(unitInterval,A) := ContinuousMap.const _ (E i).val.1
    let bTrack : C(unitInterval,B) := ContinuousMap.const _ (E i).val.2
    have hHit (t : unitInterval) : H (t,aTrack t) = f (bTrack t) :=
      (hFixedFeet t i).trans (E i).property
    have hTrack := actual_tracked_whisker A B X H f qUnit y0 hBase aTrack bTrack hHit
      pNew pNew qNew qNew
    exact (hL i pNew qNew).trans hTrack
  exact hSameFoot (E' i).val.1 (E' i).val.2 (hValues i) (E' i).property p q

theorem actual_repaired_whisker_literal : repairedWhiskerLiteralTarget.{u,v,w,j} :=
  repairedWhisker_exact.mp actual_repaired_whisker

end Poincare4D.ActualOriginalRepairedSphereLedger

#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_whisker
#print axioms Poincare4D.ActualOriginalRepairedSphereLedger.actual_repaired_whisker_literal
