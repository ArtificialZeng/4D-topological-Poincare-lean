import OriginalWhitneyJointFramedFamilyTarget
import NativeWhitneyJointFramedReplacementFromPairCore

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualOriginalWhitneyJointFramedFamily

open Set
open ActualExpandedSphereResidualLedger (expandedSphereHits)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
open ActualOriginalPairCornerThickening (matchedCircleWithBothThickeningsForPairProperty)
open ActualNativeWhitneyFramedReplacementFromPair
  (nativeWhitneyJointFramedReplacementFromPairTarget_holds)

/-- Apply the joint framed replacement to each matched pair of the same
repaired sphere and its transported finite source ledger. -/
theorem actual_original_joint_framed_at : originalWhitneyJointFramedAtTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y₀ hu oX mu sigmaUnit
    hR hSmoothG hRankG hInteriorG hDoubleG hMu hLower hUpper hOld
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,hCorners⟩ := hOld
  let : Fintype (expandedSphereHits S' g R) := Fintype.ofEquiv (Option (Sum J J)) E'
  have hFinite' : (univ : Set (expandedSphereHits S' g R)).Finite := Set.finite_univ
  have hSignRepaired (a : Option (Sum J J)) (m : ℤ)
      (hOldSign : ∀ u wFrame, positiveFrame (E a).val.1 u wFrame →
        orientedSpherePlaneCoefficient oX S g (E a).val.1 (E a).val.2
          (E a).property u wFrame = m) :
      ∀ u wFrame, positiveFrame (E' a).val.1 u wFrame →
        orientedSpherePlaneCoefficient oX S' g (E' a).val.1 (E' a).val.2
          (E' a).property u wFrame = m := by
    intro u wFrame hFrame
    have hp : (E' a).val.1 = (E a).val.1 := congrArg Prod.fst (hValues a)
    exact (hCoefficients a u wFrame).trans (hOldSign u wFrame (hp ▸ hFrame))
  refine ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,?_⟩
  intro L hRealizes k hMatch
  let i : Option (Sum J J) := some (Sum.inl k)
  let j : Option (Sum J J) := some (Sum.inr k)
  have hPair : matchedCircleWithBothThickeningsForPairProperty S' g R E' i j :=
    hCorners L hRealizes k hMatch
  refine ⟨hPair,?_⟩
  exact nativeWhitneyJointFramedReplacementFromPairTarget_holds
    X (Option (Sum J J)) oX S' g R E' i j (mu k)
    hR hSmooth hSmoothG hRank hInterior hRankG hInteriorG
    hSpherePairs hDoubleG hFinite' hPair (hMu k)
    (hSignRepaired i (-mu k) (hLower k))
    (hSignRepaired j (mu k) (hUpper k))

end Poincare4D.ActualOriginalWhitneyJointFramedFamily
#print axioms Poincare4D.ActualOriginalWhitneyJointFramedFamily.actual_original_joint_framed_at
