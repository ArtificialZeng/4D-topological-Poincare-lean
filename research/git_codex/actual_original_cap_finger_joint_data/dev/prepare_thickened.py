from pathlib import Path
r=Path(__file__).resolve().parent.parent;b=r.parent
p=b/'actual_original_whitney_joint_framed_family/source/OriginalWhitneyJointFramedFamilyTarget.lean'
s=p.read_text();raw=s[s.index('def originalWhitneyJointFramedAtTarget'):s.index('\nend Poincare4D.')]
raw=raw[:raw.index('\n\nnoncomputable section')] if '\n\nnoncomputable section' in raw else raw
raw=raw.replace('originalWhitneyJointFramedAtTarget','thickenedPreparationTarget')
raw=raw.replace('    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty', '''    selectedResidualWhiskerClause S ⟨fun y : closedBall (0 : ℂ) R => g y.val,hg⟩
      E qUnit y0 hu mu sigmaUnit →
    ActualOriginalWhitneyThickenedFamily.repairedSphereAtWithThickenedCornersProperty''')
raw=raw.replace('    repairedSphereAtWithJointFramedProperty S g R hg E qUnit y0 hu oX mu sigmaUnit','    ∀ k : J, Nonempty (PairPreparation X g R (y0 : ℂ))')
head=(r/'dev/header.txt').read_text().replace('import InitialStateAssemblyTarget','import JointPreparationTarget\nimport OriginalWhitneyThickenedAtTarget')
head+='''open ActualOriginalResidualGroupLabels (selectedResidualWhiskerClause)
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)
'''
(r/'source/ThickenedPreparationTarget.lean').write_text(head+raw+'\nend Poincare4D.ActualOriginalCapFingerJointData\n')
core='''import ThickenedPreparationTarget

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 4096
open Set Function
open scoped Manifold ContDiff
namespace Poincare4D.ActualOriginalCapFingerJointData
open ActualCompressionCapSign (positiveFrame)
open ActualNativeChartGlobalSignBridge (orientedSpherePlaneCoefficient)

/-- Same repaired S'/E' on the original g; no new sphere choice or new matched circle. -/
theorem thickenedPreparationTarget_holds : thickenedPreparationTarget := by
  intro X J _ _ _ _ _ S g R hg E qUnit y0 hu oX mu sigmaUnit
    hR hSmoothG hRankG hInteriorG hDoubleG hMu hLower hUpper hLabelsOld hOld k
  obtain ⟨S',hSmooth,hRank,hInterior,hTransverse,hSpherePairs,H,hEnds,
    V,hOpen,hFootV,hUnitV,hFixed,hHomotopyInterior,hHits,E',hValues,hNone,
    hPhysicalValues,hPhysicalInj,hGerm,hDerivative,hCoefficients,hArcs,hu',hUnit,hLabels,
    hTransport,hCircle,hCorners⟩ := hOld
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
  obtain ⟨L,hRealizes,hUnitLabel,hMatched,hLedger⟩ := hLabelsOld
  let i : Option (Sum J J) := some (Sum.inl k)
  let j : Option (Sum J J) := some (Sum.inr k)
  exact ⟨{
    ι := Option (Sum J J), S := S', s₀ := qUnit, E := E', i := i, j := j,
    oX := oX, μ := mu k, mark := hu', radius_pos := hR,
    sphere_smooth := hSmooth, cap_smooth := hSmoothG,
    sphere_rank := hRank, sphere_interior := hInterior,
    cap_rank := hRankG, cap_interior := hInteriorG,
    sphere_finite := hSpherePairs, cap_finite := hDoubleG,
    matched := hCorners L hRealizes k (hMatched k), sign := hMu k,
    sign_i := hSignRepaired i (-mu k) (hLower k),
    sign_j := hSignRepaired j (mu k) (hUpper k) }⟩

end Poincare4D.ActualOriginalCapFingerJointData
'''
(r/'dev/probe/ThickenedPreparationCore.lean').write_text(core)
