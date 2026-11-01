import UnitCurvedTorusCore
import FrequencyIncidence

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualIntegerFrequencyTwistPatch

theorem unitCapFlatAddedNotTorusTarget_holds : unitCapFlatAddedNotTorusTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L hbeta hre q hq ht
  have hd : q∈ClosedBoundaryTwistPatch.rectangle ∧ q.2=1/2 ∧ Real.sin (angle_m m q.1)=1 := by
    simpa only [added_source_eq,mem_ofPred_eq] using hq
  have hqp : q=(q.1,(1/2 : ℝ)) := Prod.ext rfl hd.2.1
  have hval : multiPatch m q=![q.1,1/2,0,0] := by
    rw [hqp]
    exact multi_crossing_value m hd.2.2
  have h := (unitCapCurvedTorusIncidenceTarget_holds X cap c theta0 beta a U E m caller L hbeta q hd.1).mp ht
  dsimp only [curvedTorusEquation] at h
  rw [hval] at h
  norm_num [hre] at h
  nlinarith [L.P.positive]

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapFlatAddedNotTorusTarget_holds
