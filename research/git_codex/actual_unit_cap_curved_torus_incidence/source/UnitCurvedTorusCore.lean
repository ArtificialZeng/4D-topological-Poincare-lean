import UnitCurvedTorusChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualUnitCapCurvedTorusIncidence
open Set Function Filter Metric Topology
open scoped Manifold ContDiff
open ManifoldRelativeImmersion ActualImmersionSelfPairs ActualImmersionNormalFrame
open ActualUnitBoundaryPolarRoom ActualUnitCapIntegerInsertion ActualUnitPolarTwistPatch
open ActualIntegerFrequencyTwistPatch

theorem unitCapCurvedTorusIncidenceTarget_holds : unitCapCurvedTorusIncidenceTarget := by
  intro X _ _ _ _ cap c theta0 beta a U E m caller L hbeta q hq
  let p : ActualUnitPolarTwistPatch.Four := centeredScale L.P.epsilon (multiPatch m q)
  have hp : p∈E.chart.source := (L.P.fit q (L.V_physical (L.rectangle_in hq))).2
  have hsecond : (polarParam theta0 beta p).2=
      beta+(L.P.epsilon : ℂ)*((multiPatch m q 1 : ℂ)+Complex.I*(multiPatch m q 3 : ℂ)) := by
    dsimp only [polarParam,Prod.snd,p]
    rw [scaled_normal_one,scaled_normal_three]
    push_cast
    ring
  rw [L.rectangle_formula q hq]
  change E.chart p∈chartUnitTorus c ↔ curvedTorusEquation beta L.P.epsilon m q
  rw [chart_torus_iff E p hp,hsecond,
    normal_circle_norm_one_iff beta hbeta L.P.epsilon (multiPatch m q 1) (multiPatch m q 3) L.P.positive]
  change (centeredScale L.P.epsilon (multiPatch m q) 2=0 ∧
    normalCircleExpression beta L.P.epsilon (multiPatch m q 1) (multiPatch m q 3)=0) ↔ _
  rw [scaled_normal_two]
  simp only [mul_eq_zero,ne_of_gt L.P.positive,false_or,normalCircleExpression,curvedTorusEquation]

end Poincare4D.ActualUnitCapCurvedTorusIncidence
#print axioms Poincare4D.ActualUnitCapCurvedTorusIncidence.unitCapCurvedTorusIncidenceTarget_holds
