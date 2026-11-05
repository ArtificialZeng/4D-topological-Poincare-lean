import NativeCoherentFixedGenCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeCoherentFixedGen
open DifferentialGeometry.Topology ActualSmoothMorseNormalProducts ManifoldRelativeImmersion
open NormalTubeParallelTransversality ActualTransverseSphereCornerChart
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

open DifferentialGeometry.Homology ActualNativeCoherentFamilySigns ActualNativeTubeRoleReadCoefficient
open ActualNativeTubeIntegralDegree
open ActualSphereHomologyOutwardComparison (integralCanonicalSphereClass)

open ActualOriginalTwoHandleCollapse ActualOriginalNormalTubeCollapse
open ActualOriginalTwoCoreRelativeRead ActualNativeCoherentFamilyIntegral

/-- SAME calibration supplies the entire relative finite-support formula.
The already proved whole Finsupp sum is reused through actual AR linearity;
there is no new sum theorem, finite-index premise or recalibration by vector. -/
theorem nativeCoherentFixedGenColumnSumTarget_holds : nativeCoherentFixedGenColumnSumTarget := by
  classical
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,hcal⟩ :=
    nativeCoherentFixedGenTarget_holds X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,?_⟩
  intro eY
  obtain ⟨rowCalibration,hcalunit,hcalvalue,hpoint⟩ := hcal eY
  refine ⟨rowCalibration,hcalunit,hcalvalue,hpoint,?_⟩
  intro i x a b
  let d : ℤ := ∑ j ∈ x.support,x j*columnUnit j*
    tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)
  have hv := hsum (OnePoint OpenCore) eY i x a b
  calc
    _=integralAbsoluteToRelative 2 targetPoint
        ((rowUnit i*d) • targetCanonicalSphereClass (eT i) (eY i)) :=
      congrArg (integralAbsoluteToRelative 2 targetPoint) hv
    _=(rowUnit i*d) • integralAbsoluteToRelative 2 targetPoint
        (targetCanonicalSphereClass (eT i) (eY i)) := by rw [map_zsmul]
    _=(rowUnit i*d) • (rowCalibration i • ActualAllStrataLocalTwoPair.targetGenerator) :=
      congrArg (fun z => (rowUnit i*d) • z) (hcalvalue i)
    _=((rowUnit i*d)*rowCalibration i) • ActualAllStrataLocalTwoPair.targetGenerator := by
      rw [smul_smul]
    _=((rowUnit i*rowCalibration i)*d) • ActualAllStrataLocalTwoPair.targetGenerator := by
      apply congrArg (fun z : ℤ => z • ActualAllStrataLocalTwoPair.targetGenerator)
      ring

/-- Forget only the last fixed-GEN sum, retaining SAME calibration and point law. -/
theorem native_fixed_gen_sum_forget_point :
    nativeCoherentFixedGenColumnSumTarget → nativeCoherentFixedGenTarget := by
  intro h X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,hcal⟩ :=
    h X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,?_⟩
  intro eY
  obtain ⟨rowCalibration,hcalunit,hcalvalue,hpoint,_hfixedsum⟩ := hcal eY
  exact ⟨rowCalibration,hcalunit,hcalvalue,hpoint⟩

theorem native_fixed_gen_sum_forget_column_sum :
    nativeCoherentFixedGenColumnSumTarget → nativeCoherentFamilyColumnSumTarget :=
  fun h => native_fixed_gen_forget_column_sum (native_fixed_gen_sum_forget_point h)

#print axioms nativeCoherentFixedGenColumnSumTarget_holds
#print axioms native_fixed_gen_sum_forget_point
#print axioms native_fixed_gen_sum_forget_column_sum
end Poincare4D.ActualNativeCoherentFixedGen
