import NativePrimitiveCalibration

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

/-- The old units and complete old body are retained. Two actual primitive
producers supply the separate row calibration after eY and before all columns. -/
theorem nativeCoherentFixedGenTarget_holds : nativeCoherentFixedGenTarget := by
  classical
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum⟩ :=
    actual_native_coherent_family_column_sum X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,?_⟩
  intro eY
  choose rowCalibration hcalunit hcalvalue using
    fun i : I => actual_row_calibration (eT i) (eY i)
  refine ⟨rowCalibration,hcalunit,hcalvalue,?_⟩
  intro i j a b
  let D : ℤ := tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)
  let k : ℤ := (rowUnit i*columnUnit j)*D
  have hv := (hread (OnePoint OpenCore) eY).2 i j a b
  calc
    _=integralAbsoluteToRelative 2 targetPoint
        (k • targetCanonicalSphereClass (eT i) (eY i)) :=
      congrArg (integralAbsoluteToRelative 2 targetPoint) hv
    _=k • integralAbsoluteToRelative 2 targetPoint
        (targetCanonicalSphereClass (eT i) (eY i)) := by rw [map_zsmul]
    _=k • (rowCalibration i • ActualAllStrataLocalTwoPair.targetGenerator) :=
      congrArg (fun z => k • z) (hcalvalue i)
    _=(k*rowCalibration i) • ActualAllStrataLocalTwoPair.targetGenerator := by rw [smul_smul]
    _=(((rowUnit i*rowCalibration i)*columnUnit j)*D) •
        ActualAllStrataLocalTwoPair.targetGenerator := by
      apply congrArg (fun z : ℤ => z • ActualAllStrataLocalTwoPair.targetGenerator)
      dsimp [k]
      ring

/-- Remove only calibration additions: SAME old row/column witnesses and
ENTIRE previous local/global/ANY-target/Finsupp body are returned. -/
theorem native_fixed_gen_forget_column_sum :
    nativeCoherentFixedGenTarget → nativeCoherentFamilyColumnSumTarget := by
  intro h X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum,_hcal⟩ :=
    h X oX I J r s hr hs O Q T S eT eS
  exact ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,hsum⟩

#print axioms nativeCoherentFixedGenTarget_holds
#print axioms native_fixed_gen_forget_column_sum
end Poincare4D.ActualNativeCoherentFixedGen
