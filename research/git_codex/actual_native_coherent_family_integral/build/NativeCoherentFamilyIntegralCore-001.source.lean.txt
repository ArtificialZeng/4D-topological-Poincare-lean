import NativeCoherentFamilyIntegralTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualNativeCoherentFamilyIntegral
open DifferentialGeometry.Topology DifferentialGeometry.Homology
open ActualSmoothMorseNormalProducts ManifoldRelativeImmersion NormalTubeParallelTransversality
open ActualWhitneyMeetingEndpointSignComparison ActualOriginalHomologicalIncidence
open ActualNativeTubeRoleSymmetry ActualSphereFiniteLocalDegree TransverseSphereIntersections
open ActualNativeCoherentFamilySigns ActualNativeTubeRoleReadCoefficient ActualNativeTubeIntegralDegree
open ActualSphereHomologyOutwardComparison (integralCanonicalSphereClass)
attribute [local instance] TopologicalSpace.Opens.instChartedSpace

/-- The SAME coherent family witnesses read actual integral classes after ANY
real target homeomorphism. Both the primitive generator and full value are
supplied by existing genuine single-tube dictionaries, not wanted inputs. -/
theorem nativeCoherentFamilyIntegralTarget_holds : nativeCoherentFamilyIntegralTarget := by
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree⟩ :=
    actual_native_coherent_family_degree X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,?_⟩
  intro Y _ eY
  refine ⟨fun i => target_canonical_sphere_primitive (eT i) (eY i),?_⟩
  intro i j a b
  have hu2 : (rowUnit i*columnUnit j)*(rowUnit i*columnUnit j)=1 := by
    rcases hrow i with hi|hi <;> rcases hcolumn j with hj|hj <;> norm_num [hi,hj]
  have hreverse : tubeIncidenceDegree (O i) (T i) (eT i) (sliceMap (Q j) (S j) b) =
      (rowUnit i*columnUnit j)*
        tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a) := by
    rw [hdegree i j a b,←mul_assoc,hu2,one_mul]
  have hv := tube_read_target_full_value (O i) (T i) (eT i) (eY i)
    (sliceMap (Q j) (S j) b)
  rw [hreverse] at hv
  exact hv

#print axioms nativeCoherentFamilyIntegralTarget_holds
end Poincare4D.ActualNativeCoherentFamilyIntegral
