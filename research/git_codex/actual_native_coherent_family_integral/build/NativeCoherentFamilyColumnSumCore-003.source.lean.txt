import NativeCoherentFamilyColumnSumTarget
import NativeCoherentFamilyIntegralMain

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

/-- Actual class-valued columns are combined over the TRUE Finsupp support.
The same row/column units and all previous facts are retained. The finite-sum
identities include empty support, with no index-finiteness hypothesis. -/
theorem nativeCoherentFamilyColumnSumTarget_holds : nativeCoherentFamilyColumnSumTarget := by
  classical
  intro X _ _ _ _ oX I J r s hr hs O Q T S eT eS
  obtain ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread⟩ :=
    actual_native_coherent_family_integral X oX I J r s hr hs O Q T S eT eS
  refine ⟨rowUnit,columnUnit,hrow,hcolumn,hlocal,hdegree,hread,?_⟩
  intro Y _ eY i x a b
  let G : integralSingularHomology 2 Y := targetCanonicalSphereClass (eT i) (eY i)
  let D : J → ℤ := fun j =>
    tubeIncidenceDegree (Q j) (S j) (eS j) (sliceMap (O i) (T i) a)
  let A : J → integralSingularHomology 2 Y := fun j =>
    integralSingularHomologyMap 2
      (tubeReadToTarget (O i) (T i) (eY i) (sliceMap (Q j) (S j) (b j)))
      integralCanonicalSphereClass
  have hpoint (j : J) : A j=((rowUnit i*columnUnit j)*D j) • G :=
    (hread Y eY).2 i j a (b j)
  have hsum (u : Finset J) :
      (∑ j ∈ u,x j*((rowUnit i*columnUnit j)*D j)) • G =
        ∑ j ∈ u,(x j*((rowUnit i*columnUnit j)*D j)) • G := by
    induction u using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,zero_zsmul]
    | @insert j u hj ih =>
      rw [Finset.sum_insert hj,Finset.sum_insert hj,add_zsmul,ih]
  have hcoeff : (∑ j ∈ x.support,x j*((rowUnit i*columnUnit j)*D j)) =
      rowUnit i*(∑ j ∈ x.support,x j*columnUnit j*D j) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _hj
    ring
  change (∑ j ∈ x.support,x j • A j) =
    (rowUnit i*(∑ j ∈ x.support,x j*columnUnit j*D j)) • G
  calc
    _ = ∑ j ∈ x.support,(x j*((rowUnit i*columnUnit j)*D j)) • G := by
      apply Finset.sum_congr rfl
      intro j _hj
      rw [hpoint j,smul_smul]
    _ = (∑ j ∈ x.support,x j*((rowUnit i*columnUnit j)*D j)) • G := by
      exact (hsum x.support).symm
    _ = _ := congrArg (fun k : ℤ => k • G) hcoeff

#print axioms nativeCoherentFamilyColumnSumTarget_holds
end Poincare4D.ActualNativeCoherentFamilyIntegral
