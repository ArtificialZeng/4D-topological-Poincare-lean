import SphereChartLocalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree

theorem euclideanPointRead_generator (x : E) :
    euclideanPointRead x (euclideanLocalGeneratorAt x)=1 := by
  let s := localEuclideanSphereHomologyIso coeff 2 1
  change euclideanSphereTopReducedHomologyEquiv 1
    (s.hom ((localTranslationHomologyIso E x coeff 2).hom (euclideanLocalGeneratorAt x)))=1
  rw [euclideanLocalGeneratorAt_translate]
  have he : s.hom (s.inv (euclideanSphereTopGenerator 1))=euclideanSphereTopGenerator 1 :=
    s.toLinearEquiv.apply_symm_apply _
  change euclideanSphereTopReducedHomologyEquiv 1
    (s.hom (s.inv (euclideanSphereTopGenerator 1)))=1
  rw [he,euclideanSphereTopReducedHomologyEquiv_generator]

theorem euclideanPointRead_coefficient (x : E) (a : EuclideanPointH2 x) :
    euclideanPointRead x a • euclideanLocalGeneratorAt x=a := by
  apply (euclideanPointRead x).injective
  rw [map_zsmul,euclideanPointRead_generator]
  exact mul_one _

theorem sphereChartFactor_generator (c : OpenPartialHomeomorph Sphere E) (p : Sphere)
    (hp : p∈c.source) :
    (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
      (sphereLocalGenerator p)=sphereChartFactor c p hp • euclideanLocalGeneratorAt (c p) :=
  (euclideanPointRead_coefficient (c p) _).symm

/-- Unit comes from genuine chart/local generators and their actual bijections, not a chosen sign. -/
theorem sphereChartFactor_unit (c : OpenPartialHomeomorph Sphere E) (p : Sphere)
    (hp : p∈c.source) : sphereChartFactor c p hp=1 ∨ sphereChartFactor c p hp= -1 := by
  obtain ⟨a,ha⟩ := (sphereChartRead c p hp).surjective 1
  have h := congrArg (sphereChartRead c p hp) (sphereLocalRead_coefficient p a)
  have hm : sphereLocalRead p a * sphereChartFactor c p hp=1 := by
    simpa only [map_zsmul,smul_eq_mul,ha,sphereChartFactor] using h
  apply Int.isUnit_iff.mp
  apply isUnit_iff_dvd_one.mpr
  exact ⟨sphereLocalRead p a,by simpa only [mul_comm] using hm.symm⟩

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor_unit
#print axioms Poincare4D.ActualSphereChartLocalIndex.sphereChartFactor_generator
