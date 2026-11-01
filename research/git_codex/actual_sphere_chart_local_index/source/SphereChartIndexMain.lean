import SphereChartIndexCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology TopologicalSpace
namespace Poincare4D.ActualSphereChartLocalIndex
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree
theorem actual_sphere_chart_local_index : sphereChartLocalIndexTarget := sphereChartLocalIndexTarget_holds

theorem actual_sphere_chart_local_index_literal :
  (∀ (x : E) (a : EuclideanPointH2 x),
    euclideanPointRead x a • euclideanLocalGeneratorAt x=a) ∧
  (∀ (c : OpenPartialHomeomorph Sphere E) (p : Sphere) (hp : p∈c.source),
    (sphereChartFactor c p hp=1 ∨ sphereChartFactor c p hp= -1) ∧
    (chartLocalHomologyIso (X:=sphereTop) (Y:=TopCat.of E) c p hp coeff 2).hom
      (sphereLocalGenerator p)=sphereChartFactor c p hp • euclideanLocalGeneratorAt (c p)) ∧
  ∀ (F : C(Sphere,Sphere)) (y : Sphere) (hZ : (sphereFibre F y).Finite)
    (p : sphereFibre F y) (c d : OpenPartialHomeomorph Sphere E)
    (hpc : p.val∈c.source) (hyd : y∈d.source),
    ∃ (U : Opens Sphere) (hpu : p.val∈U),
      (U:Set Sphere) ⊆ c.source ∧ MapsTo F U d.source ∧
      (∀ z∈U,F z=y ↔ z=p.val) ∧
      let k := c.restrOpen U U.isOpen
      let hpk : p.val∈k.source := ⟨hpc,hpu⟩
      let f := sphereCoordinateCentered F k d p.val
      ContinuousOn f k.target ∧
      ∃ hi : isolatedZero f (k p.val),
        actualSphereLocalIndex F y hZ p =
          sphereChartFactor k p.val hpk * sphereChartFactor d y hyd *
            euclideanLocalDegree f (k p.val) hi ∧
        ∀ (_hf : DifferentiableAt ℝ f (k p.val)),
          LinearMap.det (fderiv ℝ f (k p.val)).toLinearMap≠0 →
          actualSphereLocalIndex F y hZ p =
            sphereChartFactor k p.val hpk * sphereChartFactor d y hyd *
              (SignType.sign (LinearMap.det (fderiv ℝ f (k p.val)).toLinearMap) : ℤ)
 := sphereChartLocalIndexTarget_holds

end Poincare4D.ActualSphereChartLocalIndex
#print axioms Poincare4D.ActualSphereChartLocalIndex.actual_sphere_chart_local_index
