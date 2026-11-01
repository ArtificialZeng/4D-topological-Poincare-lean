import SphereFiniteLocalCore

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Topology
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

theorem actual_sphere_finite_local_degree : sphereFiniteLocalDegreeTarget := sphereFiniteLocalDegreeTarget_holds

theorem actual_sphere_finite_local_degree_literal :
  (∀ p : Sphere,Function.Bijective (fun a : SphereH2=>spherePunctureMap {p} a)) ∧
  (∀ (p : Sphere) (a : SphereH2),
    sphereLocalRead p (spherePunctureMap {p} a)=euclideanSphereTopReducedHomologyEquiv 2 a) ∧
  (∀ (p : Sphere) (c : PunctureH2 {p}),
    sphereLocalRead p c • sphereLocalGenerator p=c) ∧
  ∀ (F : C(Sphere,Sphere)) (y : Sphere) (hZ : (sphereFibre F y).Finite),
    (∀ p : sphereFibre F y,
      fibreRelativeMap F y (finitePunctureHomologyInclusion sphereTop (sphereFibre F y)
        coeff hZ 2 p (sphereLocalGenerator p.val))=
      actualSphereLocalIndex F y hZ p • sphereLocalGenerator y) ∧
    euclideanSphereDegree F=∑ᶠ p : sphereFibre F y,actualSphereLocalIndex F y hZ p
 := actual_sphere_finite_local_degree

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.actual_sphere_finite_local_degree
