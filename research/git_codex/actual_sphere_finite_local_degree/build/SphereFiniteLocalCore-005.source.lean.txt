import SpherePunctureNaturality

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Topology
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

/-- The independently defined actual local index is the coefficient of the true relative map. -/
theorem actualSphereLocalIndex_characterization (F : C(Sphere,Sphere)) (y : Sphere)
    (hZ : (sphereFibre F y).Finite) (p : sphereFibre F y) :
    fibreRelativeMap F y (finitePunctureHomologyInclusion sphereTop (sphereFibre F y)
      coeff hZ 2 p (sphereLocalGenerator p.val))=
      actualSphereLocalIndex F y hZ p • sphereLocalGenerator y :=
  (sphereLocalRead_coefficient y _).symm

/-- Genuine local-to-global theorem: decompose the actual global class, apply actual F,
and read each local coefficient. No degree or successful sign sum is a hypothesis. -/
theorem sphere_degree_eq_finsum_actual_local (F : C(Sphere,Sphere)) (y : Sphere)
    (hZ : (sphereFibre F y).Finite) :
    euclideanSphereDegree F=∑ᶠ p : sphereFibre F y,actualSphereLocalIndex F y hZ p := by
  classical
  let _ := hZ.fintype
  have hd := spherePunctureMap_finite_decomposition (sphereFibre F y) hZ
  have hm := congrArg (fun c=>fibreRelativeMap F y c) hd
  rw [finsum_eq_sum_of_fintype,map_sum,fibreRelativeMap_global] at hm
  have hsum (s : Finset (sphereFibre F y)) :
      (∑ p∈s,actualSphereLocalIndex F y hZ p) • sphereLocalGenerator y=
        ∑ p∈s,actualSphereLocalIndex F y hZ p • sphereLocalGenerator y := by
    induction s using Finset.induction_on with
    | empty => simp only [Finset.sum_empty,zero_zsmul]
    | @insert p s hp ih =>
      rw [Finset.sum_insert hp,Finset.sum_insert hp,add_zsmul,ih]
  have hs : (∑ p : sphereFibre F y,actualSphereLocalIndex F y hZ p) •
      sphereLocalGenerator y=euclideanSphereDegree F • sphereLocalGenerator y := by
    calc
      _ = ∑ p : sphereFibre F y,actualSphereLocalIndex F y hZ p •
          sphereLocalGenerator y :=
        hsum Finset.univ
      _ = ∑ p : sphereFibre F y,fibreRelativeMap F y
          (finitePunctureHomologyInclusion sphereTop (sphereFibre F y) coeff hZ 2 p
            (sphereLocalGenerator p.val)) :=
        Finset.sum_congr rfl (fun p _=>(actualSphereLocalIndex_characterization F y hZ p).symm)
      _ = _ := hm
  have hr := congrArg (sphereLocalRead y) hs
  simp only [sphereLocalRead_zsmul_generator] at hr
  rw [finsum_eq_sum_of_fintype]
  exact hr.symm

theorem sphereFiniteLocalDegreeTarget_holds : sphereFiniteLocalDegreeTarget := by
  refine ⟨spherePunctureMap_bijective,sphereLocalRead_map,sphereLocalRead_coefficient,?_⟩
  intro F y hZ
  exact ⟨actualSphereLocalIndex_characterization F y hZ,
    sphere_degree_eq_finsum_actual_local F y hZ⟩

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.sphereFiniteLocalDegreeTarget_holds
