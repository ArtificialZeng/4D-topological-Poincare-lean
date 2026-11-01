import SphereFiniteLocalTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Topology AlgebraicTopology
namespace Poincare4D.ActualSphereFiniteLocalDegree
open DifferentialGeometry.Homology DifferentialGeometry.LocalDegree

/-- The actual quotient-projection map is an isomorphism: BOTH adjacent
homology groups of the actual punctured sphere vanish by genuine contractibility. -/
theorem sphere_projection_isIso (p : Sphere) :
    IsIso (_root_.HomologicalComplex.homologyMap
      (relativeProjection sphereTop ({p}ᶜ : Set Sphere) coeff) 2) := by
  let _ : ContractibleSpace ({p}ᶜ : Set Sphere) := contractibleSpace_poleComplement p
  let U : TopCat.{0} := TopCat.of ({p}ᶜ : Set Sphere)
  have hz₂ : IsZero ((TopCat.toSSet.obj U).homology coeff 2) :=
    (isZero_reducedSingularHomology_of_contractible coeff (TopCat.of ({p}ᶜ : Set Sphere)) 2).of_iso
      (reducedSingularHomologySuccIso coeff (TopCat.of ({p}ᶜ : Set Sphere)) 1).symm
  have hz₁ : IsZero ((TopCat.toSSet.obj U).homology coeff 1) :=
    (isZero_reducedSingularHomology_of_contractible coeff (TopCat.of ({p}ᶜ : Set Sphere)) 1).of_iso
      (reducedSingularHomologySuccIso coeff (TopCat.of ({p}ᶜ : Set Sphere)) 0).symm
  let _ : Mono (_root_.HomologicalComplex.homologyMap
      (relativeProjection sphereTop ({p}ᶜ : Set Sphere) coeff) 2) :=
    ((relativeShortExact sphereTop ({p}ᶜ : Set Sphere) coeff).homology_exact₂ 2).mono_g
      (hz₂.eq_of_src _ _)
  let _ : Epi (_root_.HomologicalComplex.homologyMap
      (relativeProjection sphereTop ({p}ᶜ : Set Sphere) coeff) 2) :=
    ((relativeShortExact sphereTop ({p}ᶜ : Set Sphere) coeff).homology_exact₃ 2 1 (by rfl)).epi_f
      (hz₁.eq_of_tgt _ _)
  exact isIso_of_mono_of_epi _

/-- Canonical actual global-to-local map, with no supplied favourable generator or isomorphism. -/
theorem spherePunctureMap_bijective (p : Sphere) :
    Function.Bijective (fun a : SphereH2=>spherePunctureMap {p} a) := by
  let _ := sphere_projection_isIso p
  have hi : IsIso (spherePunctureMap {p}) := by
    unfold spherePunctureMap
    infer_instance
  let _ := hi
  exact (asIso (spherePunctureMap {p})).toLinearEquiv.bijective

theorem sphereLocalRead_map (p : Sphere) (a : SphereH2) :
    sphereLocalRead p (spherePunctureMap {p} a)=euclideanSphereTopReducedHomologyEquiv 2 a := by
  exact congrArg (euclideanSphereTopReducedHomologyEquiv 2)
    (Function.leftInverse_invFun (spherePunctureMap_bijective p).injective a)

/-- Every genuine local class has exactly the coefficient read by the ACTUAL inverse map. -/
theorem sphereLocalRead_coefficient (p : Sphere) (c : PunctureH2 {p}) :
    sphereLocalRead p c • sphereLocalGenerator p=c := by
  let a := Function.invFun (fun a : SphereH2=>spherePunctureMap {p} a) c
  have ha : spherePunctureMap {p} a=c :=
    Function.rightInverse_invFun (spherePunctureMap_bijective p).surjective c
  change euclideanSphereTopReducedHomologyEquiv 2 a •
    spherePunctureMap {p} (euclideanSphereTopGenerator 2)=c
  calc
    _ = spherePunctureMap {p}
        (euclideanSphereTopReducedHomologyEquiv 2 a • euclideanSphereTopGenerator 2) := by
      rw [map_zsmul]
    _ = spherePunctureMap {p} a := congrArg (fun z=>spherePunctureMap {p} z)
      (euclideanSphereTopReducedHomologyEquiv_smul_generator 2 a)
    _ = c := ha

theorem sphereLocalRead_zsmul_generator (p : Sphere) (m : ℤ) :
    sphereLocalRead p (m • sphereLocalGenerator p)=m := by
  change sphereLocalRead p (m • spherePunctureMap {p} (euclideanSphereTopGenerator 2))=m
  simpa only [map_zsmul,euclideanSphereTopReducedHomologyEquiv_generator,smul_eq_mul,mul_one]
    using sphereLocalRead_map p (m • euclideanSphereTopGenerator 2)

end Poincare4D.ActualSphereFiniteLocalDegree
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.spherePunctureMap_bijective
#print axioms Poincare4D.ActualSphereFiniteLocalDegree.sphereLocalRead_coefficient
