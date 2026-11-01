import SphereOutwardConventionTarget
import NativeCoefficientMain

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits Set Function Filter Topology Bundle
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology DifferentialGeometry.LocalDegree
open ActualSphereFiniteLocalDegree ActualSphereChartLocalIndex
local instance : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 3))=2+1) := ⟨by simp⟩

/-- The same canonical sphere class is primitive through actual homology isomorphisms. -/
theorem integral_canonical_sphere_primitive :
    Function.Bijective (fun k : ℤ=>k • integralCanonicalSphereClass) := by
  let H := (reducedSingularHomologySuccIso coeff (TopCat.of Sphere) 1).toLinearEquiv.trans
    (integerAbsoluteIso (TopCat.of Sphere) 2).toLinearEquiv
  let R := H.symm.toAddEquiv.trans (euclideanSphereTopReducedHomologyEquiv 2)
  have hr : R integralCanonicalSphereClass=1 := by
    change euclideanSphereTopReducedHomologyEquiv 2 (H.symm (H (euclideanSphereTopGenerator 2)))=1
    rw [H.symm_apply_apply,euclideanSphereTopReducedHomologyEquiv_generator]
  have heq : (fun k : ℤ=>k • integralCanonicalSphereClass)=R.symm := by
    funext k
    apply R.injective
    simp only [map_zsmul,hr,smul_eq_mul,mul_one,R.apply_symm_apply]
  rw [heq]
  exact R.symm.bijective

/-- Genuine centered local reading of SAME canonical global class, no orientation convention assumed. -/
theorem integral_centered_canonical_class (c : OpenPartialHomeomorph Sphere E)
    (x : Sphere) (hx : x∈c.source) :
    integralCenteredChart c x hx (integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere) integralCanonicalSphereClass)=
      sphereChartFactor c x hx • integralOriginGenerator := by
  let L := (chartLocalHomologyIso (X:=TopCat.of Sphere) (Y:=TopCat.of E) c x hx coeff 2).hom
  let T := (localTranslationHomologyIso E (c x) coeff 2).hom
  let J := (integerRelativeIso (TopCat.of E) ({0}ᶜ : Set E) 2).hom
  let K := (integerRelativeIso (TopCat.of E) ({c x}ᶜ : Set E) 2).hom
  let I := (integerRelativeIso (TopCat.of Sphere) ({x}ᶜ : Set Sphere) 2).hom
  let C := (integralLocalHomologyOpenPartialHomeomorphIso 2 c x hx).hom.hom
  let A := integralRelativeHomologyMap 2 (toContinuousMap (Homeomorph.subRight (c x)))
    (show MapsTo (Homeomorph.subRight (c x)) ({c x}ᶜ : Set E) ({0}ᶜ : Set E)
      from fun _ hz=>sub_ne_zero.mpr hz)
  have hp := congrArg (fun m=>m
    ((reducedSingularHomologySuccIso coeff (TopCat.of Sphere) 1).hom (euclideanSphereTopGenerator 2)))
    (integer_projection_homology (TopCat.of Sphere) ({x}ᶜ : Set Sphere) 2)
  change I (sphereLocalGenerator x)=
    integralAbsoluteToRelative 2 ({x}ᶜ : Set Sphere) integralCanonicalSphereClass at hp
  have hc := congrArg (fun m=>m (sphereLocalGenerator x))
    (integer_chart_homology_naturality (TopCat.of Sphere) (TopCat.of E) c x hx 2)
  change K (L (sphereLocalGenerator x))=C (I (sphereLocalGenerator x)) at hc
  have ht := congrArg (fun m=>m (L (sphereLocalGenerator x)))
    (integer_relative_homology_naturality (X:=TopCat.of E) (Y:=TopCat.of E)
      (A:=({c x}ᶜ : Set E)) (B:=({0}ᶜ : Set E))
      (TopCat.ofHom (toContinuousMap (Homeomorph.subRight (c x))))
      (fun _ hz=>sub_ne_zero.mpr hz) 2)
  change J (T (L (sphereLocalGenerator x)))=A (K (L (sphereLocalGenerator x))) at ht
  calc
    _ = A (C (I (sphereLocalGenerator x))) := congrArg (fun z=>A (C z)) hp.symm
    _ = A (K (L (sphereLocalGenerator x))) := congrArg A hc.symm
    _ = J (T (L (sphereLocalGenerator x))) := ht.symm
    _ = J (T (sphereChartFactor c x hx • euclideanLocalGeneratorAt (c x))) :=
      congrArg (fun z=>J (T z)) (sphereChartFactor_generator c x hx)
    _ = sphereChartFactor c x hx • integralOriginGenerator := by
      rw [map_zsmul]
      change J (sphereChartFactor c x hx •
        (localTranslationHomologyIso E (c x) coeff 2).hom (euclideanLocalGeneratorAt (c x)))=_
      rw [euclideanLocalGeneratorAt_translate,map_zsmul]
      rfl

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.integral_canonical_sphere_primitive
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.integral_centered_canonical_class
