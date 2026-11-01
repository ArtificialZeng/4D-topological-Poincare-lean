import NativeCoefficientCharts
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology
theorem actual_homology_coefficient_comparison : nativeHomologyCoefficientTarget := nativeHomologyCoefficientTarget_holds

theorem actual_homology_coefficient_comparison_literal :
  (∀ (X : TopCat.{0}) (A : Set X) (n : ℕ),
    HomologicalComplex.homologyMap (relativeProjection X A coeff) n ≫
      (integerRelativeIso X A n).hom =
    (integerAbsoluteIso X n).hom ≫ ModuleCat.ofHom (integralAbsoluteToRelative n A)) ∧
  (∀ (X Y : TopCat.{0}) (A : Set X) (B : Set Y) (f : X ⟶ Y) (hf : MapsTo f A B) (n : ℕ),
    relativeHomologyMap coeff f hf n ≫ (integerRelativeIso Y B n).hom =
      (integerRelativeIso X A n).hom ≫
        ModuleCat.ofHom (integralRelativeHomologyMap n f.hom hf)) ∧
  ∀ (X Y : TopCat.{0}) [T1Space X] [T1Space Y]
    (c : OpenPartialHomeomorph X Y) (p : X) (hp : p∈c.source) (n : ℕ),
    (chartLocalHomologyIso (X:=X) (Y:=Y) c p hp coeff n).hom ≫
      (integerRelativeIso Y ({c p}ᶜ : Set Y) n).hom =
    (integerRelativeIso X ({p}ᶜ : Set X) n).hom ≫
      (integralLocalHomologyOpenPartialHomeomorphIso n c p hp).hom
 := nativeHomologyCoefficientTarget_holds

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.actual_homology_coefficient_comparison
