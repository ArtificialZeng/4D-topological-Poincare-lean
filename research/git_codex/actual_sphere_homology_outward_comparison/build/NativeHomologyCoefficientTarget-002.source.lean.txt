import OriginalBandFiniteChartMain
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ManifoldFundamentalClass

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology
abbrev coeff := ModuleCat.of ℤ ℤ

/-- The genuine coefficient equivalence lifts the SAME integer, not a local sign. -/
def integerCoefficientIso : coeff ≅ integralSingularCoefficients :=
  (ULift.moduleEquiv : ULift ℤ ≃ₗ[ℤ] ℤ).symm.toModuleIso

def integerChainIso (X : TopCat.{0}) :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).obj X) ≅ integralSingularChains X :=
  (singularChainComplexCoefficientIso (R:=coeff) (R':=integralSingularCoefficients)
    integerCoefficientIso).app X

def integerAbsoluteIso (X : TopCat.{0}) (n : ℕ) :
    (((singularHomologyFunctor (ModuleCat.{0} ℤ) n).obj coeff).obj X) ≅
      integralSingularHomology n X :=
  (HomologicalComplex.homologyFunctor (ModuleCat.{0} ℤ) (ComplexShape.down ℕ) n).mapIso
    (integerChainIso X)

def integerRelativeIso (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    relativeHomology X A coeff n ≅ integralRelativeHomology n A :=
  relativeHomologyCoefficientIso (X:=X) (s:=A) (R:=coeff)
    (R':=integralSingularCoefficients) integerCoefficientIso n

/-- SAME actual chain complexes/pairs/maps, including the entire real local-chart map.
No successful coefficient or chart naturality is an input. -/
def nativeHomologyCoefficientTarget : Prop :=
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

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.nativeHomologyCoefficientTarget
