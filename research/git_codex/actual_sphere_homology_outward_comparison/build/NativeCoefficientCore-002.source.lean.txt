import NativeHomologyCoefficientTarget

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology Set Function Filter Topology
namespace Poincare4D.ActualSphereHomologyOutwardComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology

def integerRelativeChainIso (X : TopCat.{0}) (A : Set X) :
    relativeChainComplex X A coeff ≅ integralRelativeChains A :=
  relativeChainComplexCoefficientIso (X:=X) (s:=A) (R:=coeff)
    (R':=integralSingularCoefficients) integerCoefficientIso

/-- Actual coefficient naturality on the original singular chains. -/
theorem integer_chain_naturality {X Y : TopCat.{0}} (f : X ⟶ Y) :
    (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f) ≫
      (integerChainIso Y).hom =
    (integerChainIso X).hom ≫ integralSingularChainMap f.hom :=
  (singularChainComplexCoefficientIso (R:=coeff) (R':=integralSingularCoefficients)
    integerCoefficientIso).hom.naturality f

/-- Actual quotient projection commutes with the genuine coefficient equivalence. -/
theorem integer_projection_chain (X : TopCat.{0}) (A : Set X) :
    relativeProjection X A coeff ≫ (integerRelativeChainIso X A).hom =
    (integerChainIso X).hom ≫ cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)) := by
  exact cokernel.π_desc _ _ _

/-- No pair-map compatibility input: it follows on the SAME actual quotient complexes. -/
theorem integer_relative_chain_naturality {X Y : TopCat.{0}}
    {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : MapsTo f A B) :
    relativeChainMap coeff f hf ≫ (integerRelativeChainIso Y B).hom =
      (integerRelativeChainIso X A).hom ≫ integralRelativeChainMap f.hom hf := by
  let : Epi (relativeProjection X A coeff) := inferInstanceAs (Epi (cokernel.π _))
  apply (cancel_epi (relativeProjection X A coeff)).mp
  calc
    _ = (relativeProjection X A coeff ≫ relativeChainMap coeff f hf) ≫
        (integerRelativeChainIso Y B).hom := (Category.assoc _ _ _).symm
    _ = ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f) ≫
        relativeProjection Y B coeff) ≫ (integerRelativeChainIso Y B).hom :=
      congrArg (fun q=>q ≫ (integerRelativeChainIso Y B).hom) (relativeProjection_chainMap coeff f hf)
    _ = (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f) ≫
        (relativeProjection Y B coeff ≫ (integerRelativeChainIso Y B).hom) := Category.assoc _ _ _
    _ = (((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f) ≫
        ((integerChainIso Y).hom ≫ cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))) :=
      congrArg (fun q=>_ ≫ q) (integer_projection_chain Y B)
    _ = ((((singularChainComplexFunctor (ModuleCat.{0} ℤ)).obj coeff).map f) ≫
        (integerChainIso Y).hom) ≫ cokernel.π (integralSingularChainMap (singularSubspaceInclusion B)) :=
      (Category.assoc _ _ _).symm
    _ = ((integerChainIso X).hom ≫ integralSingularChainMap f.hom) ≫
        cokernel.π (integralSingularChainMap (singularSubspaceInclusion B)) :=
      congrArg (fun q=>q ≫ cokernel.π (integralSingularChainMap (singularSubspaceInclusion B)))
        (integer_chain_naturality f)
    _ = (integerChainIso X).hom ≫ (integralSingularChainMap f.hom ≫
        cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))) := Category.assoc _ _ _
    _ = (integerChainIso X).hom ≫
        (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)) ≫ integralRelativeChainMap f.hom hf) :=
      congrArg (fun q=>(integerChainIso X).hom ≫ q) (integralRelativeSequenceMap f.hom hf).comm₂₃
    _ = ((integerChainIso X).hom ≫ cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))) ≫
        integralRelativeChainMap f.hom hf := (Category.assoc _ _ _).symm
    _ = (relativeProjection X A coeff ≫ (integerRelativeChainIso X A).hom) ≫
        integralRelativeChainMap f.hom hf :=
      congrArg (fun q=>q ≫ integralRelativeChainMap f.hom hf) (integer_projection_chain X A).symm
    _ = _ := Category.assoc _ _ _

theorem integer_projection_homology (X : TopCat.{0}) (A : Set X) (n : ℕ) :
    HomologicalComplex.homologyMap (relativeProjection X A coeff) n ≫
      (integerRelativeIso X A n).hom =
    (integerAbsoluteIso X n).hom ≫ ModuleCat.ofHom (integralAbsoluteToRelative n A) := by
  change HomologicalComplex.homologyMap (relativeProjection X A coeff) n ≫
      HomologicalComplex.homologyMap (integerRelativeChainIso X A).hom n =
    HomologicalComplex.homologyMap (integerChainIso X).hom n ≫
      HomologicalComplex.homologyMap (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))) n
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,integer_projection_chain]

theorem integer_relative_homology_naturality {X Y : TopCat.{0}}
    {A : Set X} {B : Set Y} (f : X ⟶ Y) (hf : MapsTo f A B) (n : ℕ) :
    relativeHomologyMap coeff f hf n ≫ (integerRelativeIso Y B n).hom =
      (integerRelativeIso X A n).hom ≫ ModuleCat.ofHom (integralRelativeHomologyMap n f.hom hf) := by
  change HomologicalComplex.homologyMap (relativeChainMap coeff f hf) n ≫
      HomologicalComplex.homologyMap (integerRelativeChainIso Y B).hom n =
    HomologicalComplex.homologyMap (integerRelativeChainIso X A).hom n ≫
      HomologicalComplex.homologyMap (integralRelativeChainMap f.hom hf) n
  rw [←HomologicalComplex.homologyMap_comp,←HomologicalComplex.homologyMap_comp,
    integer_relative_chain_naturality]

end Poincare4D.ActualSphereHomologyOutwardComparison
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.integer_projection_homology
#print axioms Poincare4D.ActualSphereHomologyOutwardComparison.integer_relative_homology_naturality
