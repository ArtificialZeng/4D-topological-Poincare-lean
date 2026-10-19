/-
Copyright (c) 2026 DifferentialGeometry contributors. All rights reserved.
Released under Apache 2.0 license as described in the reference LICENSE.
Adapted from Topology/Homology/IntegralReducedCoefficientBridge.lean,
restricted to its actual coefficient and reduced-homology naturality bridge.
-/
import DifferentialGeometry.Topology.Homology.Reduced.Comparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.Integral

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology
namespace Poincare4D.CircleHomologyWinding.HomologyComparison
open DifferentialGeometry.Homology DifferentialGeometry.Topology
def integralSingularCoefficientsIso : integralSingularCoefficients ≅ ModuleCat.of ℤ ℤ :=
  (ULift.moduleEquiv (M := ℤ)).toModuleIso

def integralSingularChainsCoeffIso (X : Type) [TopologicalSpace X] :
    (TopCat.toSSet.obj (TopCat.of X)).chainComplex integralSingularCoefficients ≅
      (TopCat.toSSet.obj (TopCat.of X)).chainComplex (ModuleCat.of ℤ ℤ) :=
  ((SSet.chainComplexFunctor (ModuleCat ℤ)).mapIso integralSingularCoefficientsIso).app
    (TopCat.toSSet.obj (TopCat.of X))

theorem integralSingularChainsCoeffIso_naturality {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (integralSingularChainsCoeffIso X).hom ≫
        SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ) =
      SSet.chainComplexMap (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients ≫
        (integralSingularChainsCoeffIso Y).hom :=
  (((SSet.chainComplexFunctor (ModuleCat ℤ)).mapIso integralSingularCoefficientsIso).hom.naturality
    (TopCat.toSSet.map (TopCat.ofHom f))).symm

def integralSingularHomologyCoeffIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology n X ≅
      (TopCat.toSSet.obj (TopCat.of X)).homology (ModuleCat.of ℤ ℤ) n :=
  HomologicalComplex.homologyMapIso (integralSingularChainsCoeffIso X) n

theorem integralSingularHomologyCoeffIso_hom (n : ℕ) (X : Type) [TopologicalSpace X] :
    (integralSingularHomologyCoeffIso n X).hom =
      HomologicalComplex.homologyMap (integralSingularChainsCoeffIso X).hom n :=
  HomologicalComplex.homologyMapIso_hom _ n

theorem integralSingularHomologyMap_eq_homologyMap (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : integralSingularHomology n X) :
    (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients) n) c =
      integralSingularHomologyMap n f c :=
  rfl

theorem integralSingularHomologyCoeffIso_hom_naturality (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) :
    (integralSingularHomologyCoeffIso n X).hom ≫
        (HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) n) =
      (HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) integralSingularCoefficients) n) ≫
        (integralSingularHomologyCoeffIso n Y).hom := by
  have h := congrArg (fun k => HomologicalComplex.homologyMap k n)
    (integralSingularChainsCoeffIso_naturality f)
  rw [HomologicalComplex.homologyMap_comp, HomologicalComplex.homologyMap_comp] at h
  rw [integralSingularHomologyCoeffIso_hom, integralSingularHomologyCoeffIso_hom]
  exact h

theorem integralSingularHomologyCoeffIso_naturality (n : ℕ) {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (f : C(X, Y)) (c : integralSingularHomology n X) :
    (integralSingularHomologyCoeffIso n Y).hom (integralSingularHomologyMap n f c) =
      (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) n)
        ((integralSingularHomologyCoeffIso n X).hom c) := by
  have h := congrArg (fun k => k c) (integralSingularHomologyCoeffIso_hom_naturality n f)
  simp only [ModuleCat.comp_apply] at h
  rw [integralSingularHomologyCoeffIso_hom]
  rw [← integralSingularHomologyMap_eq_homologyMap n f c]
  exact h.symm

def integralReducedSingularHomologyIso (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology (n + 1) X ≅
      reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of X) (n + 1) :=
  integralSingularHomologyCoeffIso (n + 1) X ≪≫
    (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of X) n).symm

def integralReducedSingularHomologyEquiv (n : ℕ) (X : Type) [TopologicalSpace X] :
    integralSingularHomology (n + 1) X ≃ₗ[ℤ]
      reducedSingularHomology (ModuleCat.of ℤ ℤ) (TopCat.of X) (n + 1) :=
  (integralReducedSingularHomologyIso n X).toLinearEquiv

theorem integralReducedSingularHomologyEquiv_naturality (n : ℕ) {X Y : Type}
    [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y))
    (c : integralSingularHomology (n + 1) X) :
    reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) (n + 1)
        (integralReducedSingularHomologyEquiv n X c) =
      integralReducedSingularHomologyEquiv n Y (integralSingularHomologyMap (n + 1) f c) := by
  have h1 : reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) (n + 1)
      ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of X) n).inv
        ((integralSingularHomologyCoeffIso (n + 1) X).hom c)) =
      (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ) (TopCat.of Y) n).inv
        ((HomologicalComplex.homologyMap (SSet.chainComplexMap
          (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) (n + 1))
            ((integralSingularHomologyCoeffIso (n + 1) X).hom c)) := by
    have h := congrArg (fun k => k ((reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
      (TopCat.of X) n).inv ((integralSingularHomologyCoeffIso (n + 1) X).hom c)))
      (reducedSingularHomologySuccIso_naturality (ModuleCat.of ℤ ℤ) (TopCat.ofHom f) n)
    simp only [ModuleCat.comp_apply] at h
    rw [Iso.inv_hom_id_apply] at h
    have h2 := congrArg (fun z => (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
      (TopCat.of Y) n).inv z) h
    simpa only [Iso.hom_inv_id_apply] using h2
  have h2 : (HomologicalComplex.homologyMap (SSet.chainComplexMap
        (TopCat.toSSet.map (TopCat.ofHom f)) (ModuleCat.of ℤ ℤ)) (n + 1))
          ((integralSingularHomologyCoeffIso (n + 1) X).hom c) =
      (integralSingularHomologyCoeffIso (n + 1) Y).hom
        (integralSingularHomologyMap (n + 1) f c) :=
    (integralSingularHomologyCoeffIso_naturality (n + 1) f c).symm
  exact h1.trans (congrArg (fun z => (reducedSingularHomologySuccIso (ModuleCat.of ℤ ℤ)
    (TopCat.of Y) n).inv z) h2)


end Poincare4D.CircleHomologyWinding.HomologyComparison
