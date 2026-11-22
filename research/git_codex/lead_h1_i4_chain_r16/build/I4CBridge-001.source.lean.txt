import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeComparison
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import DifferentialGeometry.Topology.Homology.Relative.SingularExcision
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance

/-!
# Bridge from `SingularPair` interior-cover excision to `integralRelativeHomology` (`I4CBridge`)

Provides:
- `integralRelativeChainsPairIso`: natural isomorphism between `integralRelativeChains A`
  and `(SingularPair.pair (TopCat.of X) A).chainComplex SingularPair.integerCoefficients`.
- `integralRelativeHomologyMap_bijective_of_interior_cover`: interior-cover excision
  (`interior U ∪ interior V = univ`) directly for `integralRelativeHomology`.
- `integralRelativeHomologyMap_bijective_of_homotopyEquiv`: pair homotopy equivalence
  bijectivity directly for `integralRelativeHomology`.
- `integralRelativeHomology_subsingleton_of_homotopyEquiv`: vanishing of
  `integralRelativeHomology n A` when `A ↪ X` is a homotopy equivalence.
-/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set

universe u

namespace Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology

section Bridge

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

set_option backward.isDefEq.respectTransparency false in
/-- Canonical chain-complex isomorphism `integralRelativeChains A ≅ (SingularPair.pair X A).chainComplex ℤ`. -/
def integralRelativeChainsPairIso (A : Set X) :
    integralRelativeChains A ≅
      (SingularPair.pair (TopCat.of X) A).chainComplex SingularPair.integerCoefficients :=
  IsColimit.coconePointUniqueUpToIso
    (cokernelIsCokernel (integralSingularChainMap (singularSubspaceInclusion A)))
    ((SingularPair.pair (TopCat.of X) A).isColimitCokernelCoforkChainComplex
      SingularPair.integerCoefficients)

set_option backward.isDefEq.respectTransparency false in
lemma integralRelativeChainsPairIso_π (A : Set X) :
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)) ≫
      (integralRelativeChainsPairIso A).hom =
      (SingularPair.pair (TopCat.of X) A).chainComplexπ SingularPair.integerCoefficients :=
  IsColimit.comp_coconePointUniqueUpToIso_hom
    (cokernelIsCokernel (integralSingularChainMap (singularSubspaceInclusion A)))
    ((SingularPair.pair (TopCat.of X) A).isColimitCokernelCoforkChainComplex
      SingularPair.integerCoefficients) WalkingParallelPair.one

set_option backward.isDefEq.respectTransparency false in
/-- Naturality of `integralRelativeChainsPairIso` with respect to continuous pair maps. -/
lemma integralRelativeChainsPairIso_natural (f : C(X, Y)) {A : Set X} {B : Set Y}
    (hf : MapsTo f A B) :
    integralRelativeChainMap f hf ≫ (integralRelativeChainsPairIso B).hom =
      (integralRelativeChainsPairIso A).hom ≫
        SSetPair.chainComplexMap (SingularPair.pairMap (TopCat.ofHom f) hf)
          SingularPair.integerCoefficients := by
  have : Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))) := inferInstance
  apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).mp
  rw [← Category.assoc, integralRelativeChainMap_π, Category.assoc,
    integralRelativeChainsPairIso_π, ← Category.assoc, integralRelativeChainsPairIso_π]
  exact SingularPair.chainComplexMap_right_chainComplexπ
    SingularPair.integerCoefficients (SingularPair.pairMap (TopCat.ofHom f) hf)

/-- Interior-cover excision (`interior U ∪ interior V = univ`) directly for `integralRelativeHomology`. -/
theorem integralRelativeHomologyMap_bijective_of_interior_cover (U V : Set X)
    (hcover : interior U ∪ interior V = Set.univ) (n : ℕ) :
    Function.Bijective (integralRelativeHomologyMap n (singularSubspaceInclusion U)
      (show MapsTo (singularSubspaceInclusion U) {x : U | x.val ∈ V} V from fun _ hx => hx)) := by
  let hf : MapsTo (singularSubspaceInclusion U) {x : U | x.val ∈ V} V := fun _ hx => hx
  have hnat := congrArg (fun φ => HomologicalComplex.homologyMap φ n)
    (integralRelativeChainsPairIso_natural (singularSubspaceInclusion U) hf)
  simp only [HomologicalComplex.homologyMap_comp] at hnat
  have hiso₁ : IsIso (HomologicalComplex.homologyMap (integralRelativeChainsPairIso {x : U | x.val ∈ V}).hom n) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMapIso (integralRelativeChainsPairIso {x : U | x.val ∈ V}) n).hom)
  have hiso₂ : IsIso (HomologicalComplex.homologyMap (integralRelativeChainsPairIso V).hom n) :=
    inferInstanceAs (IsIso (HomologicalComplex.homologyMapIso (integralRelativeChainsPairIso V) n).hom)
  have hexc : IsIso (HomologicalComplex.homologyMap
      (SSetPair.chainComplexMap (SingularPair.pairMap (TopCat.ofHom (singularSubspaceInclusion U)) hf)
        SingularPair.integerCoefficients) n) :=
    SingularPair.excision SingularPair.integerCoefficients hcover n
  have hcompIso : IsIso (HomologicalComplex.homologyMap (integralRelativeChainMap (singularSubspaceInclusion U) hf) n ≫
      HomologicalComplex.homologyMap (integralRelativeChainsPairIso V).hom n) := by
    rw [hnat]
    exact IsIso.comp_isIso
  have hmapIso : IsIso (HomologicalComplex.homologyMap (integralRelativeChainMap (singularSubspaceInclusion U) hf) n) :=
    IsIso.of_isIso_comp_right _ (HomologicalComplex.homologyMap (integralRelativeChainsPairIso V).hom n)
  exact (ConcreteCategory.isIso_iff_bijective _).mp hmapIso

/-- Homotopy equivalence of both total space and subspace induces a bijection on `integralRelativeHomology`. -/
theorem integralRelativeHomologyMap_bijective_of_homotopyEquiv
    (f : C(X, Y)) {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (hX : ∃ e : X ≃ₕ Y, e.toFun = f)
    (hA : ∃ e : A ≃ₕ B, e.toFun = singularPairRestriction f hf) (n : ℕ) :
    Function.Bijective (integralRelativeHomologyMap n f hf) := by
  apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace f hf
  · intro k
    obtain ⟨e, rfl⟩ := hX
    exact (integralSingularHomologyHomotopyEquiv k e).bijective
  · intro k
    obtain ⟨e, he⟩ := hA
    rw [← he]
    exact (integralSingularHomologyHomotopyEquiv k e).bijective

/-- If `A ↪ X` is a homotopy equivalence, then `integralRelativeHomology n A` is trivial for all `n`. -/
theorem integralRelativeHomology_subsingleton_of_homotopyEquiv (A : Set X)
    (hA : ∃ e : A ≃ₕ X, e.toFun = singularSubspaceInclusion A) (n : ℕ) :
    Subsingleton (integralRelativeHomology n A) := by
  have hbij : ∀ k, Function.Bijective (integralSingularHomologyMap k (singularSubspaceInclusion A)) := by
    intro k
    obtain ⟨e, he⟩ := hA
    rw [← he]
    exact (integralSingularHomologyHomotopyEquiv k e).bijective
  have habsZero : integralAbsoluteToRelative n A = 0 := by
    ext x
    obtain ⟨a, rfl⟩ := (hbij n).2 x
    exact (integralRelative_exact_absolute n A _).mpr ⟨a, rfl⟩
  cases n with
  | zero =>
    have hEpi0 : Epi ((integralRelativeChainSequence A).g.f 0) :=
      (ModuleCat.epi_iff_surjective _).mpr
        (chainCokernelπ_surjective (integralSingularChainMap (singularSubspaceInclusion A)) 0)
    have hEpiH : Epi (HomologicalComplex.homologyMap (integralRelativeChainSequence A).g 0) :=
      HomologicalComplex.epi_homologyMap_of_epi_of_not_rel _ 0 (fun j => by change ¬ j + 1 = 0; omega)
    have hsurj : Function.Surjective (integralAbsoluteToRelative 0 A) :=
      (ModuleCat.epi_iff_surjective _).mp hEpiH
    refine ⟨fun x y => ?_⟩
    obtain ⟨a, rfl⟩ := hsurj x
    obtain ⟨b, rfl⟩ := hsurj y
    simp [habsZero]
  | succ k =>
    have hinj : Function.Injective (integralRelativeConnecting k A) :=
      (LinearMap.injective_iff_eq_zero_of_exact (integralRelative_exact_relative k A)).mpr habsZero
    have hconnZero : integralRelativeConnecting k A = 0 := by
      ext z
      apply (hbij k).1
      rw [LinearMap.zero_apply, map_zero]
      exact (integralRelative_exact_subspace k A _).mpr ⟨z, rfl⟩
    refine ⟨fun x y => hinj (by simp [hconnZero])⟩

end Bridge
end Poincare4D.H1.Handle.I4C
