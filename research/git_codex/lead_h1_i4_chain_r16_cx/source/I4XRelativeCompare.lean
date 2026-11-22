import I4XCoreQuotient
import DifferentialGeometry.Topology.Homology.Relative.HomotopyInvariance

noncomputable section
set_option autoImplicit false
open Set Function Topology CategoryTheory CategoryTheory.Limits HomologicalComplex
namespace Poincare4D.H1.Handle.I4X
open DifferentialGeometry.Topology

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

private abbrev coeff : ModuleCat.{0} ℤ := integralSingularCoefficients

private def canonicalPairChainIso (A : Set X) :
    integralRelativeChains A ≅ (SingularPair.pair (TopCat.of X) A).chainComplex coeff :=
  IsColimit.coconePointUniqueUpToIso (cokernelIsCokernel _)
    ((SingularPair.pair (TopCat.of X) A).isColimitCokernelCoforkChainComplex coeff)

@[reassoc]
private theorem canonicalPairChainIso_π (A : Set X) :
    cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)) ≫
        (canonicalPairChainIso A).hom =
      (SingularPair.pair (TopCat.of X) A).chainComplexπ coeff :=
  IsColimit.comp_coconePointUniqueUpToIso_hom (cokernelIsCokernel _)
    ((SingularPair.pair (TopCat.of X) A).isColimitCokernelCoforkChainComplex coeff)
    WalkingParallelPair.one

set_option backward.isDefEq.respectTransparency false in
theorem canonicalRelative_bijective_of_singularPair (k : ℕ) (f : C(X, Y))
    {A : Set X} {B : Set Y} (hf : MapsTo f A B)
    (hg : IsIso (SingularPair.relativeHomologyMap coeff (TopCat.ofHom f) hf k)) :
    Bijective (integralRelativeHomologyMap k f hf) := by
  let g := SingularPair.pairMap (TopCat.ofHom f) hf
  have hchain : integralRelativeChainMap f hf ≫ (canonicalPairChainIso B).hom =
      (canonicalPairChainIso A).hom ≫ SSetPair.chainComplexMap g coeff := by
    apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A)))).mp
    let πA := cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))
    let πB := cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))
    let α := (canonicalPairChainIso A).hom
    let β := (canonicalPairChainIso B).hom
    let q := integralRelativeChainMap f hf
    let p := SSetPair.chainComplexMap g coeff
    change πA ≫ (q ≫ β) = πA ≫ (α ≫ p)
    calc
      _ = (πA ≫ q) ≫ β := (Category.assoc ..).symm
      _ = (integralSingularChainMap f ≫ πB) ≫ β :=
        congrArg (fun k => k ≫ β) (integralRelativeChainMap_π f hf)
      _ = integralSingularChainMap f ≫ (πB ≫ β) := Category.assoc ..
      _ = integralSingularChainMap f ≫ (SingularPair.pair (TopCat.of Y) B).chainComplexπ coeff :=
        congrArg (fun k => integralSingularChainMap f ≫ k) (canonicalPairChainIso_π B)
      _ = (SingularPair.pair (TopCat.of X) A).chainComplexπ coeff ≫ p :=
        SingularPair.chainComplexMap_right_chainComplexπ coeff g
      _ = (πA ≫ α) ≫ p :=
        congrArg (fun k => k ≫ p) (canonicalPairChainIso_π A).symm
      _ = _ := Category.assoc ..
  let eA := homologyMapIso (canonicalPairChainIso A) k
  let eB := homologyMapIso (canonicalPairChainIso B) k
  have hh := congrArg (fun p => homologyMap p k) hchain
  simp only [homologyMap_comp] at hh
  change homologyMap (integralRelativeChainMap f hf) k ≫ eB.hom =
    eA.hom ≫ SingularPair.relativeHomologyMap coeff (TopCat.ofHom f) hf k at hh
  have eq : homologyMap (integralRelativeChainMap f hf) k =
      eA.hom ≫ SingularPair.relativeHomologyMap coeff (TopCat.ofHom f) hf k ≫ eB.inv := by
    rw [← cancel_mono eB.hom, hh]
    simp
  have : IsIso (homologyMap (integralRelativeChainMap f hf) k) := by
    rw [eq]
    infer_instance
  exact (asIso (homologyMap (integralRelativeChainMap f hf) k)).toLinearEquiv.bijective

theorem canonical_excision (k : ℕ) (A B : Set X)
    (h : interior B ∪ interior A = univ) :
    Bijective (integralRelativeHomologyMap k (singularSubspaceInclusion B)
      (show MapsTo (singularSubspaceInclusion B) (Subtype.val ⁻¹' A) A from fun _ hx => hx)) :=
  canonicalRelative_bijective_of_singularPair k _ _
    (SingularPair.excision coeff h k)

theorem enlargeMap_bijective_of_inclusion_homotopyEquiv (k : ℕ) {A B : Set X}
    (h : isHomotopyEquivInclusion A B) :
    Bijective (enlargeMap k h.subset) := by
  let hf : MapsTo (ContinuousMap.id X) A B := h.subset
  change Bijective (integralRelativeHomologyMap k (ContinuousMap.id X) hf)
  obtain ⟨e, he⟩ := h
  have hs : SingularPair.restr (TopCat.ofHom (ContinuousMap.id X)) hf =
      TopCat.ofHom e.toFun := by
    apply TopCat.hom_ext
    apply ContinuousMap.ext
    intro x
    exact Subtype.ext (he x).symm
  apply canonicalRelative_bijective_of_singularPair
  apply SingularPair.isIso_relativeHomologyMap_of_isIso_singularHomologyMap
  · intro n
    rw [hs]
    exact SingularPair.isIso_singularHomologyMap_of_homotopyEquiv coeff e n
  · intro n
    exact SingularPair.isIso_singularHomologyMap_of_homotopyEquiv coeff (.refl X) n

end Poincare4D.H1.Handle.I4X
