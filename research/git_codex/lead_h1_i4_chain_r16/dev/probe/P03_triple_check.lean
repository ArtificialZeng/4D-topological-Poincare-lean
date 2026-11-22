import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Noetherian.Basic

noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set

universe u

section Triple

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)

open DifferentialGeometry.Topology

/-- `A` viewed as a subspace of `B`. -/
def subOfSubset : Set B := {x : B | x.val ∈ A}

lemma mapsTo_subOfSubset : MapsTo (singularSubspaceInclusion B) (subOfSubset A B) A :=
  fun _ hx => hx

/-- The triple chain sequence `C(B, A) → C(X, A) → C(X, B)`. -/
def tripleF : integralRelativeChains (subOfSubset A B) ⟶ integralRelativeChains A :=
  integralRelativeChainMap (singularSubspaceInclusion B) (mapsTo_subOfSubset A B)

def tripleG : integralRelativeChains A ⟶ integralRelativeChains B :=
  integralRelativeChainMap (ContinuousMap.id X) hAB

lemma tripleF_comp_tripleG : tripleF A B hAB ≫ tripleG A B hAB = 0 := by
  have hepi : Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B)))) :=
    inferInstance
  apply (cancel_epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B))))).mp
  rw [comp_zero, ← Category.assoc, integralRelativeChainMap_π, Category.assoc,
    integralRelativeChainMap_π, ← Category.assoc, ← integralSingularChainMap_comp]
  have hcomp : (ContinuousMap.id X).comp (singularSubspaceInclusion B) = singularSubspaceInclusion B := rfl
  rw [hcomp, cokernel.condition]

#check @tripleF_comp_tripleG
#check @ShortComplex.ShortExact.mk
#check @Module.Finite.of_surjective
#check @Submodule.fg_of_fg_map_of_fg_inf_ker

end Triple
