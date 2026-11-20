import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.ChainCokernelElements
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.RelativeFunctoriality
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.RingTheory.Noetherian.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Algebra.EuclideanDomain.Int

/-!
# Long exact sequence of a triple for `integralRelativeHomology` (`I4CTriple`)

For any topological space `X` and subsets `A ⊆ B ⊆ X`, proves unconditionally that
`0 → C(B, A) → C(X, A) → C(X, B) → 0` is short exact, giving the exact sequence of
integral relative homology groups, the connecting isomorphism when `(X, A)` is acyclic,
and Noetherian exact-sequence closure of `Module.Finite ℤ`.
-/
noncomputable section
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicTopology ContinuousMap Set

universe u

namespace Poincare4D.H1.Handle.I4C
open DifferentialGeometry.Topology

section AlgebraFG

/-- Over `ℤ` (Noetherian), `Module.Finite ℤ` is closed under extensions in an exact sequence. -/
theorem module_finite_of_exact_int {M N P : Type*} [AddCommGroup M] [AddCommGroup N]
    [AddCommGroup P] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P) (hex : Function.Exact f g)
    (hM : Module.Finite ℤ M) (hP : Module.Finite ℤ P) : Module.Finite ℤ N := by
  rw [Module.finite_def]
  apply Submodule.fg_of_fg_map_of_fg_inf_ker g
  · have : IsNoetherian ℤ P := isNoetherian_of_isNoetherianRing_of_finite ℤ P
    exact IsNoetherian.noetherian _
  · rw [top_inf_eq, LinearMap.exact_iff.mp hex, ← Submodule.map_top]
    exact (Module.finite_def.mp hM).map f

/-- `Module.Finite ℤ` transfers across any bijective `ℤ`-linear map. -/
theorem module_finite_iff_of_bijective {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →ₗ[ℤ] N) (hf : Function.Bijective f) :
    Module.Finite ℤ M ↔ Module.Finite ℤ N := by
  let e : M ≃ₗ[ℤ] N := LinearEquiv.ofBijective f hf
  exact ⟨fun _ => Module.Finite.equiv e, fun _ => Module.Finite.equiv e.symm⟩

end AlgebraFG

section Triple

variable {X : Type u} [TopologicalSpace X] (A B : Set X) (hAB : A ⊆ B)

/-- `A` viewed as a subset of `B`. -/
def subOfSubset : Set B := {x : B | x.val ∈ A}

lemma mapsTo_subOfSubset : MapsTo (singularSubspaceInclusion B) (subOfSubset A B) A :=
  fun _ hx => hx

/-- Homeomorphism between `A` viewed inside `B` and `A` viewed inside `X`. -/
def subOfSubsetHomeomorph : (subOfSubset A B : Set B) ≃ₜ A where
  toFun x := ⟨x.val.val, x.property⟩
  invFun y := ⟨⟨y.val, hAB y.property⟩, y.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

/-- First map of the triple chain sequence: `C(B, A) → C(X, A)`. -/
def integralTripleChainF : integralRelativeChains (subOfSubset A B) ⟶ integralRelativeChains A :=
  integralRelativeChainMap (singularSubspaceInclusion B) (mapsTo_subOfSubset A B)

/-- Second map of the triple chain sequence: `C(X, A) → C(X, B)`. -/
def integralTripleChainG : integralRelativeChains A ⟶ integralRelativeChains B :=
  integralRelativeChainMap (ContinuousMap.id X) hAB

set_option backward.isDefEq.respectTransparency false in
lemma integralTripleChain_comp_zero :
    integralTripleChainF A B ≫ integralTripleChainG A B hAB = 0 := by
  have : Epi (cokernel.π (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B)))) :=
    inferInstance
  apply (cancel_epi (cokernel.π (integralSingularChainMap
    (singularSubspaceInclusion (subOfSubset A B))))).mp
  rw [comp_zero, ← Category.assoc, integralTripleChainF, integralTripleChainG,
    integralRelativeChainMap_π, Category.assoc, integralRelativeChainMap_π,
    ← Category.assoc, ← integralSingularChainMap_comp]
  have hcomp : (ContinuousMap.id X).comp (singularSubspaceInclusion B) =
      singularSubspaceInclusion B := rfl
  rw [hcomp, cokernel.condition]

/-- The triple short complex `C(B, A) → C(X, A) → C(X, B)`. -/
def integralTripleShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} ℤ) ℕ) :=
  ShortComplex.mk (integralTripleChainF A B) (integralTripleChainG A B hAB)
    (integralTripleChain_comp_zero A B hAB)

private lemma tripleF_f_injective (hAB : A ⊆ B) (n : ℕ) :
    Function.Injective ((integralTripleChainF A B).f n) := by
  apply (injective_iff_map_eq_zero ((integralTripleChainF A B).f n).hom).mpr
  intro y hy
  obtain ⟨b, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B))) n y
  have hπ : (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n
      ((integralSingularChainMap (singularSubspaceInclusion B)).f n b) = 0 := by
    have h := congrArg (fun f : integralSingularChains B ⟶ integralRelativeChains A => f.f n b)
      (integralRelativeChainMap_π (singularSubspaceInclusion B) (mapsTo_subOfSubset A B))
    exact h.symm.trans hy
  obtain ⟨a, ha⟩ := (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion A)) n _).mp hπ
  let invA : C(A, subOfSubset A B) :=
    ⟨(subOfSubsetHomeomorph A B hAB).symm, (subOfSubsetHomeomorph A B hAB).symm.continuous⟩
  let a' := (integralSingularChainMap invA).f n a
  have hba : (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B))).f n a' = b := by
    have hinj : Function.Injective ((integralSingularChainMap (singularSubspaceInclusion B)).f n) :=
      (ModuleCat.mono_iff_injective _).mp inferInstance
    apply hinj
    have hcomp : (singularSubspaceInclusion B).comp
        ((singularSubspaceInclusion (subOfSubset A B)).comp invA) =
        singularSubspaceInclusion A := rfl
    have hc : integralSingularChainMap (singularSubspaceInclusion A) =
        integralSingularChainMap invA ≫
          integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B)) ≫
          integralSingularChainMap (singularSubspaceInclusion B) := by
      rw [← hcomp, integralSingularChainMap_comp, integralSingularChainMap_comp, Category.assoc]
    have hmap : ((integralSingularChainMap (singularSubspaceInclusion B)).f n)
        (((integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B))).f n) a') =
        (integralSingularChainMap (singularSubspaceInclusion A)).f n a :=
      (congrArg (fun f : integralSingularChains A ⟶ integralSingularChains X => f.f n a) hc).symm
    exact hmap.trans ha
  rw [← hba]
  exact congrArg (fun f : integralSingularChains (subOfSubset A B) ⟶
    integralRelativeChains (subOfSubset A B) => f.f n a') (cokernel.condition _)

private lemma tripleG_f_surjective (n : ℕ) :
    Function.Surjective ((integralTripleChainG A B hAB).f n) := by
  intro z
  obtain ⟨x, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion B)) n z
  refine ⟨(cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n x, ?_⟩
  have h := integralRelativeChainMap_π (ContinuousMap.id X) hAB
  rw [integralSingularChainMap_id, Category.id_comp] at h
  exact congrArg (fun f : integralSingularChains X ⟶ integralRelativeChains B => f.f n x) h

private lemma triple_f_exact (n : ℕ) (z : (integralRelativeChains A).X n)
    (hz : (integralTripleChainG A B hAB).f n z = 0) :
    ∃ y : (integralRelativeChains (subOfSubset A B)).X n,
      (integralTripleChainF A B).f n y = z := by
  obtain ⟨x, rfl⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) n z
  have hπB : (cokernel.π (integralSingularChainMap (singularSubspaceInclusion B))).f n x = 0 := by
    have h := integralRelativeChainMap_π (ContinuousMap.id X) hAB
    rw [integralSingularChainMap_id, Category.id_comp] at h
    exact (congrArg (fun f : integralSingularChains X ⟶ integralRelativeChains B => f.f n x) h).symm.trans hz
  obtain ⟨b, hb⟩ := (chainCokernelπ_eq_zero_iff
    (integralSingularChainMap (singularSubspaceInclusion B)) n x).mp hπB
  refine ⟨(cokernel.π (integralSingularChainMap (singularSubspaceInclusion (subOfSubset A B)))).f n b, ?_⟩
  have h := congrArg (fun f : integralSingularChains B ⟶ integralRelativeChains A => f.f n b)
    (integralRelativeChainMap_π (singularSubspaceInclusion B) (mapsTo_subOfSubset A B))
  exact h.trans (congrArg (fun w => (cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))).f n w) hb)

/-- The triple chain sequence `0 → C(B, A) → C(X, A) → C(X, B) → 0` is short exact. -/
theorem integralTripleShortComplex_shortExact :
    (integralTripleShortComplex A B hAB).ShortExact := by
  apply HomologicalComplex.shortExact_of_degreewise_shortExact
  intro n
  refine { exact := ?_, mono_f := ?_, epi_g := ?_ }
  · exact (ShortComplex.moduleCat_exact_iff _).mpr (triple_f_exact A B hAB n)
  · exact (ModuleCat.mono_iff_injective _).mpr (tripleF_f_injective A B hAB n)
  · exact (ModuleCat.epi_iff_surjective _).mpr (tripleG_f_surjective A B hAB n)

/-- Connecting homomorphism `∂ : H_{n+1}(X, B) → H_n(B, A)` of the triple `(X, B, A)`. -/
def integralTripleConnecting (n : ℕ) :
    integralRelativeHomology (n + 1) B →ₗ[ℤ] integralRelativeHomology n (subOfSubset A B) :=
  ((integralTripleShortComplex_shortExact A B hAB).δ (n + 1) n (by simp)).hom

/-- Exactness at `H_{n+1}(X, B)`: `H_{n+1}(X, A) → H_{n+1}(X, B) → H_n(B, A)`. -/
theorem integralTriple_exact_right (n : ℕ) :
    Function.Exact (integralRelativeHomologyMap (n + 1) (ContinuousMap.id X) hAB)
      (integralTripleConnecting A B hAB n) :=
  (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).mp
    ((integralTripleShortComplex_shortExact A B hAB).homology_exact₃ (n + 1) n (by simp))

/-- When `H_{n+1}(X, A)` and `H_n(X, A)` vanish, `∂ : H_{n+1}(X, B) ≃ₗ[ℤ] H_n(B, A)`. -/
def integralTripleConnectingEquiv (n : ℕ)
    [Subsingleton (integralRelativeHomology (n + 1) A)]
    [Subsingleton (integralRelativeHomology n A)] :
    integralRelativeHomology (n + 1) B ≃ₗ[ℤ] integralRelativeHomology n (subOfSubset A B) :=
  ((integralTripleShortComplex_shortExact A B hAB).δIso (n + 1) n (by simp)
    (ModuleCat.isZero_of_subsingleton (integralRelativeHomology (n + 1) A))
    (ModuleCat.isZero_of_subsingleton (integralRelativeHomology n A))).toLinearEquiv

/-- If `H_{n+1}(X, A) → H_{n+1}(X, B)` is `0` and `H_n(B, A)` is trivial, then `H_{n+1}(X, B)` is trivial. -/
theorem integralTriple_subsingleton_of_zero_and_subsingleton (n : ℕ)
    (hzero : integralRelativeHomologyMap (n + 1) (ContinuousMap.id X) hAB = 0)
    (hsub : Subsingleton (integralRelativeHomology n (subOfSubset A B))) :
    Subsingleton (integralRelativeHomology (n + 1) B) := by
  have hex := integralTriple_exact_right A B hAB n
  refine ⟨fun x y => ?_⟩
  have hx : x = 0 := by
    have hδ : integralTripleConnecting A B hAB n x = 0 := hsub.allEq _ 0
    obtain ⟨w, hw⟩ := (hex x).mp hδ
    rw [hzero] at hw
    exact hw.symm
  have hy : y = 0 := by
    have hδ : integralTripleConnecting A B hAB n y = 0 := hsub.allEq _ 0
    obtain ⟨w, hw⟩ := (hex y).mp hδ
    rw [hzero] at hw
    exact hw.symm
  exact hx.trans hy.symm

end Triple
end Poincare4D.H1.Handle.I4C
