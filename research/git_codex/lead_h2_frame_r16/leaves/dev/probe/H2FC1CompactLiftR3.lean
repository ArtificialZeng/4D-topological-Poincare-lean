import H2FStatementsR3
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.CompactSupport
import DifferentialGeometry.External.CanonicalTopology.Topology.Homology.SubspaceCarriers

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace
open CategoryTheory CategoryTheory.Limits
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H2F

open DifferentialGeometry.Topology

section Relative

variable {X : Type} [TopologicalSpace X]
variable (A : Set X)

private abbrev π (A : Set X) : integralSingularChains X ⟶ integralRelativeChains A :=
  cokernel.π (integralSingularChainMap (singularSubspaceInclusion A))

/-- The same relative class lifts to every subspace containing a compact
carrier of one absolute chain representing its relative cycle. This is
a statement about the original singular inclusion, including its
relative boundary, and uses no excision assumption. -/
theorem relative_H3_compact_lift_R3 (a : integralRelativeHomology 3 A) :
    ∃ K : Set X, IsCompact K ∧
      ∀ B : Set X, K ⊆ B →
        ∃ b : integralRelativeHomology 3 (subspaceIntersection A B),
          integralRelativeHomologyMap 3 (singularSubspaceInclusion B)
            (show MapsTo (singularSubspaceInclusion B) (subspaceIntersection A B) A
              from fun _ hx => hx) b = a := by
  obtain ⟨z,hz⟩ := moduleHomologyClass_surjective ((integralRelativeChains A).sc 3) a
  obtain ⟨c,hc⟩ := chainCokernelπ_surjective
    (integralSingularChainMap (singularSubspaceInclusion A)) 3 z.val
  have hcπ : (π A).f 3 c = z.val := hc
  have hdc : (integralSingularChains X).d 3 2 c ∈ integralSingularChainsIn 2 A := by
    rw [integralSingularChainsIn_eq_range]
    apply (chainCokernelπ_eq_zero_iff _ 2 _).mp
    change (π A).f 2 ((integralSingularChains X).d 3 2 c) = 0
    have H := congrArg (fun g : (integralSingularChains X).X 3 ⟶
      (integralRelativeChains A).X 2 => g c) ((π A).comm 3 2)
    change (integralRelativeChains A).d 3 2 ((π A).f 3 c) =
      (π A).f 2 ((integralSingularChains X).d 3 2 c) at H
    rw [← H,hcπ]
    have h := z.property
    change (integralRelativeChains A).d 3 ((ComplexShape.down ℕ).next 3) z.val = 0 at h
    rwa [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)] at h
  obtain ⟨K,hK,_,hCarrier⟩ := exists_compact_carrier_integral_singular_chain 3 univ c
    (by rw [integralSingularChainsIn_univ]; trivial)
  refine ⟨K,hK,?_⟩
  intro B hKB
  have hB : c ∈ integralSingularChainsIn 3 B :=
    integralSingularChainsIn_mono 3 hKB hCarrier
  let cB := integralSingularChainRestriction 3 B ⟨c,hB⟩
  have hInclude :
      (integralSingularChainMap (singularSubspaceInclusion B)).f 3 cB = c :=
    integralSingularChainRestriction_inclusion 3 B _
  let AB := subspaceIntersection A B
  have hdcB : (integralSingularChains B).d 3 2 cB ∈ integralSingularChainsIn 2 AB := by
    apply (integralSingularChainsIn_subspace_iff 2 A B _).mpr
    rw [integralSingularChainMap_boundary,hInclude]
    exact hdc
  have hδπ : (π AB).f 2 ((integralSingularChains B).d 3 2 cB) = 0 := by
    apply (chainCokernelπ_eq_zero_iff _ 2 _).mpr
    rw [integralSingularChainsIn_eq_range] at hdcB
    exact hdcB
  let w : LinearMap.ker ((integralRelativeChains AB).sc 3).g.hom :=
    ⟨(π AB).f 3 cB,by
      change (integralRelativeChains AB).d 3 ((ComplexShape.down ℕ).next 3) ((π AB).f 3 cB) = 0
      rw [(ComplexShape.down ℕ).next_eq' (show (ComplexShape.down ℕ).Rel 3 2 from rfl)]
      have h := congrArg (fun f : (integralSingularChains B).X 3 ⟶
        (integralRelativeChains AB).X 2 => f cB) ((π AB).comm 3 2)
      exact h.trans hδπ⟩
  let hf : MapsTo (singularSubspaceInclusion B) AB A := fun _ hx => hx
  let ρ := integralRelativeChainMap (singularSubspaceInclusion B) hf
  let φ := (HomologicalComplex.shortComplexFunctor (ModuleCat ℤ) (ComplexShape.down ℕ) 3).map ρ
  refine ⟨moduleHomologyClass ((integralRelativeChains AB).sc 3) w,?_⟩
  change ShortComplex.homologyMap φ
    (moduleHomologyClass ((integralRelativeChains AB).sc 3) w) = a
  rw [moduleHomologyClass_map]
  have hwz : moduleCycleMap φ w = z := by
    apply Subtype.ext
    change ρ.f 3 ((π AB).f 3 cB) = z.val
    have h := congrArg (fun f : integralSingularChains B ⟶ integralRelativeChains A =>
      f.f 3 cB) (integralRelativeChainMap_π (singularSubspaceInclusion B) hf)
    change ρ.f 3 ((π AB).f 3 cB) =
      (π A).f 3 ((integralSingularChainMap (singularSubspaceInclusion B)).f 3 cB) at h
    exact h.trans (by rw [hInclude,hcπ])
  rw [hwz]
  exact hz

/-- NON-VACUOUS specialization of the supporting chain argument on a
literal inclusion in the real line, with compact carrier in its target. -/
theorem relative_H3_compact_lift_real_R3 (a : integralRelativeHomology 3 ({0} : Set ℝ)) :
    ∃ K : Set ℝ, IsCompact K ∧
      ∀ B : Set ℝ, K ⊆ B →
        ∃ b : integralRelativeHomology 3 (subspaceIntersection {0} B),
          integralRelativeHomologyMap 3 (singularSubspaceInclusion B)
            (show MapsTo (singularSubspaceInclusion B) (subspaceIntersection {0} B) {0}
              from fun _ hx => hx) b = a :=
  relative_H3_compact_lift_R3 {0} a

end Relative
end Poincare4D.H2F
