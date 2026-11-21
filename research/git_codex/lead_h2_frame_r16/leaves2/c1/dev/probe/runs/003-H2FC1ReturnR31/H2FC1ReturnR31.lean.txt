import H2FC1BasisSupplyR3

noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace

namespace Poincare4D.H2F
open DifferentialGeometry.Topology H1.Handle.I4X

variable {X : Type} [TopologicalSpace X]

/-- A self-map homotopic to identity, fixing the relative part, whose image
outside that part is contained in one compact support. -/
def RelativeReturnR31 (A K : Set X) : Prop :=
  ∃ f : C(X,X), f.Homotopic (ContinuousMap.id X) ∧ EqOn f id A ∧ ∀ x, f x ∈ K ∪ A

/-- Excision after localizing one self-map gives simultaneous lifts of all
relative classes. The same closed support works in every degree. -/
theorem relativeMap_surjective_of_return_R31 (A K Y : Set X) (hK : IsClosed K)
    (hKY : K ⊆ interior Y) (hret : RelativeReturnR31 A K) (d : ℕ) :
    Surjective (integralRelativeHomologyMap d (singularSubspaceInclusion Y)
      (show MapsTo (singularSubspaceInclusion Y) (Subtype.val ⁻¹' A : Set Y) A from fun _ h => h)) := by
  obtain ⟨f,hhom,hfix,hsupp⟩ := hret
  have hf : MapsTo f A A := fun x hx => hfix hx ▸ hx
  have hbij : Bijective (integralRelativeHomologyMap d f hf) := by
    apply integralRelativeHomologyMap_bijective_of_absolute_and_subspace f hf
    · intro j
      rw [integralSingularHomologyMap_homotopic j hhom,integralSingularHomologyMap_id]
      exact bijective_id
    · have heq : singularPairRestriction f hf = ContinuousMap.id A := by
        ext x
        exact hfix x.property
      intro j
      rw [heq,integralSingularHomologyMap_id]
      exact bijective_id
  let B := K ∪ A
  let AB : Set B := Subtype.val ⁻¹' A
  let YB : Set B := Subtype.val ⁻¹' Y
  let AYB : Set YB := Subtype.val ⁻¹' AB
  let fb : C(X,B) := ⟨fun x => ⟨f x,hsupp x⟩,f.continuous.subtype_mk _⟩
  let hfb : MapsTo fb A AB := fun x hx => hf hx
  have cover : interior YB ∪ interior AB = univ := by
    ext x
    refine iff_true_intro ?_
    by_cases hk : x.val ∈ K
    · left
      have hopen : IsOpen (Subtype.val ⁻¹' interior Y : Set B) :=
        isOpen_interior.preimage continuous_subtype_val
      have hsub : (Subtype.val ⁻¹' interior Y : Set B) ⊆ YB := preimage_mono interior_subset
      exact interior_maximal hsub hopen (hKY hk)
    · right
      have hopen : IsOpen (Subtype.val ⁻¹' Kᶜ : Set B) :=
        hK.isOpen_compl.preimage continuous_subtype_val
      have hsub : (Subtype.val ⁻¹' Kᶜ : Set B) ⊆ AB := fun y hy => y.property.resolve_left hy
      exact interior_maximal hsub hopen hk

  let ib : C(YB,B) := singularSubspaceInclusion YB
  let hib : MapsTo ib AYB AB := fun _ h => h
  have hex := canonical_excision d AB YB cover
  let g : C(YB,Y) := ⟨fun x => ⟨x.val.val,x.property⟩,
    (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _⟩
  let hg : MapsTo g AYB (Subtype.val ⁻¹' A : Set Y) := fun _ h => h
  let i : C(B,X) := singularSubspaceInclusion B
  let hi : MapsTo i AB A := fun _ h => h
  let iy : C(Y,X) := singularSubspaceInclusion Y
  let hiy : MapsTo iy (Subtype.val ⁻¹' A : Set Y) A := fun _ h => h
  have hg_eq : iy.comp g = i.comp ib := by ext _; rfl
  have hf_eq : i.comp fb = f := by ext _; rfl
  intro a
  obtain ⟨b,hb⟩ := hbij.2 a
  obtain ⟨c,hc⟩ := hex.2 (integralRelativeHomologyMap d fb hfb b)
  refine ⟨integralRelativeHomologyMap d g hg c,?_⟩
  change integralRelativeHomologyMap d iy hiy (integralRelativeHomologyMap d g hg c) = a
  have eq : (integralRelativeHomologyMap d iy hiy).comp (integralRelativeHomologyMap d g hg) =
      (integralRelativeHomologyMap d i hi).comp (integralRelativeHomologyMap d ib hib) := by
    rw [← integralRelativeHomologyMap_comp,← integralRelativeHomologyMap_comp]
    congr 1
  rw [← LinearMap.comp_apply,eq,LinearMap.comp_apply,hc,← LinearMap.comp_apply,
    ← integralRelativeHomologyMap_comp]
  exact (show integralRelativeHomologyMap d (i.comp fb) (hi.comp hfb) b = a from hb)

end Poincare4D.H2F
