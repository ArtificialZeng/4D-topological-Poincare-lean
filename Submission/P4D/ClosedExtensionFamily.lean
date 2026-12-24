import Submission.P4D.Port436
import Submission.P4D.DifferentialGeometry.Topology.Homeomorph.ExtensionByIdentity
import Mathlib.Topology.Constructions.SumProd

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-! Jointly continuous identity extension across a fixed closed carrier.
This is the parameter-family gluing step used after an actual handle isotopy
has been converted into self-homeomorphisms of its unchanged source. -/

noncomputable section
set_option autoImplicit false

namespace EdwardsKirbyFiniteGluing

open Set Topology
open DifferentialGeometry.Topology

variable {T X Y : Type*} [TopologicalSpace T] [TopologicalSpace X]
  [TopologicalSpace Y]

theorem continuous_extendHomeomorphClosed_family {C : Set X} (hC : IsClosed C)
    (e : T → C ≃ₜ C)
    (hfix : ∀ t (x : C), (x : X) ∈ frontier C → e t x = x)
    (he : Continuous (fun p : T × C => e p.1 p.2)) :
    Continuous (fun p : T × X => extendHomeomorphClosed hC (e p.1) (hfix p.1) p.2) := by
  let F : T × X → X := fun p => extendHomeomorphClosed hC (e p.1) (hfix p.1) p.2
  have hFC : ContinuousOn F (Prod.snd ⁻¹' C) := by
    rw [continuousOn_iff_continuous_domRestrict]
    have hpair : Continuous (fun p : (Prod.snd ⁻¹' C : Set (T × X)) =>
        (p.1.1, (⟨p.1.2, p.2⟩ : C))) :=
      (continuous_fst.comp continuous_subtype_val).prodMk
        ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.2))
    apply (continuous_subtype_val.comp (he.comp hpair)).congr
    intro p
    exact (extendHomeomorphClosed_apply hC (e p.1.1) (hfix p.1.1)
      (⟨p.1.2, p.2⟩ : C)).symm
  have hFO : ContinuousOn F (Prod.snd ⁻¹' closure Cᶜ) := by
    apply continuous_snd.continuousOn.congr
    intro p hp
    apply extendHomeomorphClosed_eq_self_of_not_mem_interior
    simpa only [mem_preimage, closure_compl, mem_compl_iff] using hp
  have hcover : (Prod.snd ⁻¹' C : Set (T × X)) ∪
      (Prod.snd ⁻¹' closure Cᶜ) = univ := by
    apply eq_univ_of_forall
    intro p
    by_cases hp : p.2 ∈ C
    · exact Or.inl hp
    · exact Or.inr (subset_closure hp)
  have hc := hFC.union_of_isClosed hFO (hC.preimage continuous_snd)
    (isClosed_closure.preimage continuous_snd)
  rwa [hcover, continuousOn_univ] at hc

/-- A family on an actual closed embedded carrier extends jointly in both
directions. No openness of the carrier, compactness, or ambient separation
axiom is needed. The family fixes the carrier's actual ambient frontier. -/
theorem exists_homeomorph_extension_family_of_isClosedEmbedding {j : Y → X}
    (hj : IsClosedEmbedding j) (e : T → Y ≃ₜ Y)
    (hfix : ∀ t y, j y ∈ frontier (range j) → e t y = y)
    (he : Continuous (fun p : T × Y => e p.1 p.2))
    (heinv : Continuous (fun p : T × Y => (e p.1).symm p.2)) :
    ∃ H : T → X ≃ₜ X,
      (∀ t y, H t (j y) = j (e t y)) ∧
      (∀ t x, x ∉ interior (range j) → H t x = x) ∧
      Continuous (fun p : T × X => H p.1 p.2) ∧
      Continuous (fun p : T × X => (H p.1).symm p.2) ∧
      (∀ t, e t = Homeomorph.refl Y → H t = Homeomorph.refl X) := by
  let k : Y ≃ₜ range j := hj.isEmbedding.toHomeomorph
  let e' : T → range j ≃ₜ range j := fun t => (k.symm.trans (e t)).trans k
  have hfix' (t : T) (x : range j) (hx : (x : X) ∈ frontier (range j)) :
      e' t x = x := by
    have hk : j (k.symm x) = x := congrArg Subtype.val (k.apply_symm_apply x)
    change k (e t (k.symm x)) = x
    rw [hfix t (k.symm x) (hk.symm ▸ hx), k.apply_symm_apply]
  let H : T → X ≃ₜ X := fun t =>
    extendHomeomorphClosed hj.isClosed_range (e' t) (hfix' t)
  have hH (t : T) (y : Y) : H t (j y) = j (e t y) := by
    change extendHomeomorphClosed _ (e' t) (hfix' t) (k y : range j) = _
    rw [extendHomeomorphClosed_apply]
    change j (e t (k.symm (k y))) = j (e t y)
    rw [k.symm_apply_apply]
  have hHfix (t : T) (x : X) (hx : x ∉ interior (range j)) : H t x = x :=
    extendHomeomorphClosed_eq_self_of_not_mem_interior _ _ _ hx
  have he' : Continuous (fun p : T × range j => e' p.1 p.2) :=
    k.continuous.comp (he.comp (continuous_fst.prodMk
      (k.symm.continuous.comp continuous_snd)))
  have heinv' : Continuous (fun p : T × range j => (e' p.1).symm p.2) :=
    k.continuous.comp (heinv.comp (continuous_fst.prodMk
      (k.symm.continuous.comp continuous_snd)))
  have hinvfix (t : T) (x : range j) (hx : (x : X) ∈ frontier (range j)) :
      (e' t).symm x = x := by
    apply (e' t).injective
    rw [(e' t).apply_symm_apply, hfix' t x hx]
  refine ⟨H, hH, hHfix,
    continuous_extendHomeomorphClosed_family hj.isClosed_range e' hfix' he', ?_, ?_⟩
  · exact continuous_extendHomeomorphClosed_family hj.isClosed_range
      (fun t => (e' t).symm) hinvfix heinv'
  · intro t ht
    ext x
    by_cases hx : x ∈ range j
    · obtain ⟨y, rfl⟩ := hx
      rw [hH, ht]
      rfl
    · exact hHfix t x (fun hi => hx (interior_subset hi))

end EdwardsKirbyFiniteGluing
