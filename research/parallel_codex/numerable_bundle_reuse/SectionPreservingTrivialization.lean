import Poincare4D.Freedman.Smoothing.MicrobundleGerms
import Mathlib.Topology.FiberBundle.IsHomeomorphicTrivialBundle

/-! A genuine fibrewise product neighbourhood of an entire microbundle section
can be translated to take that section to zero. No global microbundle
triviality is supplied as an input. -/

noncomputable section

namespace PunctureSmoothing.Microbundle

open Set Topology

variable {E B T : Type*} [TopologicalSpace E] [AddGroup E] [IsTopologicalAddGroup E]
  [TopologicalSpace B] [TopologicalSpace T]

/-- Translation by a continuous section in each fibre preserves the base. -/
def sectionTranslation (s : C(B, E)) : B × E ≃ₜ B × E where
  toFun p := (p.1, p.2 - s p.1)
  invFun p := (p.1, p.2 + s p.1)
  left_inv p := by ext <;> simp
  right_inv p := by ext <;> simp
  continuous_toFun := continuous_fst.prodMk
    (continuous_snd.sub (s.continuous.comp continuous_fst))
  continuous_invFun := continuous_fst.prodMk
    (continuous_snd.add (s.continuous.comp continuous_fst))

/-- A product structure on an open neighbourhood of the whole section gives a
section-preserving equivalence of microbundle germs. -/
def germEquivOfProductNeighborhood (ξ : Microbundle E B T) (U : Set T)
    (hU : IsOpen U) (hs : ∀ b, ξ.sectionMap b ∈ U)
    (h : U ≃ₜ B × E) (hp : ∀ u, (h u).1 = ξ.projection u.val) :
    GermEquiv ξ (trivial E B) := by
  classical
  by_cases hb : IsEmpty B
  ·
    letI := hb
    letI : IsEmpty T := (ξ.projection : T → B).isEmpty
    exact { chart := Homeomorph.empty.toOpenPartialHomeomorph
            section_mem_source := fun b ↦ isEmptyElim b
            map_section := fun b ↦ isEmptyElim b
            projection_eq := fun z ↦ isEmptyElim z }
  ·
    haveI : Nonempty B := not_isEmpty_iff.mp hb
    let s : C(B, E) := ⟨fun b ↦ (h ⟨ξ.sectionMap b, hs b⟩).2,
      continuous_snd.comp (h.continuous.comp (ξ.sectionMap.continuous.subtype_mk hs))⟩
    let h0 := h.trans (sectionTranslation s)
    have h0p (u : U) : (h0 u).1 = ξ.projection u.val := hp u
    have h0s (b : B) : h0 ⟨ξ.sectionMap b, hs b⟩ = (b, 0) := by
      ext
      · exact (hp _).trans (ξ.projection_section b)
      · change (h ⟨ξ.sectionMap b, hs b⟩).2 - s ((h ⟨ξ.sectionMap b, hs b⟩).1) = 0
        rw [hp, ξ.projection_section]
        exact sub_self _
    let j : B × E → T := fun p ↦ (h0.symm p).val
    have hj : IsOpenEmbedding j := hU.isOpenEmbedding_subtypeVal.comp h0.symm.isOpenEmbedding
    let e := hj.toOpenPartialHomeomorph j
    have he (p : B × E) : e.symm (j p) = p :=
      hj.toOpenPartialHomeomorph_left_inv j
    refine { chart := e.symm
             section_mem_source := ?_
             map_section := ?_
             projection_eq := ?_ }
    · intro b
      change ξ.sectionMap b ∈ e.target
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target]
      exact ⟨h0 ⟨ξ.sectionMap b, hs b⟩,
        congrArg Subtype.val (h0.symm_apply_apply _)⟩
    · intro b
      change e.symm (ξ.sectionMap b) = (b, 0)
      have hjb : j (b, 0) = ξ.sectionMap b := by
        change (h0.symm (b, 0)).val = _
        rw [← h0s b, h0.symm_apply_apply]
      rw [← hjb, he]
    · intro z hz
      change z ∈ e.target at hz
      rw [Topology.IsOpenEmbedding.toOpenPartialHomeomorph_target] at hz
      obtain ⟨p, rfl⟩ := hz
      change (e.symm (j p)).1 = ξ.projection (j p)
      rw [he]
      exact (congrArg Prod.fst (h0.apply_symm_apply p)).symm.trans (h0p (h0.symm p))

/-- The native ordinary-bundle proposition suffices; its trivialization is
normalized along the actual microbundle section by the preceding construction. -/
theorem isTrivial_of_trivialBundleNeighborhood (ξ : Microbundle E B T) (U : Set T)
    (hU : IsOpen U) (hs : ∀ b, ξ.sectionMap b ∈ U)
    (h : IsHomeomorphicTrivialFiberBundle E (fun u : U ↦ ξ.projection u.val)) :
    ξ.IsTrivial := by
  obtain ⟨h, hp⟩ := h
  exact ⟨germEquivOfProductNeighborhood ξ U hU hs h hp⟩

end PunctureSmoothing.Microbundle
