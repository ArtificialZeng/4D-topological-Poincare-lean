import Submission.P4D.Port436
import Submission.P4D.LocalAmbientExtension

set_option autoImplicit true
set_option maxHeartbeats 8000000

noncomputable section


/-!
# Local ambient extension at an arbitrary injective family member

The base map is made into a homeomorphism onto its actual open image using
Euclidean invariance of domain. The family is then recentered on that image
and the actual near-inclusion local section is pulled back in the original
compact-open topology. No global extension of the base map is assumed.
-/

noncomputable section

open Set Topology Function
open scoped ContinuousMap
open EdwardsKirbyUniformHandle

namespace EdwardsKirbyLocalAmbientExtension

variable {P E : Type*} [TopologicalSpace P]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [LocallyCompactSpace E]

/-- Local ambient extension recentered at the actual member `f (p₀, ·)` of an
arbitrary jointly continuous injective family on one fixed Euclidean open
source. The support is contained in the actual base image, hence in any
ambient open set containing that image. The output is an actual total
homeomorphism preserving the original parameter, with both directions fixed
outside one compact set and agreement on one common open source neighborhood.
-/
theorem exists_recentered_local_ambient_extension
    (h4 : Module.finrank ℝ E = 4) (U : TopologicalSpace.Opens E)
    (f : C(P × U, E)) (hinj : ∀ p, Injective (fun x : U => f (p, x)))
    (C : Set E) (hC : IsCompact C) (hCU : C ⊆ U) (p₀ : P) :
    ∃ K : Set E, IsCompact K ∧ K ⊆ range (fun x : U => f (p₀, x)) ∧
      ∃ P₀ : TopologicalSpace.Opens P, ∃ hp₀ : p₀ ∈ P₀,
        ∃ H : (P₀ × E) ≃ₜ (P₀ × E),
          (∀ z, (H z).1 = z.1) ∧
          (∀ z, (H.symm z).1 = z.1) ∧
          (∀ y, (H (⟨p₀, hp₀⟩, y)).2 = y) ∧
          (∀ p y, y ∉ K →
            (H (p, y)).2 = y ∧ (H.symm (p, y)).2 = y) ∧
          ∃ N : TopologicalSpace.Opens E,
            C ⊆ N ∧ (N : Set E) ⊆ U ∧
              ∀ (p : P₀) (x : U), x.val ∈ N →
                (H (p, f (p₀, x))).2 = f (p.val, x) := by
  let f₀ : C(U, E) :=
    ⟨fun x => f (p₀, x), f.continuous.comp (continuous_const.prodMk continuous_id)⟩
  have htotal := CompactIsotopySource.isOpenEmbedding_total U f hinj
  have hf₀open : IsOpenMap f₀ := by
    intro S hS
    have hopen := htotal.isOpenMap (Prod.snd ⁻¹' S)
      (hS.preimage continuous_snd)
    have heq : f₀ '' S = (fun y : E => (p₀, y)) ⁻¹'
        ((fun q : P × U => (q.1, f q)) '' (Prod.snd ⁻¹' S)) := by
      ext y
      constructor
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(p₀, x), hx, rfl⟩
      · rintro ⟨⟨p, x⟩, hx, he⟩
        have hp : p = p₀ := congrArg Prod.fst he
        subst p
        exact ⟨x, hx, congrArg Prod.snd he⟩
    rw [heq]
    exact hopen.preimage (continuous_const.prodMk continuous_id)
  have hf₀ : IsOpenEmbedding f₀ :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap f₀.continuous (hinj p₀) hf₀open
  let W : TopologicalSpace.Opens E := ⟨range f₀, hf₀.isOpen_range⟩
  let e : U ≃ₜ W := hf₀.isEmbedding.toHomeomorph
  let _ : LocallyCompactSpace W := W.isOpen.locallyCompactSpace
  let Cs : Set U := Subtype.val ⁻¹' C
  have hCs : IsCompact Cs :=
    U.isOpenEmbedding'.isEmbedding.isInducing.isCompact_preimage' hC
      (fun x hx => ⟨⟨x, hCU hx⟩, rfl⟩)
  let C₀ : Set E := f₀ '' Cs
  have hC₀ : IsCompact C₀ := hCs.image f₀.continuous
  have hC₀W : C₀ ⊆ W := by
    rintro y ⟨x, _, rfl⟩
    exact mem_range_self x
  let g : C(P × W, E) :=
    ⟨fun q => f (q.1, e.symm q.2),
      f.continuous.comp (continuous_fst.prodMk
        (e.symm.continuous.comp continuous_snd))⟩
  let a : C(P, OriginalEmbeddings W (⊥ : TopologicalSpace.Opens E)) :=
    ⟨fun p => ⟨g.curry p, (hinj p).comp e.symm.injective,
      fun _ hx => False.elim hx⟩,
      g.curry.continuous.subtype_mk _⟩
  have ha₀ : a p₀ = originalInclusion W (⊥ : TopologicalSpace.Opens E) := by
    apply Subtype.ext
    apply ContinuousMap.ext
    intro y
    exact congrArg Subtype.val (e.apply_symm_apply y)
  obtain ⟨K, hK, hKW, Q, hi, G, hGfst, hGbase, hGfix, M, hC₀M, hMW, hagree⟩ :=
    exists_local_ambient_extension h4 W ⊥ C₀ ∅ hC₀ hC₀W
      isClosed_empty (empty_subset _)
  let P₀ : TopologicalSpace.Opens P := ⟨a ⁻¹' Q, Q.isOpen.preimage a.continuous⟩
  have hp₀ : p₀ ∈ P₀ := by
    change a p₀ ∈ Q
    rw [ha₀]
    exact hi
  let b : C(P₀, Q) :=
    ⟨fun p => ⟨a p.val, p.property⟩,
      (a.continuous.comp continuous_subtype_val).subtype_mk _⟩
  have hGifst (z) : (G.symm z).1 = z.1 := by
    have h := hGfst (G.symm z)
    rw [G.apply_symm_apply] at h
    exact h.symm
  let H : (P₀ × E) ≃ₜ (P₀ × E) :=
    { toFun := fun z => (z.1, (G (b z.1, z.2)).2)
      invFun := fun z => (z.1, (G.symm (b z.1, z.2)).2)
      left_inv := by
        intro z
        have he : G (b z.1, z.2) = (b z.1, (G (b z.1, z.2)).2) :=
          Prod.ext (hGfst _) rfl
        have h := G.symm_apply_apply (b z.1, z.2)
        rw [he] at h
        exact Prod.ext rfl (congrArg (fun q : Q × E => q.2) h)
      right_inv := by
        intro z
        have he : G.symm (b z.1, z.2) = (b z.1, (G.symm (b z.1, z.2)).2) :=
          Prod.ext (hGifst _) rfl
        have h := G.apply_symm_apply (b z.1, z.2)
        rw [he] at h
        exact Prod.ext rfl (congrArg (fun q : Q × E => q.2) h)
      continuous_toFun := continuous_fst.prodMk
        (G.continuous.snd.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd))
      continuous_invFun := continuous_fst.prodMk
        (G.symm.continuous.snd.comp ((b.continuous.comp continuous_fst).prodMk continuous_snd)) }
  let Ns : TopologicalSpace.Opens U := ⟨f₀ ⁻¹' (M : Set E), M.isOpen.preimage f₀.continuous⟩
  let N : TopologicalSpace.Opens E :=
    ⟨Subtype.val '' (Ns : Set U), U.isOpenEmbedding'.isOpenMap _ Ns.isOpen⟩
  have hNU : (N : Set E) ⊆ U := by
    rintro x ⟨y, _, rfl⟩
    exact y.property
  refine ⟨K, hK, hKW, P₀, hp₀, H, fun _ => rfl, fun _ => rfl, ?_, ?_, N, ?_, hNU, ?_⟩
  · intro y
    have hb₀ : b ⟨p₀, hp₀⟩ = ⟨originalInclusion W (⊥ : TopologicalSpace.Opens E), hi⟩ :=
      Subtype.ext ha₀
    change (G (b ⟨p₀, hp₀⟩, y)).2 = y
    rw [hb₀]
    exact hGbase y
  · intro p y hy
    have hforward : (G (b p, y)).2 = y := hGfix (b p) y (Or.inr hy)
    have he : G (b p, y) = (b p, y) := Prod.ext (hGfst _) hforward
    have hinverse := congrArg G.symm he
    rw [G.symm_apply_apply] at hinverse
    exact ⟨hforward, (congrArg Prod.snd hinverse).symm⟩
  · intro x hx
    refine ⟨⟨x, hCU hx⟩, ?_, rfl⟩
    exact hC₀M ⟨⟨x, hCU hx⟩, hx, rfl⟩
  · intro p x hx
    have hxM : f₀ x ∈ M := by
      obtain ⟨y, hy, he⟩ := hx
      have hyx : y = x := Subtype.ext he
      exact hyx ▸ hy
    have h := hagree (b p) ⟨f₀ x, hxM⟩
    change (G (b p, f (p₀, x))).2 = f (p.val, e.symm (e x)) at h
    rw [e.symm_apply_apply] at h
    exact h

end EdwardsKirbyLocalAmbientExtension
