import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.ContinuousMap.Basic

noncomputable section

/-!
# Pasting representatives near a section

A locally finite closed cover on the base permits simultaneous shrinking of all
representative domains and all pairwise agreement domains. The common open domain
is constructed by deleting the locally finite union of their closed bad sets.
No separation, compactness or countability assumption is used.
-/

namespace PunctureSmoothing.MicrobundleHomotopy

open Set Topology

variable {ι B T Y : Type*} [TopologicalSpace B] [TopologicalSpace T]
  [TopologicalSpace Y]

private theorem locallyFinite_pair_inter {C : ι → Set B} (hC : LocallyFinite C) :
    LocallyFinite (fun p : ι × ι ↦ C p.1 ∩ C p.2) := by
  intro b
  obtain ⟨V, hbV, hfin⟩ := hC b
  refine ⟨V, hbV, (hfin.prod hfin).subset ?_⟩
  rintro ⟨i, j⟩ ⟨x, ⟨hxi, hxj⟩, hxV⟩
  exact ⟨⟨x, hxi, hxV⟩, ⟨x, hxj, hxV⟩⟩

/-- Shrink all local domains and all overlap domains simultaneously, while retaining
an open neighbourhood of the entire section. The cover need not be countable. -/
theorem exists_common_section_neighborhood
    (π : T → B) (s : B → T) (hπ : Continuous π) (hπs : ∀ b, π (s b) = b)
    (C : ι → Set B) (hC : ∀ i, IsClosed (C i)) (hfin : LocallyFinite C)
    (V : ι → Set T) (hV : ∀ i, IsOpen (V i))
    (hsV : ∀ i b, b ∈ C i → s b ∈ V i)
    (W : ι → ι → Set T) (hW : ∀ i j, IsOpen (W i j))
    (hsW : ∀ i j b, b ∈ C i → b ∈ C j → s b ∈ W i j) :
    ∃ U : Set T, IsOpen U ∧ (∀ b, s b ∈ U) ∧
      (∀ i x, x ∈ U → π x ∈ C i → x ∈ V i) ∧
      (∀ i j x, x ∈ U → π x ∈ C i → π x ∈ C j → x ∈ W i j) := by
  let D : ι → Set T := fun i ↦ π ⁻¹' C i \ V i
  let E : (ι × ι) → Set T := fun p ↦ π ⁻¹' (C p.1 ∩ C p.2) \ W p.1 p.2
  have hD : LocallyFinite D := (hfin.preimage_continuous hπ).subset fun _ ↦ sdiff_subset
  have hE : LocallyFinite E :=
    ((locallyFinite_pair_inter hfin).preimage_continuous hπ).subset fun _ ↦ sdiff_subset
  have hDc : ∀ i, IsClosed (D i) := fun i ↦
    ((hC i).preimage hπ).inter (hV i).isClosed_compl
  have hEc : ∀ p, IsClosed (E p) := fun p ↦
    (((hC p.1).inter (hC p.2)).preimage hπ).inter (hW p.1 p.2).isClosed_compl
  let U : Set T := ((⋃ i, D i) ∪ ⋃ p, E p)ᶜ
  refine ⟨U, ((hD.isClosed_iUnion hDc).union (hE.isClosed_iUnion hEc)).isOpen_compl,
    ?_, ?_, ?_⟩
  · intro b
    rintro (hb | hb)
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hb
      exact hi.2 (hsV i b (by simpa only [mem_preimage, hπs] using hi.1))
    · obtain ⟨⟨i, j⟩, hij⟩ := mem_iUnion.mp hb
      exact hij.2 (hsW i j b
        (by simpa only [mem_preimage, mem_inter_iff, hπs] using hij.1.1)
        (by simpa only [mem_preimage, mem_inter_iff, hπs] using hij.1.2))
  · intro i x hx hxi
    by_contra hnot
    exact hx (Or.inl (mem_iUnion.mpr ⟨i, hxi, hnot⟩))
  · intro i j x hx hxi hxj
    by_contra hnot
    exact hx (Or.inr (mem_iUnion.mpr ⟨(i, j), ⟨hxi, hxj⟩, hnot⟩))

/-- Representatives continuous on their relative closed pieces, and agreeing only
near the overlap section, paste to an actual continuous map on one open neighbourhood
of the entire section. The produced map equals every applicable representative. -/
theorem exists_continuous_section_germ_pasting
    (π : T → B) (s : B → T) (hπ : Continuous π) (hπs : ∀ b, π (s b) = b)
    (C : ι → Set B) (hC : ∀ i, IsClosed (C i)) (hfin : LocallyFinite C)
    (hcover : ⋃ i, C i = univ)
    (V : ι → Set T) (hV : ∀ i, IsOpen (V i))
    (hsV : ∀ i b, b ∈ C i → s b ∈ V i)
    (W : ι → ι → Set T) (hW : ∀ i j, IsOpen (W i j))
    (hsW : ∀ i j b, b ∈ C i → b ∈ C j → s b ∈ W i j)
    (f : ι → T → Y) (hf : ∀ i, ContinuousOn (f i) (π ⁻¹' C i ∩ V i))
    (heq : ∀ i j x, π x ∈ C i → π x ∈ C j → x ∈ V i → x ∈ V j →
      x ∈ W i j → f i x = f j x) :
    ∃ (U : Set T) (_hU : IsOpen U) (_hsU : ∀ b, s b ∈ U),
      (∀ i x, x ∈ U → π x ∈ C i → x ∈ V i) ∧
      (∀ i j x, x ∈ U → π x ∈ C i → π x ∈ C j → x ∈ W i j) ∧
      ∃ F : C(U, Y), ∀ i (x : U), π x.val ∈ C i → F x = f i x.val := by
  classical
  obtain ⟨U, hU, hsU, hUV, hUW⟩ :=
    exists_common_section_neighborhood π s hπ hπs C hC hfin V hV hsV W hW hsW
  let D : ι → Set U := fun i ↦ (fun x : U ↦ π x.val) ⁻¹' C i
  have hD : LocallyFinite D :=
    hfin.preimage_continuous (hπ.comp continuous_subtype_val)
  have hDc : ∀ i, IsClosed (D i) := fun i ↦
    (hC i).preimage (hπ.comp continuous_subtype_val)
  have hDcover : ⋃ i, D i = univ := by
    apply iUnion_eq_univ_iff.mpr
    intro x
    obtain ⟨i, hi⟩ := iUnion_eq_univ_iff.mp hcover (π x.val)
    exact ⟨i, hi⟩
  let g : ∀ i, D i → Y := fun i x ↦ f i x.val.val
  have hg : ∀ i j (x : U) (hxi : x ∈ D i) (hxj : x ∈ D j),
      g i ⟨x, hxi⟩ = g j ⟨x, hxj⟩ := by
    intro i j x hxi hxj
    exact heq i j x.val hxi hxj (hUV i x.val x.property hxi)
      (hUV j x.val x.property hxj) (hUW i j x.val x.property hxi hxj)
  let F : U → Y := Set.liftCover D g hg hDcover
  have hF (i : ι) (x : U) (hxi : π x.val ∈ C i) : F x = f i x.val :=
    Set.liftCover_of_mem (S := D) (f := g) (hf := hg) (hS := hDcover) hxi
  have hFc : Continuous F := hD.continuous hDcover hDc fun i ↦ by
    rw [continuousOn_iff_continuous_domRestrict]
    have hfi : Continuous (fun x : D i ↦ f i x.val.val) :=
      (hf i).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
        (fun x ↦ ⟨x.property, hUV i x.val.val x.val.property x.property⟩)
    exact hfi.congr fun x ↦ (hF i x.val x.property).symm
  exact ⟨U, hU, hsU, hUV, hUW, ⟨F, hFc⟩, hF⟩

end PunctureSmoothing.MicrobundleHomotopy
