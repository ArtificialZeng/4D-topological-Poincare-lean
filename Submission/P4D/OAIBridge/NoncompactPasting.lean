import Submission.P4D.Port436
import Mathlib.Topology.LocallyFinite
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Separation.Hausdorff
import Mathlib.Analysis.SpecialFunctions.Pow.Real

noncomputable section

/-! Disjoint locally finite ambient edits, without compactness or countability of the ambient space. -/

open Set Function Filter Topology
noncomputable section

namespace Homeomorph

variable {M ι : Type*} [TopologicalSpace M]

private theorem symm_fix (h : M ≃ₜ M) {U : Set M}
    (hf : ∀ x, x ∉ U → h x = x) (x : M) (hx : x ∉ U) :
    h.symm x = x := by
  apply h.injective
  rw [h.apply_symm_apply, hf x hx]

private theorem maps_supported (h : M ≃ₜ M) {U : Set M}
    (hf : ∀ x, x ∉ U → h x = x) : MapsTo h U U := by
  intro x hx
  by_contra hn
  have he : h (h x) = h x := hf _ hn
  exact hn ((h.injective he).symm ▸ hx)

private def pasteMap (U : ι → Set M) (h : ι → M ≃ₜ M) (x : M) : M :=
  by
    classical
    exact if hx : ∃ i, x ∈ U i then h (Classical.choose hx) x else x

private theorem pasteMap_on (U : ι → Set M) (h : ι → M ≃ₜ M)
    (hd : Pairwise (Disjoint on U)) (i : ι) {x : M} (hx : x ∈ U i) :
    pasteMap U h x = h i x := by
  classical
  rw [pasteMap, dite_eq_left ⟨i, hx⟩]
  congr 2
  by_contra hn
  exact Set.disjoint_left.mp (hd hn) (Classical.choose_spec (show ∃ j, x ∈ U j from ⟨i,hx⟩)) hx

private theorem pasteMap_off (U : ι → Set M) (h : ι → M ≃ₜ M)
    {x : M} (hx : ∀ i, x ∉ U i) : pasteMap U h x = x := by
  classical
  exact dite_eq_right (not_exists.mpr hx)

private theorem pasteMap_continuous (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) : Continuous (pasteMap U h) := by
  classical
  let S : Option ι → Set M := Option.elim' (⋃ i, U i)ᶜ (fun i => closure (U i))
  have hlf : LocallyFinite S := hl.closure.option_elim' _
  apply hlf.continuous
  · ext x
    simp only [mem_iUnion, mem_univ, iff_true]
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      exact ⟨some i, subset_closure hi⟩
    · exact ⟨none, by simpa [S] using hx⟩
  · intro i
    cases i with
    | none => exact (isOpen_iUnion ho).isClosed_compl
    | some i => exact isClosed_closure
  · intro i
    cases i with
    | none =>
        apply continuous_id.continuousOn.congr
        intro x hx
        exact pasteMap_off U h (by simpa [S] using hx)
    | some i =>
        apply (h i).continuous.continuousOn.congr
        intro x hx
        by_cases hi : x ∈ U i
        · exact pasteMap_on U h hd i hi
        · have hn : ∀ j, x ∉ U j := by
            intro j hj
            by_cases e : i = j
            · exact hi (e.symm ▸ hj)
            · exact Set.disjoint_left.mp ((hd e).closure_left (ho j)) hx hj
          rw [pasteMap_off U h hn, hf i x hi]

/-- Paste arbitrary many supported homeomorphisms along a locally finite disjoint open family. -/
def pasteLocallyFinite (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) : M ≃ₜ M where
  toFun := pasteMap U h
  invFun := pasteMap U (fun i => (h i).symm)
  left_inv x := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [pasteMap_on U h hd i hi, pasteMap_on U _ hd i (maps_supported (h i) (hf i) hi)]
      exact (h i).symm_apply_apply x
    · rw [pasteMap_off U h (not_exists.mp hx), pasteMap_off U _ (not_exists.mp hx)]
  right_inv x := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [pasteMap_on U _ hd i hi, pasteMap_on U h hd i
        (maps_supported (h i).symm (symm_fix (h i) (hf i)) hi)]
      exact (h i).apply_symm_apply x
    · rw [pasteMap_off U _ (not_exists.mp hx), pasteMap_off U h (not_exists.mp hx)]
  continuous_toFun := pasteMap_continuous U h ho hl hd hf
  continuous_invFun := pasteMap_continuous U _ ho hl hd (fun i => symm_fix (h i) (hf i))

variable (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x)

theorem pasteLocallyFinite_apply (i : ι) {x : M} (hx : x ∈ U i) :
    pasteLocallyFinite U h ho hl hd hf x = h i x := pasteMap_on U h hd i hx

theorem pasteLocallyFinite_apply_of_notMem {x : M} (hx : ∀ i, x ∉ U i) :
    pasteLocallyFinite U h ho hl hd hf x = x := pasteMap_off U h hx

theorem pasteLocallyFinite_symm_apply (i : ι) {x : M} (hx : x ∈ U i) :
    (pasteLocallyFinite U h ho hl hd hf).symm x = (h i).symm x :=
  pasteMap_on U (fun j => (h j).symm) hd i hx

theorem pasteLocallyFinite_symm_apply_of_notMem {x : M} (hx : ∀ i, x ∉ U i) :
    (pasteLocallyFinite U h ho hl hd hf).symm x = x := pasteMap_off U (fun j => (h j).symm) hx

theorem pasteLocallyFinite_image (i : ι) :
    pasteLocallyFinite U h ho hl hd hf '' U i = U i := by
  apply Subset.antisymm
  · rintro _ ⟨x,hx,rfl⟩
    rw [pasteLocallyFinite_apply U h ho hl hd hf i hx]
    exact maps_supported (h i) (hf i) hx
  · intro y hy
    refine ⟨(pasteLocallyFinite U h ho hl hd hf).symm y, ?_, by simp⟩
    rw [pasteLocallyFinite_symm_apply U h ho hl hd hf i hy]
    exact maps_supported (h i).symm (symm_fix (h i) (hf i)) hy

/-- An arbitrary real-valued control, with a nonnegative radius-dependent bound. -/
theorem pasteLocallyFinite_control (r : M → ℝ) (δ : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ δ t)
    (hb : ∀ i x y, x ∈ U i → y ∈ U i → |r y - r x| ≤ δ (r x)) (x : M) :
    |r (pasteLocallyFinite U h ho hl hd hf x) - r x| ≤ δ (r x) := by
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hx
    rw [pasteLocallyFinite_apply U h ho hl hd hf i hi]
    exact hb i x (h i x) hi (maps_supported (h i) (hf i) hi)
  · rw [pasteLocallyFinite_apply_of_notMem U h ho hl hd hf (not_exists.mp hx), sub_self, abs_zero]
    exact hn _

section Extension

variable {N : Type*} [TopologicalSpace N] {V K : Set M} {W : Set N}

private def patchMap (g : V ≃ₜ V) (x : M) : M := by
  classical
  exact if hx : x ∈ V then (g ⟨x,hx⟩ : M) else x

private theorem patchMap_on (g : V ≃ₜ V) (x : V) :
    patchMap g x = (g x : M) := by
  classical
  simp [patchMap, x.property]

private theorem patchMap_off (g : V ≃ₜ V) {x : M} (hx : x ∉ V) :
    patchMap g x = x := by
  classical
  simp [patchMap, hx]

private theorem patchMap_continuous (g : V ≃ₜ V) (hv : IsOpen V) (hk : IsClosed K)
    (hkv : K ⊆ V) (hf : ∀ x : V, (x : M) ∉ K → g x = x) : Continuous (patchMap g) := by
  have hV : ContinuousOn (patchMap g) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr (fun x => (patchMap_on g x).symm)
  have hK : ContinuousOn (patchMap g) Kᶜ := by
    apply continuous_id.continuousOn.congr
    intro x hx
    by_cases h : x ∈ V
    · rw [patchMap_on g (⟨x,h⟩ : V), hf (⟨x,h⟩ : V) hx]
      rfl
    · exact patchMap_off g h
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ V
  · exact (hV x h).continuousAt (hv.mem_nhds h)
  · have : x ∉ K := fun hx => h (hkv hx)
    exact (hK x this).continuousAt (hk.isOpen_compl.mem_nhds this)

private def patchHomeomorph (g : V ≃ₜ V) (hv : IsOpen V) (hk : IsClosed K)
    (hkv : K ⊆ V) (hf : ∀ x : V, (x : M) ∉ K → g x = x) : M ≃ₜ M where
  toFun := patchMap g
  invFun := patchMap g.symm
  left_inv x := by
    by_cases hx : x ∈ V
    · rw [patchMap_on g (⟨x,hx⟩ : V), patchMap_on g.symm, g.symm_apply_apply]
    · rw [patchMap_off g hx, patchMap_off g.symm hx]
  right_inv x := by
    by_cases hx : x ∈ V
    · rw [patchMap_on g.symm (⟨x,hx⟩ : V), patchMap_on g, g.apply_symm_apply]
    · rw [patchMap_off g.symm hx, patchMap_off g hx]
  continuous_toFun := patchMap_continuous g hv hk hkv hf
  continuous_invFun := patchMap_continuous g.symm hv hk hkv (fun x hx => by
    apply g.injective
    rw [g.apply_symm_apply, hf x hx])

/-- Extend a chart-supported homeomorphism by the identity. The support is contained in the
transport of any compact set containing the moved points and lying inside the chart. -/
theorem extendOfOpenEmbedding [T2Space M] (hv : IsOpen V) (φ : V ≃ₜ W)
    (d : N ≃ₜ N) (C : Set N) (hc : IsCompact C) (hcw : C ⊆ W)
    (hd : ∀ z, z ∉ C → d z = z) :
    ∃ D : M ≃ₜ M, ∃ K : Set M, IsCompact K ∧ K ⊆ V ∧
      (∀ x : V, ∃ hz : d (φ x : N) ∈ W,
        D x = (φ.symm ⟨d (φ x : N), hz⟩ : M)) ∧
      (∀ x, x ∉ K → D x = x) ∧
      K = (fun z : W => (φ.symm z : M)) '' (Subtype.val ⁻¹' C) := by
  classical
  have hW : ∀ z : N, z ∈ W ↔ d z ∈ W := by
    intro z
    constructor
    · intro hz
      exact maps_supported d (fun z hz => hd z (fun h => hz (hcw h))) hz
    · intro hz
      have hm := maps_supported d.symm
        (symm_fix d (fun z hz => hd z (fun h => hz (hcw h)))) hz
      simpa using hm
  let g : V ≃ₜ V := (φ.trans (d.subtype hW)).trans φ.symm
  let K : Set M := (fun z : W => (φ.symm z : M)) '' (Subtype.val ⁻¹' C)
  have hc' : IsCompact (Subtype.val ⁻¹' C : Set W) :=
    (Topology.IsEmbedding.isCompact_iff Topology.IsEmbedding.subtypeVal).mpr (by rwa [image_preimage_eq_inter_range,
      Subtype.range_coe, inter_eq_left.mpr hcw])
  have hk : IsCompact K := hc'.image (continuous_subtype_val.comp φ.symm.continuous)
  have hkv : K ⊆ V := by
    rintro _ ⟨z,_,rfl⟩
    exact (φ.symm z).property
  have hf : ∀ x : V, (x : M) ∉ K → g x = x := by
    intro x hx
    have h : (φ x : N) ∉ C := by
      intro hz
      apply hx
      exact ⟨φ x, hz, by simp⟩
    change φ.symm ⟨d (φ x : N), _⟩ = x
    rw [show (⟨d (φ x : N), (hW _).mp (φ x).property⟩ : W) = φ x from Subtype.ext (hd _ h)]
    exact φ.symm_apply_apply x
  let D := patchHomeomorph g hv hk.isClosed hkv hf
  refine ⟨D,K,hk,hkv,?_,?_,rfl⟩
  · intro x
    exact ⟨(hW _).mp (φ x).property, patchMap_on g x⟩
  · intro x hx
    by_cases h : x ∈ V
    · change patchMap g x = x
      rw [patchMap_on g (⟨x,h⟩ : V), hf (⟨x,h⟩ : V) hx]
    · exact patchMap_off g h

end Extension
end Homeomorph

#print axioms Homeomorph.pasteLocallyFinite
#print axioms Homeomorph.pasteLocallyFinite_apply
#print axioms Homeomorph.pasteLocallyFinite_apply_of_notMem
#print axioms Homeomorph.pasteLocallyFinite_symm_apply
#print axioms Homeomorph.pasteLocallyFinite_symm_apply_of_notMem
#print axioms Homeomorph.pasteLocallyFinite_image
#print axioms Homeomorph.pasteLocallyFinite_control
#print axioms Homeomorph.extendOfOpenEmbedding
