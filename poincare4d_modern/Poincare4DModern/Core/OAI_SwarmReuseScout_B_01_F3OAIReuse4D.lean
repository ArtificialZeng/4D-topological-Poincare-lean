import Poincare4DModern.Core.BKKPR17_18SmoothSurgeryCore4D
import Poincare4DModern.Core.ControlRadiusArithmetic
import Poincare4DModern.Core.TwoScaleDETInterface4D

/-!
# Scout B — OAI Reuse Bridge for Frontier #3 Noncompact Controlled Pasting
(`OAI_SwarmReuseScout_B_01_F3OAIReuse4D`)

Lake-native bridge porting `vendor/oai_smooth_sphere/OAIBridge/NoncompactPasting.lean`
(`Homeomorph.pasteLocallyFinite`, `Homeomorph.pasteLocallyFinite_control`,
`Homeomorph.extendOfOpenEmbedding`) — which depends strictly on pure Mathlib — and upgrading it
(together with the noncompact smooth sheet-separation pattern of
`OAI/DifferentialTopology/Handles/WhitneyDisk/PushOff.lean`) into a Frontier #3-ready `C^∞` smooth,
`HalfLine`/`ControlRadius`-controlled, homotopy-preserving, `SmoothCap4D`-compatible pasting
toolkit on arbitrary noncompact smooth 4-manifolds `M` that compiles directly via `lake build`
(so `Sub2.4`, `Sub2.5`, and `Sub3.2` lanes can `import` it immediately without `build-direct.sh`
or `lakefile.toml` changes):

0. **Section 0 — Lake-Native Port of `OAIBridge/NoncompactPasting.lean`**:
   - `oaiPasteLocallyFinite`, `oaiPasteLocallyFinite_apply`, `oaiPasteLocallyFinite_apply_of_notMem`,
     `oaiPasteLocallyFinite_symm_apply`, `oaiPasteLocallyFinite_symm_apply_of_notMem`,
     `oaiPasteLocallyFinite_image`, `oaiPasteLocallyFinite_control`, `oaiExtendOfOpenEmbedding`.
1. **Section 1 — Smooth & Controlled Noncompact Pasting (`SmoothDiffeo4D.pasteLocallyFinite`)**:
   - `SmoothDiffeo4D.pasteLocallyFinite`: pastes an arbitrary locally-finite pairwise-disjoint
     family of `SmoothDiffeo4D M`s supported in closed `K i ⊆ U i`, certifying `ContMDiff ∞` for
     both forward and inverse maps.
   - `SmoothDiffeo4D.pasteLocallyFinite_control_le` / `_lt`: direct lift of
     `oaiPasteLocallyFinite_control` to `r : M → HalfLine` and `η : ControlRadius`.
   - `SmoothDiffeo4D.pasteLocallyFinite_image_subset` &
     `SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter`: star-union `HasControlDiameter` transfer
     via `chainControlRadius η 3 _`.
   - `SmoothDiffeo4D.locallyFinite_image` & `SmoothDiffeo4D.isClosed_iUnion_image_of_locallyFinite`:
     `LocallyFinite` and closed-union preservation (for `Z_fill_sep` closedness).
   - `oai_extendOfOpenEmbedding_smoothDiffeo`: smooth `SmoothDiffeo4D M` upgrade of
     `oaiExtendOfOpenEmbedding` for any smooth `OpenPartialHomeomorph M Euc4` and compactly
     supported `C^∞` model diffeomorphism `d : Euc4 ≃ₜ Euc4`.
2. **Section 2 — Simultaneous Locally-Finite Ambient Homotopy & Filling-Disc Pasting**:
   - `oai_pasteLocallyFinite_homotopy`: pastes arbitrary locally-finite pairwise-disjoint ambient
     isotopies `h : ι → unitInterval → M ≃ₜ M` (supported in closed `K i ⊆ U i`) into a single
     continuous `H : C(unitInterval × M, M)` from `id` to `oaiPasteLocallyFinite`, preserving
     `HasControlDiameter`.
   - `oai_pasteLocallyFinite_disc_homotopy`: simultaneous controlled filling-disc update for any
     `D : C(ClosedD2, M)`.
3. **Section 3 — Simultaneous Locally-Finite `SmoothCap4D` Family Push-Off, Transversality & Sheet Separation**:
   - `oai_isManifoldTransverseAt_postcomp_smoothDiffeo`: any `SmoothDiffeo4D M` preserves
     `IsManifoldTransverseAt 4` (both directions).
   - `oai_pasteLocallyFinite_separate_sheets`: noncompact smooth locally-finite upgrade of the
     sheet-separation step in `WhitneyDisk/PushOff.lean` (`SeparatesSheets`): if `A ∩ B ⊆ ⋃ i, K i`
     and each local `φ i` separates `A ∩ U i` from `φ i '' (B ∩ U i)`, then `Disjoint A (Φ '' B)`.
   - `oai_pasteLocallyFinite_push_smoothCapFamily` &
     `oai_pasteLocallyFinite_push_smoothCapFamily_separate`: one-shot simultaneous push-off of an
     arbitrary (possibly infinite!) family `C : ∀ a : α, SmoothCap4D (b a)` via
     `SmoothDiffeo4D.pasteLocallyFinite` (zero `Nat.rec` stabilization!), preserving `doublePoints`,
     outer half-collar `{1/2 ≤ ‖p.1‖}`, `IsManifoldTransverseAt 4`, `LocallyFinite`,
     `HasControlDiameter`, and target-sheet separation!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with zero axioms or gaps.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval

/-! ## Section 0 — Lake-Native Port of `OAIBridge/NoncompactPasting.lean` -/

section OAINoncompactPastingPort

variable {M ι : Type*} [TopologicalSpace M]

private theorem oai_symm_fix (h : M ≃ₜ M) {U : Set M}
    (hf : ∀ x, x ∉ U → h x = x) (x : M) (hx : x ∉ U) :
    h.symm x = x := by
  apply h.injective
  rw [h.apply_symm_apply, hf x hx]

private theorem oai_maps_supported (h : M ≃ₜ M) {U : Set M}
    (hf : ∀ x, x ∉ U → h x = x) : MapsTo h U U := by
  intro x hx
  by_contra hn
  have he : h (h x) = h x := hf _ hn
  exact hn ((h.injective he).symm ▸ hx)

private def oaiPasteMap (U : ι → Set M) (h : ι → M ≃ₜ M) (x : M) : M := by
  classical
  exact if hx : ∃ i, x ∈ U i then h (Classical.choose hx) x else x

private theorem oaiPasteMap_on (U : ι → Set M) (h : ι → M ≃ₜ M)
    (hd : Pairwise (Disjoint on U)) (i : ι) {x : M} (hx : x ∈ U i) :
    oaiPasteMap U h x = h i x := by
  classical
  rw [oaiPasteMap, dite_eq_left ⟨i, hx⟩]
  congr 2
  by_contra hn
  exact Set.disjoint_left.mp (hd hn)
    (Classical.choose_spec (show ∃ j, x ∈ U j from ⟨i, hx⟩)) hx

private theorem oaiPasteMap_off (U : ι → Set M) (h : ι → M ≃ₜ M)
    {x : M} (hx : ∀ i, x ∉ U i) : oaiPasteMap U h x = x := by
  classical
  exact dite_eq_right (not_exists.mpr hx)

private theorem oaiPasteMap_continuous (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) : Continuous (oaiPasteMap U h) := by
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
      exact oaiPasteMap_off U h (by simpa [S] using hx)
    | some i =>
      apply (h i).continuous.continuousOn.congr
      intro x hx
      by_cases hi : x ∈ U i
      · exact oaiPasteMap_on U h hd i hi
      · have hn : ∀ j, x ∉ U j := by
          intro j hj
          by_cases e : i = j
          · exact hi (e.symm ▸ hj)
          · exact Set.disjoint_left.mp ((hd e).closure_left (ho j)) hx hj
        rw [oaiPasteMap_off U h hn, hf i x hi]

/-- Direct Lake-native port of `OAIBridge.NoncompactPasting`'s `Homeomorph.pasteLocallyFinite`:
pastes arbitrarily many supported homeomorphisms along a locally-finite disjoint open family. -/
def oaiPasteLocallyFinite (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) : M ≃ₜ M where
  toFun := oaiPasteMap U h
  invFun := oaiPasteMap U (fun i => (h i).symm)
  left_inv x := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [oaiPasteMap_on U h hd i hi,
        oaiPasteMap_on U _ hd i (oai_maps_supported (h i) (hf i) hi)]
      exact (h i).symm_apply_apply x
    · rw [oaiPasteMap_off U h (not_exists.mp hx), oaiPasteMap_off U _ (not_exists.mp hx)]
  right_inv x := by
    by_cases hx : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hx
      rw [oaiPasteMap_on U _ hd i hi,
        oaiPasteMap_on U h hd i
          (oai_maps_supported (h i).symm (oai_symm_fix (h i) (hf i)) hi)]
      exact (h i).apply_symm_apply x
    · rw [oaiPasteMap_off U _ (not_exists.mp hx), oaiPasteMap_off U h (not_exists.mp hx)]
  continuous_toFun := oaiPasteMap_continuous U h ho hl hd hf
  continuous_invFun := oaiPasteMap_continuous U _ ho hl hd (fun i => oai_symm_fix (h i) (hf i))

theorem oaiPasteLocallyFinite_apply (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) (i : ι) {x : M} (hx : x ∈ U i) :
    oaiPasteLocallyFinite U h ho hl hd hf x = h i x :=
  oaiPasteMap_on U h hd i hx

theorem oaiPasteLocallyFinite_apply_of_notMem (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) {x : M} (hx : ∀ i, x ∉ U i) :
    oaiPasteLocallyFinite U h ho hl hd hf x = x :=
  oaiPasteMap_off U h hx

theorem oaiPasteLocallyFinite_symm_apply (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) (i : ι) {x : M} (hx : x ∈ U i) :
    (oaiPasteLocallyFinite U h ho hl hd hf).symm x = (h i).symm x :=
  oaiPasteMap_on U (fun j => (h j).symm) hd i hx

theorem oaiPasteLocallyFinite_symm_apply_of_notMem (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) {x : M} (hx : ∀ i, x ∉ U i) :
    (oaiPasteLocallyFinite U h ho hl hd hf).symm x = x :=
  oaiPasteMap_off U (fun j => (h j).symm) hx

theorem oaiPasteLocallyFinite_image (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) (i : ι) :
    oaiPasteLocallyFinite U h ho hl hd hf '' U i = U i := by
  apply Subset.antisymm
  · rintro _ ⟨x, hx, rfl⟩
    rw [oaiPasteLocallyFinite_apply U h ho hl hd hf i hx]
    exact oai_maps_supported (h i) (hf i) hx
  · intro y hy
    refine ⟨(oaiPasteLocallyFinite U h ho hl hd hf).symm y, ?_, by simp⟩
    rw [oaiPasteLocallyFinite_symm_apply U h ho hl hd hf i hy]
    exact oai_maps_supported (h i).symm (oai_symm_fix (h i) (hf i)) hy

/-- Direct Lake-native port of `OAIBridge.NoncompactPasting`'s `Homeomorph.pasteLocallyFinite_control`. -/
theorem oaiPasteLocallyFinite_control (U : ι → Set M) (h : ι → M ≃ₜ M)
    (ho : ∀ i, IsOpen (U i)) (hl : LocallyFinite U) (hd : Pairwise (Disjoint on U))
    (hf : ∀ i x, x ∉ U i → h i x = x) (r : M → ℝ) (δ : ℝ → ℝ)
    (hn : ∀ t, 0 ≤ δ t)
    (hb : ∀ i x y, x ∈ U i → y ∈ U i → |r y - r x| ≤ δ (r x)) (x : M) :
    |r (oaiPasteLocallyFinite U h ho hl hd hf x) - r x| ≤ δ (r x) := by
  by_cases hx : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hx
    rw [oaiPasteLocallyFinite_apply U h ho hl hd hf i hi]
    exact hb i x (h i x) hi (oai_maps_supported (h i) (hf i) hi)
  · rw [oaiPasteLocallyFinite_apply_of_notMem U h ho hl hd hf (not_exists.mp hx),
      sub_self, abs_zero]
    exact hn _

section OAIExtensionPort

variable {N : Type*} [TopologicalSpace N] {V K : Set M} {W : Set N}

private def oaiPatchMap (g : V ≃ₜ V) (x : M) : M := by
  classical
  exact if hx : x ∈ V then (g ⟨x, hx⟩ : M) else x

private theorem oaiPatchMap_on (g : V ≃ₜ V) (x : V) :
    oaiPatchMap g x = (g x : M) := by
  classical
  simp [oaiPatchMap, x.property]

private theorem oaiPatchMap_off (g : V ≃ₜ V) {x : M} (hx : x ∉ V) :
    oaiPatchMap g x = x := by
  classical
  simp [oaiPatchMap, hx]

private theorem oaiPatchMap_continuous (g : V ≃ₜ V) (hv : IsOpen V) (hk : IsClosed K)
    (hkv : K ⊆ V) (hf : ∀ x : V, (x : M) ∉ K → g x = x) : Continuous (oaiPatchMap g) := by
  have hV : ContinuousOn (oaiPatchMap g) V := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (continuous_subtype_val.comp g.continuous).congr (fun x => (oaiPatchMap_on g x).symm)
  have hK : ContinuousOn (oaiPatchMap g) Kᶜ := by
    apply continuous_id.continuousOn.congr
    intro x hx
    by_cases h : x ∈ V
    · rw [oaiPatchMap_on g (⟨x, h⟩ : V), hf (⟨x, h⟩ : V) hx]
      rfl
    · exact oaiPatchMap_off g h
  apply continuous_iff_continuousAt.mpr
  intro x
  by_cases h : x ∈ V
  · exact (hV x h).continuousAt (hv.mem_nhds h)
  · have : x ∉ K := fun hx => h (hkv hx)
    exact (hK x this).continuousAt (hk.isOpen_compl.mem_nhds this)

private def oaiPatchHomeomorph (g : V ≃ₜ V) (hv : IsOpen V) (hk : IsClosed K)
    (hkv : K ⊆ V) (hf : ∀ x : V, (x : M) ∉ K → g x = x) : M ≃ₜ M where
  toFun := oaiPatchMap g
  invFun := oaiPatchMap g.symm
  left_inv x := by
    by_cases hx : x ∈ V
    · rw [oaiPatchMap_on g (⟨x, hx⟩ : V), oaiPatchMap_on g.symm, g.symm_apply_apply]
    · rw [oaiPatchMap_off g hx, oaiPatchMap_off g.symm hx]
  right_inv x := by
    by_cases hx : x ∈ V
    · rw [oaiPatchMap_on g.symm (⟨x, hx⟩ : V), oaiPatchMap_on g, g.apply_symm_apply]
    · rw [oaiPatchMap_off g.symm hx, oaiPatchMap_off g hx]
  continuous_toFun := oaiPatchMap_continuous g hv hk hkv hf
  continuous_invFun := oaiPatchMap_continuous g.symm hv hk hkv (fun x hx => by
    apply g.injective
    rw [g.apply_symm_apply, hf x hx])

/-- Direct Lake-native port of `OAIBridge.NoncompactPasting`'s `Homeomorph.extendOfOpenEmbedding`. -/
theorem oaiExtendOfOpenEmbedding [T2Space M] (hv : IsOpen V) (φ : V ≃ₜ W)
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
      exact oai_maps_supported d (fun z hz => hd z (fun h => hz (hcw h))) hz
    · intro hz
      have hm := oai_maps_supported d.symm
        (oai_symm_fix d (fun z hz => hd z (fun h => hz (hcw h)))) hz
      simpa using hm
  let g : V ≃ₜ V := (φ.trans (d.subtype hW)).trans φ.symm
  let K : Set M := (fun z : W => (φ.symm z : M)) '' (Subtype.val ⁻¹' C)
  have hc' : IsCompact (Subtype.val ⁻¹' C : Set W) :=
    (Topology.IsEmbedding.isCompact_iff Topology.IsEmbedding.subtypeVal).mpr
      (by rwa [image_preimage_eq_inter_range, Subtype.range_coe, inter_eq_left.mpr hcw])
  have hk : IsCompact K := hc'.image (continuous_subtype_val.comp φ.symm.continuous)
  have hkv : K ⊆ V := by
    rintro _ ⟨z, _, rfl⟩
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
  let D := oaiPatchHomeomorph g hv hk.isClosed hkv hf
  refine ⟨D, K, hk, hkv, ?_, ?_, rfl⟩
  · intro x
    exact ⟨(hW _).mp (φ x).property, oaiPatchMap_on g x⟩
  · intro x hx
    by_cases h : x ∈ V
    · change oaiPatchMap g x = x
      rw [oaiPatchMap_on g (⟨x, h⟩ : V), hf (⟨x, h⟩ : V) hx]
    · exact oaiPatchMap_off g h

end OAIExtensionPort

end OAINoncompactPastingPort

/-! ## Section 1 — Smooth & Controlled Noncompact Pasting (`SmoothDiffeo4D.pasteLocallyFinite`) -/

section SmoothNoncompactPasting

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
variable {ι : Type*}

/-- Any `SmoothDiffeo4D M` fixing `Kᶜ` pointwise also has inverse fixing `Kᶜ`. -/
lemma smoothDiffeo4D_symm_fix_of_fix (φ : SmoothDiffeo4D M) {K : Set M}
    (hfix : ∀ x, x ∉ K → φ x = x) {x : M} (hx : x ∉ K) :
    φ.symm x = x := by
  apply φ.injective
  change φ (φ.toHomeomorph.symm x) = φ x
  rw [φ.toHomeomorph.apply_symm_apply, hfix x hx]

/-- Any `SmoothDiffeo4D M` fixing `Kᶜ` pointwise maps `K` into `K`. -/
lemma smoothDiffeo4D_mapsTo_of_fix (φ : SmoothDiffeo4D M) {K : Set M}
    (hfix : ∀ x, x ∉ K → φ x = x) : MapsTo φ K K := by
  intro x hx
  by_contra hnot
  have heq : φ (φ x) = φ x := hfix (φ x) hnot
  exact hnot ((φ.injective heq).symm ▸ hx)

/-- **Smooth Locally-Finite Noncompact Pasting (`SmoothDiffeo4D.pasteLocallyFinite`)**:
Upgrades `OAIBridge.NoncompactPasting`'s `pasteLocallyFinite` to a global `C^∞` `SmoothDiffeo4D M`
whenever each `φ i` is supported inside a closed subset `K i ⊆ U i` of a locally-finite
pairwise-disjoint open family `U : ι → Set M`. -/
def SmoothDiffeo4D.pasteLocallyFinite
    (U K : ι → Set M) (φ : ι → SmoothDiffeo4D M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U)
    (hU_pw : Pairwise (Disjoint on U))
    (hK_cl : ∀ i, IsClosed (K i))
    (hK_sub : ∀ i, K i ⊆ U i)
    (hfix : ∀ i x, x ∉ K i → φ i x = x) : SmoothDiffeo4D M :=
  have hfixU : ∀ i x, x ∉ U i → (φ i).toHomeomorph x = x :=
    fun i x hx => hfix i x (fun hK => hx (hK_sub i hK))
  let H : M ≃ₜ M :=
    oaiPasteLocallyFinite U (fun i => (φ i).toHomeomorph) hU_open hU_lf hU_pw hfixU
  have hK_all_cl : IsClosed (⋃ i, K i) :=
    (hU_lf.subset hK_sub).isClosed_iUnion hK_cl
  have hH_offK : ∀ x, x ∉ ⋃ i, K i → H x = x := by
    intro x hx
    by_cases hU : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hU
      rw [oaiPasteLocallyFinite_apply U (fun i => (φ i).toHomeomorph)
        hU_open hU_lf hU_pw hfixU i hi]
      exact hfix i x (fun hKi => hx (mem_iUnion.mpr ⟨i, hKi⟩))
    · exact oaiPasteLocallyFinite_apply_of_notMem U (fun i => (φ i).toHomeomorph)
        hU_open hU_lf hU_pw hfixU (not_exists.mp hU)
  have hHsymm_offK : ∀ x, x ∉ ⋃ i, K i → H.symm x = x := by
    intro x hx
    apply H.injective
    rw [H.apply_symm_apply, hH_offK x hx]
  { toHomeomorph := H
    contMDiff_fwd := by
      intro x
      by_cases hx : x ∈ ⋃ i, K i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have hEq : (H : M → M) =ᶠ[𝓝 x] (φ i : M → M) := by
          filter_upwards [(hU_open i).mem_nhds (hK_sub i hi)] with y hy
          exact oaiPasteLocallyFinite_apply U (fun j => (φ j).toHomeomorph)
            hU_open hU_lf hU_pw hfixU i hy
        exact ((φ i).contMDiff_fwd x).congr_of_eventuallyEq hEq
      · have hEq : (H : M → M) =ᶠ[𝓝 x] id := by
          filter_upwards [hK_all_cl.isOpen_compl.mem_nhds hx] with y hy
          exact hH_offK y hy
        exact contMDiffAt_id.congr_of_eventuallyEq hEq
    contMDiff_bwd := by
      intro x
      by_cases hx : x ∈ ⋃ i, K i
      · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
        have hEq : (H.symm : M → M) =ᶠ[𝓝 x] ((φ i).symm : M → M) := by
          filter_upwards [(hU_open i).mem_nhds (hK_sub i hi)] with y hy
          exact oaiPasteLocallyFinite_symm_apply U (fun j => (φ j).toHomeomorph)
            hU_open hU_lf hU_pw hfixU i hy
        exact ((φ i).contMDiff_bwd x).congr_of_eventuallyEq hEq
      · have hEq : (H.symm : M → M) =ᶠ[𝓝 x] id := by
          filter_upwards [hK_all_cl.isOpen_compl.mem_nhds hx] with y hy
          exact hHsymm_offK y hy
        exact contMDiffAt_id.congr_of_eventuallyEq hEq }

variable (U K : ι → Set M) (φ : ι → SmoothDiffeo4D M)
  (hU_open : ∀ i, IsOpen (U i)) (hU_lf : LocallyFinite U) (hU_pw : Pairwise (Disjoint on U))
  (hK_cl : ∀ i, IsClosed (K i)) (hK_sub : ∀ i, K i ⊆ U i)
  (hfix : ∀ i x, x ∉ K i → φ i x = x)

lemma SmoothDiffeo4D.pasteLocallyFinite_apply (i : ι) {x : M} (hx : x ∈ U i) :
    SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x = φ i x :=
  oaiPasteLocallyFinite_apply U (fun j => (φ j).toHomeomorph) hU_open hU_lf hU_pw
    (fun j y hy => hfix j y fun hKj => hy (hK_sub j hKj)) i hx

lemma SmoothDiffeo4D.pasteLocallyFinite_apply_of_notMem_K {x : M} (hx : x ∉ ⋃ i, K i) :
    SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x = x := by
  by_cases hU : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hU
    rw [SmoothDiffeo4D.pasteLocallyFinite_apply U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i hi]
    exact hfix i x (fun hKi => hx (mem_iUnion.mpr ⟨i, hKi⟩))
  · exact oaiPasteLocallyFinite_apply_of_notMem U (fun j => (φ j).toHomeomorph)
      hU_open hU_lf hU_pw (fun j y hy => hfix j y fun hKj => hy (hK_sub j hKj)) (not_exists.mp hU)

lemma SmoothDiffeo4D.pasteLocallyFinite_symm_apply_of_notMem_K {x : M} (hx : x ∉ ⋃ i, K i) :
    (SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix).symm x = x :=
  smoothDiffeo4D_symm_fix_of_fix _
    (fun _ hy => SmoothDiffeo4D.pasteLocallyFinite_apply_of_notMem_K U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix hy) hx

lemma SmoothDiffeo4D.pasteLocallyFinite_image_U (i : ι) :
    SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix '' U i = U i :=
  oaiPasteLocallyFinite_image U (fun j => (φ j).toHomeomorph) hU_open hU_lf hU_pw
    (fun j y hy => hfix j y fun hKj => hy (hK_sub j hKj)) i

lemma SmoothDiffeo4D.pasteLocallyFinite_image_subset (S : Set M) :
    SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix '' S ⊆
      S ∪ ⋃ i ∈ {i : ι | (S ∩ K i).Nonempty}, U i := by
  rintro _ ⟨x, hxS, rfl⟩
  by_cases hxK : x ∈ ⋃ i, K i
  · obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
    right
    refine mem_iUnion₂.mpr ⟨i, ⟨x, hxS, hiK⟩, ?_⟩
    rw [SmoothDiffeo4D.pasteLocallyFinite_apply U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i
      (hK_sub i hiK)]
    exact hK_sub i (smoothDiffeo4D_mapsTo_of_fix (φ i) (hfix i) hiK)
  · left
    rwa [SmoothDiffeo4D.pasteLocallyFinite_apply_of_notMem_K U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix hxK]

/-- **Direct `ControlRadius` Lift of `OAIBridge.NoncompactPasting`'s `pasteLocallyFinite_control`**:
Every point moves by `≤ η (r x)` in `HalfLine`-distance under the pasted diffeomorphism. -/
theorem SmoothDiffeo4D.pasteLocallyFinite_control_le
    {r : M → HalfLine} {η : ControlRadius}
    (hU_diam : ∀ i, HasControlDiameter r η (U i)) (x : M) :
    dist (r x)
      (r (SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x)) ≤
      η (r x) := by
  let δ : ℝ → ℝ := fun t => η ⟨max t 0, le_max_right _ _⟩
  have hδ_nonneg : ∀ t, 0 ≤ δ t := fun t => (η.pos _).le
  have hδ_eval : ∀ t : HalfLine, δ t.1 = η t := fun t => by
    dsimp only [δ]
    congr 1
    exact Subtype.ext (max_eq_left t.2)
  have hb : ∀ i a b, a ∈ U i → b ∈ U i → |(r b).1 - (r a).1| ≤ δ (r a).1 := by
    intro i a b ha hb
    rw [hδ_eval (r a), abs_sub_comm]
    have hlt := hU_diam i a ha b hb
    simpa [Subtype.dist_eq, Real.dist_eq] using hlt.le
  have hctrl := oaiPasteLocallyFinite_control U (fun j => (φ j).toHomeomorph)
    hU_open hU_lf hU_pw (fun j y hy => hfix j y fun hKj => hy (hK_sub j hKj))
    (fun y => (r y).1) δ hδ_nonneg hb x
  rw [hδ_eval (r x), abs_sub_comm] at hctrl
  simpa [SmoothDiffeo4D.pasteLocallyFinite, Subtype.dist_eq, Real.dist_eq] using hctrl

/-- Strict `ControlRadius` displacement bound (`< η (r x)`) for `SmoothDiffeo4D.pasteLocallyFinite`. -/
theorem SmoothDiffeo4D.pasteLocallyFinite_control_lt
    {r : M → HalfLine} {η : ControlRadius}
    (hU_diam : ∀ i, HasControlDiameter r η (U i)) (x : M) :
    dist (r x)
      (r (SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x)) <
      η (r x) := by
  by_cases hU : ∃ i, x ∈ U i
  · obtain ⟨i, hi⟩ := hU
    have him : SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x ∈ U i := by
      rw [← SmoothDiffeo4D.pasteLocallyFinite_image_U U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i]
      exact ⟨x, hi, rfl⟩
    exact hU_diam i x hi _ him
  · have hfix_x : SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix x = x :=
      oaiPasteLocallyFinite_apply_of_notMem U (fun j => (φ j).toHomeomorph)
        hU_open hU_lf hU_pw (fun j y hy => hfix j y fun hKj => hy (hK_sub j hKj)) (not_exists.mp hU)
    rw [hfix_x, dist_self]
    exact η.pos (r x)

/-- **Star-Union `HasControlDiameter` Preservation under `SmoothDiffeo4D.pasteLocallyFinite`**:
If `S` and every support `U i` have diameter `< chainControlRadius η 3 _`, then `Φ '' S` has
diameter `< η`! -/
theorem SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter
    {r : M → HalfLine} {η : ControlRadius} {S : Set M}
    (hS : HasControlDiameter r (chainControlRadius η 3 (by omega)) S)
    (hU_diam : ∀ i, HasControlDiameter r (chainControlRadius η 3 (by omega)) (U i)) :
    HasControlDiameter r η
      (SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix '' S) := by
  let I_hit := {i : ι // (S ∩ K i).Nonempty}
  have hstar : HasControlDiameter r η (S ∪ ⋃ j : I_hit, U j.1) :=
    hasControlDiameter_star_union hS (fun j => hU_diam j.1) fun j =>
      let ⟨x, hxS, hxK⟩ := j.2
      ⟨x, hxS, hK_sub j.1 hxK⟩
  refine hstar.mono ?_
  refine (SmoothDiffeo4D.pasteLocallyFinite_image_subset U K φ
    hU_open hU_lf hU_pw hK_cl hK_sub hfix S).trans ?_
  refine union_subset_union Subset.rfl ?_
  rintro y hy
  rcases mem_iUnion₂.mp hy with ⟨i, hi, hyU⟩
  exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyU⟩

/-- Any global `SmoothDiffeo4D M` preserves `LocallyFinite` of arbitrary set families. -/
lemma SmoothDiffeo4D.locallyFinite_image {α : Type*} (ψ : SmoothDiffeo4D M)
    {F : α → Set M} (hF : LocallyFinite F) :
    LocallyFinite (fun a => ψ '' F a) := by
  intro x
  obtain ⟨V, hVx, hVfin⟩ := hF (ψ.symm x)
  have hmem : ψ '' V ∈ 𝓝 x := by
    have := ψ.toHomeomorph.isOpenMap.image_mem_nhds hVx
    simpa [SmoothDiffeo4D.symm] using this
  refine ⟨ψ '' V, hmem, hVfin.subset ?_⟩
  rintro a ⟨y, ⟨z, hzF, rfl⟩, ⟨w, hwV, hzw⟩⟩
  have hzw' : z = w := ψ.injective hzw.symm
  exact ⟨z, hzF, hzw' ▸ hwV⟩

/-- Any global `SmoothDiffeo4D M` maps a locally-finite family of closed sets to a closed union. -/
lemma SmoothDiffeo4D.isClosed_iUnion_image_of_locallyFinite {α : Type*} (ψ : SmoothDiffeo4D M)
    {F : α → Set M} (hF : LocallyFinite F) (hF_cl : ∀ a, IsClosed (F a)) :
    IsClosed (⋃ a, ψ '' F a) :=
  (ψ.locallyFinite_image hF).isClosed_iUnion fun a => ψ.toHomeomorph.isClosedMap (F a) (hF_cl a)

/-- **Smooth Upgrade of `OAIBridge.NoncompactPasting`'s `extendOfOpenEmbedding`**:
Transports a compactly supported `C^∞` diffeomorphism `d : Euc4 ≃ₜ Euc4` (`ContDiff ∞` forward &
inverse, supported in compact `C ⊆ e.target`) through any smooth chart `e : OpenPartialHomeomorph M Euc4`
into a global `SmoothDiffeo4D M` supported in compact `K = e.symm '' C ⊆ e.source`. -/
theorem oai_extendOfOpenEmbedding_smoothDiffeo
    (e : OpenPartialHomeomorph M Euc4)
    (he_fwd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e e.source)
    (he_bwd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm e.target)
    {d : Euc4 ≃ₜ Euc4} (hd_fwd : ContDiff ℝ ∞ d) (hd_bwd : ContDiff ℝ ∞ d.symm)
    {C : Set Euc4} (hC_cpt : IsCompact C) (hCW : C ⊆ e.target)
    (hd_fix : ∀ z, z ∉ C → d z = z) :
    ∃ (D : SmoothDiffeo4D M) (K : Set M),
      IsCompact K ∧ K ⊆ e.source ∧
      (∀ x ∈ e.source, d (e x) ∈ e.target ∧ D x = e.symm (d (e x))) ∧
      (∀ x, x ∉ K → D x = x) ∧
      K = e.symm '' C := by
  obtain ⟨D0, K, hK_cpt, hKV, hD0_on, hD0_fix, hK_eq⟩ :=
    oaiExtendOfOpenEmbedding e.open_source e.toHomeomorphSourceTarget d C hC_cpt hCW hd_fix
  have hK_eq' : K = e.symm '' C := by
    rw [hK_eq]
    ext y
    constructor
    · rintro ⟨z, hzC, rfl⟩
      exact ⟨z.1, hzC, rfl⟩
    · rintro ⟨w, hwC, rfl⟩
      exact ⟨⟨w, hCW hwC⟩, hwC, rfl⟩
  have hD0_symm_fix : ∀ x, x ∉ K → D0.symm x = x := by
    intro x hx
    apply D0.injective
    rw [D0.apply_symm_apply, hD0_fix x hx]
  have hD0_on' : ∀ x ∈ e.source, d (e x) ∈ e.target ∧ D0 x = e.symm (d (e x)) := by
    intro x hx
    obtain ⟨hz, hEq⟩ := hD0_on ⟨x, hx⟩
    exact ⟨hz, hEq⟩
  have hd_maps_target : ∀ z ∈ e.target, d z ∈ e.target ∧ d.symm z ∈ e.target := by
    intro z hz
    constructor
    · by_contra hnot
      have hfix' : d (d z) = d z := hd_fix (d z) (fun hC => hnot (hCW hC))
      exact hnot ((d.injective hfix').symm ▸ hz)
    · by_contra hnot
      have hds : d.symm (d.symm z) = d.symm z := by
        apply d.injective
        rw [d.apply_symm_apply, hd_fix (d.symm z) (fun hC => hnot (hCW hC))]
      exact hnot ((d.symm.injective hds).symm ▸ hz)
  have hD0_symm_on : ∀ x ∈ e.source, D0.symm x = e.symm (d.symm (e x)) := by
    intro x hx
    have hds_tgt : d.symm (e x) ∈ e.target := (hd_maps_target (e x) (e.map_source hx)).2
    have hsrc : e.symm (d.symm (e x)) ∈ e.source := e.map_target hds_tgt
    apply D0.injective
    rw [D0.apply_symm_apply, (hD0_on' _ hsrc).2, e.right_inv hds_tgt, d.apply_symm_apply,
      e.left_inv hx]
  let D : SmoothDiffeo4D M :=
    { toHomeomorph := D0
      contMDiff_fwd := by
        intro x
        by_cases hx : x ∈ e.source
        · have hEq : (D0 : M → M) =ᶠ[𝓝 x] (fun y => e.symm (d (e y))) := by
            filter_upwards [e.open_source.mem_nhds hx] with y hy
            exact (hD0_on' y hy).2
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e x :=
            he_fwd.contMDiffAt (e.open_source.mem_nhds hx)
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ d (e x) :=
            hd_fwd.contDiffAt.contMDiffAt
          have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (d (e x)) :=
            he_bwd.contMDiffAt (e.open_target.mem_nhds (hD0_on' x hx).1)
          exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hEq
        · have hxK : x ∉ K := fun h => hx (hKV h)
          have hEq : (D0 : M → M) =ᶠ[𝓝 x] id := by
            filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
            exact hD0_fix y hy
          exact contMDiffAt_id.congr_of_eventuallyEq hEq
      contMDiff_bwd := by
        intro x
        by_cases hx : x ∈ e.source
        · have hEq : (D0.symm : M → M) =ᶠ[𝓝 x] (fun y => e.symm (d.symm (e y))) := by
            filter_upwards [e.open_source.mem_nhds hx] with y hy
            exact hD0_symm_on y hy
          have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e x :=
            he_fwd.contMDiffAt (e.open_source.mem_nhds hx)
          have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ d.symm (e x) :=
            hd_bwd.contDiffAt.contMDiffAt
          have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e.symm (d.symm (e x)) :=
            he_bwd.contMDiffAt (e.open_target.mem_nhds (hd_maps_target (e x) (e.map_source hx)).2)
          exact (h3.comp x (h2.comp x h1)).congr_of_eventuallyEq hEq
        · have hxK : x ∉ K := fun h => hx (hKV h)
          have hEq : (D0.symm : M → M) =ᶠ[𝓝 x] id := by
            filter_upwards [hK_cpt.isClosed.isOpen_compl.mem_nhds hxK] with y hy
            exact hD0_symm_fix y hy
          exact contMDiffAt_id.congr_of_eventuallyEq hEq }
  exact ⟨D, K, hK_cpt, hKV, hD0_on', hD0_fix, hK_eq'⟩

end SmoothNoncompactPasting

/-! ## Section 2 — Simultaneous Locally-Finite Ambient Homotopy & Filling-Disc Pasting -/

section LocallyFiniteHomotopyPasting

variable {M : Type} [MetricSpace M]
variable {ι : Type*}

/-- **Simultaneous Locally-Finite Ambient Homotopy Pasting (`oai_pasteLocallyFinite_homotopy`)**:
Pastes an arbitrary locally-finite pairwise-disjoint family of ambient isotopies
`h : ι → unitInterval → M ≃ₜ M` (each supported inside closed `K i ⊆ U i` with `h i 0 = refl`)
via `oaiPasteLocallyFinite` into a single continuous global ambient homotopy
`H : C(unitInterval × M, M)` with exact `HalfLine`/`ControlRadius` displacement control. -/
theorem oai_pasteLocallyFinite_homotopy
    (U K : ι → Set M)
    (h : ι → unitInterval → M ≃ₜ M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U)
    (hU_pw : Pairwise (Disjoint on U))
    (hK_cl : ∀ i, IsClosed (K i))
    (hK_sub : ∀ i, K i ⊆ U i)
    (hcont : ∀ i, Continuous (fun p : unitInterval × M => h i p.1 p.2))
    (h0 : ∀ i x, h i 0 x = x)
    (hfix : ∀ i t x, x ∉ K i → h i t x = x) :
    ∃ H : C(unitInterval × M, M),
      (∀ x, H (0, x) = x) ∧
      (∀ x, H (1, x) = oaiPasteLocallyFinite U (fun i => h i 1) hU_open hU_lf hU_pw
        (fun i y hy => hfix i 1 y fun hKi => hy (hK_sub i hKi)) x) ∧
      (∀ i t, ∀ x ∈ U i, H (t, x) = h i t x ∧ H (t, x) ∈ U i) ∧
      (∀ t x, x ∉ ⋃ i, K i → H (t, x) = x) ∧
      (∀ (r : M → HalfLine) (η : ControlRadius),
        (∀ i, HasControlDiameter r η (U i)) →
        ∀ t x, dist (r x) (r (H (t, x))) < η (r x)) := by
  have hfixU : ∀ t i x, x ∉ U i → h i t x = x :=
    fun t i x hx => hfix i t x (fun hKi => hx (hK_sub i hKi))
  let F : unitInterval × M → M := fun p =>
    oaiPasteLocallyFinite U (fun i => h i p.1) hU_open hU_lf hU_pw (hfixU p.1) p.2
  have hK_all_cl : IsClosed (⋃ i, K i) :=
    (hU_lf.subset hK_sub).isClosed_iUnion hK_cl
  have hF_apply : ∀ i t, ∀ x ∈ U i, F (t, x) = h i t x := fun i t x hx =>
    oaiPasteLocallyFinite_apply U (fun j => h j t) hU_open hU_lf hU_pw (hfixU t) i hx
  have hF_inU : ∀ i t, ∀ x ∈ U i, F (t, x) ∈ U i := fun i t x hx => by
    rw [← oaiPasteLocallyFinite_image U (fun j => h j t) hU_open hU_lf hU_pw (hfixU t) i]
    exact ⟨x, hx, rfl⟩
  have hF_offK : ∀ t x, x ∉ ⋃ i, K i → F (t, x) = x := by
    intro t x hx
    by_cases hU : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hU
      rw [hF_apply i t x hi]
      exact hfix i t x (fun hKi => hx (mem_iUnion.mpr ⟨i, hKi⟩))
    · exact oaiPasteLocallyFinite_apply_of_notMem U (fun j => h j t)
        hU_open hU_lf hU_pw (hfixU t) (not_exists.mp hU)
  have hF_cont : Continuous F := by
    rw [continuous_iff_continuousAt]
    rintro ⟨t₀, x₀⟩
    by_cases hx : x₀ ∈ ⋃ i, K i
    · obtain ⟨i, hi⟩ := mem_iUnion.mp hx
      have hEq : F =ᶠ[𝓝 (t₀, x₀)] (fun p : unitInterval × M => h i p.1 p.2) := by
        have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ U i) :=
          isOpen_univ.prod (hU_open i)
        filter_upwards [hopen.mem_nhds ⟨trivial, hK_sub i hi⟩] with p hp
        exact hF_apply i p.1 p.2 hp.2
      exact (hcont i).continuousAt.congr hEq.symm
    · have hEq : F =ᶠ[𝓝 (t₀, x₀)] Prod.snd := by
        have hopen : IsOpen ((Set.univ : Set unitInterval) ×ˢ (⋃ i, K i)ᶜ) :=
          isOpen_univ.prod hK_all_cl.isOpen_compl
        filter_upwards [hopen.mem_nhds ⟨trivial, hx⟩] with p hp
        exact hF_offK p.1 p.2 hp.2
      exact continuous_snd.continuousAt.congr hEq.symm
  refine ⟨⟨F, hF_cont⟩, ?_, fun _ => rfl, fun i t x hx => ⟨hF_apply i t x hx, hF_inU i t x hx⟩,
    hF_offK, ?_⟩
  · intro x
    by_cases hU : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hU
      rw [show (⟨F, hF_cont⟩ : C(unitInterval × M, M)) (0, x) = F (0, x) from rfl,
        hF_apply i 0 x hi, h0 i x]
    · exact oaiPasteLocallyFinite_apply_of_notMem U (fun j => h j 0)
        hU_open hU_lf hU_pw (hfixU 0) (not_exists.mp hU)
  · intro r η hU_diam t x
    by_cases hU : ∃ i, x ∈ U i
    · obtain ⟨i, hi⟩ := hU
      exact hU_diam i x hi (F (t, x)) (hF_inU i t x hi)
    · have hfx : F (t, x) = x :=
        oaiPasteLocallyFinite_apply_of_notMem U (fun j => h j t)
          hU_open hU_lf hU_pw (hfixU t) (not_exists.mp hU)
      change dist (r x) (r (F (t, x))) < η (r x)
      rw [hfx, dist_self]
      exact η.pos (r x)

/-- **Simultaneous Controlled Filling-Disc Update (`oai_pasteLocallyFinite_disc_homotopy`)**:
Given a pasted homotopy `H` from `oai_pasteLocallyFinite_homotopy`, pushes any continuous filling
disc `D : C(ClosedD2, M)` to `D'(u) := H (1, D u)`, keeping the entire homotopy track inside the
controlled star union `Set.range D ∪ ⋃ i ∈ {i | (Set.range D ∩ K i).Nonempty}, U i`! -/
theorem oai_pasteLocallyFinite_disc_homotopy
    (U K : ι → Set M) (hK_sub : ∀ i, K i ⊆ U i)
    (H : C(unitInterval × M, M))
    (hH_inU : ∀ i t, ∀ x ∈ U i, H (t, x) ∈ U i)
    (hH_offK : ∀ t x, x ∉ ⋃ i, K i → H (t, x) = x)
    {r : M → HalfLine} {η : ControlRadius}
    (hU_diam : ∀ i, HasControlDiameter r (chainControlRadius η 3 (by omega)) (U i))
    (D : C(ClosedD2, M))
    (hD_diam : HasControlDiameter r (chainControlRadius η 3 (by omega)) (Set.range D)) :
    let D' : C(ClosedD2, M) := ⟨fun u => H (1, D u),
      H.continuous.comp (continuous_const.prodMk D.continuous)⟩
    let Track : Set M := Set.range (fun p : unitInterval × ClosedD2 => H (p.1, D p.2))
    Track ⊆ Set.range D ∪ ⋃ i ∈ {i : ι | (Set.range D ∩ K i).Nonempty}, U i ∧
    Set.range D' ⊆ Track ∧
    HasControlDiameter r η Track ∧
    HasControlDiameter r η (Set.range D') := by
  intro D' Track
  have hTrack_sub : Track ⊆ Set.range D ∪ ⋃ i ∈ {i : ι | (Set.range D ∩ K i).Nonempty}, U i := by
    rintro _ ⟨⟨t, u⟩, rfl⟩
    by_cases hxK : D u ∈ ⋃ i, K i
    · obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
      right
      exact mem_iUnion₂.mpr ⟨i, ⟨D u, ⟨u, rfl⟩, hiK⟩, hH_inU i t (D u) (hK_sub i hiK)⟩
    · left
      dsimp only
      rw [hH_offK t (D u) hxK]
      exact ⟨u, rfl⟩
  have hD'_sub : Set.range D' ⊆ Track := by
    rintro _ ⟨u, rfl⟩
    exact ⟨(1, u), rfl⟩
  let I_hit := {i : ι // (Set.range D ∩ K i).Nonempty}
  have hStar : HasControlDiameter r η (Set.range D ∪ ⋃ j : I_hit, U j.1) :=
    hasControlDiameter_star_union hD_diam (fun j => hU_diam j.1) fun j =>
      let ⟨x, hxD, hxK⟩ := j.2
      ⟨x, hxD, hK_sub j.1 hxK⟩
  have hTrack_diam : HasControlDiameter r η Track := by
    refine hStar.mono (hTrack_sub.trans (union_subset_union Subset.rfl ?_))
    rintro y hy
    rcases mem_iUnion₂.mp hy with ⟨i, hi, hyU⟩
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hyU⟩
  exact ⟨hTrack_sub, hD'_sub, hTrack_diam, hTrack_diam.mono hD'_sub⟩

end LocallyFiniteHomotopyPasting

/-! ## Section 3 — Simultaneous Locally-Finite `SmoothCap4D` Family Push-Off, Transversality & Sheet Separation -/

section SmoothCapFamilyPushOff

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Diffeomorphism Invariance of `IsManifoldTransverseAt 4` (Forward)**:
Post-composing two `C^∞` maps `α, β : Euc 2 → M` with any global `SmoothDiffeo4D M` preserves
`IsManifoldTransverseAt 4`. -/
lemma oai_isManifoldTransverseAt_postcomp_smoothDiffeo_of
    (Φ : SmoothDiffeo4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y)
    (htr : IsManifoldTransverseAt 4 α β x y) :
    IsManifoldTransverseAt 4 (Φ ∘ α) (Φ ∘ β) x y := by
  intro hEq
  have hEq0 : α x = β y := Φ.injective hEq
  have hspan0 := htr hEq0
  let e₀ := chartAt Euc4 (α x)
  let e₁ := chartAt Euc4 (Φ (α x))
  have he₀_src : α x ∈ e₀.source := mem_chart_source Euc4 (α x)
  have he₁_src : Φ (α x) ∈ e₁.source := mem_chart_source Euc4 (Φ (α x))
  let g : Euc4 → Euc4 := e₁ ∘ Φ ∘ e₀.symm
  let ginv : Euc4 → Euc4 := e₀ ∘ Φ.symm ∘ e₁.symm
  have hg_cd : ContDiffAt ℝ ∞ g (e₀ (α x)) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm (e₀ (α x)) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (α x))
        (e₀.map_source he₀_src)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ (e₀.symm (e₀ (α x))) :=
      Φ.contMDiff_fwd _
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁ (Φ (e₀.symm (e₀ (α x)))) := by
      rw [e₀.left_inv he₀_src]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ (α x))) he₁_src
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₀ (α x)) (h2.comp (e₀ (α x)) h1))
  have hginv_cd : ContDiffAt ℝ ∞ ginv (e₁ (Φ (α x))) := by
    have h1 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₁.symm (e₁ (Φ (α x))) :=
      contMDiffAt_symm_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (Φ (α x)))
        (e₁.map_source he₁_src)
    have h2 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ Φ.symm (e₁.symm (e₁ (Φ (α x)))) :=
      Φ.contMDiff_bwd _
    have h3 : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ (Φ.symm (e₁.symm (e₁ (Φ (α x))))) := by
      rw [e₁.left_inv he₁_src]
      have hsym : Φ.symm (Φ (α x)) = α x := Φ.toHomeomorph.symm_apply_apply (α x)
      rw [hsym]
      exact contMDiffAt_of_mem_maximalAtlas (IsManifold.chart_mem_maximalAtlas (α x)) he₀_src
    exact contMDiffAt_iff_contDiffAt.mp (h3.comp (e₁ (Φ (α x))) (h2.comp (e₁ (Φ (α x))) h1))
  have hg_ginv : (g ∘ ginv) =ᶠ[𝓝 (e₁ (Φ (α x)))] id := by
    have hmem : e₁ (Φ (α x)) ∈ e₁.target := e₁.map_source he₁_src
    have ht1 : Tendsto e₁.symm (𝓝 (e₁ (Φ (α x)))) (𝓝 (Φ (α x))) := by
      have hc : Tendsto e₁.symm (𝓝 (e₁ (Φ (α x)))) (𝓝 (e₁.symm (e₁ (Φ (α x))))) :=
        (e₁.continuousAt_symm hmem).tendsto
      rwa [e₁.left_inv he₁_src] at hc
    have ht2 : Tendsto (fun z => Φ.symm (e₁.symm z)) (𝓝 (e₁ (Φ (α x)))) (𝓝 (α x)) := by
      have hc : Tendsto Φ.symm (𝓝 (Φ (α x))) (𝓝 (Φ.symm (Φ (α x)))) :=
        (Φ.symm.continuous.continuousAt (x := Φ (α x))).tendsto
      have hsym : Φ.symm (Φ (α x)) = α x := Φ.toHomeomorph.symm_apply_apply (α x)
      rw [hsym] at hc
      exact hc.comp ht1
    filter_upwards [e₁.open_target.mem_nhds hmem, ht2.eventually (e₀.open_source.mem_nhds he₀_src)]
      with z hz1 hz2
    change e₁ (Φ (e₀.symm (e₀ (Φ.symm (e₁.symm z))))) = z
    rw [e₀.left_inv hz2]
    have hΦ : Φ (Φ.symm (e₁.symm z)) = e₁.symm z := Φ.toHomeomorph.apply_symm_apply _
    rw [hΦ, e₁.right_inv hz1]
  have hdg_surj : Function.Surjective (fderiv ℝ g (e₀ (α x))).toLinearMap := by
    have hval : ginv (e₁ (Φ (α x))) = e₀ (α x) := by
      change e₀ (Φ.symm (e₁.symm (e₁ (Φ (α x))))) = e₀ (α x)
      rw [e₁.left_inv he₁_src]
      exact congrArg e₀ (Φ.toHomeomorph.symm_apply_apply (α x))
    have hcomp : fderiv ℝ (g ∘ ginv) (e₁ (Φ (α x))) =
        (fderiv ℝ g (ginv (e₁ (Φ (α x))))).comp (fderiv ℝ ginv (e₁ (Φ (α x)))) :=
      fderiv_comp _ (by rw [hval]; exact hg_cd.differentiableAt (by simp))
        (hginv_cd.differentiableAt (by simp))
    rw [hval, hg_ginv.fderiv_eq, fderiv_id] at hcomp
    intro v
    refine ⟨fderiv ℝ ginv (e₁ (Φ (α x))) v, ?_⟩
    have hv := congrArg (fun L : Euc4 →L[ℝ] Euc4 => L v) hcomp.symm
    simpa [ContinuousLinearMap.comp_apply] using hv
  have heα_diff : DifferentiableAt ℝ (e₀ ∘ α) x := by
    have hmd := (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (α x)) he₀_src).comp x hα
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have heβ_diff : DifferentiableAt ℝ (e₀ ∘ β) y := by
    have hmd := (contMDiffAt_of_mem_maximalAtlas
      (IsManifold.chart_mem_maximalAtlas (α x)) (hEq0 ▸ he₀_src)).comp y hβ
    exact (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
  have hα_eq : (e₁ ∘ (Φ ∘ α)) =ᶠ[𝓝 x] (g ∘ (e₀ ∘ α)) := by
    filter_upwards [hα.continuousAt.eventually (e₀.open_source.mem_nhds he₀_src)] with u hu
    change e₁ (Φ (α u)) = e₁ (Φ (e₀.symm (e₀ (α u))))
    rw [e₀.left_inv hu]
  have hβ_eq : (e₁ ∘ (Φ ∘ β)) =ᶠ[𝓝 y] (g ∘ (e₀ ∘ β)) := by
    filter_upwards [hβ.continuousAt.eventually (e₀.open_source.mem_nhds (hEq0 ▸ he₀_src))] with v hv
    change e₁ (Φ (β v)) = e₁ (Φ (e₀.symm (e₀ (β v))))
    rw [e₀.left_inv hv]
  have hfα : fderiv ℝ (e₁ ∘ (Φ ∘ α)) x =
      (fderiv ℝ g (e₀ (α x))).comp (fderiv ℝ (e₀ ∘ α) x) := by
    rw [hα_eq.fderiv_eq]
    exact fderiv_comp x (hg_cd.differentiableAt (by simp)) heα_diff
  have hfβ : fderiv ℝ (e₁ ∘ (Φ ∘ β)) y =
      (fderiv ℝ g (e₀ (α x))).comp (fderiv ℝ (e₀ ∘ β) y) := by
    rw [hβ_eq.fderiv_eq]
    have hβx : (e₀ ∘ β) y = e₀ (α x) := congrArg e₀ hEq0.symm
    rw [← hβx]
    exact fderiv_comp y (by rw [hβx]; exact hg_cd.differentiableAt (by simp)) heβ_diff
  change LinearMap.range (fderiv ℝ (e₁ ∘ (Φ ∘ α)) x).toLinearMap ⊔
    LinearMap.range (fderiv ℝ (e₁ ∘ (Φ ∘ β)) y).toLinearMap = ⊤
  rw [hfα, hfβ]
  refine top_unique fun w _ => ?_
  obtain ⟨u, rfl⟩ := hdg_surj w
  have hu : u ∈ LinearMap.range (fderiv ℝ (e₀ ∘ α) x).toLinearMap ⊔
      LinearMap.range (fderiv ℝ (e₀ ∘ β) y).toLinearMap := by
    rw [hspan0]; trivial
  rcases Submodule.mem_sup.mp hu with ⟨u₁, ⟨v₁, rfl⟩, u₂, ⟨v₂, rfl⟩, rfl⟩
  rw [map_add]
  exact Submodule.add_mem_sup ⟨v₁, rfl⟩ ⟨v₂, rfl⟩

/-- **Diffeomorphism Invariance of `IsManifoldTransverseAt 4` (Iff)**:
Post-composing two `C^∞` maps `α, β : Euc 2 → M` with any global `SmoothDiffeo4D M` preserves
`IsManifoldTransverseAt 4` in both directions. -/
theorem oai_isManifoldTransverseAt_postcomp_smoothDiffeo
    (Φ : SmoothDiffeo4D M) {α β : Euc 2 → M} {x y : Euc 2}
    (hα : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ α x)
    (hβ : ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ β y) :
    IsManifoldTransverseAt 4 (Φ ∘ α) (Φ ∘ β) x y ↔ IsManifoldTransverseAt 4 α β x y := by
  constructor
  · intro h
    have h1 := oai_isManifoldTransverseAt_postcomp_smoothDiffeo_of Φ.symm
      ((Φ.contMDiff_fwd (α x)).comp x hα) ((Φ.contMDiff_fwd (β y)).comp y hβ) h
    have hα_id : Φ.symm ∘ (Φ ∘ α) = α := funext fun u => Φ.toHomeomorph.symm_apply_apply (α u)
    have hβ_id : Φ.symm ∘ (Φ ∘ β) = β := funext fun v => Φ.toHomeomorph.symm_apply_apply (β v)
    rwa [hα_id, hβ_id] at h1
  · exact oai_isManifoldTransverseAt_postcomp_smoothDiffeo_of Φ hα hβ

/-- **Noncompact Smooth Sheet Separation (`oai_pasteLocallyFinite_separate_sheets`)**:
Upgrades the simultaneous sheet-separation argument of
`OAI/DifferentialTopology/Handles/WhitneyDisk/PushOff.lean` (`SheetNeighborhood.exists_separation`)
from compact manifolds + finite bigons + `C^0` `pushMap` to arbitrary noncompact smooth 4-manifolds
+ arbitrary locally-finite pairwise-disjoint open supports `U i` + `C^∞` `SmoothDiffeo4D`s `φ i`!
If all intersections `A ∩ B` lie in `⋃ i, U i` and each local `φ i` clears `B ∩ U i` off `A ∩ U i`,
then `Φ := SmoothDiffeo4D.pasteLocallyFinite U K φ ...` satisfies `Disjoint A (Φ '' B)`! -/
theorem oai_pasteLocallyFinite_separate_sheets
    {ι : Type*} (U K : ι → Set M) (φ : ι → SmoothDiffeo4D M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U)
    (hU_pw : Pairwise (Disjoint on U))
    (hK_cl : ∀ i, IsClosed (K i))
    (hK_sub : ∀ i, K i ⊆ U i)
    (hfix : ∀ i x, x ∉ K i → φ i x = x)
    {A B : Set M}
    (hcov : A ∩ B ⊆ ⋃ i, U i)
    (hsep : ∀ i, Disjoint (A ∩ U i) (φ i '' (B ∩ U i))) :
    Disjoint A (SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix '' B) := by
  let Φ := SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix
  rw [Set.disjoint_left]
  rintro _ hA ⟨y, hyB, rfl⟩
  by_cases hyU : ∃ i, y ∈ U i
  · obtain ⟨i, hi⟩ := hyU
    have hΦy_eq : Φ y = φ i y :=
      SmoothDiffeo4D.pasteLocallyFinite_apply U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i hi
    have hΦy_inU : Φ y ∈ U i := by
      rw [← SmoothDiffeo4D.pasteLocallyFinite_image_U U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i]
      exact ⟨y, hi, rfl⟩
    exact Set.disjoint_left.mp (hsep i) ⟨hA, hΦy_inU⟩ ⟨y, ⟨hyB, hi⟩, hΦy_eq.symm⟩
  · have hfixU : ∀ j x, x ∉ U j → (φ j).toHomeomorph x = x :=
      fun j x hx => hfix j x fun hKj => hx (hK_sub j hKj)
    have hΦy_id : Φ y = y :=
      oaiPasteLocallyFinite_apply_of_notMem U (fun j => (φ j).toHomeomorph)
        hU_open hU_lf hU_pw hfixU (not_exists.mp hyU)
    rw [hΦy_id] at hA
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hcov ⟨hA, hyB⟩)
    exact (not_exists.mp hyU i) hi

/-- **Simultaneous Locally-Finite `SmoothCap4D` Family Push-Off
(`oai_pasteLocallyFinite_push_smoothCapFamily`)**:
Pushes an arbitrary (possibly infinite!) family `C : ∀ a : α, SmoothCap4D (b a)` simultaneously
via `SmoothDiffeo4D.pasteLocallyFinite` in ONE step (zero `Nat.rec` stabilization!), preserving:
1. Exact framing/core/coreMap push-forward `(C' a).disc.framing p = Φ ((C a).disc.framing p)`,
2. Exact double-point set `(C' a).disc.doublePoints = (C a).disc.doublePoints`,
3. Exact `IsManifoldTransverseAt 4` for ALL pairs `(C' a, C' a')`,
4. Exact outer half-collar `{1/2 ≤ ‖p.1‖}` whenever every `K i` avoids outer half-collars,
5. Exact star-union support containment and `HasControlDiameter r η` (from `chainControlRadius η 3`),
6. Exact `LocallyFinite` preservation! -/
theorem oai_pasteLocallyFinite_push_smoothCapFamily
    {ι α : Type*} {K_obs : Set M}
    (U K : ι → Set M) (φ : ι → SmoothDiffeo4D M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U)
    (hU_pw : Pairwise (Disjoint on U))
    (hK_cl : ∀ i, IsClosed (K i))
    (hK_sub : ∀ i, K i ⊆ U i)
    (hfix : ∀ i x, x ∉ K i → φ i x = x)
    (hK_disj_obs : ∀ i, Disjoint (K i) K_obs)
    {b : α → FramedDiskBoundary M K_obs}
    (C : ∀ a : α, SmoothCap4D (b a))
    (hK_disj_bdy : ∀ a i, Disjoint (K i) (Set.range (b a).map)) :
    let Φ : SmoothDiffeo4D M :=
      SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix
    ∃ C' : ∀ a : α, SmoothCap4D (b a),
      (∀ a p, (C' a).disc.framing p = Φ ((C a).disc.framing p)) ∧
      (∀ a u, (C' a).disc.core u = Φ ((C a).disc.core u)) ∧
      (∀ a u, discCoreMap4D (C' a).disc u = Φ (discCoreMap4D (C a).disc u)) ∧
      (∀ a, (C' a).disc.doublePoints = (C a).disc.doublePoints) ∧
      (∀ a, Set.range (C' a).disc.framing ⊆
        Set.range (C a).disc.framing ∪
          ⋃ i ∈ {i : ι | (Set.range (C a).disc.framing ∩ K i).Nonempty}, U i) ∧
      (∀ a a' (u v : Euc 2),
        IsManifoldTransverseAt 4 (discCoreMap4D (C' a).disc) (discCoreMap4D (C' a').disc) u v ↔
        IsManifoldTransverseAt 4 (discCoreMap4D (C a).disc) (discCoreMap4D (C a').disc) u v) ∧
      (∀ a, (∀ i, Disjoint (K i) ((C a).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) →
        ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
          (C' a).disc.framing p = (C a).disc.framing p) ∧
      (LocallyFinite (fun a => Set.range (C a).disc.framing) →
        LocallyFinite (fun a => Set.range (C' a).disc.framing)) ∧
      (∀ (r : M → HalfLine) (η : ControlRadius),
        (∀ i, HasControlDiameter r (chainControlRadius η 3 (by omega)) (U i)) →
        ∀ a, HasControlDiameter r (chainControlRadius η 3 (by omega)) (Set.range (C a).disc.framing) →
          HasControlDiameter r η (Set.range (C' a).disc.framing)) := by
  intro Φ
  have hΦ_offK : ∀ x, x ∉ ⋃ i, K i → Φ x = x := fun x hx =>
    SmoothDiffeo4D.pasteLocallyFinite_apply_of_notMem_K U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix hx
  have hΦ_disj_obs : ∀ a, Disjoint (Φ '' Set.range (C a).disc.framing) K_obs := by
    intro a
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxF, rfl⟩ hxKobs
    by_cases hxK : x ∈ ⋃ i, K i
    · obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
      have hΦx_eq : Φ x = φ i x :=
        SmoothDiffeo4D.pasteLocallyFinite_apply U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i
          (hK_sub i hiK)
      rw [hΦx_eq] at hxKobs
      exact Set.disjoint_left.mp (hK_disj_obs i) (smoothDiffeo4D_mapsTo_of_fix (φ i) (hfix i) hiK) hxKobs
    · rw [hΦ_offK x hxK] at hxKobs
      exact Set.disjoint_left.mp (C a).disc.disjoint_K hxF hxKobs
  have hΦ_fix_bdy : ∀ a (p : attachingRegion), Φ ((b a).map p) = (b a).map p := by
    intro a p
    refine hΦ_offK ((b a).map p) ?_
    intro hxK
    obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
    exact Set.disjoint_left.mp (hK_disj_bdy a i) hiK ⟨p, rfl⟩
  let C' : ∀ a : α, SmoothCap4D (b a) := fun a =>
    (C a).mapDiffeoRel Φ (hΦ_disj_obs a) (hΦ_fix_bdy a)
  have hRange_eq : ∀ a, Set.range (C' a).disc.framing = Φ '' Set.range (C a).disc.framing := by
    intro a
    ext y
    simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨p, rfl⟩; exact ⟨(C a).disc.framing p, ⟨p, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨p, rfl⟩, rfl⟩; exact ⟨p, rfl⟩
  have hCore_cd : ∀ a (u : Euc 2),
      ContMDiffAt (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ (discCoreMap4D (C a).disc) u := by
    intro a u
    have hemb : ContDiff ℝ ∞ (fun w : Euc 2 => euc2ProdToEuc4 (w, (0 : Euc 2))) :=
      euc2ProdToEuc4CLM.contDiff.comp (contDiff_id.prodMk contDiff_const)
    exact ((C a).disc.contMDiff_extMap _).comp u hemb.contDiffAt.contMDiffAt
  refine ⟨C', fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a
    ext p
    change (p.1 ≠ p.2 ∧ Φ ((C a).disc.core p.1) = Φ ((C a).disc.core p.2)) ↔
      (p.1 ≠ p.2 ∧ (C a).disc.core p.1 = (C a).disc.core p.2)
    exact and_congr_right fun _ => Φ.injective.eq_iff
  · intro a
    rw [hRange_eq a]
    exact SmoothDiffeo4D.pasteLocallyFinite_image_subset U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix (Set.range (C a).disc.framing)
  · intro a a' u v
    exact oai_isManifoldTransverseAt_postcomp_smoothDiffeo Φ (hCore_cd a u) (hCore_cd a' v)
  · intro a hHalf p hp
    change Φ ((C a).disc.framing p) = (C a).disc.framing p
    refine hΦ_offK _ ?_
    intro hxK
    obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
    exact Set.disjoint_left.mp (hHalf i) hiK ⟨p, hp, rfl⟩
  · intro hlf
    have hlf' := Φ.locallyFinite_image hlf
    simpa only [← hRange_eq] using hlf'
  · intro r η hU_diam a hCa_diam
    rw [hRange_eq a]
    exact SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix hCa_diam hU_diam

/-- **Combined Simultaneous `SmoothCap4D` Push-Off & Target-Sheet Separation
(`oai_pasteLocallyFinite_push_smoothCapFamily_separate`)**:
One-call Frontier #3 helper (directly targeting `Sub24Piece2_PushOffAndMove` Step F):
pushes an entire locally-finite family `C : ∀ a : α, SmoothCap4D (b a)` simultaneously via
`SmoothDiffeo4D.pasteLocallyFinite`, preserving collars, transversality, double points,
`LocallyFinite`, and `HasControlDiameter`, while ALSO certifying global separation
`Disjoint (Set.range (C' a).disc.core) Z_target` AND global closed-obstacle preservation
`Disjoint (Set.range (C' a).disc.core) Z_keep` whenever all `K i` avoid `Z_keep`! -/
theorem oai_pasteLocallyFinite_push_smoothCapFamily_separate
    {ι α : Type*} {K_obs : Set M}
    (U K : ι → Set M) (φ : ι → SmoothDiffeo4D M)
    (hU_open : ∀ i, IsOpen (U i))
    (hU_lf : LocallyFinite U)
    (hU_pw : Pairwise (Disjoint on U))
    (hK_cl : ∀ i, IsClosed (K i))
    (hK_sub : ∀ i, K i ⊆ U i)
    (hfix : ∀ i x, x ∉ K i → φ i x = x)
    (hK_disj_obs : ∀ i, Disjoint (K i) K_obs)
    {b : α → FramedDiskBoundary M K_obs}
    (C : ∀ a : α, SmoothCap4D (b a))
    (hK_disj_bdy : ∀ a i, Disjoint (K i) (Set.range (b a).map))
    (Z_target : Set M)
    (hcov : ∀ a, Z_target ∩ Set.range (C a).disc.core ⊆ ⋃ i, U i)
    (hsep : ∀ a i, Disjoint (Z_target ∩ U i) (φ i '' (Set.range (C a).disc.core ∩ U i))) :
    let Φ : SmoothDiffeo4D M :=
      SmoothDiffeo4D.pasteLocallyFinite U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix
    ∃ C' : ∀ a : α, SmoothCap4D (b a),
      (∀ a p, (C' a).disc.framing p = Φ ((C a).disc.framing p)) ∧
      (∀ a u, (C' a).disc.core u = Φ ((C a).disc.core u)) ∧
      (∀ a, Disjoint (Set.range (C' a).disc.core) Z_target) ∧
      (∀ a (Z_keep : Set M),
        Disjoint (Set.range (C a).disc.core) Z_keep →
        (∀ i, Disjoint (K i) Z_keep) →
        Disjoint (Set.range (C' a).disc.core) Z_keep) ∧
      (∀ a (Z_open : Set M),
        Disjoint ((C a).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z_open →
        (∀ i, Disjoint (K i) Z_open) →
        Disjoint ((C' a).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) Z_open) ∧
      (∀ a, (∀ i, Disjoint (K i) ((C a).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})) →
        ∀ p : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
          (C' a).disc.framing p = (C a).disc.framing p) ∧
      (∀ (r : M → HalfLine) (η : ControlRadius),
        (∀ i, HasControlDiameter r (chainControlRadius η 3 (by omega)) (U i)) →
        ∀ a, HasControlDiameter r (chainControlRadius η 3 (by omega)) (Set.range (C a).disc.framing) →
          HasControlDiameter r η (Set.range (C' a).disc.framing)) := by
  intro Φ
  obtain ⟨C', hfr, hcore, _, _, _, _, hhalf, _, hdiam⟩ :=
    oai_pasteLocallyFinite_push_smoothCapFamily U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix
      hK_disj_obs C hK_disj_bdy
  have hΦ_offK : ∀ x, x ∉ ⋃ i, K i → Φ x = x := fun x hx =>
    SmoothDiffeo4D.pasteLocallyFinite_apply_of_notMem_K U K φ
      hU_open hU_lf hU_pw hK_cl hK_sub hfix hx
  have hRange_core : ∀ a, Set.range (C' a).disc.core = Φ '' Set.range (C a).disc.core := by
    intro a; ext y; simp only [Set.mem_range, Set.mem_image]
    constructor
    · rintro ⟨u, rfl⟩; exact ⟨(C a).disc.core u, ⟨u, rfl⟩, (hcore a u).symm⟩
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩; exact ⟨u, hcore a u⟩
  have hkeep_img : ∀ (S Z_keep : Set M),
      Disjoint S Z_keep → (∀ i, Disjoint (K i) Z_keep) → Disjoint (Φ '' S) Z_keep := by
    intro S Z_keep hSZ hKZ
    rw [Set.disjoint_left]
    rintro _ ⟨x, hxS, rfl⟩ hxZ
    by_cases hxK : x ∈ ⋃ i, K i
    · obtain ⟨i, hiK⟩ := mem_iUnion.mp hxK
      have hΦx : Φ x = φ i x :=
        SmoothDiffeo4D.pasteLocallyFinite_apply U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix i
          (hK_sub i hiK)
      rw [hΦx] at hxZ
      exact Set.disjoint_left.mp (hKZ i) (smoothDiffeo4D_mapsTo_of_fix (φ i) (hfix i) hiK) hxZ
    · rw [hΦ_offK x hxK] at hxZ
      exact Set.disjoint_left.mp hSZ hxS hxZ
  refine ⟨C', hfr, hcore, ?_, ?_, ?_, hhalf, hdiam⟩
  · intro a
    rw [hRange_core a]
    exact (oai_pasteLocallyFinite_separate_sheets U K φ hU_open hU_lf hU_pw hK_cl hK_sub hfix
      (hcov a) (hsep a)).symm
  · intro a Z_keep hCZ hKZ
    rw [hRange_core a]
    exact hkeep_img _ _ hCZ hKZ
  · intro a Z_open hCZ hKZ
    have hOpen_eq : (C' a).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2} =
        Φ '' ((C a).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) := by
      ext y; simp only [Set.mem_image]
      constructor
      · rintro ⟨u, hu, rfl⟩; exact ⟨(C a).disc.core u, ⟨u, hu, rfl⟩, (hcore a u).symm⟩
      · rintro ⟨_, ⟨u, hu, rfl⟩, rfl⟩; exact ⟨u, hu, hcore a u⟩
    rw [hOpen_eq]
    exact hkeep_img _ _ hCZ hKZ

end SmoothCapFamilyPushOff

#print axioms oaiPasteLocallyFinite
#print axioms oaiPasteLocallyFinite_control
#print axioms oaiExtendOfOpenEmbedding
#print axioms SmoothDiffeo4D.pasteLocallyFinite
#print axioms SmoothDiffeo4D.pasteLocallyFinite_control_le
#print axioms SmoothDiffeo4D.pasteLocallyFinite_control_lt
#print axioms SmoothDiffeo4D.pasteLocallyFinite_hasControlDiameter
#print axioms SmoothDiffeo4D.isClosed_iUnion_image_of_locallyFinite
#print axioms oai_extendOfOpenEmbedding_smoothDiffeo
#print axioms oai_pasteLocallyFinite_homotopy
#print axioms oai_pasteLocallyFinite_disc_homotopy
#print axioms oai_isManifoldTransverseAt_postcomp_smoothDiffeo
#print axioms oai_pasteLocallyFinite_separate_sheets
#print axioms oai_pasteLocallyFinite_push_smoothCapFamily
#print axioms oai_pasteLocallyFinite_push_smoothCapFamily_separate

end Poincare4DModern.Core
