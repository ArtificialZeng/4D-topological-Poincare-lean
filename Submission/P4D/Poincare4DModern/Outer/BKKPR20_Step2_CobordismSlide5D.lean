import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ModelHandleSlide5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 2B — In-Place 5D Cobordism Tube Shrinking & Parallel Handle Slides
(Zero Quotient Spaces, Zero Smooth Structure on Modified 5-Manifolds!)

This module lifts the purely topological 5D model homeomorphisms of `BKKPR20_Step2_ModelHandleSlide5D`
(`L5`, `tubeToL5Bot`, `peelCollarL5Homeo`, `shrinkL5`) onto ANY `Regular23HandleCobordism5D`:

1. **Part 1 — Locally Finite Block Pasting & 4D Invariance of Domain**:
   - `blockPasteHomeo` with explicit pointwise evaluation lemmas `_apply_K`, `_apply_out`,
     `_symm_apply_L`, `_symm_apply_out`.
   - `isOpen_hiTube_interior_4d`, `isOpen_loTube_interior_4d`, `isOpen_ball3ProdSphere2_interior_4d`.
2. **Part 2 — Unified Half-Cobordism Interface (`RegularUpper3Half5D`) & 2/3-Handle Duality**:
   - Captures the `hi`-side of `Regular23HandleCobordism5D` verbatim (`toUpperHalf` / `replaceUpperHalf`),
     AND the upside-down `lo`-side via `Prod.swap`, `modelH2ToDiskCap ↔ modelH3ToDiskCap`, and
     `t ↦ 1 - 3*t` (`toDualLowerHalf` / `replaceLowerHalf`).
   - Thus every shrinking and sliding theorem proved ONCE for `RegularUpper3Half5D` immediately yields
     both 3-handle operations on `R.hi` AND 2-handle operations on `R.lo`!
3. **Part 3 — `L5` Handle-Neighborhood Embeddings & Simultaneous Tube Shrinking**:
   - `topSliceUpperHalf H j : closedBall (0 : Euc 3) 2 × unitSphere 2 → M₁`
   - `embL5UpperHalf H j s₀ : L5 → W_hi` (compact closed embedding matching `H.hi.botEmb ∘ H.hiTube j`
     on `L5Bot` and having open interior in `W_hi`).
   - `pullbackUpperHalf_5d` and **`shrinkUpperHalf_5d`** → `shrinkUpper3Handles_5d` &
     `shrinkLower2Handles_5d`.
4. **Part 4 — Peeled Slice `UpperHalfPeeledSlice` & Simultaneous Parallel Handle Slides**:
   - `UpperHalfPeeledSlice H S_active : Set W_hi` (zero quotient space: literally a subtype of `W_hi`!)
     containing `M_mid \ ⋃_{b ∉ S_active} int(C b)` AND the full surgered belt charts
     `ball (0 : Euc 3) 2 × unitSphere 2` of every `b ∉ S_active` as open embeddings!
   - `peelCollarHomeo_upperHalf` and **`slideUpperHalf_5d`** → `slideUpper3Handles_5d` &
     `slideLower2Handles_5d`, fixing `botEmb`, all inactive handles `H3 b` (`b ∉ S_active`), and the
     entire opposite half of the cobordism!
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

/-! ## Part 1 — Locally Finite Block Pasting & 4D Invariance of Domain Helpers -/

section Part1BlockPasteAndIOD

/-- Explicit locally finite block pasting function. -/
def blockPasteFun {W Y ι : Type*}
    (K : ι → Set W) (U : ι → Set W)
    (hUK : ∀ i, U i ⊆ K i)
    (eOut : ((⋃ i, U i)ᶜ : Set W) → Y)
    (eBlock : ∀ i, K i → Y) (x : W) : Y :=
  open Classical in
  if hx : ∃ i, x ∈ K i then eBlock hx.choose ⟨x, hx.choose_spec⟩
  else eOut ⟨x, fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨i, hi⟩
    exact hx ⟨i, hUK i hi⟩⟩

lemma blockPasteFun_apply_K {W Y ι : Type*}
    {K U : ι → Set W} (hUK : ∀ i, U i ⊆ K i) (hK_disj : Pairwise (Disjoint on K))
    {eOut : ((⋃ i, U i)ᶜ : Set W) → Y} {eBlock : ∀ i, K i → Y}
    {i : ι} {x : W} (hx : x ∈ K i) :
    blockPasteFun K U hUK eOut eBlock x = eBlock i ⟨x, hx⟩ := by
  classical
  have hex : ∃ j, x ∈ K j := ⟨i, hx⟩
  unfold blockPasteFun
  rw [dif_pos hex]
  have heq : hex.choose = i := by
    by_contra hne
    exact Set.disjoint_left.mp (hK_disj hne) hex.choose_spec hx
  subst heq; rfl

lemma blockPasteFun_apply_out {W Y ι : Type*}
    {K U : ι → Set W} (hUK : ∀ i, U i ⊆ K i) (hK_disj : Pairwise (Disjoint on K))
    {eOut : ((⋃ i, U i)ᶜ : Set W) → Y} {eBlock : ∀ i, K i → Y}
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      eBlock i ⟨x, hxK⟩ = eOut ⟨x, hxOut⟩)
    {x : W} (hxOut : x ∈ (⋃ j, U j)ᶜ) :
    blockPasteFun K U hUK eOut eBlock x = eOut ⟨x, hxOut⟩ := by
  classical
  by_cases hex : ∃ i, x ∈ K i
  · rcases hex with ⟨i, hxi⟩
    rw [blockPasteFun_apply_K hUK hK_disj hxi, hagree i x hxi hxOut]
  · unfold blockPasteFun; rw [dif_neg hex]

lemma continuous_blockPasteFun {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {K U : ι → Set W}
    (hK_closed : ∀ i, IsClosed (K i)) (hU_open : ∀ i, IsOpen (U i))
    (hUK : ∀ i, U i ⊆ K i) (hK_lf : LocallyFinite K) (hK_disj : Pairwise (Disjoint on K))
    {eOut : ((⋃ i, U i)ᶜ : Set W) → Y} (heOut : Continuous eOut)
    {eBlock : ∀ i, K i → Y} (heBlock : ∀ i, Continuous (eBlock i))
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      eBlock i ⟨x, hxK⟩ = eOut ⟨x, hxOut⟩) :
    Continuous (blockPasteFun K U hUK eOut eBlock) := by
  classical
  let Wout : Set W := (⋃ i, U i)ᶜ
  have hWout_closed : IsClosed Wout := (isOpen_iUnion hU_open).isClosed_compl
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨O, hOnhds, hOfin⟩ := hK_lf x
  let F : Finset ι := hOfin.toFinset
  have hcov : O ⊆ Wout ∪ ⋃ i ∈ F, K i := by
    intro z hzO
    by_cases hz : z ∈ Wout
    · exact Or.inl hz
    · right
      rw [Set.mem_compl_iff, not_not] at hz
      rcases mem_iUnion.mp hz with ⟨i, hzi⟩
      exact mem_biUnion (hOfin.mem_toFinset.mpr ⟨z, hUK i hzi, hzO⟩) (hUK i hzi)
  have hcont_out : ContinuousOn (blockPasteFun K U hUK eOut eBlock) Wout := by
    rw [continuousOn_iff_continuous_domRestrict]
    exact heOut.congr fun z => (blockPasteFun_apply_out hUK hK_disj hagree z.2).symm
  have hcont_K : ∀ i, ContinuousOn (blockPasteFun K U hUK eOut eBlock) (K i) := fun i => by
    rw [continuousOn_iff_continuous_domRestrict]
    exact (heBlock i).congr fun z => (blockPasteFun_apply_K hUK hK_disj z.2).symm
  have hcont_union : ContinuousOn (blockPasteFun K U hUK eOut eBlock) (Wout ∪ ⋃ i ∈ F, K i) := by
    refine hcont_out.union_of_isClosed ?_ hWout_closed
      (F.finite_toSet.isClosed_biUnion fun i _ => hK_closed i)
    induction F using Finset.induction_on with
    | empty => simp [continuousOn_empty]
    | insert a s _ ih =>
      have heq : (⋃ i ∈ insert a s, K i) = K a ∪ ⋃ i ∈ s, K i := by simp
      rw [heq]
      exact (hcont_K a).union_of_isClosed ih (hK_closed a)
        (s.finite_toSet.isClosed_biUnion fun i _ => hK_closed i)
  exact hcont_union.continuousAt (Filter.mem_of_superset hOnhds hcov)

/-- **Transparent Locally Finite Block Pasting Homeomorphism (`blockPasteHomeo`)**:
Same hypotheses as `paste_locallyFinite_block_homeomorph`, with transparent `blockPasteFun` so
pointwise evaluation on blocks and on the exterior is immediate via `blockPasteHomeo_apply_K`,
`blockPasteHomeo_apply_out`, `blockPasteHomeo_symm_apply_L`, `blockPasteHomeo_symm_apply_out`. -/
def blockPasteHomeo {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    (K : ι → Set W) (U : ι → Set W)
    (L : ι → Set Y) (V : ι → Set Y)
    (hK_closed : ∀ i, IsClosed (K i)) (hL_closed : ∀ i, IsClosed (L i))
    (hU_open : ∀ i, IsOpen (U i)) (hV_open : ∀ i, IsOpen (V i))
    (hUK : ∀ i, U i ⊆ K i) (hVL : ∀ i, V i ⊆ L i)
    (hK_lf : LocallyFinite K) (hL_lf : LocallyFinite L)
    (hK_disj : Pairwise (Disjoint on K)) (hL_disj : Pairwise (Disjoint on L))
    (eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y))
    (eBlock : ∀ i, K i ≃ₜ L i)
    (hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i)
    (hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1) : W ≃ₜ Y :=
  have hagree_inv : ∀ i (y : Y) (hyL : y ∈ L i) (hyOut : y ∈ (⋃ j, V j)ᶜ),
      ((eBlock i).symm ⟨y, hyL⟩).1 = (eOut.symm ⟨y, hyOut⟩).1 := by
    intro i y hyL hyOut
    set x := (eBlock i).symm ⟨y, hyL⟩
    have hxnotU : x.1 ∉ U i := by
      intro hxi
      have hyV : (eBlock i x).1 ∈ V i := (hmaps_UV i x).mp hxi
      have hyeq : (eBlock i x).1 = y := congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
      rw [hyeq] at hyV
      exact hyOut (mem_iUnion.mpr ⟨i, hyV⟩)
    have hxOut : x.1 ∈ (⋃ j, U j)ᶜ := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨j, hxj⟩
      by_cases hij : j = i
      · exact hxnotU (hij ▸ hxj)
      · exact Set.disjoint_left.mp (hK_disj hij) (hUK j hxj) x.2
    have hval : (eOut ⟨x.1, hxOut⟩).1 = y := by
      rw [← hagree i x.1 x.2 hxOut]
      exact congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
    have hsub : eOut ⟨x.1, hxOut⟩ = ⟨y, hyOut⟩ := Subtype.ext hval
    have hinv := congrArg (fun p => (eOut.symm p).1) hsub
    simpa [eOut.symm_apply_apply] using hinv
  { toFun := blockPasteFun K U hUK (fun x => (eOut x).1) (fun i x => (eBlock i x).1)
    invFun := blockPasteFun L V hVL (fun y => (eOut.symm y).1) (fun i y => ((eBlock i).symm y).1)
    left_inv := fun x => by
      by_cases hex : ∃ i, x ∈ K i
      · rcases hex with ⟨i, hxK⟩
        rw [blockPasteFun_apply_K hUK hK_disj hxK,
          blockPasteFun_apply_K hVL hL_disj (eBlock i ⟨x, hxK⟩).2]
        exact congrArg Subtype.val ((eBlock i).symm_apply_apply ⟨x, hxK⟩)
      · have hxOut : x ∈ (⋃ i, U i)ᶜ := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨i, hi⟩; exact hex ⟨i, hUK i hi⟩
        rw [blockPasteFun_apply_out hUK hK_disj hagree hxOut,
          blockPasteFun_apply_out hVL hL_disj hagree_inv (eOut ⟨x, hxOut⟩).2]
        exact congrArg Subtype.val (eOut.symm_apply_apply ⟨x, hxOut⟩)
    right_inv := fun y => by
      by_cases hex : ∃ i, y ∈ L i
      · rcases hex with ⟨i, hyL⟩
        rw [blockPasteFun_apply_K hVL hL_disj hyL,
          blockPasteFun_apply_K hUK hK_disj ((eBlock i).symm ⟨y, hyL⟩).2]
        exact congrArg Subtype.val ((eBlock i).apply_symm_apply ⟨y, hyL⟩)
      · have hyOut : y ∈ (⋃ i, V i)ᶜ := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨i, hi⟩; exact hex ⟨i, hVL i hi⟩
        rw [blockPasteFun_apply_out hVL hL_disj hagree_inv hyOut,
          blockPasteFun_apply_out hUK hK_disj hagree (eOut.symm ⟨y, hyOut⟩).2]
        exact congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hyOut⟩)
    continuous_toFun := continuous_blockPasteFun hK_closed hU_open hUK hK_lf hK_disj
      (continuous_subtype_val.comp eOut.continuous)
      (fun i => continuous_subtype_val.comp (eBlock i).continuous) hagree
    continuous_invFun := continuous_blockPasteFun hL_closed hV_open hVL hL_lf hL_disj
      (continuous_subtype_val.comp eOut.symm.continuous)
      (fun i => continuous_subtype_val.comp (eBlock i).symm.continuous) hagree_inv }

lemma blockPasteHomeo_apply_K {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {K U : ι → Set W} {L V : ι → Set Y}
    {hK_closed : ∀ i, IsClosed (K i)} {hL_closed : ∀ i, IsClosed (L i)}
    {hU_open : ∀ i, IsOpen (U i)} {hV_open : ∀ i, IsOpen (V i)}
    {hUK : ∀ i, U i ⊆ K i} {hVL : ∀ i, V i ⊆ L i}
    {hK_lf : LocallyFinite K} {hL_lf : LocallyFinite L}
    {hK_disj : Pairwise (Disjoint on K)} {hL_disj : Pairwise (Disjoint on L)}
    {eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y)}
    {eBlock : ∀ i, K i ≃ₜ L i}
    {hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i}
    {hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1}
    {i : ι} {x : W} (hx : x ∈ K i) :
    blockPasteHomeo K U L V hK_closed hL_closed hU_open hV_open hUK hVL hK_lf hL_lf
      hK_disj hL_disj eOut eBlock hmaps_UV hagree x = (eBlock i ⟨x, hx⟩).1 := by
  change blockPasteFun K U hUK (fun x => (eOut x).1) (fun i x => (eBlock i x).1) x = (eBlock i ⟨x, hx⟩).1
  exact blockPasteFun_apply_K hUK hK_disj hx

lemma blockPasteHomeo_apply_out {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {K U : ι → Set W} {L V : ι → Set Y}
    {hK_closed : ∀ i, IsClosed (K i)} {hL_closed : ∀ i, IsClosed (L i)}
    {hU_open : ∀ i, IsOpen (U i)} {hV_open : ∀ i, IsOpen (V i)}
    {hUK : ∀ i, U i ⊆ K i} {hVL : ∀ i, V i ⊆ L i}
    {hK_lf : LocallyFinite K} {hL_lf : LocallyFinite L}
    {hK_disj : Pairwise (Disjoint on K)} {hL_disj : Pairwise (Disjoint on L)}
    {eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y)}
    {eBlock : ∀ i, K i ≃ₜ L i}
    {hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i}
    {hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1}
    {x : W} (hxOut : x ∈ (⋃ j, U j)ᶜ) :
    blockPasteHomeo K U L V hK_closed hL_closed hU_open hV_open hUK hVL hK_lf hL_lf
      hK_disj hL_disj eOut eBlock hmaps_UV hagree x = (eOut ⟨x, hxOut⟩).1 := by
  change blockPasteFun K U hUK (fun x => (eOut x).1) (fun i x => (eBlock i x).1) x = (eOut ⟨x, hxOut⟩).1
  exact blockPasteFun_apply_out hUK hK_disj hagree hxOut

lemma blockPasteHomeo_symm_apply_L {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {K U : ι → Set W} {L V : ι → Set Y}
    {hK_closed : ∀ i, IsClosed (K i)} {hL_closed : ∀ i, IsClosed (L i)}
    {hU_open : ∀ i, IsOpen (U i)} {hV_open : ∀ i, IsOpen (V i)}
    {hUK : ∀ i, U i ⊆ K i} {hVL : ∀ i, V i ⊆ L i}
    {hK_lf : LocallyFinite K} {hL_lf : LocallyFinite L}
    {hK_disj : Pairwise (Disjoint on K)} {hL_disj : Pairwise (Disjoint on L)}
    {eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y)}
    {eBlock : ∀ i, K i ≃ₜ L i}
    {hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i}
    {hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1}
    {i : ι} {y : Y} (hy : y ∈ L i) :
    (blockPasteHomeo K U L V hK_closed hL_closed hU_open hV_open hUK hVL hK_lf hL_lf
      hK_disj hL_disj eOut eBlock hmaps_UV hagree).symm y = ((eBlock i).symm ⟨y, hy⟩).1 := by
  change blockPasteFun L V hVL (fun y => (eOut.symm y).1) (fun i y => ((eBlock i).symm y).1) y =
    ((eBlock i).symm ⟨y, hy⟩).1
  exact blockPasteFun_apply_K hVL hL_disj hy

lemma blockPasteHomeo_symm_apply_out {W Y ι : Type*} [TopologicalSpace W] [TopologicalSpace Y]
    {K U : ι → Set W} {L V : ι → Set Y}
    {hK_closed : ∀ i, IsClosed (K i)} {hL_closed : ∀ i, IsClosed (L i)}
    {hU_open : ∀ i, IsOpen (U i)} {hV_open : ∀ i, IsOpen (V i)}
    {hUK : ∀ i, U i ⊆ K i} {hVL : ∀ i, V i ⊆ L i}
    {hK_lf : LocallyFinite K} {hL_lf : LocallyFinite L}
    {hK_disj : Pairwise (Disjoint on K)} {hL_disj : Pairwise (Disjoint on L)}
    {eOut : ((⋃ i, U i)ᶜ : Set W) ≃ₜ ((⋃ i, V i)ᶜ : Set Y)}
    {eBlock : ∀ i, K i ≃ₜ L i}
    {hmaps_UV : ∀ i (x : K i), x.1 ∈ U i ↔ (eBlock i x).1 ∈ V i}
    {hagree : ∀ i (x : W) (hxK : x ∈ K i) (hxOut : x ∈ (⋃ j, U j)ᶜ),
      (eBlock i ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1}
    {y : Y} (hyOut : y ∈ (⋃ j, V j)ᶜ) :
    (blockPasteHomeo K U L V hK_closed hL_closed hU_open hV_open hUK hVL hK_lf hL_lf
      hK_disj hL_disj eOut eBlock hmaps_UV hagree).symm y = (eOut.symm ⟨y, hyOut⟩).1 := by
  let e := blockPasteHomeo K U L V hK_closed hL_closed hU_open hV_open hUK hVL hK_lf hL_lf
    hK_disj hL_disj eOut eBlock hmaps_UV hagree
  apply e.injective
  rw [e.apply_symm_apply]
  have hxOut : (eOut.symm ⟨y, hyOut⟩).1 ∈ (⋃ j, U j)ᶜ := (eOut.symm ⟨y, hyOut⟩).2
  change y = e (eOut.symm ⟨y, hyOut⟩).1
  rw [blockPasteHomeo_apply_out hxOut]
  exact (congrArg Subtype.val (eOut.apply_symm_apply ⟨y, hyOut⟩)).symm

/-- 4D Invariance of Domain for radius-2 `S² × closedBall 0 2` attaching tubes. -/
theorem isOpen_hiTube_interior_4d {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {q | ‖q.2.1‖ < 2}) := by
  let β : unitSphere 3 × unitDisk 2 → M := fun p =>
    f (p.1, ⟨(2 : ℝ) • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
      have h1 : ‖p.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      linarith⟩)
  have hβ_cont : Continuous β :=
    hf_cont.comp (continuous_fst.prodMk
      ((continuous_const (y := (2 : ℝ)).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _))
  have hβ_inj : Function.Injective β := fun p₁ p₂ hEq => by
    have h := hf_inj hEq
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h2' : (2 : ℝ) • p₁.2.1 = (2 : ℝ) • p₂.2.1 := congrArg Subtype.val h2
    exact Prod.ext h1 (Subtype.ext (smul_right_injective (Euc 2) (by norm_num : (2 : ℝ) ≠ 0) h2'))
  have hImg : f '' {q | ‖q.2.1‖ < 2} = β '' (Set.univ ×ˢ {y : unitDisk 2 | ‖y.1‖ < 1}) := by
    ext m; constructor
    · rintro ⟨⟨θ, w⟩, hw, rfl⟩
      have hw' : ‖w.1‖ < 2 := hw
      refine ⟨(θ, ⟨(2⁻¹ : ℝ) • w.1, by
        show (2⁻¹ : ℝ) • w.1 ∈ Metric.closedBall (0 : Euc 2) 1
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]
        linarith⟩), ⟨mem_univ _, ?_⟩, ?_⟩
      · change ‖(2⁻¹ : ℝ) • w.1‖ < 1
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
      · change f (θ, ⟨(2 : ℝ) • ((2⁻¹ : ℝ) • w.1), _⟩) = f (θ, w)
        congr 1; refine Prod.ext rfl (Subtype.ext ?_)
        change (2 : ℝ) • ((2⁻¹ : ℝ) • w.1) = w.1; rw [smul_smul]; norm_num
    · rintro ⟨⟨θ, y⟩, ⟨_, hy⟩, rfl⟩
      have hy' : ‖y.1‖ < 1 := hy
      refine ⟨(θ, ⟨(2 : ℝ) • y.1, _⟩), ?_, rfl⟩
      change ‖(2 : ℝ) • y.1‖ < 2
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num)]; linarith
  rw [hImg]
  exact isOpen_openSphereTube_of_continuous_injective_4d β hβ_cont hβ_inj

/-- 4D Invariance of Domain for radius-2 `closedBall 0 2 × S²` belt tubes. -/
theorem isOpen_loTube_interior_4d {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    (f : Metric.closedBall (0 : Euc 2) 2 × unitSphere 3 → M)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {q | ‖q.1.1‖ < 2}) := by
  let g : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 → M := fun p => f (p.2, p.1)
  have hImg : f '' {q | ‖q.1.1‖ < 2} = g '' {q | ‖q.2.1‖ < 2} := by
    ext m; constructor
    · rintro ⟨⟨u, θ⟩, hu, rfl⟩; exact ⟨(θ, u), hu, rfl⟩
    · rintro ⟨⟨θ, u⟩, hu, rfl⟩; exact ⟨(u, θ), hu, rfl⟩
  rw [hImg]
  exact isOpen_hiTube_interior_4d g (hf_cont.comp (continuous_snd.prodMk continuous_fst))
    fun p₁ p₂ hEq => by
      have h := hf_inj hEq; exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)

/-- Local circle chart rotating `u₀ ∈ unitSphere 2` by angle `t : ℝ`. -/
def rotUnitSphere2 (u₀ : unitSphere 2) (t : ℝ) : unitSphere 2 :=
  ⟨WithLp.toLp 2 ![Real.cos t * u₀.1 0 - Real.sin t * u₀.1 1,
      Real.sin t * u₀.1 0 + Real.cos t * u₀.1 1], by
    have hu : (u₀.1 0) ^ 2 + (u₀.1 1) ^ 2 = 1 := by
      have h1 : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
      have hsq : ‖u₀.1‖ ^ 2 = ∑ i : Fin 2, ‖u₀.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq u₀.1
      rw [h1, one_pow, Fin.sum_univ_two] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm]
    have hsq : ‖WithLp.toLp 2 ![Real.cos t * u₀.1 0 - Real.sin t * u₀.1 1,
        Real.sin t * u₀.1 0 + Real.cos t * u₀.1 1]‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      have hsc := Real.sin_sq_add_cos_sq t
      nlinarith
    nlinarith [norm_nonneg (WithLp.toLp 2 ![Real.cos t * u₀.1 0 - Real.sin t * u₀.1 1,
      Real.sin t * u₀.1 0 + Real.cos t * u₀.1 1])]⟩

lemma rotUnitSphere2_zero (u₀ : unitSphere 2) : rotUnitSphere2 u₀ 0 = u₀ := by
  apply Subtype.ext; ext i
  match i with
  | 0 => simp [rotUnitSphere2]
  | 1 => simp [rotUnitSphere2]

lemma rotUnitSphere2_injOn (u₀ : unitSphere 2) :
    Set.InjOn (rotUnitSphere2 u₀) (Set.Ioo (-(Real.pi / 2)) (Real.pi / 2)) := by
  intro t₁ ht₁ t₂ ht₂ hEq
  have hu : (u₀.1 0) ^ 2 + (u₀.1 1) ^ 2 = 1 := by
    have h1 : ‖u₀.1‖ = 1 := mem_sphere_zero_iff_norm.mp u₀.2
    have hsq : ‖u₀.1‖ ^ 2 = ∑ i : Fin 2, ‖u₀.1 i‖ ^ 2 := EuclideanSpace.norm_sq_eq u₀.1
    rw [h1, one_pow, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs] using hsq.symm
  have h0 : Real.cos t₁ * u₀.1 0 - Real.sin t₁ * u₀.1 1 =
      Real.cos t₂ * u₀.1 0 - Real.sin t₂ * u₀.1 1 :=
    congrArg (fun v : unitSphere 2 => v.1 0) hEq
  have h1 : Real.sin t₁ * u₀.1 0 + Real.cos t₁ * u₀.1 1 =
      Real.sin t₂ * u₀.1 0 + Real.cos t₂ * u₀.1 1 :=
    congrArg (fun v : unitSphere 2 => v.1 1) hEq
  have hsin : Real.sin t₁ = Real.sin t₂ := by
    have hcomb := congrArg (fun x => -(u₀.1 1) * x) h0
    have hcomb2 := congrArg (fun x => u₀.1 0 * x) h1
    nlinarith
  exact Real.strictMonoOn_sin.injOn (Set.Ioo_subset_Icc_self ht₁) (Set.Ioo_subset_Icc_self ht₂) hsin

/-- **4D Invariance of Domain for `closedBall (0 : Euc 3) r × unitSphere 2` in Any 4-Manifold**:
Any continuous injective map `f : closedBall (0 : Euc 3) r × unitSphere 2 → M` (`r > 0`) into a
`ChartedSpace Euc4 M` automatically maps `{‖x‖ < r} × S¹` onto an open subset of `M`! -/
theorem isOpen_ball3ProdSphere2_interior_4d {M : Type*} [TopologicalSpace M] [ChartedSpace Euc4 M]
    {r : ℝ} (hr : 0 < r) (f : Metric.closedBall (0 : Euc 3) r × unitSphere 2 → M)
    (hf_cont : Continuous f) (hf_inj : Function.Injective f) :
    IsOpen (f '' {q | ‖q.1.1‖ < r}) := by
  rw [isOpen_iff_mem_nhds]
  rintro m ⟨⟨x₀, u₀⟩, hx₀, rfl⟩
  let toEuc3 : Euc4 → Euc 3 := fun v => WithLp.toLp 2 ![v 0, v 1, v 2]
  have htoEuc3_cont : Continuous toEuc3 :=
    (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => by
      match i with
      | 0 => exact PiLp.continuous_apply 2 _ 0
      | 1 => exact PiLp.continuous_apply 2 _ 1
      | 2 => exact PiLp.continuous_apply 2 _ 2)
  let V : Set Euc4 := {v | ‖toEuc3 v‖ < r ∧ -(Real.pi / 2) < v 3 ∧ v 3 < Real.pi / 2}
  have hV_open : IsOpen V :=
    (isOpen_lt htoEuc3_cont.norm continuous_const).inter
      ((isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 3)).inter
        (isOpen_lt (PiLp.continuous_apply 2 _ 3) continuous_const))
  let g : V → M := fun v =>
    f (⟨toEuc3 v.1, mem_closedBall_zero_iff.mpr (le_of_lt v.2.1)⟩, rotUnitSphere2 u₀ (v.1 3))
  have hrot_cont : Continuous (rotUnitSphere2 u₀) := by
    apply continuous_induced_rng.mpr
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    match i with
    | 0 => exact (Real.continuous_cos.mul continuous_const).sub (Real.continuous_sin.mul continuous_const)
    | 1 => exact (Real.continuous_sin.mul continuous_const).add (Real.continuous_cos.mul continuous_const)
  have hg_cont : Continuous g :=
    hf_cont.comp (((htoEuc3_cont.comp continuous_subtype_val).subtype_mk _).prodMk
      (hrot_cont.comp ((PiLp.continuous_apply 2 _ 3).comp continuous_subtype_val)))
  have hg_inj : Function.Injective g := fun v₁ v₂ hEq => by
    have h := hf_inj hEq
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have h1' : toEuc3 v₁.1 = toEuc3 v₂.1 := congrArg Subtype.val h1
    have h3 : v₁.1 3 = v₂.1 3 := rotUnitSphere2_injOn u₀ v₁.2.2 v₂.2.2 h2
    apply Subtype.ext; ext i
    match i with
    | 0 => exact congrArg (fun z : Euc 3 => z 0) h1'
    | 1 => exact congrArg (fun z : Euc 3 => z 1) h1'
    | 2 => exact congrArg (fun z : Euc 3 => z 2) h1'
    | 3 => exact h3
  have hO_open : IsOpen (Set.range g) := isOpen_range_of_continuous_injective_manifold hV_open hg_cont hg_inj
  let v₀ : Euc4 := WithLp.toLp 2 ![x₀.1 0, x₀.1 1, x₀.1 2, 0]
  have hv₀_euc3 : toEuc3 v₀ = x₀.1 := by
    ext i; match i with | 0 => rfl | 1 => rfl | 2 => rfl
  have hv₀_mem : v₀ ∈ V :=
    ⟨by rw [hv₀_euc3]; exact hx₀,
     by change -(Real.pi / 2) < (0 : ℝ); linarith [Real.pi_pos],
     by change (0 : ℝ) < Real.pi / 2; linarith [Real.pi_pos]⟩
  have hmem_O : f (x₀, u₀) ∈ Set.range g := by
    refine ⟨⟨v₀, hv₀_mem⟩, ?_⟩
    change f (⟨toEuc3 v₀, _⟩, rotUnitSphere2 u₀ 0) = f (x₀, u₀)
    congr 1; exact Prod.ext (Subtype.ext hv₀_euc3) (rotUnitSphere2_zero u₀)
  have hsub : Set.range g ⊆ f '' {q | ‖q.1.1‖ < r} := by
    rintro _ ⟨v, rfl⟩
    exact ⟨(⟨toEuc3 v.1, mem_closedBall_zero_iff.mpr (le_of_lt v.2.1)⟩, rotUnitSphere2 u₀ (v.1 3)), v.2.1, rfl⟩
  exact Filter.mem_of_superset (hO_open.mem_nhds hmem_O) hsub

end Part1BlockPasteAndIOD

/-! ## Part 2 — Unified Half-Cobordism Interface (`RegularUpper3Half5D`) & 2/3-Handle Duality -/

section Part2HalfCobordismAndDuality

/-- **Regular 5D Half-Cobordism (`RegularUpper3Half5D W_hi M_mid M₁ κ`)**:
Captures the exact upper 3-handle half of `Regular23HandleCobordism5D` (and symmetrically,
via `toDualLowerHalf`, the upside-down lower 2-handle half!). Every tube-shrinking and
parallel handle-slide theorem is proved ONCE on `RegularUpper3Half5D` and instantiated
immediately on both `R.hi` (3-handles) and `R.lo` (2-handles)! -/
structure RegularUpper3Half5D
    (W_hi M_mid M₁ κ : Type*)
    [TopologicalSpace W_hi] [T2Space W_hi]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁] where
  hi : Upper3HandleCobordism5D W_hi M_mid M₁ κ
  hiBelt3 : κ → ModelBelt3 → M₁
  continuous_hiBelt3 : ∀ j, Continuous (hiBelt3 j)
  injective_hiBelt3 : ∀ j, Function.Injective (hiBelt3 j)
  disjoint_hiBelt3 : Pairwise (Disjoint on fun j => Set.range (hiBelt3 j))
  locallyFinite_hiBelt3 : LocallyFinite (fun j => Set.range (hiBelt3 j))
  hiBelt3_collar : ∀ (j : κ) (q : ModelBelt3),
    (hi.collarHiHomeo.symm (hiBelt3 j q, 0)).1 = ((hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
  hiFlow :
    ((⋃ j, (fun q : ModelAttach3 => (hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
    ((⋃ j, hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁)
  hiFlow_collar : ∀ m, (hi.collarHiHomeo.symm ((hiFlow m).1, 0)).1 = hi.botEmb m.1
  hiFlow_corner : ∀ (j : κ) (q : ModelAttach3) (hB : q.1 ∈ ModelBelt3)
    (hm : (hi.attach3 j q).1 ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ),
    (hiFlow ⟨(hi.attach3 j q).1, hm⟩).1 = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_collar_H3 : ∀ (j : κ) (m₁ : M₁) (s : unitInterval) (q : ModelH3),
    (hi.collarHiHomeo.symm (m₁, s)).1 = ((hi.h3Chart j).symm q).1 →
      ∃ hB : q.1 ∈ ModelBelt3, s = 0 ∧ m₁ = hiBelt3 j ⟨q.1, hB⟩
  hi_inter_bot_collar : ∀ (m : M_mid) (m₁ : M₁) (s : unitInterval),
    hi.botEmb m = (hi.collarHiHomeo.symm (m₁, s)).1 →
      s = 0 ∧ ∃ hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ,
        m₁ = (hiFlow ⟨m, hm⟩).1
  hi_inter_bot_H3 : ∀ (j : κ) (m : M_mid) (q : ModelH3),
    hi.botEmb m = ((hi.h3Chart j).symm q).1 →
      ∃ hA : q.1 ∈ ModelAttach3, m = (hi.attach3 j ⟨q.1, hA⟩).1
  hiTube : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid
  continuous_hiTube : ∀ j, Continuous (hiTube j)
  injective_hiTube : ∀ j, Function.Injective (hiTube j)
  disjoint_hiTube : Pairwise (Disjoint on fun j => Set.range (hiTube j))
  locallyFinite_hiTube : LocallyFinite (fun j => Set.range (hiTube j))
  hi_r₀ : κ → ℝ
  hi_r₀_pos : ∀ j, 0 < hi_r₀ j
  hiAtt_eq_hiTube : ∀ (j : κ) (q : ModelAttach3),
    (hi.attach3 j q).1 = hiTube j
      (⟨(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1, by
        have h1 : ‖(modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
          mem_closedBall_zero_iff.mp (modelH3ToDiskCap (hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
        rw [mem_closedBall_zero_iff]; linarith⟩)

/-- Extract the upper 3-handle half from a `Regular23HandleCobordism5D`. -/
def Regular23HandleCobordism5D.toUpperHalf
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) :
    RegularUpper3Half5D R.C.upper M_mid M₁ κ where
  hi := R.hi
  hiBelt3 := R.hiBelt3
  continuous_hiBelt3 := R.continuous_hiBelt3
  injective_hiBelt3 := R.injective_hiBelt3
  disjoint_hiBelt3 := R.disjoint_hiBelt3
  locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3
  hiBelt3_collar := R.hiBelt3_collar
  hiFlow := R.hiFlow
  hiFlow_collar := R.hiFlow_collar
  hiFlow_corner := R.hiFlow_corner
  hi_inter_collar_H3 := R.hi_inter_collar_H3
  hi_inter_bot_collar := R.hi_inter_bot_collar
  hi_inter_bot_H3 := R.hi_inter_bot_H3
  hiTube := R.hiTube
  continuous_hiTube := R.continuous_hiTube
  injective_hiTube := R.injective_hiTube
  disjoint_hiTube := R.disjoint_hiTube
  locallyFinite_hiTube := R.locallyFinite_hiTube
  hi_r₀ := R.hi_r₀
  hi_r₀_pos := R.hi_r₀_pos
  hiAtt_eq_hiTube := R.hiAtt_eq_hiTube

/-- Replace the upper 3-handle half of a `Regular23HandleCobordism5D` (when `botEmb` is preserved). -/
def Regular23HandleCobordism5D.replaceUpperHalf
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (H : RegularUpper3Half5D R.C.upper M_mid M₁ κ)
    (hbot : H.hi.botEmb = R.hi.botEmb) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ where
  C := R.C
  U_bot := R.U_bot
  lo := R.lo
  hi := H.hi
  lo_top_eq := R.lo_top_eq
  hi_bot_eq := fun m => by rw [hbot]; exact R.hi_bot_eq m
  loFlow := R.loFlow
  loFlow_collar := R.loFlow_collar
  loFlow_corner := R.loFlow_corner
  lo_inter_collar_H2 := R.lo_inter_collar_H2
  lo_inter_top_collar := R.lo_inter_top_collar
  lo_inter_top_H2 := R.lo_inter_top_H2
  hiBelt3 := H.hiBelt3
  continuous_hiBelt3 := H.continuous_hiBelt3
  injective_hiBelt3 := H.injective_hiBelt3
  disjoint_hiBelt3 := H.disjoint_hiBelt3
  locallyFinite_hiBelt3 := H.locallyFinite_hiBelt3
  hiBelt3_collar := H.hiBelt3_collar
  hiFlow := H.hiFlow
  hiFlow_collar := H.hiFlow_collar
  hiFlow_corner := H.hiFlow_corner
  hi_inter_collar_H3 := H.hi_inter_collar_H3
  hi_inter_bot_collar := H.hi_inter_bot_collar
  hi_inter_bot_H3 := H.hi_inter_bot_H3
  loTube := R.loTube
  continuous_loTube := R.continuous_loTube
  injective_loTube := R.injective_loTube
  disjoint_loTube := R.disjoint_loTube
  locallyFinite_loTube := R.locallyFinite_loTube
  lo_r₀ := R.lo_r₀
  lo_r₀_pos := R.lo_r₀_pos
  loBelt_eq_loTube := R.loBelt_eq_loTube
  hiTube := H.hiTube
  continuous_hiTube := H.continuous_hiTube
  injective_hiTube := H.injective_hiTube
  disjoint_hiTube := H.disjoint_hiTube
  locallyFinite_hiTube := H.locallyFinite_hiTube
  hi_r₀ := H.hi_r₀
  hi_r₀_pos := H.hi_r₀_pos
  hiAtt_eq_hiTube := H.hiAtt_eq_hiTube

/-- Order-reversing homeomorphism `[0, 1/3] ≃ₜ [0, 1]` sending `1/3 ↦ 0` and `0 ↦ 1`. -/
def flipIcc013 : Set.Icc (0 : ℝ) (1 / 3) ≃ₜ unitInterval where
  toFun t := ⟨1 - 3 * t.1, by linarith [t.2.2], by linarith [t.2.1]⟩
  invFun s := ⟨(1 - s.1) / 3, by linarith [s.2.2], by linarith [s.2.1]⟩
  left_inv t := Subtype.ext (by ring)
  right_inv s := Subtype.ext (by ring)
  continuous_toFun := continuous_induced_rng.mpr (continuous_const.sub (continuous_const.mul continuous_subtype_val))
  continuous_invFun := continuous_induced_rng.mpr ((continuous_const.sub continuous_subtype_val).div_const 3)

/-- Canonical duality homeomorphism `ModelH2 ≃ₜ ModelH3` swapping `D² × D³ ↔ D³ × D²` so
`ModelBelt2 ↔ ModelAttach3` and `ModelA2 ↔ ModelBelt3`! -/
def modelH2EquivModelH3R {r₀ : ℝ} (hr₀ : 0 < r₀) : ModelH2 ≃ₜ ModelH3 :=
  ((modelH2ToDiskCap hr₀).trans (Homeomorph.prodComm (unitDisk 2) (unitDisk 3))).trans
    (modelH3ToDiskCap hr₀).symm

lemma modelH2EquivModelH3R_mem_ModelAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    (modelH2EquivModelH3R hr₀ q).1 ∈ ModelAttach3 ↔ q.1 ∈ ModelBelt2 := by
  rw [← modelH3ToDiskCap_mem_ModelAttach3 hr₀, ← modelH2ToDiskCap_mem_ModelBelt2 hr₀]
  have h : (modelH3ToDiskCap hr₀ (modelH2EquivModelH3R hr₀ q)).1 = (modelH2ToDiskCap hr₀ q).2 := by
    simp only [modelH2EquivModelH3R, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [h]

lemma modelH2EquivModelH3R_mem_ModelBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelH2) :
    (modelH2EquivModelH3R hr₀ q).1 ∈ ModelBelt3 ↔ q.1 ∈ ModelA2 := by
  rw [← modelH3ToDiskCap_mem_ModelBelt3 hr₀, ← modelH2ToDiskCap_mem_ModelA2 hr₀]
  have h : (modelH3ToDiskCap hr₀ (modelH2EquivModelH3R hr₀ q)).2 = (modelH2ToDiskCap hr₀ q).1 := by
    simp only [modelH2EquivModelH3R, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
  rw [h]

/-- Restriction of `modelH2EquivModelH3R hr₀` to `ModelBelt2 ≃ₜ ModelAttach3`. -/
def modelBelt2EquivAttach3 {r₀ : ℝ} (hr₀ : 0 < r₀) : ModelBelt2 ≃ₜ ModelAttach3 where
  toFun q := ⟨(modelH2EquivModelH3R hr₀ ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3R_mem_ModelAttach3 hr₀ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((modelH2EquivModelH3R hr₀).symm ⟨q.1, q.2.1⟩).1, by
    have h := (modelH2EquivModelH3R_mem_ModelAttach3 hr₀ ((modelH2EquivModelH3R hr₀).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(modelH2EquivModelH3R hr₀).apply_symm_apply]; exact q.2)
    exact h⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((modelH2EquivModelH3R hr₀).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((modelH2EquivModelH3R hr₀).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((modelH2EquivModelH3R hr₀).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((modelH2EquivModelH3R hr₀).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

/-- Restriction of `modelH2EquivModelH3R hr₀` to `ModelA2 ≃ₜ ModelBelt3`. -/
def modelA2EquivBelt3 {r₀ : ℝ} (hr₀ : 0 < r₀) : ModelA2 ≃ₜ ModelBelt3 where
  toFun q := ⟨(modelH2EquivModelH3R hr₀ ⟨q.1, q.2.1⟩).1,
    (modelH2EquivModelH3R_mem_ModelBelt3 hr₀ ⟨q.1, q.2.1⟩).mpr q.2⟩
  invFun q := ⟨((modelH2EquivModelH3R hr₀).symm ⟨q.1, q.2.1⟩).1, by
    have h := (modelH2EquivModelH3R_mem_ModelBelt3 hr₀ ((modelH2EquivModelH3R hr₀).symm ⟨q.1, q.2.1⟩)).mp
      (by rw [(modelH2EquivModelH3R hr₀).apply_symm_apply]; exact q.2)
    exact h⟩
  left_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((modelH2EquivModelH3R hr₀).symm_apply_apply ⟨q.1, q.2.1⟩)
  right_inv q := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((modelH2EquivModelH3R hr₀).apply_symm_apply ⟨q.1, q.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((modelH2EquivModelH3R hr₀).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((modelH2EquivModelH3R hr₀).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

lemma modelBelt2EquivAttach3_val {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelBelt2) :
    (modelBelt2EquivAttach3 hr₀ q).1 = (modelH2EquivModelH3R hr₀ ⟨q.1, q.2.1⟩).1 := rfl

lemma modelA2EquivBelt3_val {r₀ : ℝ} (hr₀ : 0 < r₀) (q : ModelA2) :
    (modelA2EquivBelt3 hr₀ q).1 = (modelH2EquivModelH3R hr₀ ⟨q.1, q.2.1⟩).1 := rfl

lemma isCompact_ModelBelt2 : IsCompact ModelBelt2 := by
  have hsub : ModelBelt2 ⊆ ModelH2 := fun _ h => h.1
  have hH2 : IsCompact ModelH2 := by
    haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    haveI : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    haveI : CompactSpace ModelH2 := (modelH2ToDiskCap zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hcl : IsClosed ModelBelt2 := by
    have heq : ModelBelt2 = {p : Euc 2 × Euc 2 × ℝ | p ∈ ModelH2 ∧
        (supNorm p.2.1 = 1 ∨ p.2.2 = -1 ∨ p.2.2 = 1 / 3)} := rfl
    rw [heq]
    have hsn : Continuous (fun p : Euc 2 × Euc 2 × ℝ => supNorm p.2.1) := by
      have heq_sn : (fun p : Euc 2 × Euc 2 × ℝ => supNorm p.2.1) =
          fun p => max |p.2.1 0| |p.2.1 1| := by
        funext p
        have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        simp only [supNorm, h2, Finset.sup_insert, Finset.sup_singleton,
          NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
      rw [heq_sn]
      exact ((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)).abs.max
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp continuous_snd)).abs
    exact hH2.isClosed.inter
      ((isClosed_eq hsn continuous_const).union
        ((isClosed_eq (continuous_snd.comp continuous_snd) continuous_const).union
          (isClosed_eq (continuous_snd.comp continuous_snd) continuous_const)))
  exact hH2.of_isClosed_subset hcl hsub

/-- **Exact Upside-Down Duality (`toDualLowerHalf`)**:
Views the lower 2-handle half `R.lo` of ANY `Regular23HandleCobordism5D` as a genuine
`RegularUpper3Half5D R.C.lower M_mid M₀ ι` (with `botEmb = R.lo.topEmb` and
`hiTube i (θ, w) = R.loTube i (w, θ)`!). -/
def Regular23HandleCobordism5D.toDualLowerHalf
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ) :
    RegularUpper3Half5D R.C.lower M_mid M₀ ι :=
  let eH : ∀ i : ι, ModelH2 ≃ₜ ModelH3 := fun i => modelH2EquivModelH3R (R.lo_r₀_pos i)
  let eB : ∀ i : ι, ModelBelt2 ≃ₜ ModelAttach3 := fun i => modelBelt2EquivAttach3 (R.lo_r₀_pos i)
  let eA : ∀ i : ι, ModelA2 ≃ₜ ModelBelt3 := fun i => modelA2EquivBelt3 (R.lo_r₀_pos i)
  let C_dual : ι → Set M_mid := fun i => Set.range (R.lo.belt2 i)
  have hC_comp : ∀ i, IsCompact (C_dual i) := fun i => by
    haveI : CompactSpace ModelBelt2 := isCompact_iff_compactSpace.mp isCompact_ModelBelt2
    exact isCompact_range (R.lo.continuous_belt2 i)
  have hbelt_inj : ∀ i, Function.Injective (R.lo.belt2 i) := fun i q₁ q₂ hEq => by
    rw [R.loBelt_eq_loTube i q₁, R.loBelt_eq_loTube i q₂] at hEq
    have h := R.injective_loTube i hEq
    rcases Prod.mk.inj h with ⟨h1, h2⟩
    have hD : modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q₁.1, q₁.2.1⟩ =
        modelH2ToDiskCap (R.lo_r₀_pos i) ⟨q₂.1, q₂.2.1⟩ :=
      Prod.ext
        (Subtype.ext (congrArg (fun z : Metric.closedBall (0 : Euc 2) 2 => z.1) h1))
        (Subtype.ext (congrArg (fun z : unitSphere 3 => z.1) h2))
    exact Subtype.ext (congrArg (fun z : ModelH2 => z.1) ((modelH2ToDiskCap (R.lo_r₀_pos i)).injective hD))
  have hC_disj : Pairwise (Disjoint on C_dual) := fun i₁ i₂ hne =>
    (R.disjoint_loTube hne).mono
      (by rintro _ ⟨q, rfl⟩; rw [R.loBelt_eq_loTube]; exact ⟨_, rfl⟩)
      (by rintro _ ⟨q, rfl⟩; rw [R.loBelt_eq_loTube]; exact ⟨_, rfl⟩)
  have hC_lf : LocallyFinite C_dual := R.locallyFinite_loTube.subset fun i => by
    rintro _ ⟨q, rfl⟩; rw [R.loBelt_eq_loTube]; exact ⟨_, rfl⟩
  let beltHomeo : ∀ i, ModelBelt2 ≃ₜ C_dual i := fun i => by
    haveI : CompactSpace ModelBelt2 := isCompact_iff_compactSpace.mp isCompact_ModelBelt2
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun q => ⟨R.lo.belt2 i q, ⟨q, rfl⟩⟩)
        ⟨fun _ _ h => hbelt_inj i (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
      (continuous_induced_rng.mpr (R.lo.continuous_belt2 i))
  let hiDual : Upper3HandleCobordism5D R.C.lower M_mid M₀ ι :=
    { collarHi := R.lo.collarLo
      isClosed_collarHi := R.lo.isClosed_collarLo
      collarHiHomeo := R.lo.collarLoHomeo.trans ((Homeomorph.refl M₀).prodCongr flipIcc013)
      H3 := R.lo.H2
      isClosed_H3 := R.lo.isClosed_H2
      disjoint_H3 := R.lo.disjoint_H2
      locallyFinite_H3 := R.lo.locallyFinite_H2
      h3Chart := fun i => (R.lo.h2Chart i).trans (eH i)
      cover_hi := R.lo.cover_lo
      C := C_dual
      isClosed_C := fun i => (hC_comp i).isClosed
      disjoint_C := hC_disj
      locallyFinite_C := hC_lf
      attach3 := fun i => (eB i).symm.trans (beltHomeo i)
      botEmb := R.lo.topEmb
      continuous_botEmb := R.lo.continuous_topEmb
      botEmb_attach3 := fun i q => by
        change R.lo.topEmb (R.lo.belt2 i ((eB i).symm q)) =
          ((R.lo.h2Chart i).symm ((eH i).symm ⟨q.1, q.2.1⟩)).1
        exact R.lo.topEmb_belt2 i ((eB i).symm q) }
  let hiBelt3Dual : ι → ModelBelt3 → M₀ := fun i q => (R.lo.attach2 i ((eA i).symm q)).1
  have hDomMid :
      ((⋃ i, (fun q : ModelAttach3 => (hiDual.attach3 i q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ i, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eB i).symm q, fun hA => hnot ?_, hEq⟩
      have h1 := (modelH2EquivModelH3R_mem_ModelBelt3 (R.lo_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).mpr hA
      have h2 : (modelH2EquivModelH3R (R.lo_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).1 = q.1 := by
        rw [← modelBelt2EquivAttach3_val (R.lo_r₀_pos i) ((eB i).symm q)]
        exact congrArg Subtype.val ((eB i).apply_symm_apply q)
      rwa [h2] at h1
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, eB i q, fun hB => hnot ?_, ?_⟩
      · rw [modelBelt2EquivAttach3_val] at hB
        exact (modelH2EquivModelH3R_mem_ModelBelt3 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mp hB
      · change R.lo.belt2 i ((eB i).symm (eB i q)) = m
        rw [(eB i).symm_apply_apply]; exact hEq
  have hDomM0 :
      ((⋃ i, hiBelt3Dual i '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₀) =
      ((⋃ i, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eA i).symm q, fun hB => hnot ?_, hEq⟩
      have h1 := (modelH2EquivModelH3R_mem_ModelAttach3 (R.lo_r₀_pos i) ⟨((eA i).symm q).1, ((eA i).symm q).2.1⟩).mpr hB
      have h2 : (modelH2EquivModelH3R (R.lo_r₀_pos i) ⟨((eA i).symm q).1, ((eA i).symm q).2.1⟩).1 = q.1 := by
        rw [← modelA2EquivBelt3_val (R.lo_r₀_pos i) ((eA i).symm q)]
        exact congrArg Subtype.val ((eA i).apply_symm_apply q)
      rwa [h2] at h1
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, eA i q, fun hA => hnot ?_, ?_⟩
      · rw [modelA2EquivBelt3_val] at hA
        exact (modelH2EquivModelH3R_mem_ModelAttach3 (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).mp hA
      · change (R.lo.attach2 i ((eA i).symm (eA i q))).1 = m
        rw [(eA i).symm_apply_apply]; exact hEq
  let eDomMid := Homeomorph.setCongr hDomMid
  let eDomM0 := Homeomorph.setCongr hDomM0.symm
  { hi := hiDual
    hiBelt3 := hiBelt3Dual
    continuous_hiBelt3 := fun i =>
      continuous_subtype_val.comp ((R.lo.attach2 i).continuous.comp (eA i).symm.continuous)
    injective_hiBelt3 := fun i q₁ q₂ hEq =>
      (eA i).symm.injective ((R.lo.attach2 i).injective (Subtype.ext hEq))
    disjoint_hiBelt3 := fun i₁ i₂ hne =>
      (R.lo.disjoint_A hne).mono
        (by rintro _ ⟨q, rfl⟩; exact (R.lo.attach2 i₁ ((eA i₁).symm q)).2)
        (by rintro _ ⟨q, rfl⟩; exact (R.lo.attach2 i₂ ((eA i₂).symm q)).2)
    locallyFinite_hiBelt3 := R.lo.locallyFinite_A.subset fun i => by
      rintro _ ⟨q, rfl⟩; exact (R.lo.attach2 i ((eA i).symm q)).2
    hiBelt3_collar := fun i q => by
      have h0 : flipIcc013.symm 0 = ⟨1 / 3, by norm_num, le_rfl⟩ := by apply Subtype.ext; norm_num [flipIcc013]
      change (R.lo.collarLoHomeo.symm ((R.lo.attach2 i ((eA i).symm q)).1, flipIcc013.symm 0)).1 =
        ((R.lo.h2Chart i).symm ((eH i).symm ⟨q.1, q.2.1⟩)).1
      rw [h0]
      exact (R.lo.h2_attach_eq i ((eA i).symm q)).symm
    hiFlow := (eDomMid.trans R.loFlow.symm).trans eDomM0
    hiFlow_collar := fun m => by
      have h0 : flipIcc013.symm 0 = ⟨1 / 3, by norm_num, le_rfl⟩ := by apply Subtype.ext; norm_num [flipIcc013]
      change (R.lo.collarLoHomeo.symm ((R.loFlow.symm (eDomMid m)).1, flipIcc013.symm 0)).1 = R.lo.topEmb m.1
      rw [h0]
      have h1 := R.loFlow_collar (R.loFlow.symm (eDomMid m))
      rw [R.loFlow.apply_symm_apply] at h1
      exact Subtype.ext h1.symm
    hiFlow_corner := fun i q hB hm => by
      have hA_lo : ((eB i).symm q).1 ∈ ModelA2 := by
        have h1 := (modelH2EquivModelH3R_mem_ModelBelt3 (R.lo_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).mp
        have h2 : (modelH2EquivModelH3R (R.lo_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).1 = q.1 := by
          rw [← modelBelt2EquivAttach3_val (R.lo_r₀_pos i) ((eB i).symm q)]
          exact congrArg Subtype.val ((eB i).apply_symm_apply q)
        exact h1 (h2.symm ▸ hB)
      let qa : ModelA2 := ⟨((eB i).symm q).1, hA_lo⟩
      have hqa_dom : (R.lo.attach2 i qa).1 ∈
          (⋃ k, (fun r : ModelA2 => (R.lo.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, r, hrnot, hrEq⟩
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (R.lo.disjoint_A hne)
            (hrEq ▸ (R.lo.attach2 k r).2) (R.lo.attach2 i qa).2
        subst hki
        have hrqa : r = qa := (R.lo.attach2 k).injective (Subtype.ext hrEq)
        rw [hrqa] at hrnot; exact hrnot ((eB k).symm q).2
      have hcor := R.loFlow_corner i qa ((eB i).symm q).2 hqa_dom
      have hsub : eDomMid ⟨(hiDual.attach3 i q).1, hm⟩ = R.loFlow ⟨(R.lo.attach2 i qa).1, hqa_dom⟩ := by
        apply Subtype.ext; exact hcor.symm
      change (R.loFlow.symm (eDomMid ⟨(hiDual.attach3 i q).1, hm⟩)).1 = (R.lo.attach2 i ((eA i).symm ⟨q.1, hB⟩)).1
      rw [hsub, R.loFlow.symm_apply_apply]
      dsimp only
      have hqa_eq : qa = (eA i).symm ⟨q.1, hB⟩ := Subtype.ext rfl
      rw [hqa_eq]
    hi_inter_collar_H3 := fun i m₀ s q hEq => by
      change (R.lo.collarLoHomeo.symm (m₀, flipIcc013.symm s)).1 = ((R.lo.h2Chart i).symm ((eH i).symm q)).1 at hEq
      obtain ⟨hA, ht, hm₀⟩ := R.lo_inter_collar_H2 i m₀ (flipIcc013.symm s) ((eH i).symm q) hEq
      have hB : q.1 ∈ ModelBelt3 := by
        have h1 := (modelH2EquivModelH3R_mem_ModelBelt3 (R.lo_r₀_pos i) ((eH i).symm q)).mpr hA
        rwa [(eH i).apply_symm_apply] at h1
      have hs : s = 0 := by
        apply Subtype.ext
        have : (1 - s.1) / 3 = 1 / 3 := ht
        change s.1 = 0; linarith
      exact ⟨hB, hs, hm₀⟩
    hi_inter_bot_collar := fun m m₀ s hEq => by
      change R.lo.topEmb m = (R.lo.collarLoHomeo.symm (m₀, flipIcc013.symm s)).1 at hEq
      obtain ⟨ht, hm₀, hm⟩ := R.lo_inter_top_collar m₀ (flipIcc013.symm s) m hEq.symm
      have hs : s = 0 := by
        apply Subtype.ext; have : (1 - s.1) / 3 = 1 / 3 := ht; change s.1 = 0; linarith
      have hm_dom : m ∈ (⋃ k, (fun q : ModelAttach3 => (hiDual.attach3 k q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ := by
        rw [hDomMid, hm]; exact (R.loFlow ⟨m₀, hm₀⟩).2
      refine ⟨hs, hm_dom, ?_⟩
      change m₀ = (R.loFlow.symm (eDomMid ⟨m, hm_dom⟩)).1
      have hsub : eDomMid ⟨m, hm_dom⟩ = R.loFlow ⟨m₀, hm₀⟩ := Subtype.ext hm
      rw [hsub, R.loFlow.symm_apply_apply]
    hi_inter_bot_H3 := fun i m q hEq => by
      change R.lo.topEmb m = ((R.lo.h2Chart i).symm ((eH i).symm q)).1 at hEq
      obtain ⟨hB, hm⟩ := R.lo_inter_top_H2 i m ((eH i).symm q) hEq
      have hA : q.1 ∈ ModelAttach3 := by
        have h1 := (modelH2EquivModelH3R_mem_ModelAttach3 (R.lo_r₀_pos i) ((eH i).symm q)).mpr hB
        rwa [(eH i).apply_symm_apply] at h1
      exact ⟨hA, hm⟩
    hiTube := fun i p => R.loTube i (p.2, p.1)
    continuous_hiTube := fun i => (R.continuous_loTube i).comp (continuous_snd.prodMk continuous_fst)
    injective_hiTube := fun i p₁ p₂ hEq => by
      have h := R.injective_loTube i hEq
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    disjoint_hiTube := fun i₁ i₂ hne =>
      (R.disjoint_loTube hne).mono
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩)
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩)
    locallyFinite_hiTube := R.locallyFinite_loTube.subset fun i => by
      rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩
    hi_r₀ := R.lo_r₀
    hi_r₀_pos := R.lo_r₀_pos
    hiAtt_eq_hiTube := fun i q => by
      change R.lo.belt2 i ((eB i).symm q) = _
      rw [R.loBelt_eq_loTube i ((eB i).symm q)]
      have hd : modelH2ToDiskCap (R.lo_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩ =
          ((modelH3ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).2,
            (modelH3ToDiskCap (R.lo_r₀_pos i) ⟨q.1, q.2.1⟩).1) := by
        change modelH2ToDiskCap (R.lo_r₀_pos i) ((eH i).symm ⟨q.1, q.2.1⟩) = _
        simp only [eH, modelH2EquivModelH3R, Homeomorph.symm_trans_apply, Homeomorph.symm_symm,
          Homeomorph.apply_symm_apply]; rfl
      congr 1; apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun p : unitDisk 2 × unitDisk 3 => p.1.1) hd
      · exact congrArg (fun p : unitDisk 2 × unitDisk 3 => p.2.1) hd }

lemma isCompact_ModelBelt3 : IsCompact ModelBelt3 := by
  have hH3 : IsCompact ModelH3 := by
    haveI : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    haveI : CompactSpace ModelH3 := (modelH3ToDiskCap zero_lt_one).symm.compactSpace
    exact isCompact_iff_compactSpace.mpr inferInstance
  have hcl : IsClosed ModelBelt3 := by
    have hsn : Continuous (fun p : Euc 2 × Euc 2 × ℝ => supNorm p.2.1) := by
      have heq_sn : (fun p : Euc 2 × Euc 2 × ℝ => supNorm p.2.1) =
          fun p => max |p.2.1 0| |p.2.1 1| := by
        funext p
        have h2 : (Finset.univ : Finset (Fin 2)) = {0, 1} := by decide
        simp only [supNorm, h2, Finset.sup_insert, Finset.sup_singleton,
          NNReal.coe_max, coe_nnnorm, Real.norm_eq_abs]
      rw [heq_sn]
      exact ((PiLp.continuous_apply 2 _ 0).comp (continuous_fst.comp continuous_snd)).abs.max
        ((PiLp.continuous_apply 2 _ 1).comp (continuous_fst.comp continuous_snd)).abs
    exact hH3.isClosed.inter (isClosed_eq hsn continuous_const)
  exact hH3.of_isClosed_subset hcl fun _ h => h.1

/-- Replace the lower 2-handle half of `R : Regular23HandleCobordism5D` by the dual of ANY
`H : RegularUpper3Half5D R.C.lower M_mid M₀ ι` preserving `botEmb = R.lo.topEmb`! -/
def Regular23HandleCobordism5D.replaceLowerHalf
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (H : RegularUpper3Half5D R.C.lower M_mid M₀ ι)
    (hbot : H.hi.botEmb = R.lo.topEmb) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  let eH : ∀ i : ι, ModelH2 ≃ₜ ModelH3 := fun i => modelH2EquivModelH3R (H.hi_r₀_pos i)
  let eB : ∀ i : ι, ModelBelt2 ≃ₜ ModelAttach3 := fun i => modelBelt2EquivAttach3 (H.hi_r₀_pos i)
  let eA : ∀ i : ι, ModelA2 ≃ₜ ModelBelt3 := fun i => modelA2EquivBelt3 (H.hi_r₀_pos i)
  let A_new : ι → Set M₀ := fun i => Set.range (H.hiBelt3 i)
  have hA_comp : ∀ i, IsCompact (A_new i) := fun i => by
    haveI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
    exact isCompact_range (H.continuous_hiBelt3 i)
  let attHomeo : ∀ i, ModelBelt3 ≃ₜ A_new i := fun i => by
    haveI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun q => ⟨H.hiBelt3 i q, ⟨q, rfl⟩⟩)
        ⟨fun _ _ h => H.injective_hiBelt3 i (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
      (continuous_induced_rng.mpr (H.continuous_hiBelt3 i))
  let lo' : Lower2HandleCobordism5D R.C.lower M₀ M_mid ι :=
    { collarLo := H.hi.collarHi
      isClosed_collarLo := H.hi.isClosed_collarHi
      collarLoHomeo := H.hi.collarHiHomeo.trans ((Homeomorph.refl M₀).prodCongr flipIcc013.symm)
      H2 := H.hi.H3
      isClosed_H2 := H.hi.isClosed_H3
      disjoint_H2 := H.hi.disjoint_H3
      locallyFinite_H2 := H.hi.locallyFinite_H3
      h2Chart := fun i => (H.hi.h3Chart i).trans (eH i).symm
      cover_lo := H.hi.cover_hi
      A := A_new
      isClosed_A := fun i => (hA_comp i).isClosed
      disjoint_A := H.disjoint_hiBelt3
      locallyFinite_A := H.locallyFinite_hiBelt3
      attach2 := fun i => (eA i).trans (attHomeo i)
      h2_attach_eq := fun i q => by
        have h0 : flipIcc013 ⟨1 / 3, by norm_num, le_rfl⟩ = 0 := by apply Subtype.ext; norm_num [flipIcc013]
        change ((H.hi.h3Chart i).symm (eH i ⟨q.1, q.2.1⟩)).1 =
          (H.hi.collarHiHomeo.symm (H.hiBelt3 i (eA i q), flipIcc013 ⟨1 / 3, by norm_num, le_rfl⟩)).1
        rw [h0]; exact (H.hiBelt3_collar i (eA i q)).symm
      topEmb := H.hi.botEmb
      continuous_topEmb := H.hi.continuous_botEmb
      belt2 := fun i q => (H.hi.attach3 i (eB i q)).1
      continuous_belt2 := fun i =>
        continuous_subtype_val.comp ((H.hi.attach3 i).continuous.comp (eB i).continuous)
      topEmb_belt2 := fun i q => by
        change H.hi.botEmb (H.hi.attach3 i (eB i q)).1 = ((H.hi.h3Chart i).symm (eH i ⟨q.1, q.2.1⟩)).1
        exact H.hi.botEmb_attach3 i (eB i q) }
  have hDomA :
      ((⋃ i, (fun q : ModelA2 => (lo'.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i, H.hiBelt3 i '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₀) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, eA i q, fun hA => hnot ?_, hEq⟩
      rw [modelA2EquivBelt3_val] at hA
      exact (modelH2EquivModelH3R_mem_ModelAttach3 (H.hi_r₀_pos i) ⟨q.1, q.2.1⟩).mp hA
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eA i).symm q, fun hB => hnot ?_, ?_⟩
      · have h1 := (modelH2EquivModelH3R_mem_ModelAttach3 (H.hi_r₀_pos i) ⟨((eA i).symm q).1, ((eA i).symm q).2.1⟩).mpr hB
        have h2 : (modelH2EquivModelH3R (H.hi_r₀_pos i) ⟨((eA i).symm q).1, ((eA i).symm q).2.1⟩).1 = q.1 := by
          rw [← modelA2EquivBelt3_val (H.hi_r₀_pos i) ((eA i).symm q)]
          exact congrArg Subtype.val ((eA i).apply_symm_apply q)
        rwa [h2] at h1
      · change H.hiBelt3 i (eA i ((eA i).symm q)) = m
        rw [(eA i).apply_symm_apply]; exact hEq
  have hDomB :
      ((⋃ i, lo'.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i, (fun q : ModelAttach3 => (H.hi.attach3 i q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m
    simp only [Set.mem_compl_iff, Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, eB i q, fun hB => hnot ?_, hEq⟩
      rw [modelBelt2EquivAttach3_val] at hB
      exact (modelH2EquivModelH3R_mem_ModelBelt3 (H.hi_r₀_pos i) ⟨q.1, q.2.1⟩).mp hB
    · rintro ⟨i, q, hnot, hEq⟩
      refine ⟨i, (eB i).symm q, fun hA => hnot ?_, ?_⟩
      · have h1 := (modelH2EquivModelH3R_mem_ModelBelt3 (H.hi_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).mpr hA
        have h2 : (modelH2EquivModelH3R (H.hi_r₀_pos i) ⟨((eB i).symm q).1, ((eB i).symm q).2.1⟩).1 = q.1 := by
          rw [← modelBelt2EquivAttach3_val (H.hi_r₀_pos i) ((eB i).symm q)]
          exact congrArg Subtype.val ((eB i).apply_symm_apply q)
        rwa [h2] at h1
      · change (H.hi.attach3 i (eB i ((eB i).symm q))).1 = m
        rw [(eB i).apply_symm_apply]; exact hEq
  let eDomA := Homeomorph.setCongr hDomA
  let eDomB := Homeomorph.setCongr hDomB.symm
  { C := R.C
    U_bot := R.U_bot
    lo := lo'
    hi := R.hi
    lo_top_eq := fun m => by change (H.hi.botEmb m).1 = _; rw [hbot]; exact R.lo_top_eq m
    hi_bot_eq := R.hi_bot_eq
    loFlow := (eDomA.trans H.hiFlow.symm).trans eDomB
    loFlow_collar := fun m => by
      have h0 : flipIcc013 ⟨1 / 3, by norm_num, le_rfl⟩ = 0 := by apply Subtype.ext; norm_num [flipIcc013]
      change (H.hi.botEmb (H.hiFlow.symm (eDomA m)).1).1 =
        ((H.hi.collarHiHomeo.symm (m.1, flipIcc013 ⟨1 / 3, by norm_num, le_rfl⟩)).1).1
      rw [h0]
      have h1 := H.hiFlow_collar (H.hiFlow.symm (eDomA m))
      rw [H.hiFlow.apply_symm_apply] at h1
      exact congrArg Subtype.val h1.symm
    loFlow_corner := fun i q hB hm => by
      have hB3 : (eA i q).1 ∈ ModelAttach3 := by
        rw [modelA2EquivBelt3_val]
        exact (modelH2EquivModelH3R_mem_ModelAttach3 (H.hi_r₀_pos i) ⟨q.1, q.2.1⟩).mpr hB
      let qa : ModelAttach3 := ⟨(eA i q).1, hB3⟩
      have hqa_dom : (H.hi.attach3 i qa).1 ∈
          (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := by
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, r, hrnot, hrEq⟩
        have hki : k = i := by
          by_contra hne
          exact Set.disjoint_left.mp (H.hi.disjoint_C hne)
            (hrEq ▸ (H.hi.attach3 k r).2) (H.hi.attach3 i qa).2
        subst hki
        have hrqa : r = qa := (H.hi.attach3 k).injective (Subtype.ext hrEq)
        rw [hrqa] at hrnot; exact hrnot (eA k q).2
      have hcor := H.hiFlow_corner i qa (eA i q).2 hqa_dom
      have hsub : eDomA ⟨(lo'.attach2 i q).1, hm⟩ = H.hiFlow ⟨(H.hi.attach3 i qa).1, hqa_dom⟩ := by
        apply Subtype.ext; exact hcor.symm
      change (H.hiFlow.symm (eDomA ⟨(lo'.attach2 i q).1, hm⟩)).1 = (H.hi.attach3 i (eB i ⟨q.1, hB⟩)).1
      rw [hsub, H.hiFlow.symm_apply_apply]
      dsimp only
      have hqa_eq : qa = eB i ⟨q.1, hB⟩ := Subtype.ext rfl
      rw [hqa_eq]
    lo_inter_collar_H2 := fun i m₀ t q hEq => by
      change (H.hi.collarHiHomeo.symm (m₀, flipIcc013 t)).1 = ((H.hi.h3Chart i).symm (eH i q)).1 at hEq
      obtain ⟨hB, hs, hm₀⟩ := H.hi_inter_collar_H3 i m₀ (flipIcc013 t) (eH i q) hEq
      have hA : q.1 ∈ ModelA2 := (modelH2EquivModelH3R_mem_ModelBelt3 (H.hi_r₀_pos i) q).mp hB
      have ht : t.1 = 1 / 3 := by
        have : 1 - 3 * t.1 = 0 := congrArg Subtype.val hs
        linarith
      exact ⟨hA, ht, hm₀⟩
    lo_inter_top_collar := fun m₀ t m hEq => by
      change (H.hi.collarHiHomeo.symm (m₀, flipIcc013 t)).1 = H.hi.botEmb m at hEq
      obtain ⟨hs, hm, hm₀⟩ := H.hi_inter_bot_collar m m₀ (flipIcc013 t) hEq.symm
      have ht : t.1 = 1 / 3 := by
        have : 1 - 3 * t.1 = 0 := congrArg Subtype.val hs; linarith
      have hm₀_dom : m₀ ∈ (⋃ k, (fun r : ModelA2 => (lo'.attach2 k r).1) '' {r : ModelA2 | r.1 ∉ ModelBelt2})ᶜ := by
        rw [hDomA, hm₀]; exact (H.hiFlow ⟨m, hm⟩).2
      refine ⟨ht, hm₀_dom, ?_⟩
      change m = (H.hiFlow.symm (eDomA ⟨m₀, hm₀_dom⟩)).1
      have hsub : eDomA ⟨m₀, hm₀_dom⟩ = H.hiFlow ⟨m, hm⟩ := Subtype.ext hm₀
      rw [hsub, H.hiFlow.symm_apply_apply]
    lo_inter_top_H2 := fun i m q hEq => by
      change H.hi.botEmb m = ((H.hi.h3Chart i).symm (eH i q)).1 at hEq
      obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 i m (eH i q) hEq
      have hB : q.1 ∈ ModelBelt2 := (modelH2EquivModelH3R_mem_ModelAttach3 (H.hi_r₀_pos i) q).mp hA
      exact ⟨hB, hm⟩
    hiBelt3 := R.hiBelt3
    continuous_hiBelt3 := R.continuous_hiBelt3
    injective_hiBelt3 := R.injective_hiBelt3
    disjoint_hiBelt3 := R.disjoint_hiBelt3
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3
    hiBelt3_collar := R.hiBelt3_collar
    hiFlow := R.hiFlow
    hiFlow_collar := R.hiFlow_collar
    hiFlow_corner := R.hiFlow_corner
    hi_inter_collar_H3 := R.hi_inter_collar_H3
    hi_inter_bot_collar := R.hi_inter_bot_collar
    hi_inter_bot_H3 := R.hi_inter_bot_H3
    loTube := fun i p => H.hiTube i (p.2, p.1)
    continuous_loTube := fun i => (H.continuous_hiTube i).comp (continuous_snd.prodMk continuous_fst)
    injective_loTube := fun i p₁ p₂ hEq => by
      have h := H.injective_hiTube i hEq
      exact Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h)
    disjoint_loTube := fun i₁ i₂ hne =>
      (H.disjoint_hiTube hne).mono
        (by rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(θ, u), rfl⟩)
        (by rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(θ, u), rfl⟩)
    locallyFinite_loTube := H.locallyFinite_hiTube.subset fun i => by
      rintro _ ⟨⟨u, θ⟩, rfl⟩; exact ⟨(θ, u), rfl⟩
    lo_r₀ := H.hi_r₀
    lo_r₀_pos := H.hi_r₀_pos
    loBelt_eq_loTube := fun i q => by
      change (H.hi.attach3 i (eB i q)).1 = _
      rw [H.hiAtt_eq_hiTube i (eB i q)]
      have hd : modelH3ToDiskCap (H.hi_r₀_pos i) ⟨(eB i q).1, (eB i q).2.1⟩ =
          ((modelH2ToDiskCap (H.hi_r₀_pos i) ⟨q.1, q.2.1⟩).2,
            (modelH2ToDiskCap (H.hi_r₀_pos i) ⟨q.1, q.2.1⟩).1) := by
        change modelH3ToDiskCap (H.hi_r₀_pos i) (eH i ⟨q.1, q.2.1⟩) = _
        simp only [eH, modelH2EquivModelH3R, Homeomorph.trans_apply, Homeomorph.apply_symm_apply]; rfl
      congr 1; apply Prod.ext <;> apply Subtype.ext
      · exact congrArg (fun p : unitDisk 3 × unitDisk 2 => p.1.1) hd
      · exact congrArg (fun p : unitDisk 3 × unitDisk 2 => p.2.1) hd
    hiTube := R.hiTube
    continuous_hiTube := R.continuous_hiTube
    injective_hiTube := R.injective_hiTube
    disjoint_hiTube := R.disjoint_hiTube
    locallyFinite_hiTube := R.locallyFinite_hiTube
    hi_r₀ := R.hi_r₀
    hi_r₀_pos := R.hi_r₀_pos
    hiAtt_eq_hiTube := R.hiAtt_eq_hiTube }

end Part2HalfCobordismAndDuality

/-! ## Part 3 — `L5` Handle-Neighborhood Embeddings & Simultaneous Tube Shrinking -/

section Part3EmbL5AndShrinking

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

lemma injective_botEmb_upperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    Function.Injective H.hi.botEmb := by
  intro m₁ m₂ hEq
  have hcov : H.hi.botEmb m₁ ∈ H.hi.collarHi ∪ ⋃ j, H.hi.H3 j := by rw [H.hi.cover_hi]; trivial
  rcases hcov with hcol | hH
  · set p := H.hi.collarHiHomeo ⟨H.hi.botEmb m₁, hcol⟩
    have hp1 : H.hi.botEmb m₁ = (H.hi.collarHiHomeo.symm p).1 := by
      exact (congrArg Subtype.val (H.hi.collarHiHomeo.symm_apply_apply ⟨H.hi.botEmb m₁, hcol⟩)).symm
    have hp2 : H.hi.botEmb m₂ = (H.hi.collarHiHomeo.symm p).1 := hEq.symm.trans hp1
    obtain ⟨_, hm₁, h1⟩ := H.hi_inter_bot_collar m₁ p.1 p.2 hp1
    obtain ⟨_, hm₂, h2⟩ := H.hi_inter_bot_collar m₂ p.1 p.2 hp2
    have hfl : H.hiFlow ⟨m₁, hm₁⟩ = H.hiFlow ⟨m₂, hm₂⟩ := Subtype.ext (h1.symm.trans h2)
    exact congrArg Subtype.val (H.hiFlow.injective hfl)
  · rcases mem_iUnion.mp hH with ⟨j, hj⟩
    set q := H.hi.h3Chart j ⟨H.hi.botEmb m₁, hj⟩
    have hq1 : H.hi.botEmb m₁ = ((H.hi.h3Chart j).symm q).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨H.hi.botEmb m₁, hj⟩)).symm
    have hq2 : H.hi.botEmb m₂ = ((H.hi.h3Chart j).symm q).1 := hEq.symm.trans hq1
    obtain ⟨hA₁, hm₁⟩ := H.hi_inter_bot_H3 j m₁ q hq1
    obtain ⟨hA₂, hm₂⟩ := H.hi_inter_bot_H3 j m₂ q hq2
    rw [hm₁, hm₂]

lemma hiTube_eq_attach3_of_le_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hw : ‖q.2.1‖ ≤ 1) :
    let d3 : unitDisk 3 := ⟨q.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp q.1.2))⟩
    let d2 : unitDisk 2 := ⟨q.2.1, mem_closedBall_zero_iff.mpr hw⟩
    let pH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
    have hA : pH3.1 ∈ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j)]
      rw [(modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact q.1.2
    H.hiTube j q = (H.hi.attach3 j ⟨pH3.1, hA⟩).1 := by
  intro d3 d2 pH3 hA
  rw [H.hiAtt_eq_hiTube j ⟨pH3.1, hA⟩]
  have hsub : (⟨pH3.1, hA.1⟩ : ModelH3) = pH3 := Subtype.ext rfl
  congr 1
  apply Prod.ext <;> apply Subtype.ext <;>
    simp only [hsub, pH3, Homeomorph.apply_symm_apply, d3, d2]

lemma hiTube_mem_C_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    H.hiTube j q ∈ H.hi.C j ↔ ‖q.2.1‖ ≤ 1 := by
  constructor
  · intro hC
    set r := (H.hi.attach3 j).symm ⟨H.hiTube j q, hC⟩
    have hr : (H.hi.attach3 j r).1 = H.hiTube j q :=
      congrArg Subtype.val ((H.hi.attach3 j).apply_symm_apply ⟨H.hiTube j q, hC⟩)
    rw [H.hiAtt_eq_hiTube j r] at hr
    have hq := H.injective_hiTube j hr
    have hw : q.2.1 = (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨r.1, r.2.1⟩).2.1 :=
      (congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) hq).symm
    rw [hw]
    exact mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨r.1, r.2.1⟩).2.2
  · intro hw
    rw [hiTube_eq_attach3_of_le_one H j q hw]
    exact (H.hi.attach3 j _).2

lemma hiTube_mem_hiFlowDom_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    H.hiTube j q ∈ (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) ''
      {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ ↔ 1 ≤ ‖q.2.1‖ := by
  constructor
  · intro hmem
    by_contra hlt; push Not at hlt
    have hw : ‖q.2.1‖ ≤ 1 := le_of_lt hlt
    let d3 : unitDisk 3 := ⟨q.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp q.1.2))⟩
    let d2 : unitDisk 2 := ⟨q.2.1, mem_closedBall_zero_iff.mpr hw⟩
    let pH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
    have hA : pH3.1 ∈ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
        (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact q.1.2
    have hnotB : pH3.1 ∉ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
        (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
    exact hmem (mem_iUnion.mpr ⟨j, ⟨pH3.1, hA⟩, hnotB, (hiTube_eq_attach3_of_le_one H j q hw).symm⟩)
  · intro hge hmem
    rcases mem_iUnion.mp hmem with ⟨k, r, hrnotB, hrEq⟩
    dsimp only at hrEq
    rw [H.hiAtt_eq_hiTube k r] at hrEq
    have hkj : k = j := by
      by_contra hne
      exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨q, hrEq.symm⟩
    subst hkj
    have hq := H.injective_hiTube k hrEq
    have hw : (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1 = q.2.1 :=
      congrArg (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => p.2.1) hq
    have hle1 : ‖q.2.1‖ ≤ 1 := hw ▸ mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.2
    have heq1 : (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).2.1 ∈ unitSphere 2 := by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, hw]; exact le_antisymm hle1 hge
    exact hrnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨r.1, r.2.1⟩).mp heq1)

/-- Belt chart `unitDisk 3 × unitSphere 2 → M₁` for handle `j` in disk-cap coordinates. -/
def hiBelt3DiskCap (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : unitDisk 3 × unitSphere 2) : M₁ :=
  let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (p.1, d2)
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    exact p.2.2
  H.hiBelt3 j ⟨qH3.1, hB⟩

lemma continuous_hiBelt3DiskCap (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Continuous (hiBelt3DiskCap H j) := by
  unfold hiBelt3DiskCap
  refine (H.continuous_hiBelt3 j).comp ?_
  refine (continuous_subtype_val.comp ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm.continuous.comp
    (continuous_fst.prodMk ((continuous_subtype_val.comp continuous_snd).subtype_mk _)))).subtype_mk _

lemma injective_hiBelt3DiskCap (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Function.Injective (hiBelt3DiskCap H j) := fun p₁ p₂ hEq => by
  have h1 := H.injective_hiBelt3 j hEq
  have h2 : (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
      (p₁.1, ⟨p₁.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₁.2.2))⟩) =
      (modelH3ToDiskCap (H.hi_r₀_pos j)).symm
      (p₂.1, ⟨p₂.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p₂.2.2))⟩) :=
    Subtype.ext (congrArg (fun z : ModelBelt3 => z.1) h1)
  have h3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm.injective h2
  exact Prod.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1) h3)
    (Subtype.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) h3))

lemma hiBelt3DiskCap_mem_range (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : unitDisk 3 × unitSphere 2) : hiBelt3DiskCap H j p ∈ Set.range (H.hiBelt3 j) := ⟨_, rfl⟩

lemma range_hiBelt3DiskCap (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Set.range (hiBelt3DiskCap H j) = Set.range (H.hiBelt3 j) := by
  ext m; constructor
  · rintro ⟨p, rfl⟩; exact hiBelt3DiskCap_mem_range H j p
  · rintro ⟨q, rfl⟩
    let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
    have hu : d.2.1 ∈ unitSphere 2 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
    refine ⟨(d.1, ⟨d.2.1, hu⟩), ?_⟩
    unfold hiBelt3DiskCap; dsimp only
    congr 1; apply Subtype.ext; dsimp only
    have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
      Prod.ext rfl (Subtype.ext rfl)
    rw [hd]
    exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩)

lemma hiBelt3DiskCap_collar (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : unitDisk 3 × unitSphere 2) :
    (H.hi.collarHiHomeo.symm (hiBelt3DiskCap H j p, 0)).1 =
      ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm
        (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩))).1 := by
  unfold hiBelt3DiskCap; dsimp only
  rw [H.hiBelt3_collar]

lemma hiBelt3DiskCap_eq_hiFlow_of_norm_eq_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (x : unitDisk 3) (hx : ‖x.1‖ = 1) (u : unitSphere 2)
    (hm : H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩) ∈
      (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ) :
    (H.hiFlow ⟨H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩), hm⟩).1 =
    hiBelt3DiskCap H j (x, u) := by
  let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (x, d2)
  have hA : qH3.1 ∈ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    change _ ∈ Metric.sphere _ _; exact mem_sphere_zero_iff_norm.mpr hx
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    exact u.2
  have hatt : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 =
      H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
        ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩) := by
    rw [H.hiAtt_eq_hiTube j ⟨qH3.1, hA⟩]
    have hsub : (⟨qH3.1, hA.1⟩ : ModelH3) = qH3 := Subtype.ext rfl
    congr 1; apply Prod.ext <;> apply Subtype.ext <;>
      simp only [hsub, qH3, Homeomorph.apply_symm_apply, d2]
  have hm' : (H.hi.attach3 j ⟨qH3.1, hA⟩).1 ∈ _ := hatt.symm ▸ hm
  have hcor := H.hiFlow_corner j ⟨qH3.1, hA⟩ hB hm'
  have hsub : (⟨H.hiTube j (⟨x.1, mem_sphere_zero_iff_norm.mpr hx⟩,
      ⟨u.1, mem_closedBall_zero_iff.mpr (by rw [mem_sphere_zero_iff_norm.mp u.2]; norm_num)⟩), hm⟩ :
      ((⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ : Set M_mid)) =
      ⟨(H.hi.attach3 j ⟨qH3.1, hA⟩).1, hm'⟩ := Subtype.ext hatt.symm
  rw [hsub, hcor]; rfl

lemma hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (x : unitDisk 3) (hx : ‖x.1‖ < 1) (u : unitSphere 2) :
    hiBelt3DiskCap H j (x, u) ∉
      (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
  intro hmem
  let d2 : unitDisk 2 := ⟨u.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp u.2))⟩
  let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (x, d2)
  have hB : qH3.1 ∈ ModelBelt3 := by
    rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact u.2
  have hnotA : qH3.1 ∉ ModelAttach3 := by
    rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
      (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
    intro h; exact ne_of_lt hx (mem_sphere_zero_iff_norm.mp h)
  exact hmem (mem_iUnion.mpr ⟨j, ⟨qH3.1, hB⟩, hnotA, rfl⟩)

/-- **Top-level belt + collar slice map `topSliceUpperHalf H j : closedBall (0 : Euc 3) 2 × unitSphere 2 → M₁`**:
Maps `{‖x‖ ≤ 1}` via `hiBelt3DiskCap H j` and `{1 ≤ ‖x‖ ≤ 2}` via `H.hiFlow ∘ H.hiTube j`. -/
def topSliceUpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) : M₁ :=
  if hx : ‖p.1.1‖ ≤ 1 then
    hiBelt3DiskCap H j (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2)
  else
    have hx_pos : 0 < ‖p.1.1‖ := by linarith [not_le.mp hx]
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; linarith [not_le.mp hx]
    (H.hiFlow ⟨H.hiTube j (θ, w), (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1⟩).1

lemma topSliceUpperHalf_le_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : ‖p.1.1‖ ≤ 1) :
    topSliceUpperHalf H j p = hiBelt3DiskCap H j (⟨p.1.1, mem_closedBall_zero_iff.mpr hx⟩, p.2) := by
  unfold topSliceUpperHalf; rw [dif_pos hx]

lemma topSliceUpperHalf_ge_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hx : 1 ≤ ‖p.1.1‖) :
    have hx_pos : 0 < ‖p.1.1‖ := by linarith
    have hx2 : ‖p.1.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.1.2
    have hu1 : ‖p.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp p.2.2
    let θ : unitSphere 3 := ⟨‖p.1.1‖⁻¹ • p.1.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖p.1.1‖ • p.2.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx2⟩
    have hw_ge1 : 1 ≤ ‖w.1‖ := by
      change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, hu1, mul_one]; exact hx
    topSliceUpperHalf H j p =
      (H.hiFlow ⟨H.hiTube j (θ, w), (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1⟩).1 := by
  intro hx_pos hx2 hu1 θ w hw_ge1
  unfold topSliceUpperHalf
  split_ifs with hle
  · have h1 : ‖p.1.1‖ = 1 := le_antisymm hle hx
    have hθ : θ = ⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩ := by
      apply Subtype.ext; change ‖p.1.1‖⁻¹ • p.1.1 = p.1.1; rw [h1, inv_one, one_smul]
    have hw : w = ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩ := by
      apply Subtype.ext; change ‖p.1.1‖ • p.2.1 = p.2.1; rw [h1, one_smul]
    have hq : (θ, w) = (⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩,
        ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩) := Prod.ext hθ hw
    have hm : H.hiTube j (⟨p.1.1, mem_sphere_zero_iff_norm.mpr h1⟩,
        ⟨p.2.1, mem_closedBall_zero_iff.mpr (by rw [hu1]; norm_num)⟩) ∈
        (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ :=
      hq ▸ (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr hw_ge1
    rw [← hiBelt3DiskCap_eq_hiFlow_of_norm_eq_one H j ⟨p.1.1, mem_closedBall_zero_iff.mpr hle⟩ h1 p.2 hm]
    congr 1; apply congrArg H.hiFlow; apply Subtype.ext; exact congrArg (H.hiTube j) hq.symm
  · rfl

lemma topSliceUpperHalf_ge_one_mem_hiFlowCodom (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) (hp : 1 ≤ ‖p.1.1‖) :
    topSliceUpperHalf H j p ∈ (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
  rw [topSliceUpperHalf_ge_one H j p hp]
  exact (H.hiFlow _).2

lemma topSliceUpperHalf_of_hiTube_ge_one (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hge : 1 ≤ ‖q.2.1‖) :
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    topSliceUpperHalf H j
      (⟨‖q.2.1‖ • q.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; exact mem_closedBall_zero_iff.mp q.2.2)⟩,
       ⟨‖q.2.1‖⁻¹ • q.2.1, by
         change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
           abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩) =
      (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge⟩).1 := by
  intro hw_pos hx_norm
  let xj : Metric.closedBall (0 : Euc 3) 2 :=
    ⟨‖q.2.1‖ • q.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; exact mem_closedBall_zero_iff.mp q.2.2)⟩
  let uj : unitSphere 2 := ⟨‖q.2.1‖⁻¹ • q.2.1, by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
      abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩
  rw [topSliceUpperHalf_ge_one H j (xj, uj) (by change 1 ≤ ‖‖q.2.1‖ • q.1.1‖; rw [hx_norm]; exact hge)]
  apply congrArg (fun z => (H.hiFlow z).1); apply Subtype.ext; apply congrArg (H.hiTube j); apply Prod.ext <;> apply Subtype.ext
  · change ‖‖q.2.1‖ • q.1.1‖⁻¹ • (‖q.2.1‖ • q.1.1) = q.1.1
    rw [hx_norm, smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
  · change ‖‖q.2.1‖ • q.1.1‖ • (‖q.2.1‖⁻¹ • q.2.1) = q.2.1
    rw [hx_norm, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]

lemma continuous_topSliceUpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Continuous (topSliceUpperHalf H j) := by
  let S1 : Set (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | ‖p.1.1‖ ≤ 1}
  let S2 : Set (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) := {p | 1 ≤ ‖p.1.1‖}
  have hcl1 : IsClosed S1 := isClosed_le (continuous_subtype_val.comp continuous_fst).norm continuous_const
  have hcl2 : IsClosed S2 := isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  have hcov : S1 ∪ S2 = Set.univ := by
    ext p; simp only [S1, S2, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact le_total _ _
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun p : S1 =>
        hiBelt3DiskCap H j (⟨p.1.1.1, mem_closedBall_zero_iff.mpr p.2⟩, p.1.2)) :=
      (continuous_hiBelt3DiskCap H j).comp
        (((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk _).prodMk
          (continuous_snd.comp continuous_subtype_val))
    exact hcont.congr fun p => (topSliceUpperHalf_le_one H j p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    let mapOut : S2 → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := fun p =>
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      (⟨‖p.1.1.1‖⁻¹ • p.1.1.1, by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩,
       ⟨‖p.1.1.1‖ • p.1.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
          mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
        exact mem_closedBall_zero_iff.mp p.1.1.2⟩)
    have hmapOut_cont : Continuous mapOut := by
      have hx : Continuous (fun p : S2 => p.1.1.1) :=
        continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)
      have hu : Continuous (fun p : S2 => p.1.2.1) :=
        continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)
      have hne : ∀ p : S2, ‖p.1.1.1‖ ≠ 0 := fun p => by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      exact ((hx.norm.inv₀ hne).smul hx).subtype_mk _ |>.prodMk ((hx.norm.smul hu).subtype_mk _)
    have hdom : ∀ p : S2, H.hiTube j (mapOut p) ∈
        (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := fun p => by
      refine (hiTube_mem_hiFlowDom_iff H j (mapOut p)).mpr ?_
      have hx_pos : 0 < ‖p.1.1.1‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.1‖ from p.2]
      change 1 ≤ ‖‖p.1.1.1‖ • p.1.2.1‖
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.1.2.2, mul_one]
      exact p.2
    have hcont : Continuous (fun p : S2 => (H.hiFlow ⟨H.hiTube j (mapOut p), hdom p⟩).1) :=
      continuous_subtype_val.comp (H.hiFlow.continuous.comp (((H.continuous_hiTube j).comp hmapOut_cont).subtype_mk hdom))
    exact hcont.congr fun p => (topSliceUpperHalf_ge_one H j p.1 p.2).symm

lemma injective_topSliceUpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Function.Injective (topSliceUpperHalf H j) := by
  intro p₁ p₂ hEq
  by_cases h1 : ‖p₁.1.1‖ < 1
  · by_cases h2 : ‖p₂.1.1‖ < 1
    · rw [topSliceUpperHalf_le_one H j p₁ h1.le, topSliceUpperHalf_le_one H j p₂ h2.le] at hEq
      have h := injective_hiBelt3DiskCap H j hEq
      exact Prod.ext (Subtype.ext (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.1.1) h))
        (congrArg (fun z : unitDisk 3 × unitSphere 2 => z.2) h)
    · push Not at h2
      have hmem : hiBelt3DiskCap H j (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩, p₁.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← topSliceUpperHalf_le_one H j p₁ h1.le, hEq]
        exact topSliceUpperHalf_ge_one_mem_hiFlowCodom H j p₂ h2
      exact absurd hmem (hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j
        ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1.le⟩ h1 p₁.2)
  · push Not at h1
    by_cases h2 : ‖p₂.1.1‖ < 1
    · have hmem : hiBelt3DiskCap H j (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩, p₂.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← topSliceUpperHalf_le_one H j p₂ h2.le, ← hEq]
        exact topSliceUpperHalf_ge_one_mem_hiFlowCodom H j p₁ h1
      exact absurd hmem (hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2.le⟩ h2 p₂.2)
    · push Not at h2
      rw [topSliceUpperHalf_ge_one H j p₁ h1, topSliceUpperHalf_ge_one H j p₂ h2] at hEq
      have hfl := H.hiFlow.injective (Subtype.ext hEq)
      have ht := H.injective_hiTube j (congrArg Subtype.val hfl)
      have hθ : ‖p₁.1.1‖⁻¹ • p₁.1.1 = ‖p₂.1.1‖⁻¹ • p₂.1.1 := congrArg (fun z => z.1.1) ht
      have hw : ‖p₁.1.1‖ • p₁.2.1 = ‖p₂.1.1‖ • p₂.2.1 := congrArg (fun z => z.2.1) ht
      have hx1_pos : 0 < ‖p₁.1.1‖ := by linarith
      have hx2_pos : 0 < ‖p₂.1.1‖ := by linarith
      have hnorm_eq : ‖p₁.1.1‖ = ‖p₂.1.1‖ := by
        have := congrArg norm hw
        rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hx1_pos, abs_of_pos hx2_pos,
          mem_sphere_zero_iff_norm.mp p₁.2.2, mem_sphere_zero_iff_norm.mp p₂.2.2, mul_one, mul_one] at this
        exact this
      apply Prod.ext <;> apply Subtype.ext
      · have := congrArg (fun z => ‖p₁.1.1‖ • z) hθ
        rw [smul_smul, mul_inv_cancel₀ hx1_pos.ne', one_smul, hnorm_eq, smul_smul,
          mul_inv_cancel₀ hx2_pos.ne', one_smul] at this
        exact this
      · have := congrArg (fun z => ‖p₁.1.1‖⁻¹ • z) hw
        rw [smul_smul, inv_mul_cancel₀ hx1_pos.ne', one_smul, hnorm_eq, smul_smul,
          inv_mul_cancel₀ hx2_pos.ne', one_smul] at this
        exact this

lemma disjoint_topSliceUpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    Pairwise (Disjoint on fun j => Set.range (topSliceUpperHalf H j)) := by
  intro j₁ j₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro m ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  by_cases h1 : ‖p₁.1.1‖ ≤ 1
  · by_cases h2 : ‖p₂.1.1‖ ≤ 1
    · rw [topSliceUpperHalf_le_one H j₁ p₁ h1, topSliceUpperHalf_le_one H j₂ p₂ h2] at hEq
      exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne)
        (hiBelt3DiskCap_mem_range H j₁ _) (hEq.symm ▸ hiBelt3DiskCap_mem_range H j₂ _)
    · push Not at h2
      by_cases h1lt : ‖p₁.1.1‖ < 1
      · have hmem : hiBelt3DiskCap H j₁ (⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩, p₁.2) ∈
            (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
          rw [← topSliceUpperHalf_le_one H j₁ p₁ h1, ← hEq]
          exact topSliceUpperHalf_ge_one_mem_hiFlowCodom H j₂ p₂ h2.le
        exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j₁
          ⟨p₁.1.1, mem_closedBall_zero_iff.mpr h1⟩ h1lt p₁.2 hmem
      · push Not at h1lt
        rw [topSliceUpperHalf_ge_one H j₁ p₁ h1lt, topSliceUpperHalf_ge_one H j₂ p₂ h2.le] at hEq
        have hfl := H.hiFlow.injective (Subtype.ext hEq)
        exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩
  · push Not at h1
    by_cases h2lt : ‖p₂.1.1‖ < 1
    · have hmem : hiBelt3DiskCap H j₂ (⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩, p₂.2) ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [← topSliceUpperHalf_le_one H j₂ p₂ h2lt.le, hEq]
        exact topSliceUpperHalf_ge_one_mem_hiFlowCodom H j₁ p₁ h1.le
      exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j₂
        ⟨p₂.1.1, mem_closedBall_zero_iff.mpr h2lt.le⟩ h2lt p₂.2 hmem
    · push Not at h2lt
      rw [topSliceUpperHalf_ge_one H j₁ p₁ h1.le, topSliceUpperHalf_ge_one H j₂ p₂ h2lt] at hEq
      have hfl := H.hiFlow.injective (Subtype.ext hEq)
      exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨_, rfl⟩ ⟨_, congrArg Subtype.val hfl⟩

lemma locallyFinite_topSliceUpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    LocallyFinite (fun j => Set.range (topSliceUpperHalf H j)) := by
  intro m₁
  by_cases hm : m₁ ∈ (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ
  · set m := (H.hiFlow.symm ⟨m₁, hm⟩).1
    obtain ⟨O_mid, hO_mid_nhds, hO_mid_fin⟩ := H.locallyFinite_hiTube m
    obtain ⟨G₂, hG₂_nhds, hG₂_fin⟩ := H.locallyFinite_hiBelt3 m₁
    have hnhds_sub : (H.hiFlow '' {z | z.1 ∈ O_mid}) ∈ 𝓝 (⟨m₁, hm⟩ :
        ((⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ : Set M₁)) := by
      rw [← Homeomorph.preimage_symm]
      exact (continuous_subtype_val.comp H.hiFlow.symm.continuous).continuousAt.preimage_mem_nhds hO_mid_nhds
    rw [nhds_induced] at hnhds_sub
    rcases hnhds_sub with ⟨G₁, hG₁_nhds, hG₁_sub⟩
    refine ⟨G₁ ∩ G₂, Filter.inter_mem hG₁_nhds hG₂_nhds, (hO_mid_fin.union hG₂_fin).subset ?_⟩
    rintro j ⟨y, ⟨p, rfl⟩, hy1, hy2⟩
    by_cases hp : ‖p.1.1‖ < 1
    · right
      rw [topSliceUpperHalf_le_one H j p hp.le] at hy2
      exact ⟨_, hiBelt3DiskCap_mem_range H j _, hy2⟩
    · push Not at hp
      left
      have hge := topSliceUpperHalf_ge_one H j p hp
      have hy_cod : topSliceUpperHalf H j p ∈
          (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
        rw [hge]; exact (H.hiFlow _).2
      have hy_img := hG₁_sub (show (⟨topSliceUpperHalf H j p, hy_cod⟩ :
        ((⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ : Set M₁)).1 ∈ G₁ from hy1)
      rcases hy_img with ⟨z, hzO, hzEq⟩
      have hfl : H.hiFlow z = H.hiFlow _ := hzEq.trans (Subtype.ext hge)
      have hzTube : z.1 ∈ Set.range (H.hiTube j) := ⟨_, (congrArg Subtype.val (H.hiFlow.injective hfl)).symm⟩
      exact ⟨z.1, hzTube, hzO⟩
  · rw [Set.mem_compl_iff, not_not] at hm
    rcases mem_iUnion.mp hm with ⟨k, q, hnotA, hqEq⟩
    have hopen : IsOpen (hiBelt3DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1}) :=
      isOpen_ball3ProdSphere2_interior_4d zero_lt_one (hiBelt3DiskCap H k)
        (continuous_hiBelt3DiskCap H k) (injective_hiBelt3DiskCap H k)
    let d := modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩
    have hu : d.2.1 ∈ unitSphere 2 :=
      (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2
    have hlt1 : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
      hnotA ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
    have hm₁_mem : m₁ ∈ hiBelt3DiskCap H k '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
      refine ⟨(d.1, ⟨d.2.1, hu⟩), hlt1, ?_⟩
      rw [← hqEq]; unfold hiBelt3DiskCap; dsimp only
      congr 1; apply Subtype.ext; dsimp only
      have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
        Prod.ext rfl (Subtype.ext rfl)
      rw [hd]
      exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos k)).symm_apply_apply ⟨q.1, q.2.1⟩)
    refine ⟨hiBelt3DiskCap H k '' {p | ‖p.1.1‖ < 1}, hopen.mem_nhds hm₁_mem, (Set.finite_singleton k).subset ?_⟩
    rintro j ⟨y, hyj, ⟨p, _, rfl⟩⟩
    by_contra hne
    have hp1 : ‖p.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp p.1.2
    have hyk : hiBelt3DiskCap H k p ∈ Set.range (topSliceUpperHalf H k) :=
      ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2),
        topSliceUpperHalf_le_one H k (⟨p.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, p.2) hp1⟩
    exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) hyj hyk

/-- Open interior `U_top H j ⊆ M₁` of `topSliceUpperHalf H j`. -/
def U_top (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) : Set M₁ :=
  topSliceUpperHalf H j '' {p | ‖p.1.1‖ < 2}

lemma isOpen_U_top (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) : IsOpen (U_top H j) :=
  isOpen_ball3ProdSphere2_interior_4d (by norm_num) (topSliceUpperHalf H j)
    (continuous_topSliceUpperHalf H j) (injective_topSliceUpperHalf H j)

lemma range_hiBelt3_subset_U_top (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ) :
    Set.range (H.hiBelt3 j) ⊆ U_top H j := by
  rw [← range_hiBelt3DiskCap H j]
  rintro _ ⟨⟨x, u⟩, rfl⟩
  have hx1 : ‖x.1‖ ≤ 1 := mem_closedBall_zero_iff.mp x.2
  refine ⟨(⟨x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, u), show ‖x.1‖ < 2 by linarith, ?_⟩
  exact topSliceUpperHalf_le_one H j (⟨x.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, u) hx1

/-- **Compact `L5` handle-neighborhood embedding `embL5UpperHalf H j hs₀0 hs₀1 : L5 → W_hi`**:
Maps `L5H3` onto `H.hi.H3 j` and `{1 ≤ ‖p.2‖ ≤ 2}` into `H.hi.collarHi` up to height `s₀`. -/
def embL5UpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (p : L5) : W_hi :=
  if h : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1 then
    ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm
      (⟨p.1.1, mem_closedBall_zero_iff.mpr h.1⟩, ⟨p.1.2, mem_closedBall_zero_iff.mpr h.2⟩))).1
  else
    have hy1 : 1 ≤ ‖p.1.2‖ := by
      rcases p.2.2.2 with hx1 | hy1
      · by_contra hlt; push Not at hlt; exact h ⟨hx1, hlt.le⟩
      · exact hy1
    have hy_pos : 0 < ‖p.1.2‖ := by linarith
    let x : Metric.closedBall (0 : Euc 3) 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩
    let u : unitSphere 2 := ⟨‖p.1.2‖⁻¹ • p.1.2, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩
    let s : unitInterval := ⟨s₀ * (‖p.1.2‖ - 1),
      mul_nonneg hs₀0.le (by linarith), by nlinarith [p.2.2.1]⟩
    (H.hi.collarHiHomeo.symm (topSliceUpperHalf H j (x, u), s)).1

lemma embL5UpperHalf_on_H3 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (p : L5) (h : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1) :
    embL5UpperHalf H j hs₀0 hs₀1 p =
      ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm
        (⟨p.1.1, mem_closedBall_zero_iff.mpr h.1⟩, ⟨p.1.2, mem_closedBall_zero_iff.mpr h.2⟩))).1 := by
  unfold embL5UpperHalf; rw [dif_pos h]

lemma embL5UpperHalf_on_collar (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (p : L5) (hy1 : 1 ≤ ‖p.1.2‖) :
    have hy_pos : 0 < ‖p.1.2‖ := by linarith
    let x : Metric.closedBall (0 : Euc 3) 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩
    let u : unitSphere 2 := ⟨‖p.1.2‖⁻¹ • p.1.2, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩
    let s : unitInterval := ⟨s₀ * (‖p.1.2‖ - 1),
      mul_nonneg hs₀0.le (by linarith), by nlinarith [p.2.2.1]⟩
    embL5UpperHalf H j hs₀0 hs₀1 p = (H.hi.collarHiHomeo.symm (topSliceUpperHalf H j (x, u), s)).1 := by
  intro hy_pos x u s
  unfold embL5UpperHalf
  split_ifs with h
  · have hny : ‖p.1.2‖ = 1 := le_antisymm h.2 hy1
    have hs0 : s = 0 := Subtype.ext (by change s₀ * (‖p.1.2‖ - 1) = 0; rw [hny]; ring)
    have hu : u.1 = p.1.2 := by change ‖p.1.2‖⁻¹ • p.1.2 = p.1.2; rw [hny, inv_one, one_smul]
    rw [hs0, topSliceUpperHalf_le_one H j (x, u) h.1, hiBelt3DiskCap_collar]
    apply congrArg (fun z : unitDisk 3 × unitDisk 2 => ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm z)).1)
    apply Prod.ext <;> apply Subtype.ext
    · rfl
    · exact hu.symm
  · rfl

set_option maxHeartbeats 400000 in
lemma embL5UpperHalf_tubeToL5Bot (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    embL5UpperHalf H j hs₀0 hs₀1 ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ = H.hi.botEmb (H.hiTube j q) := by
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  by_cases hw : ‖q.2.1‖ ≤ 1
  · have ht : (tubeToL5Bot q).1 = (q.1.1, q.2.1) := by
      change tubeToL5BotFun q = _; unfold tubeToL5BotFun; rw [if_pos hw]
    have hH3 : ‖(tubeToL5Bot q).1.1‖ ≤ 1 ∧ ‖(tubeToL5Bot q).1.2‖ ≤ 1 := by
      rw [ht]; exact ⟨hθ.le, hw⟩
    rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ hH3]
    rw [hiTube_eq_attach3_of_le_one H j q hw, H.hi.botEmb_attach3]
    apply congrArg (fun z : unitDisk 3 × unitDisk 2 => ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm z)).1)
    apply Prod.ext <;> apply Subtype.ext <;> simp only [ht]
  · push Not at hw
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have ht : (tubeToL5Bot q).1 = (‖q.2.1‖ • q.1.1, ‖q.2.1‖⁻¹ • q.2.1) := by
      change tubeToL5BotFun q = _; unfold tubeToL5BotFun; rw [if_neg (not_le.mpr hw)]
    have hn1 : ‖(tubeToL5Bot q).1.1‖ = ‖q.2.1‖ := by
      rw [ht]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hθ, mul_one]
    have hn2 : ‖(tubeToL5Bot q).1.2‖ = 1 := by
      rw [ht]; dsimp only; rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']
    rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ hn2.ge]
    have hs0 : (⟨s₀ * (‖(tubeToL5Bot q).1.2‖ - 1),
        mul_nonneg hs₀0.le (by linarith), by nlinarith [(tubeToL5Bot q).2.1.2.1]⟩ : unitInterval) = 0 :=
      Subtype.ext (by change s₀ * (‖(tubeToL5Bot q).1.2‖ - 1) = 0; rw [hn2]; ring)
    have hp_eq : (⟨(tubeToL5Bot q).1.1, mem_closedBall_zero_iff.mpr (tubeToL5Bot q).2.1.1⟩,
        ⟨‖(tubeToL5Bot q).1.2‖⁻¹ • (tubeToL5Bot q).1.2, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos (by linarith), inv_mul_cancel₀ (by linarith)]⟩) =
        ((⟨‖q.2.1‖ • q.1.1, mem_closedBall_zero_iff.mpr (by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, hθ, mul_one]
            exact mem_closedBall_zero_iff.mp q.2.2)⟩ : Metric.closedBall (0 : Euc 3) 2),
         (⟨‖q.2.1‖⁻¹ • q.2.1, by
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩ : unitSphere 2)) := by
      apply Prod.ext <;> apply Subtype.ext
      · exact congrArg Prod.fst ht
      · change ‖(tubeToL5Bot q).1.2‖⁻¹ • (tubeToL5Bot q).1.2 = ‖q.2.1‖⁻¹ • q.2.1
        rw [hn2, inv_one, one_smul]; exact congrArg Prod.snd ht
    rw [hs0, hp_eq, topSliceUpperHalf_of_hiTube_ge_one H j q hw.le]
    exact H.hiFlow_collar ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hw.le⟩

lemma continuous_embL5UpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    Continuous (embL5UpperHalf H j hs₀0 hs₀1) := by
  let S1 : Set L5 := {p | ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1}
  let S2 : Set L5 := {p | 1 ≤ ‖p.1.2‖}
  have hcl1 : IsClosed S1 :=
    (isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)
  have hcl2 : IsClosed S2 :=
    isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm
  have hcov : S1 ∪ S2 = Set.univ := by
    ext p; simp only [S1, S2, mem_union, mem_setOf_eq, mem_univ, iff_true]
    by_cases hy : ‖p.1.2‖ ≤ 1
    · rcases p.2.2.2 with hx1 | hy1
      · exact Or.inl ⟨hx1, hy⟩
      · exact Or.inr hy1
    · exact Or.inr (le_of_not_ge hy)
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · rw [continuousOn_iff_continuous_domRestrict]
    have hcont : Continuous (fun p : S1 =>
        ((H.hi.h3Chart j).symm ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm
          (⟨p.1.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩, ⟨p.1.1.2, mem_closedBall_zero_iff.mpr p.2.2⟩))).1) :=
      continuous_subtype_val.comp ((H.hi.h3Chart j).symm.continuous.comp
        ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm.continuous.comp
          (((continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).prodMk
            ((continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _))))
    exact hcont.congr fun p => (embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    have hx : Continuous (fun p : S2 => p.1.1.1) :=
      continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hy : Continuous (fun p : S2 => p.1.1.2) :=
      continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val)
    have hne : ∀ p : S2, ‖p.1.1.2‖ ≠ 0 := fun p => by linarith [show (1 : ℝ) ≤ ‖p.1.1.2‖ from p.2]
    have hcont : Continuous (fun p : S2 =>
        (H.hi.collarHiHomeo.symm (topSliceUpperHalf H j
          (⟨p.1.1.1, mem_closedBall_zero_iff.mpr p.1.2.1⟩,
           ⟨‖p.1.1.2‖⁻¹ • p.1.1.2, by
             have hpos : 0 < ‖p.1.1.2‖ := by linarith [show (1 : ℝ) ≤ ‖p.1.1.2‖ from p.2]
             change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
               abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩),
          ⟨s₀ * (‖p.1.1.2‖ - 1), mul_nonneg hs₀0.le (by linarith [show (1 : ℝ) ≤ ‖p.1.1.2‖ from p.2]),
            by nlinarith [p.1.2.2.1]⟩)).1) :=
      continuous_subtype_val.comp (H.hi.collarHiHomeo.symm.continuous.comp
        (((continuous_topSliceUpperHalf H j).comp
          ((hx.subtype_mk _).prodMk (((hy.norm.inv₀ hne).smul hy).subtype_mk _))).prodMk
            ((continuous_const.mul (hy.norm.sub continuous_const)).subtype_mk _)))
    exact hcont.congr fun p => (embL5UpperHalf_on_collar H j hs₀0 hs₀1 p.1 p.2).symm

set_option maxHeartbeats 800000 in
lemma injective_embL5UpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    Function.Injective (embL5UpperHalf H j hs₀0 hs₀1) := by
  intro p₁ p₂ hEq
  by_cases h1 : ‖p₁.1.1‖ ≤ 1 ∧ ‖p₁.1.2‖ ≤ 1
  · by_cases h2 : ‖p₂.1.1‖ ≤ 1 ∧ ‖p₂.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p₁ h1, embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p₂ h2] at hEq
      have h3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm.injective ((H.hi.h3Chart j).symm.injective (Subtype.ext hEq))
      exact Subtype.ext (Prod.ext (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.1.1) h3)
        (congrArg (fun z : unitDisk 3 × unitDisk 2 => z.2.1) h3))
    · have hy2 : 1 ≤ ‖p₂.1.2‖ := by
        rcases p₂.2.2.2 with hx2 | hy2
        · by_contra hlt; push Not at hlt; exact h2 ⟨hx2, hlt.le⟩
        · exact hy2
      rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p₁ h1, embL5UpperHalf_on_collar H j hs₀0 hs₀1 p₂ hy2] at hEq
      obtain ⟨hB, hs0, hm₁⟩ := H.hi_inter_collar_H3 j _ _ _ hEq.symm
      have hny2 : ‖p₂.1.2‖ = 1 := by
        have : s₀ * (‖p₂.1.2‖ - 1) = 0 := congrArg Subtype.val hs0
        nlinarith
      have hny1 : ‖p₁.1.2‖ = 1 := by
        have hmem : p₁.1.2 ∈ unitSphere 2 := by
          have := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) _).mpr hB
          simpa only [Homeomorph.apply_symm_apply] using this
        exact mem_sphere_zero_iff_norm.mp hmem
      have hm₁' : topSliceUpperHalf H j
          (⟨p₂.1.1, mem_closedBall_zero_iff.mpr p₂.2.1⟩,
           ⟨‖p₂.1.2‖⁻¹ • p₂.1.2, by
             have hpos : 0 < ‖p₂.1.2‖ := by linarith
             change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
               abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩) =
          topSliceUpperHalf H j
          (⟨p₁.1.1, mem_closedBall_zero_iff.mpr (by linarith [h1.1])⟩,
           ⟨p₁.1.2, mem_sphere_zero_iff_norm.mpr hny1⟩) := by
        rw [hm₁, topSliceUpperHalf_le_one H j
          (⟨p₁.1.1, mem_closedBall_zero_iff.mpr (by linarith [h1.1])⟩,
           ⟨p₁.1.2, mem_sphere_zero_iff_norm.mpr hny1⟩) h1.1]; rfl
      have hp := injective_topSliceUpperHalf H j hm₁'
      have hx_eq : p₂.1.1 = p₁.1.1 := congrArg (fun z => z.1.1) hp
      exact absurd ⟨hx_eq ▸ h1.1, hny2.le⟩ h2
  · have hy1 : 1 ≤ ‖p₁.1.2‖ := by
      rcases p₁.2.2.2 with hx1 | hy1
      · by_contra hlt; push Not at hlt; exact h1 ⟨hx1, hlt.le⟩
      · exact hy1
    by_cases h2 : ‖p₂.1.1‖ ≤ 1 ∧ ‖p₂.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 p₁ hy1, embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p₂ h2] at hEq
      obtain ⟨hB, hs0, hm₁⟩ := H.hi_inter_collar_H3 j _ _ _ hEq
      have hny1 : ‖p₁.1.2‖ = 1 := by
        have : s₀ * (‖p₁.1.2‖ - 1) = 0 := congrArg Subtype.val hs0
        nlinarith
      have hny2 : ‖p₂.1.2‖ = 1 := by
        have hmem : p₂.1.2 ∈ unitSphere 2 := by
          have := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) _).mpr hB
          simpa only [Homeomorph.apply_symm_apply] using this
        exact mem_sphere_zero_iff_norm.mp hmem
      have hm₁' : topSliceUpperHalf H j
          (⟨p₁.1.1, mem_closedBall_zero_iff.mpr p₁.2.1⟩,
           ⟨‖p₁.1.2‖⁻¹ • p₁.1.2, by
             have hpos : 0 < ‖p₁.1.2‖ := by linarith
             change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
               abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩) =
          topSliceUpperHalf H j
          (⟨p₂.1.1, mem_closedBall_zero_iff.mpr (by linarith [h2.1])⟩,
           ⟨p₂.1.2, mem_sphere_zero_iff_norm.mpr hny2⟩) := by
        rw [hm₁, topSliceUpperHalf_le_one H j
          (⟨p₂.1.1, mem_closedBall_zero_iff.mpr (by linarith [h2.1])⟩,
           ⟨p₂.1.2, mem_sphere_zero_iff_norm.mpr hny2⟩) h2.1]; rfl
      have hp := injective_topSliceUpperHalf H j hm₁'
      have hx_eq : p₁.1.1 = p₂.1.1 := congrArg (fun z => z.1.1) hp
      exact absurd ⟨hx_eq ▸ h2.1, hny1.le⟩ h1
    · have hy2 : 1 ≤ ‖p₂.1.2‖ := by
        rcases p₂.2.2.2 with hx2 | hy2
        · by_contra hlt; push Not at hlt; exact h2 ⟨hx2, hlt.le⟩
        · exact hy2
      rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 p₁ hy1, embL5UpperHalf_on_collar H j hs₀0 hs₀1 p₂ hy2] at hEq
      have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
      have hm₁ := injective_topSliceUpperHalf H j (congrArg Prod.fst hc)
      have hs := congrArg (fun z : M₁ × unitInterval => z.2.1) hc
      have hny : ‖p₁.1.2‖ = ‖p₂.1.2‖ := by nlinarith
      have hy_pos : 0 < ‖p₁.1.2‖ := by linarith
      have hu : ‖p₁.1.2‖⁻¹ • p₁.1.2 = ‖p₂.1.2‖⁻¹ • p₂.1.2 := congrArg (fun z => z.2.1) hm₁
      apply Subtype.ext; apply Prod.ext
      · exact congrArg (fun z => z.1.1) hm₁
      · have := congrArg (fun z => ‖p₁.1.2‖ • z) hu
        rw [smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul, hny, smul_smul,
          mul_inv_cancel₀ (by linarith : ‖p₂.1.2‖ ≠ 0), one_smul] at this
        exact this

def embL5UpperHalfHomeo (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    L5 ≃ₜ Set.range (embL5UpperHalf H j hs₀0 hs₀1) := by
  haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
  exact Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective (fun p => ⟨embL5UpperHalf H j hs₀0 hs₀1 p, ⟨p, rfl⟩⟩)
      ⟨fun _ _ h => injective_embL5UpperHalf H j hs₀0 hs₀1 (congrArg Subtype.val h),
       fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩)
    ((continuous_embL5UpperHalf H j hs₀0 hs₀1).subtype_mk _)

lemma embL5UpperHalf_disjoint_H3_ne (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) {j k : κ} (hne : j ≠ k) :
    Disjoint (Set.range (embL5UpperHalf H j hs₀0 hs₀1)) (H.hi.H3 k) := by
  rw [Set.disjoint_left]
  rintro x ⟨p, rfl⟩ hxk
  by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
  · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p hp] at hxk
    exact Set.disjoint_left.mp (H.hi.disjoint_H3 hne) ((H.hi.h3Chart j).symm _).2 hxk
  · have hy1 : 1 ≤ ‖p.1.2‖ := by
      rcases p.2.2.2 with hx1 | hy1
      · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
      · exact hy1
    rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 p hy1] at hxk
    have hq : (H.hi.collarHiHomeo.symm _).1 = ((H.hi.h3Chart k).symm (H.hi.h3Chart k ⟨_, hxk⟩)).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨_, hxk⟩)).symm
    obtain ⟨_, _, hm₁⟩ := H.hi_inter_collar_H3 k _ _ _ hq
    exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨_, rfl⟩
      (hm₁ ▸ range_hiBelt3_subset_U_top H k ⟨_, rfl⟩ |> fun ⟨r, _, hr⟩ => ⟨r, hr⟩)

lemma disjoint_embL5UpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    Pairwise (Disjoint on fun j => Set.range (embL5UpperHalf H j hs₀0 hs₀1)) := by
  intro j₁ j₂ hne
  change Disjoint _ _
  rw [Set.disjoint_left]
  rintro x ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  by_cases h1 : ‖p₁.1.1‖ ≤ 1 ∧ ‖p₁.1.2‖ ≤ 1
  · rw [embL5UpperHalf_on_H3 H j₁ hs₀0 hs₀1 p₁ h1] at hEq
    exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1 hne.symm)
      ⟨p₂, rfl⟩ (hEq ▸ ((H.hi.h3Chart j₁).symm _).2)
  · by_cases h2 : ‖p₂.1.1‖ ≤ 1 ∧ ‖p₂.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_H3 H j₂ hs₀0 hs₀1 p₂ h2] at hEq
      exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1 hne)
        ⟨p₁, rfl⟩ (hEq.symm ▸ ((H.hi.h3Chart j₂).symm _).2)
    · have hy1 : 1 ≤ ‖p₁.1.2‖ := by
        rcases p₁.2.2.2 with hx1 | hy1
        · by_contra hlt; push Not at hlt; exact h1 ⟨hx1, hlt.le⟩
        · exact hy1
      have hy2 : 1 ≤ ‖p₂.1.2‖ := by
        rcases p₂.2.2.2 with hx2 | hy2
        · by_contra hlt; push Not at hlt; exact h2 ⟨hx2, hlt.le⟩
        · exact hy2
      rw [embL5UpperHalf_on_collar H j₁ hs₀0 hs₀1 p₁ hy1,
        embL5UpperHalf_on_collar H j₂ hs₀0 hs₀1 p₂ hy2] at hEq
      have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
      have htop : topSliceUpperHalf H j₁ (⟨p₁.1.1, mem_closedBall_zero_iff.mpr p₁.2.1⟩,
          ⟨‖p₁.1.2‖⁻¹ • p₁.1.2, by
            have hy_pos : 0 < ‖p₁.1.2‖ := by linarith
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩) =
          topSliceUpperHalf H j₂ (⟨p₂.1.1, mem_closedBall_zero_iff.mpr p₂.2.1⟩,
          ⟨‖p₂.1.2‖⁻¹ • p₂.1.2, by
            have hy_pos : 0 < ‖p₂.1.2‖ := by linarith
            change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
              abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩) := (congrArg Prod.fst hc).symm
      exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨_, rfl⟩ ⟨_, htop.symm⟩

lemma locallyFinite_embL5UpperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    LocallyFinite (fun j => Set.range (embL5UpperHalf H j hs₀0 hs₀1)) := by
  have hcol_lf : LocallyFinite (fun j =>
      (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
        (Set.range (topSliceUpperHalf H j) ×ˢ Set.univ)) := by
    intro w
    by_cases hw : w ∈ H.hi.collarHi
    · set m₁ := (H.hi.collarHiHomeo ⟨w, hw⟩).1
      obtain ⟨O₁, hO₁_nhds, hO₁_fin⟩ := locallyFinite_topSliceUpperHalf H m₁
      have hnhds : (H.hi.collarHiHomeo ⁻¹' (O₁ ×ˢ Set.univ)) ∈ 𝓝 (⟨w, hw⟩ : H.hi.collarHi) :=
        H.hi.collarHiHomeo.continuous.continuousAt.preimage_mem_nhds
          (prod_mem_nhds hO₁_nhds Filter.univ_mem)
      rw [nhds_induced] at hnhds
      rcases hnhds with ⟨G, hG_nhds, hG_sub⟩
      refine ⟨G, hG_nhds, hO₁_fin.subset ?_⟩
      rintro j ⟨y, ⟨⟨y₁, s⟩, ⟨hy₁, _⟩, rfl⟩, hyG⟩
      have hmem := hG_sub (show (H.hi.collarHiHomeo.symm (y₁, s)).1 ∈ G from hyG)
      simp only [Set.mem_preimage, Homeomorph.apply_symm_apply, Set.mem_prod, Set.mem_univ, and_true] at hmem
      exact ⟨y₁, hy₁, hmem⟩
    · refine ⟨(H.hi.collarHi)ᶜ, H.hi.isClosed_collarHi.isOpen_compl.mem_nhds hw, Set.finite_empty.subset ?_⟩
      rintro j ⟨y, ⟨q, _, rfl⟩, hyc⟩
      exact hyc (H.hi.collarHiHomeo.symm q).2
  have hunion_lf : LocallyFinite (fun j => H.hi.H3 j ∪
      (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
        (Set.range (topSliceUpperHalf H j) ×ˢ Set.univ)) := fun w => by
    obtain ⟨t₁, ht₁, hf₁⟩ := H.hi.locallyFinite_H3 w
    obtain ⟨t₂, ht₂, hf₂⟩ := hcol_lf w
    refine ⟨t₁ ∩ t₂, Filter.inter_mem ht₁ ht₂, (hf₁.union hf₂).subset ?_⟩
    rintro j ⟨y, hy1 | hy2, hyt1, hyt2⟩
    · exact Or.inl ⟨y, hy1, hyt1⟩
    · exact Or.inr ⟨y, hy2, hyt2⟩
  refine hunion_lf.subset fun j => ?_
  rintro x ⟨p, rfl⟩
  by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
  · left; rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1 p hp]; exact ((H.hi.h3Chart j).symm _).2
  · right
    have hy1 : 1 ≤ ‖p.1.2‖ := by
      rcases p.2.2.2 with hx1 | hy1
      · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
      · exact hy1
    rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1 p hy1]
    exact ⟨_, ⟨⟨_, rfl⟩, trivial⟩, rfl⟩

/-- Open interior of `embL5UpperHalf H j hs₀0 hs₀1` inside `W_hi`. -/
def embL5UpperHalfOpen (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) : Set W_hi :=
  embL5UpperHalf H j hs₀0 hs₀1 '' {p : L5 | ‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2}

lemma isOpen_embL5UpperHalfOpen (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (j : κ)
    {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    IsOpen (embL5UpperHalfOpen H j hs₀0 hs₀1.le) := by
  let K_other : Set W_hi := ⋃ k : {k : κ // k ≠ j}, H.hi.H3 k.1
  let K_top : Set W_hi := (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
    (Set.univ ×ˢ Set.Icc ⟨s₀, hs₀0.le, hs₀1.le⟩ 1)
  let K_side : Set W_hi := (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
    ((U_top H j)ᶜ ×ˢ Set.univ)
  have hcl_other : IsClosed K_other :=
    (H.hi.locallyFinite_H3.comp_injective Subtype.val_injective).isClosed_iUnion fun k => H.hi.isClosed_H3 k.1
  have hcol_closed_emb : Topology.IsClosedEmbedding (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) :=
    H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp H.hi.collarHiHomeo.symm.isClosedEmbedding
  have hcl_top : IsClosed K_top :=
    hcol_closed_emb.isClosedMap _ (isClosed_univ.prod isClosed_Icc)
  have hcl_side : IsClosed K_side :=
    hcol_closed_emb.isClosedMap _ ((isOpen_U_top H j).isClosed_compl.prod isClosed_univ)
  have hcompl : (embL5UpperHalfOpen H j hs₀0 hs₀1.le)ᶜ = K_other ∪ (K_top ∪ K_side) := by
    ext x; constructor
    · intro hxnot
      by_contra hnot
      simp only [mem_union, not_or] at hnot
      rcases hnot with ⟨hnot_other, hnot_top, hnot_side⟩
      have hcov : x ∈ H.hi.collarHi ∪ ⋃ k, H.hi.H3 k := by rw [H.hi.cover_hi]; trivial
      rcases hcov with hxcol | hH
      · set q := H.hi.collarHiHomeo ⟨x, hxcol⟩
        have hxq : x = (H.hi.collarHiHomeo.symm q).1 :=
          (congrArg Subtype.val (H.hi.collarHiHomeo.symm_apply_apply ⟨x, hxcol⟩)).symm
        have hs_lt : q.2.1 < s₀ := by
          by_contra hge; push Not at hge
          exact hnot_top ⟨q, ⟨trivial, hge, q.2.2.2⟩, hxq.symm⟩
        have hm₁ : q.1 ∈ U_top H j := by
          by_contra hnotU
          exact hnot_side ⟨q, ⟨hnotU, trivial⟩, hxq.symm⟩
        rcases hm₁ with ⟨⟨xp, up⟩, hxp_lt, hq1⟩
        let r : ℝ := 1 + q.2.1 / s₀
        have hr1 : 1 ≤ r := by
          have : 0 ≤ q.2.1 / s₀ := div_nonneg q.2.2.1 hs₀0.le
          linarith
        have hr2 : r < 2 := by
          have : q.2.1 / s₀ < 1 := (div_lt_one hs₀0).mpr hs_lt
          linarith
        have hnorm_ru : ‖r • up.1‖ = r := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp up.2, mul_one]
        let pL5 : L5 := ⟨(xp.1, r • up.1), ⟨mem_closedBall_zero_iff.mp xp.2, by rw [hnorm_ru]; exact hr2.le,
          Or.inr (by rw [hnorm_ru]; exact hr1)⟩⟩
        have hp_open : ‖pL5.1.1‖ < 2 ∧ ‖pL5.1.2‖ < 2 := ⟨hxp_lt, by rw [hnorm_ru]; exact hr2⟩
        have hemp : embL5UpperHalf H j hs₀0 hs₀1.le pL5 = x := by
          rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le pL5 (by rw [hnorm_ru]; exact hr1), hxq]
          congr 2; apply Prod.ext
          · dsimp only; rw [← hq1]; congr 1; apply Prod.ext <;> apply Subtype.ext
            · rfl
            · change ‖r • up.1‖⁻¹ • (r • up.1) = up.1
              rw [hnorm_ru, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
          · apply Subtype.ext; change s₀ * (‖r • up.1‖ - 1) = q.2.1
            rw [hnorm_ru]; dsimp only [r]; field_simp [hs₀0.ne']; ring
        exact hxnot ⟨pL5, hp_open, hemp⟩
      · rcases mem_iUnion.mp hH with ⟨k, hxk⟩
        have hkj : k = j := by
          by_contra hne
          exact hnot_other (mem_iUnion.mpr ⟨⟨k, hne⟩, hxk⟩)
        subst hkj
        set q := H.hi.h3Chart k ⟨x, hxk⟩
        set d := modelH3ToDiskCap (H.hi_r₀_pos k) q
        have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
        have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
        let pL5 : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
        have hemp : embL5UpperHalf H k hs₀0 hs₀1.le pL5 = x := by
          rw [embL5UpperHalf_on_H3 H k hs₀0 hs₀1.le pL5 ⟨hd1, hd2⟩]
          have hd_eq : ((⟨d.1.1, mem_closedBall_zero_iff.mpr hd1⟩ : unitDisk 3),
              (⟨d.2.1, mem_closedBall_zero_iff.mpr hd2⟩ : unitDisk 2)) = d := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
          rw [hd_eq, (modelH3ToDiskCap (H.hi_r₀_pos k)).symm_apply_apply]
          exact congrArg Subtype.val ((H.hi.h3Chart k).symm_apply_apply ⟨x, hxk⟩)
        exact hxnot ⟨pL5, ⟨by linarith, by linarith⟩, hemp⟩
    · rintro (hother | htop | hside) ⟨p, ⟨hp1, hp2⟩, hpEq⟩
      · rcases mem_iUnion.mp hother with ⟨⟨k, hne⟩, hxk⟩
        exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1.le hne.symm) ⟨p, rfl⟩ (hpEq ▸ hxk)
      · rcases htop with ⟨⟨m₁, s⟩, ⟨_, hs_ge, _⟩, hcolEq⟩
        by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
        · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le p hp] at hpEq
          obtain ⟨_, hs0, _⟩ := H.hi_inter_collar_H3 j m₁ s _ (hcolEq.trans hpEq.symm)
          have : s.1 = 0 := congrArg Subtype.val hs0
          linarith [show s₀ ≤ s.1 from hs_ge]
        · have hy1 : 1 ≤ ‖p.1.2‖ := by
            rcases p.2.2.2 with hx1 | hy1
            · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
            · exact hy1
          rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le p hy1] at hpEq
          have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext (hcolEq.trans hpEq.symm))
          have hs_eq : s.1 = s₀ * (‖p.1.2‖ - 1) := congrArg (fun z : M₁ × unitInterval => z.2.1) hc
          nlinarith [show s₀ ≤ s.1 from hs_ge]
      · rcases hside with ⟨⟨m₁, s⟩, ⟨hnotU, _⟩, hcolEq⟩
        by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
        · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le p hp] at hpEq
          obtain ⟨_, _, hm₁⟩ := H.hi_inter_collar_H3 j m₁ s _ (hcolEq.trans hpEq.symm)
          exact hnotU (range_hiBelt3_subset_U_top H j ⟨_, hm₁.symm⟩)
        · have hy1 : 1 ≤ ‖p.1.2‖ := by
            rcases p.2.2.2 with hx1 | hy1
            · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
            · exact hy1
          rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le p hy1] at hpEq
          have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext (hcolEq.trans hpEq.symm))
          have hm₁ : m₁ = topSliceUpperHalf H j (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
              ⟨‖p.1.2‖⁻¹ • p.1.2, by
                have hy_pos : 0 < ‖p.1.2‖ := by linarith
                change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                  abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩) := congrArg Prod.fst hc
          exact hnotU ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩, _), hp1, hm₁.symm⟩
  rw [← isClosed_compl_iff, hcompl]
  exact hcl_other.union (hcl_top.union hcl_side)

/-- **Pullback of a `RegularUpper3Half5D` along a compatible homeomorphism pair `(Ψ, h_bot)`**:
Keeps `botEmb` and `hiBelt3` 100% UNCHANGED while replacing `hiTube j` by `h_bot.symm ∘ H.hiTube j`! -/
def pullbackUpperHalf_5d (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (Ψ : W_hi ≃ₜ W_hi) (h_bot : M_mid ≃ₜ M_mid)
    (hcompat : ∀ m, Ψ (H.hi.botEmb m) = H.hi.botEmb (h_bot m)) :
    RegularUpper3Half5D W_hi M_mid M₁ κ :=
  have hcompat_symm : ∀ m, Ψ.symm (H.hi.botEmb m) = H.hi.botEmb (h_bot.symm m) := fun m => by
    apply Ψ.injective; rw [Ψ.apply_symm_apply, hcompat, h_bot.apply_symm_apply]
  let hi' : Upper3HandleCobordism5D W_hi M_mid M₁ κ :=
    { collarHi := Ψ.symm '' H.hi.collarHi
      isClosed_collarHi := Ψ.symm.isClosedMap _ H.hi.isClosed_collarHi
      collarHiHomeo := (Homeomorph.image Ψ.symm H.hi.collarHi).symm.trans H.hi.collarHiHomeo
      H3 := fun j => Ψ.symm '' H.hi.H3 j
      isClosed_H3 := fun j => Ψ.symm.isClosedMap _ (H.hi.isClosed_H3 j)
      disjoint_H3 := fun j₁ j₂ hne => Set.disjoint_image_of_injective Ψ.symm.injective (H.hi.disjoint_H3 hne)
      locallyFinite_H3 := by
        have h := H.hi.locallyFinite_H3.preimage_continuous Ψ.continuous
        exact h.subset fun j => by rintro x ⟨y, hy, rfl⟩; simpa [Ψ.apply_symm_apply] using hy
      h3Chart := fun j => (Homeomorph.image Ψ.symm (H.hi.H3 j)).symm.trans (H.hi.h3Chart j)
      cover_hi := by
        ext w; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
        have hcov : Ψ w ∈ H.hi.collarHi ∪ ⋃ j, H.hi.H3 j := by rw [H.hi.cover_hi]; trivial
        rcases hcov with hcol | hH
        · exact Or.inl ⟨Ψ w, hcol, Ψ.symm_apply_apply w⟩
        · rcases mem_iUnion.mp hH with ⟨j, hj⟩
          exact Or.inr ⟨j, Ψ w, hj, Ψ.symm_apply_apply w⟩
      C := fun j => h_bot.symm '' H.hi.C j
      isClosed_C := fun j => h_bot.symm.isClosedMap _ (H.hi.isClosed_C j)
      disjoint_C := fun j₁ j₂ hne => Set.disjoint_image_of_injective h_bot.symm.injective (H.hi.disjoint_C hne)
      locallyFinite_C := by
        have h := H.hi.locallyFinite_C.preimage_continuous h_bot.continuous
        exact h.subset fun j => by rintro m ⟨y, hy, rfl⟩; simpa [h_bot.apply_symm_apply] using hy
      attach3 := fun j => (H.hi.attach3 j).trans (Homeomorph.image h_bot.symm (H.hi.C j))
      botEmb := H.hi.botEmb
      continuous_botEmb := H.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        change H.hi.botEmb (h_bot.symm (H.hi.attach3 j q).1) = Ψ.symm ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
        rw [← hcompat_symm, H.hi.botEmb_attach3] }
  have hDom :
      ((⋃ j, (fun q : ModelAttach3 => (hi'.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      h_bot.symm '' ((⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    ext m; constructor
    · intro hm
      refine ⟨h_bot m, fun hmem => hm ?_, h_bot.symm_apply_apply m⟩
      rcases mem_iUnion.mp hmem with ⟨j, q, hnotB, hEq⟩
      refine mem_iUnion.mpr ⟨j, q, hnotB, ?_⟩
      dsimp only at hEq
      change h_bot.symm (H.hi.attach3 j q).1 = m
      rw [hEq, h_bot.symm_apply_apply]
    · rintro ⟨m₀, hm₀, rfl⟩ hmem
      rcases mem_iUnion.mp hmem with ⟨j, q, hnotB, hEq⟩
      refine hm₀ (mem_iUnion.mpr ⟨j, q, hnotB, ?_⟩)
      exact h_bot.symm.injective hEq
  let eDom := (Homeomorph.setCongr hDom).trans (Homeomorph.image h_bot.symm _).symm
  { hi := hi'
    hiBelt3 := H.hiBelt3
    continuous_hiBelt3 := H.continuous_hiBelt3
    injective_hiBelt3 := H.injective_hiBelt3
    disjoint_hiBelt3 := H.disjoint_hiBelt3
    locallyFinite_hiBelt3 := H.locallyFinite_hiBelt3
    hiBelt3_collar := fun j q => by
      change Ψ.symm (H.hi.collarHiHomeo.symm (H.hiBelt3 j q, 0)).1 =
        Ψ.symm ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
      rw [H.hiBelt3_collar]
    hiFlow := eDom.trans H.hiFlow
    hiFlow_collar := fun m => by
      change Ψ.symm (H.hi.collarHiHomeo.symm ((H.hiFlow (eDom m)).1, 0)).1 = H.hi.botEmb m.1
      rw [H.hiFlow_collar, hcompat_symm]
      congr 1; exact h_bot.symm_apply_apply m.1
    hiFlow_corner := fun j q hB hm => by
      have hm₀ : (H.hi.attach3 j q).1 ∈
          (⋃ k, (fun r : ModelAttach3 => (H.hi.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := by
        have h1 : h_bot.symm (H.hi.attach3 j q).1 ∈ _ := hDom ▸ hm
        rcases h1 with ⟨y, hy, hyEq⟩
        exact (h_bot.symm.injective hyEq) ▸ hy
      have he : eDom ⟨(hi'.attach3 j q).1, hm⟩ = ⟨(H.hi.attach3 j q).1, hm₀⟩ := by
        apply Subtype.ext; exact h_bot.apply_symm_apply _
      change (H.hiFlow (eDom ⟨(hi'.attach3 j q).1, hm⟩)).1 = H.hiBelt3 j ⟨q.1, hB⟩
      rw [he]; exact H.hiFlow_corner j q hB hm₀
    hi_inter_collar_H3 := fun j m₁ s q hEq => by
      have hEq' : (H.hi.collarHiHomeo.symm (m₁, s)).1 = ((H.hi.h3Chart j).symm q).1 :=
        Ψ.symm.injective hEq
      exact H.hi_inter_collar_H3 j m₁ s q hEq'
    hi_inter_bot_collar := fun m m₁ s hEq => by
      have hEq' : H.hi.botEmb (h_bot m) = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
        rw [← hcompat]; exact Ψ.symm.injective (by rw [Ψ.symm_apply_apply]; exact hEq)
      obtain ⟨hs, hm₀, hm₁⟩ := H.hi_inter_bot_collar (h_bot m) m₁ s hEq'
      have hm : m ∈ (⋃ k, (fun r : ModelAttach3 => (hi'.attach3 k r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := by
        rw [hDom]; exact ⟨h_bot m, hm₀, h_bot.symm_apply_apply m⟩
      refine ⟨hs, hm, ?_⟩
      change m₁ = (H.hiFlow (eDom ⟨m, hm⟩)).1
      have he : eDom ⟨m, hm⟩ = ⟨h_bot m, hm₀⟩ := Subtype.ext rfl
      rw [he]; exact hm₁
    hi_inter_bot_H3 := fun j m q hEq => by
      have hEq' : H.hi.botEmb (h_bot m) = ((H.hi.h3Chart j).symm q).1 := by
        rw [← hcompat]; exact Ψ.symm.injective (by rw [Ψ.symm_apply_apply]; exact hEq)
      obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 j (h_bot m) q hEq'
      refine ⟨hA, ?_⟩
      change m = h_bot.symm (H.hi.attach3 j ⟨q.1, hA⟩).1
      rw [← hm, h_bot.symm_apply_apply]
    hiTube := fun j p => h_bot.symm (H.hiTube j p)
    continuous_hiTube := fun j => h_bot.symm.continuous.comp (H.continuous_hiTube j)
    injective_hiTube := fun j => h_bot.symm.injective.comp (H.injective_hiTube j)
    disjoint_hiTube := fun j₁ j₂ hne => by
      have h := Set.disjoint_image_of_injective h_bot.symm.injective (H.disjoint_hiTube hne)
      exact h.mono (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
        (by rintro _ ⟨p, rfl⟩; exact ⟨_, ⟨p, rfl⟩, rfl⟩)
    locallyFinite_hiTube := by
      have h := H.locallyFinite_hiTube.preimage_continuous h_bot.continuous
      exact h.subset fun j => by rintro _ ⟨p, rfl⟩; simpa [h_bot.apply_symm_apply] using ⟨p, rfl⟩
    hi_r₀ := H.hi_r₀
    hi_r₀_pos := H.hi_r₀_pos
    hiAtt_eq_hiTube := fun j q => by
      change h_bot.symm (H.hi.attach3 j q).1 = h_bot.symm (H.hiTube j _)
      rw [H.hiAtt_eq_hiTube] }

/-- Restriction of `shrinkL5 ρ` to `L5Bot ≃ₜ L5Bot`. -/
def shrinkL5Bot {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2) : L5Bot ≃ₜ L5Bot where
  toFun p := ⟨(shrinkL5 ρ hρ0 hρ1 ⟨p.1, p.2.1⟩).1,
    (shrinkL5_maps_L5Bot_iff hρ0 hρ1 ⟨p.1, p.2.1⟩).mpr p.2⟩
  invFun p := ⟨((shrinkL5 ρ hρ0 hρ1).symm ⟨p.1, p.2.1⟩).1, by
    have h := (shrinkL5_maps_L5Bot_iff hρ0 hρ1 ((shrinkL5 ρ hρ0 hρ1).symm ⟨p.1, p.2.1⟩)).mp
      (by rw [(shrinkL5 ρ hρ0 hρ1).apply_symm_apply]; exact p.2)
    exact h⟩
  left_inv p := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((shrinkL5 ρ hρ0 hρ1).symm_apply_apply ⟨p.1, p.2.1⟩)
  right_inv p := by
    apply Subtype.ext; dsimp only
    exact congrArg Subtype.val ((shrinkL5 ρ hρ0 hρ1).apply_symm_apply ⟨p.1, p.2.1⟩)
  continuous_toFun :=
    (continuous_subtype_val.comp ((shrinkL5 ρ hρ0 hρ1).continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _
  continuous_invFun :=
    (continuous_subtype_val.comp ((shrinkL5 ρ hρ0 hρ1).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))).subtype_mk _

lemma shrinkL5_symm_on_H3 {ρ : ℝ} (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1 / 2)
    (p : L5) (hx : ‖p.1.1‖ ≤ 1) (hy : ‖p.1.2‖ ≤ 1) :
    ((shrinkL5 ρ hρ0 hρ1).symm p).1 = (p.1.1, ρ • p.1.2) := by
  have hny : ‖ρ • p.1.2‖ ≤ ρ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hρ0]; nlinarith
  let q : L5 := ⟨(p.1.1, ρ • p.1.2), ⟨by linarith, by linarith, Or.inl hx⟩⟩
  have hsq : shrinkL5 ρ hρ0 hρ1 q = p := by
    apply Subtype.ext
    rw [shrinkL5_on_shrunk_H3 hρ0 hρ1 q hny]
    change (p.1.1, ρ⁻¹ • (ρ • p.1.2)) = p.1
    rw [smul_smul, inv_mul_cancel₀ hρ0.ne', one_smul]
  have h1 := congrArg (fun z => ((shrinkL5 ρ hρ0 hρ1).symm z).1) hsq.symm
  rw [(shrinkL5 ρ hρ0 hρ1).symm_apply_apply] at h1
  exact h1

set_option maxHeartbeats 800000 in
/-- **Simultaneous In-Place 5D Tube Shrinking (`shrinkUpperHalf_5d`)**:
For ANY subset `S_idx : Set κ` and any radii `0 < ρ j ≤ 1/2`, shrinks EVERY handle `j ∈ S_idx`
inside `H` in place (fixing `botEmb`, `hiBelt3`, and EVERY handle `k ∉ S_idx` 100% identically!)
so that the new attaching tubes satisfy:
- for `j ∈ S_idx`: `hiTube' j (θ, w) = H.hiTube j (θ, ρ j • w)` for ALL `(θ, w) ∈ S² × D²(2)`!
- for `j ∉ S_idx`: `hiTube' j = H.hiTube j`! -/
def shrinkUpperHalf_5d (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    RegularUpper3Half5D W_hi M_mid M₁ κ :=
  open Classical in
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) < 1 := by norm_num
  let K_W : S_idx → Set W_hi := fun j => Set.range (embL5UpperHalf H j.1 hs0 hs1.le)
  let U_W : S_idx → Set W_hi := fun j => embL5UpperHalfOpen H j.1 hs0 hs1.le
  have hK_W_cl : ∀ j : S_idx, IsClosed (K_W j) := fun j => by
    haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
    exact (isCompact_range (continuous_embL5UpperHalf H j.1 hs0 hs1.le)).isClosed
  have hU_W_op : ∀ j : S_idx, IsOpen (U_W j) := fun j => isOpen_embL5UpperHalfOpen H j.1 hs0 hs1
  have hUK_W : ∀ j : S_idx, U_W j ⊆ K_W j := fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hK_W_lf : LocallyFinite K_W :=
    (locallyFinite_embL5UpperHalf H hs0 hs1.le).comp_injective Subtype.val_injective
  have hK_W_disj : Pairwise (Disjoint on K_W) := fun j₁ j₂ hne =>
    disjoint_embL5UpperHalf H hs0 hs1.le (mt Subtype.ext hne)
  let eBlock_W : ∀ j : S_idx, K_W j ≃ₜ K_W j := fun j =>
    ((embL5UpperHalfHomeo H j.1 hs0 hs1.le).symm.trans
      (shrinkL5 (ρ j.1) (hρ0 j.1) (hρ1 j.1))).trans (embL5UpperHalfHomeo H j.1 hs0 hs1.le)
  have hshrink_bdry : ∀ (j : κ) (p : L5),
      (‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2) ↔
      (‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.1‖ < 2 ∧ ‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.2‖ < 2) := by
    intro j p
    have heq_bdry : (‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2) ↔
        (‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.1‖ = 2 ∨ ‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.2‖ = 2) := by
      constructor
      · rintro (hx | hy)
        · rw [shrinkL5_fixes_outer (hρ0 j) (hρ1 j) p hx]; exact Or.inl hx
        · rw [shrinkL5_fixes_top (hρ0 j) (hρ1 j) p hy]; exact Or.inr hy
      · set q := shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p
        rintro (hx | hy)
        · have hfix : shrinkL5 (ρ j) (hρ0 j) (hρ1 j) q = q :=
            Subtype.ext (shrinkL5_fixes_outer (hρ0 j) (hρ1 j) q hx)
          have hpq : p = q := (shrinkL5 (ρ j) (hρ0 j) (hρ1 j)).injective hfix.symm
          exact Or.inl (hpq.symm ▸ hx)
        · have hfix : shrinkL5 (ρ j) (hρ0 j) (hρ1 j) q = q :=
            Subtype.ext (shrinkL5_fixes_top (hρ0 j) (hρ1 j) q hy)
          have hpq : p = q := (shrinkL5 (ρ j) (hρ0 j) (hρ1 j)).injective hfix.symm
          exact Or.inr (hpq.symm ▸ hy)
    constructor
    · intro ⟨h1, h2⟩
      have hnot : ¬ (‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.1‖ = 2 ∨ ‖(shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).1.2‖ = 2) :=
        fun hh => by rcases heq_bdry.mpr hh with h | h <;> linarith
      push Not at hnot
      exact ⟨lt_of_le_of_ne (shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).2.1 hnot.1,
        lt_of_le_of_ne (shrinkL5 (ρ j) (hρ0 j) (hρ1 j) p).2.2.1 hnot.2⟩
    · intro ⟨h1, h2⟩
      have hnot : ¬ (‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2) :=
        fun hh => by rcases heq_bdry.mp hh with h | h <;> linarith
      push Not at hnot
      exact ⟨lt_of_le_of_ne p.2.1 hnot.1, lt_of_le_of_ne p.2.2.1 hnot.2⟩
  have hmaps_W : ∀ (j : S_idx) (x : K_W j), x.1 ∈ U_W j ↔ (eBlock_W j x).1 ∈ U_W j := fun j x => by
    set p := (embL5UpperHalfHomeo H j.1 hs0 hs1.le).symm x
    have hx : x.1 = embL5UpperHalf H j.1 hs0 hs1.le p :=
      (congrArg Subtype.val ((embL5UpperHalfHomeo H j.1 hs0 hs1.le).apply_symm_apply x)).symm
    have he : (eBlock_W j x).1 = embL5UpperHalf H j.1 hs0 hs1.le (shrinkL5 (ρ j.1) (hρ0 j.1) (hρ1 j.1) p) := rfl
    rw [hx, he]
    simp only [U_W, embL5UpperHalfOpen, (injective_embL5UpperHalf H j.1 hs0 hs1.le).mem_set_image, mem_setOf_eq]
    exact hshrink_bdry j.1 p
  have hagree_W : ∀ (j : S_idx) (x : W_hi) (hxK : x ∈ K_W j) (hxOut : x ∈ (⋃ k, U_W k)ᶜ),
      (eBlock_W j ⟨x, hxK⟩).1 = (Homeomorph.refl ((⋃ k, U_W k)ᶜ : Set W_hi) ⟨x, hxOut⟩).1 := fun j x hxK hxOut => by
    set p := (embL5UpperHalfHomeo H j.1 hs0 hs1.le).symm ⟨x, hxK⟩
    have hx : x = embL5UpperHalf H j.1 hs0 hs1.le p :=
      (congrArg Subtype.val ((embL5UpperHalfHomeo H j.1 hs0 hs1.le).apply_symm_apply ⟨x, hxK⟩)).symm
    have hnot : ¬ (‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2) := fun hh =>
      hxOut (mem_iUnion.mpr ⟨j, p, hh, hx.symm⟩)
    have hfix : shrinkL5 (ρ j.1) (hρ0 j.1) (hρ1 j.1) p = p := by
      apply Subtype.ext
      by_cases h1 : ‖p.1.1‖ = 2
      · exact shrinkL5_fixes_outer (hρ0 j.1) (hρ1 j.1) p h1
      · have h2 : ‖p.1.2‖ = 2 := by
          by_contra h2'; exact hnot ⟨lt_of_le_of_ne p.2.1 h1, lt_of_le_of_ne p.2.2.1 h2'⟩
        exact shrinkL5_fixes_top (hρ0 j.1) (hρ1 j.1) p h2
    change embL5UpperHalf H j.1 hs0 hs1.le (shrinkL5 (ρ j.1) (hρ0 j.1) (hρ1 j.1) p) = x
    rw [hfix, ← hx]
  let Ψ : W_hi ≃ₜ W_hi := blockPasteHomeo K_W U_W K_W U_W
    hK_W_cl hK_W_cl hU_W_op hU_W_op hUK_W hUK_W hK_W_lf hK_W_lf hK_W_disj hK_W_disj
    (Homeomorph.refl _) eBlock_W hmaps_W hagree_W
  -- Now construct the matching boundary homeomorphism `h_bot : M_mid ≃ₜ M_mid`:
  let hiTubeHomeo : ∀ j : κ, (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) ≃ₜ Set.range (H.hiTube j) := fun j => by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective (fun q => ⟨H.hiTube j q, ⟨q, rfl⟩⟩)
        ⟨fun _ _ h => H.injective_hiTube j (congrArg Subtype.val h), fun ⟨_, q, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
      ((H.continuous_hiTube j).subtype_mk _)
  let K_M : S_idx → Set M_mid := fun j => Set.range (H.hiTube j.1)
  let U_M : S_idx → Set M_mid := fun j => H.hiTube j.1 '' {q | ‖q.2.1‖ < 2}
  have hK_M_cl : ∀ j : S_idx, IsClosed (K_M j) := fun j => by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    exact (isCompact_range (H.continuous_hiTube j.1)).isClosed
  have hU_M_op : ∀ j : S_idx, IsOpen (U_M j) := fun j =>
    isOpen_hiTube_interior_4d (H.hiTube j.1) (H.continuous_hiTube j.1) (H.injective_hiTube j.1)
  have hUK_M : ∀ j : S_idx, U_M j ⊆ K_M j := fun j _ ⟨q, _, hq⟩ => ⟨q, hq⟩
  have hK_M_lf : LocallyFinite K_M := H.locallyFinite_hiTube.comp_injective Subtype.val_injective
  have hK_M_disj : Pairwise (Disjoint on K_M) := fun j₁ j₂ hne => H.disjoint_hiTube (mt Subtype.ext hne)
  let eBlock_M : ∀ j : S_idx, K_M j ≃ₜ K_M j := fun j =>
    ((((hiTubeHomeo j.1).symm.trans tubeToL5Bot).trans (shrinkL5Bot (hρ0 j.1) (hρ1 j.1))).trans
      tubeToL5Bot.symm).trans (hiTubeHomeo j.1)
  have htube_norm_lt2 : ∀ q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2,
      ‖q.2.1‖ < 2 ↔ (‖(tubeToL5Bot q).1.1‖ < 2 ∧ ‖(tubeToL5Bot q).1.2‖ < 2) := fun q => by
    have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
    change ‖q.2.1‖ < 2 ↔ (‖(tubeToL5BotFun q).1‖ < 2 ∧ ‖(tubeToL5BotFun q).2‖ < 2)
    unfold tubeToL5BotFun; split_ifs with hw
    · simp only [hθ]; exact ⟨fun h => ⟨by norm_num, h⟩, fun h => h.2⟩
    · push Not at hw
      have hpos : 0 < ‖q.2.1‖ := by linarith
      rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_inv, abs_of_pos hpos,
        hθ, mul_one, inv_mul_cancel₀ hpos.ne']
      constructor <;> intro h
      · exact ⟨h, by norm_num⟩
      · exact h.1
  have hmaps_M : ∀ (j : S_idx) (x : K_M j), x.1 ∈ U_M j ↔ (eBlock_M j x).1 ∈ U_M j := fun j x => by
    set q := (hiTubeHomeo j.1).symm x
    have hx : x.1 = H.hiTube j.1 q :=
      (congrArg Subtype.val ((hiTubeHomeo j.1).apply_symm_apply x)).symm
    have he : (eBlock_M j x).1 = H.hiTube j.1 (tubeToL5Bot.symm (shrinkL5Bot (hρ0 j.1) (hρ1 j.1) (tubeToL5Bot q))) := rfl
    rw [hx, he]
    simp only [U_M, (H.injective_hiTube j.1).mem_set_image, mem_setOf_eq]
    rw [htube_norm_lt2 q, htube_norm_lt2, tubeToL5Bot.apply_symm_apply]
    exact hshrink_bdry j.1 ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩
  have hagree_M : ∀ (j : S_idx) (x : M_mid) (hxK : x ∈ K_M j) (hxOut : x ∈ (⋃ k, U_M k)ᶜ),
      (eBlock_M j ⟨x, hxK⟩).1 = (Homeomorph.refl ((⋃ k, U_M k)ᶜ : Set M_mid) ⟨x, hxOut⟩).1 := fun j x hxK hxOut => by
    set q := (hiTubeHomeo j.1).symm ⟨x, hxK⟩
    have hx : x = H.hiTube j.1 q :=
      (congrArg Subtype.val ((hiTubeHomeo j.1).apply_symm_apply ⟨x, hxK⟩)).symm
    have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
      (le_of_not_gt fun hlt => hxOut (mem_iUnion.mpr ⟨j, q, hlt, hx.symm⟩))
    have ht1 : ‖(tubeToL5Bot q).1.1‖ = 2 := by
      change ‖(tubeToL5BotFun q).1‖ = 2
      unfold tubeToL5BotFun; rw [if_neg (by linarith)]
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp q.1.2, mul_one, hw2]
    have hfix : shrinkL5Bot (hρ0 j.1) (hρ1 j.1) (tubeToL5Bot q) = tubeToL5Bot q :=
      Subtype.ext (shrinkL5_fixes_outer (hρ0 j.1) (hρ1 j.1) ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ ht1)
    change H.hiTube j.1 (tubeToL5Bot.symm (shrinkL5Bot (hρ0 j.1) (hρ1 j.1) (tubeToL5Bot q))) = x
    rw [hfix, tubeToL5Bot.symm_apply_apply, ← hx]
  let h_bot : M_mid ≃ₜ M_mid := blockPasteHomeo K_M U_M K_M U_M
    hK_M_cl hK_M_cl hU_M_op hU_M_op hUK_M hUK_M hK_M_lf hK_M_lf hK_M_disj hK_M_disj
    (Homeomorph.refl _) eBlock_M hmaps_M hagree_M
  have hcompat : ∀ m, Ψ (H.hi.botEmb m) = H.hi.botEmb (h_bot m) := fun m => by
    by_cases hex : ∃ j : S_idx, m ∈ K_M j
    · rcases hex with ⟨j, ⟨q, rfl⟩⟩
      have hmemW : H.hi.botEmb (H.hiTube j.1 q) ∈ K_W j :=
        ⟨⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩, embL5UpperHalf_tubeToL5Bot H j.1 hs0 hs1.le q⟩
      rw [blockPasteHomeo_apply_K hmemW, blockPasteHomeo_apply_K (⟨q, rfl⟩ : H.hiTube j.1 q ∈ K_M j)]
      have hsymW : (embL5UpperHalfHomeo H j.1 hs0 hs1.le).symm ⟨H.hi.botEmb (H.hiTube j.1 q), hmemW⟩ =
          ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ := by
        apply (embL5UpperHalfHomeo H j.1 hs0 hs1.le).injective
        rw [(embL5UpperHalfHomeo H j.1 hs0 hs1.le).apply_symm_apply]
        exact Subtype.ext (embL5UpperHalf_tubeToL5Bot H j.1 hs0 hs1.le q).symm
      have hsymM : (hiTubeHomeo j.1).symm ⟨H.hiTube j.1 q, ⟨q, rfl⟩⟩ = q := by
        apply (hiTubeHomeo j.1).injective
        rw [(hiTubeHomeo j.1).apply_symm_apply]; rfl
      change embL5UpperHalf H j.1 hs0 hs1.le
        (shrinkL5 (ρ j.1) (hρ0 j.1) (hρ1 j.1) ((embL5UpperHalfHomeo H j.1 hs0 hs1.le).symm _)) =
        H.hi.botEmb (H.hiTube j.1 (tubeToL5Bot.symm (shrinkL5Bot (hρ0 j.1) (hρ1 j.1)
          (tubeToL5Bot ((hiTubeHomeo j.1).symm _)))))
      rw [hsymW, hsymM, ← embL5UpperHalf_tubeToL5Bot H j.1 hs0 hs1.le]
      congr 1; apply Subtype.ext
      rw [tubeToL5Bot.apply_symm_apply]; rfl
    · have hmOut : m ∈ (⋃ j : S_idx, U_M j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨j, hj⟩; exact hex ⟨j, hUK_M j hj⟩
      have hwOut : H.hi.botEmb m ∈ (⋃ j : S_idx, U_W j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hp1, hp2⟩, hpEq⟩
        by_cases hp : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
        · rw [embL5UpperHalf_on_H3 H j.1 hs0 hs1.le p hp] at hpEq
          obtain ⟨_, hm⟩ := H.hi_inter_bot_H3 j.1 m _ hpEq.symm
          rw [H.hiAtt_eq_hiTube] at hm
          exact hex ⟨j, _, hm.symm⟩
        · have hy1 : 1 ≤ ‖p.1.2‖ := by
            rcases p.2.2.2 with hx1 | hy1
            · by_contra hlt; push Not at hlt; exact hp ⟨hx1, hlt.le⟩
            · exact hy1
          rw [embL5UpperHalf_on_collar H j.1 hs0 hs1.le p hy1] at hpEq
          obtain ⟨hs0', hmdom, hm₁⟩ := H.hi_inter_bot_collar m _ _ hpEq.symm
          have hny1 : ‖p.1.2‖ = 1 := by
            have : (1 / 2 : ℝ) * (‖p.1.2‖ - 1) = 0 := congrArg Subtype.val hs0'
            linarith
          have hx_gt1 : 1 < ‖p.1.1‖ := by
            by_contra hle; push Not at hle; exact hp ⟨hle, hny1.le⟩
          have htop_eq := topSliceUpperHalf_ge_one H j.1
            (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
             ⟨‖p.1.2‖⁻¹ • p.1.2, by
               have hy_pos : 0 < ‖p.1.2‖ := by linarith
               change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                 abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩) hx_gt1.le
          have hm₁' : (H.hiFlow ⟨m, hmdom⟩).1 = _ := hm₁.symm.trans htop_eq
          have hfl := H.hiFlow.injective (Subtype.ext hm₁')
          exact hex ⟨j, _, (congrArg Subtype.val hfl).symm⟩
      rw [blockPasteHomeo_apply_out hwOut, blockPasteHomeo_apply_out hmOut]; rfl
  let H_pb := pullbackUpperHalf_5d H Ψ h_bot hcompat
  -- Finally replace `hiTube` on `S_idx` by the linearly scaled shrunk tubes `H.hiTube j (θ, ρ j • w)`!
  let T_shrunk : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun j p =>
    if j ∈ S_idx then
      H.hiTube j (p.1, ⟨ρ j • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
        have h2 : ‖p.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [hρ1 j, hρ0 j, norm_nonneg p.2.1]⟩)
    else H.hiTube j p
  { hi := H_pb.hi
    hiBelt3 := H_pb.hiBelt3
    continuous_hiBelt3 := H_pb.continuous_hiBelt3
    injective_hiBelt3 := H_pb.injective_hiBelt3
    disjoint_hiBelt3 := H_pb.disjoint_hiBelt3
    locallyFinite_hiBelt3 := H_pb.locallyFinite_hiBelt3
    hiBelt3_collar := H_pb.hiBelt3_collar
    hiFlow := H_pb.hiFlow
    hiFlow_collar := H_pb.hiFlow_collar
    hiFlow_corner := H_pb.hiFlow_corner
    hi_inter_collar_H3 := H_pb.hi_inter_collar_H3
    hi_inter_bot_collar := H_pb.hi_inter_bot_collar
    hi_inter_bot_H3 := H_pb.hi_inter_bot_H3
    hiTube := T_shrunk
    continuous_hiTube := fun j => by
      dsimp only [T_shrunk]
      split_ifs
      · have hsc : Continuous (fun p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 =>
            (⟨ρ j • p.2.1, by
              rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
              have h2 : ‖p.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.2.2
              nlinarith [hρ1 j, hρ0 j, norm_nonneg p.2.1]⟩ : Metric.closedBall (0 : Euc 2) 2)) :=
          ((continuous_const (y := ρ j)).smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _
        exact (H.continuous_hiTube j).comp (continuous_fst.prodMk hsc)
      · exact H.continuous_hiTube j
    injective_hiTube := fun j p₁ p₂ hEq => by
      dsimp only [T_shrunk] at hEq
      split_ifs at hEq
      · have h := H.injective_hiTube j hEq
        have h1 : p₁.1 = p₂.1 := (Prod.mk.inj h).1
        have h2 : ρ j • p₁.2.1 = ρ j • p₂.2.1 := congrArg Subtype.val (Prod.mk.inj h).2
        exact Prod.ext h1 (Subtype.ext (smul_right_injective _ (hρ0 j).ne' h2))
      · exact H.injective_hiTube j hEq
    disjoint_hiTube := fun j₁ j₂ hne =>
      (H.disjoint_hiTube hne).mono
        (by rintro _ ⟨p, rfl⟩; dsimp only [T_shrunk]; split_ifs <;> exact ⟨_, rfl⟩)
        (by rintro _ ⟨p, rfl⟩; dsimp only [T_shrunk]; split_ifs <;> exact ⟨_, rfl⟩)
    locallyFinite_hiTube := H.locallyFinite_hiTube.subset fun j => by
      rintro _ ⟨p, rfl⟩; dsimp only [T_shrunk]; split_ifs <;> exact ⟨_, rfl⟩
    hi_r₀ := H.hi_r₀
    hi_r₀_pos := H.hi_r₀_pos
    hiAtt_eq_hiTube := fun j q => by
      have hpb := H_pb.hiAtt_eq_hiTube j q
      change (H_pb.hi.attach3 j q).1 = T_shrunk j _
      rw [hpb]
      set qM : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
        (⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
          (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩,
         ⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1, by
          have h1 : ‖(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
            mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
          rw [mem_closedBall_zero_iff]; linarith⟩)
      have hw1 : ‖qM.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2
      dsimp only [H_pb, pullbackUpperHalf_5d, T_shrunk]
      split_ifs with hj
      · rw [blockPasteHomeo_symm_apply_L (i := ⟨j, hj⟩) (⟨qM, rfl⟩ : H.hiTube j qM ∈ K_M ⟨j, hj⟩)]
        have hsymM : (hiTubeHomeo j).symm ⟨H.hiTube j qM, ⟨qM, rfl⟩⟩ = qM := by
          apply (hiTubeHomeo j).injective; rw [(hiTubeHomeo j).apply_symm_apply]; rfl
        change H.hiTube j (tubeToL5Bot.symm ((shrinkL5Bot (hρ0 j) (hρ1 j)).symm
          (tubeToL5Bot ((hiTubeHomeo j).symm ⟨H.hiTube j qM, ⟨qM, rfl⟩⟩)))) = _
        rw [hsymM]; congr 1
        apply tubeToL5Bot.injective; rw [tubeToL5Bot.apply_symm_apply]
        apply Subtype.ext
        have ht : (tubeToL5Bot qM).1 = (qM.1.1, qM.2.1) := by
          change tubeToL5BotFun qM = _; unfold tubeToL5BotFun; rw [if_pos hw1]
        have hsymL5 : ((shrinkL5 (ρ j) (hρ0 j) (hρ1 j)).symm ⟨(tubeToL5Bot qM).1, (tubeToL5Bot qM).2.1⟩).1 =
            (qM.1.1, ρ j • qM.2.1) := by
          rw [shrinkL5_symm_on_H3 (hρ0 j) (hρ1 j) _ (by rw [ht]; exact (mem_sphere_zero_iff_norm.mp qM.1.2).le)
            (by rw [ht]; exact hw1), ht]
        have hρw : ρ j • qM.2.1 ∈ Metric.closedBall (0 : Euc 2) 2 := by
          rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
          nlinarith [hρ0 j, hρ1 j, hw1, norm_nonneg qM.2.1]
        have ht2 : (tubeToL5Bot (qM.1, ⟨ρ j • qM.2.1, hρw⟩)).1 = (qM.1.1, ρ j • qM.2.1) := by
          change tubeToL5BotFun _ = _; unfold tubeToL5BotFun
          rw [if_pos (by rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]; nlinarith [hρ0 j, hρ1 j, hw1, norm_nonneg qM.2.1])]
        exact hsymL5.trans ht2.symm
      · have hnotU : H.hiTube j qM ∈ (⋃ k : S_idx, U_M k)ᶜ := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨k, hk⟩, r, _, hrEq⟩
          have hkj : k = j := by
            by_contra hne
            exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨r, rfl⟩ ⟨qM, hrEq.symm⟩
          exact hj (hkj ▸ hk)
        rw [blockPasteHomeo_symm_apply_out hnotU]; rfl }

lemma shrinkUpperHalf_5d_botEmb (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hi.botEmb = H.hi.botEmb := rfl

lemma shrinkUpperHalf_5d_hiBelt3 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hiBelt3 = H.hiBelt3 := rfl

lemma shrinkUpperHalf_5d_hiTube_mem (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {j : κ} (hj : j ∈ S_idx) (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hiTube j p =
      H.hiTube j (p.1, ⟨ρ j • p.2.1, by
        rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (hρ0 j)]
        have h2 : ‖p.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp p.2.2
        nlinarith [hρ1 j, hρ0 j, norm_nonneg p.2.1]⟩) := by
  unfold shrinkUpperHalf_5d; dsimp only; rw [if_pos hj]

lemma shrinkUpperHalf_5d_hiTube_not_mem (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2)
    {j : κ} (hj : j ∉ S_idx) (p : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    (shrinkUpperHalf_5d H S_idx ρ hρ0 hρ1).hiTube j p = H.hiTube j p := by
  unfold shrinkUpperHalf_5d; dsimp only; rw [if_neg hj]

/-- **Simultaneous Upper 3-Handle Tube Shrinking (`shrinkUpper3Handles_5d`)** on `Regular23HandleCobordism5D`. -/
def shrinkUpper3Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_idx : Set κ) (ρ : κ → ℝ) (hρ0 : ∀ j, 0 < ρ j) (hρ1 : ∀ j, ρ j ≤ 1 / 2) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  R.replaceUpperHalf (shrinkUpperHalf_5d R.toUpperHalf S_idx ρ hρ0 hρ1) rfl

/-- **Simultaneous Lower 2-Handle Tube Shrinking (`shrinkLower2Handles_5d`)** on `Regular23HandleCobordism5D`,
obtained automatically via upside-down 2/3-handle duality (`toDualLowerHalf` / `replaceLowerHalf`)! -/
def shrinkLower2Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_idx : Set ι) (ρ : ι → ℝ) (hρ0 : ∀ i, 0 < ρ i) (hρ1 : ∀ i, ρ i ≤ 1 / 2) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  R.replaceLowerHalf (shrinkUpperHalf_5d R.toDualLowerHalf S_idx ρ hρ0 hρ1) rfl

end Part3EmbL5AndShrinking

/-! ## Part 4A — Peeled Slice `UpperHalfPeeledSlice`, Open Charts, & Peeled Collar Homeomorphism -/

section Part4APeeledSliceAndCollar

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- **Zero-Quotient Peeled 4D Slice (`UpperHalfPeeledSlice H S_active ⊆ W_hi`)**:
The exact embedded 4-manifold inside `W_hi` obtained by keeping the active attaching tubes
`H.hi.botEmb '' range (H.hiTube j)` (`j ∈ S_active`) on the bottom, and passing across the
top-collar slice `s = 0` outside `⋃ j ∈ S_active, U_top H j` (which includes the full surgered
belt balls `D³ × S¹` of ALL inactive handles `b ∉ S_active`!). -/
def UpperHalfPeeledSlice (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ) : Set W_hi :=
  (⋃ j ∈ S_active, H.hi.botEmb '' Set.range (H.hiTube j)) ∪
  ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ)

lemma botEmb_hiTube_mem_peeledSlice (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {j : κ} (hj : j ∈ S_active)
    (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    H.hi.botEmb (H.hiTube j q) ∈ UpperHalfPeeledSlice H S_active :=
  Or.inl (mem_biUnion hj ⟨H.hiTube j q, ⟨q, rfl⟩, rfl⟩)

lemma collarZero_mem_peeledSlice (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ) :
    (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ UpperHalfPeeledSlice H S_active :=
  Or.inr ⟨m₁, hm₁, rfl⟩

lemma botEmb_mem_peeledSlice_of_not_inactive_C (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {m : M_mid}
    (hm : m ∈ (⋃ b : {b : κ // b ∉ S_active},
      (fun q : ModelAttach3 => (H.hi.attach3 b.1 q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ) :
    H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active := by
  by_cases hex : ∃ j ∈ S_active, m ∈ Set.range (H.hiTube j)
  · rcases hex with ⟨j, hj, ⟨q, rfl⟩⟩
    exact botEmb_hiTube_mem_peeledSlice H S_active hj q
  · have hdom : m ∈ (⋃ k, (fun q : ModelAttach3 => (H.hi.attach3 k q).1) ''
        {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ := by
      intro hmem
      rcases mem_iUnion.mp hmem with ⟨k, q, hnotB, hqEq⟩
      by_cases hk : k ∈ S_active
      · dsimp only at hqEq; rw [H.hiAtt_eq_hiTube k q] at hqEq
        exact hex ⟨k, hk, _, hqEq⟩
      · exact hm (mem_iUnion.mpr ⟨⟨k, hk⟩, q, hnotB, hqEq⟩)
    set m₁ := (H.hiFlow ⟨m, hdom⟩).1
    have hm₁_out : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := by
      intro hmem
      rcases mem_iUnion₂.mp hmem with ⟨j, hj, ⟨p, _, hpEq⟩⟩
      by_cases hp1 : ‖p.1.1‖ < 1
      · have hmem_cod : hiBelt3DiskCap H j (⟨p.1.1, mem_closedBall_zero_iff.mpr hp1.le⟩, p.2) ∈
            (⋃ k, H.hiBelt3 k '' {r : ModelBelt3 | r.1 ∉ ModelAttach3})ᶜ := by
          rw [← topSliceUpperHalf_le_one H j p hp1.le, hpEq]; exact (H.hiFlow ⟨m, hdom⟩).2
        exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j
          ⟨p.1.1, mem_closedBall_zero_iff.mpr hp1.le⟩ hp1 p.2 hmem_cod
      · push Not at hp1
        rw [topSliceUpperHalf_ge_one H j p hp1] at hpEq
        have hfl := H.hiFlow.injective (Subtype.ext hpEq)
        exact hex ⟨j, hj, _, congrArg Subtype.val hfl⟩
    rw [← H.hiFlow_collar ⟨m, hdom⟩]
    exact collarZero_mem_peeledSlice H S_active hm₁_out

lemma isClosedEmbedding_collarZero (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    Topology.IsClosedEmbedding (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) := by
  have h1 : Topology.IsClosedEmbedding (fun m₁ : M₁ => (m₁, (0 : unitInterval))) := by
    refine ⟨⟨Topology.IsInducing.of_comp (continuous_id.prodMk continuous_const) continuous_fst Topology.IsInducing.id,
      fun _ _ h => congrArg Prod.fst h⟩, ?_⟩
    have hrng : Set.range (fun m₁ : M₁ => (m₁, (0 : unitInterval))) = Set.univ ×ˢ ({0} : Set unitInterval) := by
      ext ⟨a, b⟩; simp [eq_comm]
    rw [hrng]
    exact isClosed_univ.prod isClosed_singleton
  exact (H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp H.hi.collarHiHomeo.symm.isClosedEmbedding).comp h1

lemma isClosed_collarZero_image (H : RegularUpper3Half5D W_hi M_mid M₁ κ) {S : Set M₁} (hS : IsClosed S) :
    IsClosed ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' S) :=
  (isClosedEmbedding_collarZero H).isClosedMap S hS

lemma locallyFinite_botEmb_hiTube (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    LocallyFinite (fun j => H.hi.botEmb '' Set.range (H.hiTube j)) := by
  have hs0 : (0 : ℝ) < 1 / 2 := by norm_num
  have hs1 : (1 / 2 : ℝ) ≤ 1 := by norm_num
  refine (locallyFinite_embL5UpperHalf H hs0 hs1).subset fun j => ?_
  rintro _ ⟨_, ⟨q, rfl⟩, rfl⟩
  exact ⟨⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩, embL5UpperHalf_tubeToL5Bot H j hs0 hs1 q⟩

lemma isClosed_peeledSlice (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ) :
    IsClosed (UpperHalfPeeledSlice H S_active) := by
  have h1 : IsClosed (⋃ j : S_active, H.hi.botEmb '' Set.range (H.hiTube j.1)) :=
    ((locallyFinite_botEmb_hiTube H).comp_injective Subtype.val_injective).isClosed_iUnion fun j => by
      haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
      exact ((isCompact_range (H.continuous_hiTube j.1)).image H.hi.continuous_botEmb).isClosed
  have h2 : IsClosed ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ) :=
    isClosed_collarZero_image H (isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl
  have heq : (⋃ j ∈ S_active, H.hi.botEmb '' Set.range (H.hiTube j)) =
      ⋃ j : S_active, H.hi.botEmb '' Set.range (H.hiTube j.1) := by
    ext x; simp
  unfold UpperHalfPeeledSlice; rw [heq]
  exact h1.union h2

/-- Exact characterization of intersection between `H.hi.botEmb '' range (H.hiTube j)` and
`collarZero '' (⋃ k ∈ S_active, U_top H k)ᶜ`: occurs iff `‖w‖ = 2`! -/
lemma botEmb_hiTube_eq_collarZero_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (j : κ) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (m₁ : M₁) :
    H.hi.botEmb (H.hiTube j q) = (H.hi.collarHiHomeo.symm (m₁, 0)).1 ↔
      ∃ hge : 1 ≤ ‖q.2.1‖, m₁ = (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge⟩).1 := by
  constructor
  · intro hEq
    obtain ⟨_, hdom, hm₁⟩ := H.hi_inter_bot_collar (H.hiTube j q) m₁ 0 hEq
    exact ⟨(hiTube_mem_hiFlowDom_iff H j q).mp hdom, hm₁⟩
  · rintro ⟨hge, rfl⟩
    exact (H.hiFlow_collar ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge⟩).symm

/-- Open embedding of an inactive handle's full surgered belt chart `ball (0 : Euc 3) 2 × unitSphere 2`
into `UpperHalfPeeledSlice H S_active`! -/
def beltChartUpperHalfPeeled (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (p : Metric.ball (0 : Euc 3) 2 × unitSphere 2) :
    UpperHalfPeeledSlice H S_active :=
  ⟨(H.hi.collarHiHomeo.symm
      (topSliceUpperHalf H b (⟨p.1.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp p.1.2))⟩, p.2), 0)).1,
   collarZero_mem_peeledSlice H S_active fun hmem => by
     rcases mem_iUnion₂.mp hmem with ⟨j, hj, ⟨r, _, hrEq⟩⟩
     have hne : j ≠ b := fun h => hb (h ▸ hj)
     exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨r, rfl⟩ ⟨_, hrEq.symm⟩⟩

set_option maxHeartbeats 800000 in
lemma isOpenEmbedding_beltChartUpperHalfPeeled (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active) :
    Topology.IsOpenEmbedding (beltChartUpperHalfPeeled H S_active hb) := by
  let fFull : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 → W_hi :=
    fun p => (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b p, 0)).1
  have hfFull_cont : Continuous fFull :=
    (isClosedEmbedding_collarZero H).continuous.comp (continuous_topSliceUpperHalf H b)
  have hfFull_inj : Function.Injective fFull :=
    (isClosedEmbedding_collarZero H).injective.comp (injective_topSliceUpperHalf H b)
  haveI : CompactSpace (Metric.closedBall (0 : Euc 3) 2) :=
    isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 2)
  haveI : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
  have hfFull_emb : Topology.IsEmbedding fFull := by
    let eFull : (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) ≃ₜ Set.range fFull :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective (fun p => ⟨fFull p, ⟨p, rfl⟩⟩)
          ⟨fun _ _ h => hfFull_inj (congrArg (fun z : Set.range fFull => z.1) h), fun ⟨_, p, hp⟩ => ⟨p, Subtype.ext hp⟩⟩)
        (hfFull_cont.subtype_mk _)
    exact (Topology.IsEmbedding.subtypeVal (p := (· ∈ Set.range fFull))).comp eFull.isEmbedding
  have hincl_emb : Topology.IsEmbedding
      (fun p : Metric.ball (0 : Euc 3) 2 × unitSphere 2 =>
        ((⟨p.1.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp p.1.2))⟩ : Metric.closedBall (0 : Euc 3) 2), p.2)) := by
    have h1 : Topology.IsEmbedding
        (fun x : Metric.ball (0 : Euc 3) 2 =>
          (⟨x.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp x.2))⟩ : Metric.closedBall (0 : Euc 3) 2)) :=
      (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp Topology.IsEmbedding.subtypeVal
    exact h1.prodMap Topology.IsEmbedding.id
  have hval_emb : Topology.IsEmbedding (Subtype.val ∘ beltChartUpperHalfPeeled H S_active hb) :=
    hfFull_emb.comp hincl_emb
  have hemb : Topology.IsEmbedding (beltChartUpperHalfPeeled H S_active hb) :=
    (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp hval_emb
  refine ⟨hemb, ?_⟩
  -- Prove the range is open in `UpperHalfPeeledSlice H S_active` via closed complement!
  let K_compl : Set W_hi :=
    (⋃ j : S_active, H.hi.botEmb '' Set.range (H.hiTube j.1)) ∪
    ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' ((⋃ j ∈ S_active, U_top H j)ᶜ ∩ (U_top H b)ᶜ))
  have hK_cl : IsClosed K_compl := by
    have h1 : IsClosed (⋃ j : S_active, H.hi.botEmb '' Set.range (H.hiTube j.1)) :=
      ((locallyFinite_botEmb_hiTube H).comp_injective Subtype.val_injective).isClosed_iUnion fun j => by
        haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
        haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
          isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
        exact ((isCompact_range (H.continuous_hiTube j.1)).image H.hi.continuous_botEmb).isClosed
    have h2 : IsClosed ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
        ((⋃ j ∈ S_active, U_top H j)ᶜ ∩ (U_top H b)ᶜ)) :=
      isClosed_collarZero_image H
        ((isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl.inter (isOpen_U_top H b).isClosed_compl)
    exact h1.union h2
  have hrng : (Set.range (beltChartUpperHalfPeeled H S_active hb))ᶜ = Subtype.val ⁻¹' K_compl := by
    ext z; constructor
    · intro hznot
      rcases z.2 with hbot | ⟨m₁, hm₁_out, hm₁_eq⟩
      · left; rcases mem_iUnion₂.mp hbot with ⟨j, hj, hy⟩; exact mem_iUnion.mpr ⟨⟨j, hj⟩, hy⟩
      · right; refine ⟨m₁, ⟨hm₁_out, fun hm₁_b => hznot ?_⟩, hm₁_eq⟩
        rcases hm₁_b with ⟨⟨x, u⟩, hxlt, hxEq⟩
        refine ⟨(⟨x.1, mem_ball_zero_iff.mpr hxlt⟩, u), Subtype.ext ?_⟩
        change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b (⟨x.1, _⟩, u), 0)).1 = z.1
        rw [← hm₁_eq, ← hxEq]
    · rintro (hbot | ⟨m₁, ⟨_, hm₁_notb⟩, hm₁_eq⟩) ⟨p, hpEq⟩
      · rcases mem_iUnion.mp hbot with ⟨⟨j, hj⟩, _, ⟨q, rfl⟩, hqEq⟩
        have hEq : H.hi.botEmb (H.hiTube j q) = (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b _, 0)).1 :=
          hqEq.trans (congrArg Subtype.val hpEq).symm
        obtain ⟨hge, hm₁⟩ := (botEmb_hiTube_eq_collarZero_iff H j q _).mp hEq
        have hne : b ≠ j := fun h => hb (h ▸ hj)
        have htop_j : (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge⟩).1 ∈
            Set.range (topSliceUpperHalf H j) :=
          ⟨_, topSliceUpperHalf_of_hiTube_ge_one H j q hge⟩
        exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨_, rfl⟩ (hm₁ ▸ htop_j)
      · have hEq := (isClosedEmbedding_collarZero H).injective (hm₁_eq.trans (congrArg Subtype.val hpEq).symm)
        let q0 : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
          (⟨p.1.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp p.1.2))⟩, p.2)
        exact hm₁_notb ⟨q0, mem_ball_zero_iff.mp p.1.2, hEq.symm⟩
  rw [← isClosed_compl_iff, hrng]
  exact hK_cl.preimage continuous_subtype_val

set_option maxHeartbeats 800000 in
lemma beltChartUpperHalfPeeled_on_annulus (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {b : κ} (hb : b ∉ S_active)
    (x : Metric.ball (0 : Euc 3) 2) (hx : 1 ≤ ‖x.1‖) (u : unitSphere 2) :
    have hx_pos : 0 < ‖x.1‖ := by linarith
    have hx2 : ‖x.1‖ ≤ 2 := le_of_lt (mem_ball_zero_iff.mp x.2)
    let θ : unitSphere 3 := ⟨‖x.1‖⁻¹ • x.1, by
      change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
        abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩
    let w : Metric.closedBall (0 : Euc 2) 2 := ⟨‖x.1‖ • u.1, by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
        mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hx2⟩
    (beltChartUpperHalfPeeled H S_active hb (x, u)).1 = H.hi.botEmb (H.hiTube b (θ, w)) := by
  intro hx_pos hx2 θ w
  let q0 : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
    (⟨x.1, mem_closedBall_zero_iff.mpr (le_of_lt (mem_ball_zero_iff.mp x.2))⟩, u)
  change (H.hi.collarHiHomeo.symm (topSliceUpperHalf H b q0, 0)).1 = _
  rw [topSliceUpperHalf_ge_one H b q0 hx]
  exact H.hiFlow_collar ⟨H.hiTube b (θ, w), (hiTube_mem_hiFlowDom_iff H b (θ, w)).mpr (by
    change 1 ≤ ‖‖x.1‖ • u.1‖
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp u.2, mul_one]; exact hx)⟩

/-- Open embedding of `M_mid \ ⋃ b ∉ S_active, H.hi.C b` into `UpperHalfPeeledSlice H S_active`
via `H.hi.botEmb`! -/
def botEmbUpperHalfPeeled (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ)
    (m : ((⋃ b : {b : κ // b ∉ S_active}, H.hi.C b.1)ᶜ : Set M_mid)) :
    UpperHalfPeeledSlice H S_active :=
  ⟨H.hi.botEmb m.1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨b, q, _, hqEq⟩
    exact m.2 (mem_iUnion.mpr ⟨b, hqEq ▸ (H.hi.attach3 b.1 q).2⟩)⟩

lemma isOpenEmbedding_botEmbUpperHalfPeeled (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ) :
    Topology.IsOpenEmbedding (botEmbUpperHalfPeeled H S_active) := by
  let V_mid : Set M_mid := (⋃ b : {b : κ // b ∉ S_active}, H.hi.C b.1)ᶜ
  let K_belt : Set W_hi :=
    (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ b : {b : κ // b ∉ S_active}, Set.range (H.hiBelt3 b.1))
  have hK_belt_cl : IsClosed K_belt :=
    isClosed_collarZero_image H
      ((H.locallyFinite_hiBelt3.comp_injective Subtype.val_injective).isClosed_iUnion fun b => by
        haveI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
        exact (isCompact_range (H.continuous_hiBelt3 b.1)).isClosed)
  -- First prove range(botEmbUpperHalfPeeled) = (Subtype.val ⁻¹' K_belt)ᶜ:
  have hrng : Set.range (botEmbUpperHalfPeeled H S_active) = (Subtype.val ⁻¹' K_belt)ᶜ := by
    ext z; constructor
    · rintro ⟨m, rfl⟩ ⟨m₁, hm₁_belt, hm₁_eq⟩
      rcases mem_iUnion.mp hm₁_belt with ⟨⟨b, hb⟩, q, rfl⟩
      dsimp only at hm₁_eq
      rw [H.hiBelt3_collar b q] at hm₁_eq
      obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 b m.1 ⟨q.1, q.2.1⟩ hm₁_eq.symm
      exact m.2 (mem_iUnion.mpr ⟨⟨b, hb⟩, hmEq ▸ (H.hi.attach3 b ⟨q.1, hA⟩).2⟩)
    · intro hznot
      rcases z.2 with hbot | ⟨m₁, hm₁_out, hm₁_eq⟩
      · rcases mem_iUnion₂.mp hbot with ⟨j, hj, m, ⟨q, rfl⟩, hmEq⟩
        have hmV : H.hiTube j q ∈ V_mid := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨b, hb⟩, hbC⟩
          have hne : j ≠ b := fun h => hb (h ▸ hj)
          have hsub : H.hi.C b ⊆ Set.range (H.hiTube b) := by
            rintro _ hC
            set r := (H.hi.attach3 b).symm ⟨_, hC⟩
            have hr := congrArg Subtype.val ((H.hi.attach3 b).apply_symm_apply ⟨_, hC⟩)
            rw [H.hiAtt_eq_hiTube b r] at hr; exact ⟨_, hr⟩
          exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨q, rfl⟩ (hsub hbC)
        exact ⟨⟨H.hiTube j q, hmV⟩, Subtype.ext hmEq⟩
      · have hm₁_notBelt : m₁ ∉ ⋃ k, Set.range (H.hiBelt3 k) := by
          intro hmem
          rcases mem_iUnion.mp hmem with ⟨k, hk⟩
          by_cases hks : k ∈ S_active
          · exact hm₁_out (mem_iUnion₂.mpr ⟨k, hks, range_hiBelt3_subset_U_top H k hk⟩)
          · exact hznot ⟨m₁, mem_iUnion.mpr ⟨⟨k, hks⟩, hk⟩, hm₁_eq⟩
        have hm₁_cod : m₁ ∈ (⋃ k, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨k, q, _, hqEq⟩
          exact hm₁_notBelt (mem_iUnion.mpr ⟨k, q, hqEq⟩)
        set m := (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).1
        have hmV : m ∈ V_mid := fun hmem => by
          rcases mem_iUnion.mp hmem with ⟨⟨b, hb⟩, hbC⟩
          set q := (H.hi.attach3 b).symm ⟨m, hbC⟩
          have hq : (H.hi.attach3 b q).1 = m := congrArg Subtype.val ((H.hi.attach3 b).apply_symm_apply ⟨m, hbC⟩)
          have hqB : q.1 ∈ ModelBelt3 := by
            by_contra hnotB
            exact (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).2 (mem_iUnion.mpr ⟨b, q, hnotB, hq⟩)
          have hcor := H.hiFlow_corner b q hqB (hq.symm ▸ (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).2)
          have hm₁_eq' : m₁ = H.hiBelt3 b ⟨q.1, hqB⟩ := by
            have h1 : (H.hiFlow (H.hiFlow.symm ⟨m₁, hm₁_cod⟩)).1 = m₁ :=
              congrArg Subtype.val (H.hiFlow.apply_symm_apply ⟨m₁, hm₁_cod⟩)
            have hsub : H.hiFlow.symm ⟨m₁, hm₁_cod⟩ =
                ⟨(H.hi.attach3 b q).1, hq.symm ▸ (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).2⟩ := Subtype.ext hq.symm
            rw [← h1, hsub]; exact hcor
          exact hm₁_notBelt (mem_iUnion.mpr ⟨b, ⟨q.1, hqB⟩, hm₁_eq'.symm⟩)
        refine ⟨⟨m, hmV⟩, Subtype.ext ?_⟩
        change H.hi.botEmb m = z.1
        rw [← H.hiFlow_collar (H.hiFlow.symm ⟨m₁, hm₁_cod⟩), H.hiFlow.apply_symm_apply]
        exact hm₁_eq
  -- Construct continuous inverse on the open range `(Subtype.val ⁻¹' K_belt)ᶜ`!
  have hopen_rng : IsOpen (Set.range (botEmbUpperHalfPeeled H S_active)) := by
    rw [hrng]; exact (hK_belt_cl.preimage continuous_subtype_val).isOpen_compl
  have hinj : Function.Injective (botEmbUpperHalfPeeled H S_active) := fun m₁ m₂ hEq =>
    Subtype.ext (injective_botEmb_upperHalf H (congrArg Subtype.val hEq))
  -- Build a `Homeomorph` `V_mid ≃ₜ Set.range (botEmbUpperHalfPeeled H S_active)` by checking continuity
  -- of its inverse on the locally finite closed cover `{botEmb '' range (hiTube j)} ∪ {collarZero '' ...}`!
  let eEquiv : V_mid ≃ Set.range (botEmbUpperHalfPeeled H S_active) :=
    Equiv.ofBijective (fun m => ⟨botEmbUpperHalfPeeled H S_active m, ⟨m, rfl⟩⟩)
      ⟨fun _ _ h => hinj (congrArg Subtype.val h), fun ⟨_, m, hm⟩ => ⟨m, Subtype.ext hm⟩⟩
  have hcont_inv : Continuous eEquiv.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨O, hOnhds, hOfin⟩ := (locallyFinite_botEmb_hiTube H).comp_injective (Subtype.val_injective (p := (· ∈ S_active))) y.1.1
    let F : Finset S_active := hOfin.toFinset
    let A_out : Set (Set.range (botEmbUpperHalfPeeled H S_active)) :=
      {z | z.1.1 ∈ (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ}
    let A_j : S_active → Set (Set.range (botEmbUpperHalfPeeled H S_active)) :=
      fun j => {z | z.1.1 ∈ H.hi.botEmb '' Set.range (H.hiTube j.1)}
    have hA_out_cl : IsClosed A_out :=
      (isClosed_collarZero_image H (isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hA_j_cl : ∀ j : S_active, IsClosed (A_j j) := fun j => by
      haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
      exact ((isCompact_range (H.continuous_hiTube j.1)).image H.hi.continuous_botEmb).isClosed.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hcont_out : ContinuousOn eEquiv.symm A_out := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub_col : ∀ z : A_out, z.1.1.1 ∈ H.hi.collarHi := fun z => by
        rcases z.2 with ⟨m₁, _, hm₁⟩; exact hm₁ ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
      have hsub_cod : ∀ z : A_out, (H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1 ∈
          (⋃ k, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun z => by
        rcases z.2 with ⟨m₁, hm₁_out, hm₁_eq⟩
        have hm₁' : (H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1 = m₁ := by
          have : (⟨z.1.1.1, hsub_col z⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hm₁_eq.symm
          rw [this, H.hi.collarHiHomeo.apply_symm_apply]
        rw [hm₁']
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, q, _, hqEq⟩
        by_cases hks : k ∈ S_active
        · exact hm₁_out (mem_iUnion₂.mpr ⟨k, hks, range_hiBelt3_subset_U_top H k ⟨q, hqEq⟩⟩)
        · have hz_not : z.1.1.1 ∉ K_belt := (Set.ext_iff.mp hrng z.1.1).mp z.1.2
          exact hz_not ⟨m₁, mem_iUnion.mpr ⟨⟨k, hks⟩, q, hqEq⟩, hm₁_eq⟩
      have heq_out : ∀ z : A_out,
          (H.hiFlow.symm ⟨(H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1, hsub_cod z⟩).1 = (eEquiv.symm z.1).1 := fun z => by
        apply injective_botEmb_upperHalf H
        rw [← H.hiFlow_collar, H.hiFlow.apply_symm_apply]
        have hz_bot : H.hi.botEmb (eEquiv.symm z.1).1 = z.1.1.1 :=
          congrArg (fun p : Set.range (botEmbUpperHalfPeeled H S_active) => p.1.1) (eEquiv.apply_symm_apply z.1)
        rw [hz_bot]
        rcases z.2 with ⟨m₁, _, hm₁_eq⟩
        dsimp only
        have h1 : (⟨z.1.1.1, hsub_col z⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hm₁_eq.symm
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; exact hm₁_eq
      let g : A_out → V_mid := fun z =>
        ⟨(H.hiFlow.symm ⟨(H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1, hsub_cod z⟩).1,
          (heq_out z).symm ▸ (eEquiv.symm z.1).2⟩
      have hg_cont : Continuous g := by
        refine (continuous_subtype_val.comp (H.hiFlow.symm.continuous.comp ?_)).subtype_mk _
        exact (continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hsub_col))).subtype_mk hsub_cod
      exact hg_cont.congr fun z => Subtype.ext (heq_out z)
    have hcont_j : ∀ j : S_active, ContinuousOn eEquiv.symm (A_j j) := fun j => by
      rw [continuousOn_iff_continuous_domRestrict]
      haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
      let eTube : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) ≃ₜ (H.hi.botEmb '' Set.range (H.hiTube j.1)) :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun q => ⟨H.hi.botEmb (H.hiTube j.1 q), ⟨H.hiTube j.1 q, ⟨q, rfl⟩, rfl⟩⟩)
            ⟨fun _ _ h => H.injective_hiTube j.1 (injective_botEmb_upperHalf H (congrArg Subtype.val h)),
             fun ⟨_, _, ⟨q, rfl⟩, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
          ((H.hi.continuous_botEmb.comp (H.continuous_hiTube j.1)).subtype_mk _)
      have heq_j : ∀ z : A_j j, H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩) = (eEquiv.symm z.1).1 := fun z => by
        apply injective_botEmb_upperHalf H
        have h1 : H.hi.botEmb (H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩)) = z.1.1.1 :=
          congrArg Subtype.val (eTube.apply_symm_apply ⟨z.1.1.1, z.2⟩)
        have h2 : H.hi.botEmb (eEquiv.symm z.1).1 = z.1.1.1 :=
          congrArg (fun p : Set.range (botEmbUpperHalfPeeled H S_active) => p.1.1) (eEquiv.apply_symm_apply z.1)
        exact h1.trans h2.symm
      let g : A_j j → V_mid := fun z =>
        ⟨H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩), (heq_j z).symm ▸ (eEquiv.symm z.1).2⟩
      have hg_cont : Continuous g :=
        ((H.continuous_hiTube j.1).comp (eTube.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun z => z.2))).subtype_mk _
      exact hg_cont.congr fun z => Subtype.ext (heq_j z)
    have hcov : (fun z : Set.range (botEmbUpperHalfPeeled H S_active) => z.1.1) ⁻¹' O ⊆
        A_out ∪ ⋃ j ∈ F, A_j j := by
      intro z hzO
      rcases z.1.2 with hbot | hcol
      · right
        rcases mem_iUnion₂.mp hbot with ⟨j, hj, hzmem⟩
        have hmem_F : (⟨j, hj⟩ : S_active) ∈ F :=
          hOfin.mem_toFinset.mpr ⟨z.1.1, hzmem, hzO⟩
        exact mem_biUnion hmem_F hzmem
      · exact Or.inl hcol
    have hcont_u : ContinuousOn eEquiv.symm (A_out ∪ ⋃ j ∈ F, A_j j) := by
      classical
      refine hcont_out.union_of_isClosed ?_ hA_out_cl
        (F.finite_toSet.isClosed_biUnion fun j _ => hA_j_cl j)
      induction F using Finset.induction_on with
      | empty => simp [continuousOn_empty]
      | insert a s _ ih =>
        have heq : (⋃ j ∈ insert a s, A_j j) = A_j a ∪ ⋃ j ∈ s, A_j j := by simp
        rw [heq]
        exact (hcont_j a).union_of_isClosed ih (hA_j_cl a)
          (s.finite_toSet.isClosed_biUnion fun j _ => hA_j_cl j)
    have hO_pre : ((fun z : Set.range (botEmbUpperHalfPeeled H S_active) => z.1.1) ⁻¹' O) ∈ 𝓝 y :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hOnhds
    exact hcont_u.continuousAt (Filter.mem_of_superset hO_pre hcov)
  have hcont_fwd : Continuous (botEmbUpperHalfPeeled H S_active) :=
    (H.hi.continuous_botEmb.comp continuous_subtype_val).subtype_mk _
  let eHomeo : V_mid ≃ₜ Set.range (botEmbUpperHalfPeeled H S_active) :=
    { toEquiv := eEquiv
      continuous_toFun := hcont_fwd.subtype_mk _
      continuous_invFun := hcont_inv }
  have hemb : Topology.IsEmbedding (botEmbUpperHalfPeeled H S_active) :=
    Topology.IsEmbedding.subtypeVal.comp eHomeo.isEmbedding
  exact ⟨hemb, hopen_rng⟩

/-- **Peeled Collar Subset (`UpperHalfPeeledCollar H S_active s₀ ⊆ W_hi`)**. -/
def UpperHalfPeeledCollar (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) : Set W_hi :=
  (⋃ j ∈ S_active, embL5UpperHalf H j hs₀0 hs₀1 '' {p : L5 | p.1 ∈ L5Collar}) ∪
  ((fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
    ((⋃ j ∈ S_active, U_top H j)ᶜ ×ˢ Set.Icc 0 ⟨s₀ / 4, by linarith, by linarith⟩))

lemma isClosed_peeledCollar (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ ≤ 1) :
    IsClosed (UpperHalfPeeledCollar H S_active hs₀0 hs₀1) := by
  have h1 : IsClosed (⋃ j : S_active, embL5UpperHalf H j.1 hs₀0 hs₀1 '' {p : L5 | p.1 ∈ L5Collar}) := by
    have hlf : LocallyFinite (fun j : S_active =>
        embL5UpperHalf H j.1 hs₀0 hs₀1 '' {p : L5 | p.1 ∈ L5Collar}) :=
      ((locallyFinite_embL5UpperHalf H hs₀0 hs₀1).comp_injective Subtype.val_injective).subset
        fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
    refine hlf.isClosed_iUnion fun j => ?_
    have hcomp : IsCompact ({p : L5 | p.1 ∈ L5Collar} : Set L5) := by
      haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
      have heq : ({p : L5 | p.1 ∈ L5Collar} : Set L5) =
          {p : L5 | 3 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.2‖ ≤ 5 / 4} := by
        ext p; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨p.2, h.1, h.2⟩⟩
      rw [heq]
      exact ((isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm).inter
        (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)).isCompact
    exact (hcomp.image (continuous_embL5UpperHalf H j.1 hs₀0 hs₀1)).isClosed
  have h2 : IsClosed ((fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
      ((⋃ j ∈ S_active, U_top H j)ᶜ ×ˢ Set.Icc 0 ⟨s₀ / 4, by linarith, by linarith⟩)) :=
    (H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp H.hi.collarHiHomeo.symm.isClosedEmbedding).isClosedMap _
      ((isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl.prod isClosed_Icc)
  have heq : (⋃ j ∈ S_active, embL5UpperHalf H j hs₀0 hs₀1 '' {p : L5 | p.1 ∈ L5Collar}) =
      ⋃ j : S_active, embL5UpperHalf H j.1 hs₀0 hs₀1 '' {p : L5 | p.1 ∈ L5Collar} := by
    ext x; simp
  unfold UpperHalfPeeledCollar; rw [heq]
  exact h1.union h2

set_option maxHeartbeats 800000 in
/-- **Peeled Collar Homeomorphism (`peelCollarHomeo_upperHalf`)**:
Constructs `(UpperHalfPeeledSlice H S_active × [0, 1/4]) ≃ₜ UpperHalfPeeledCollar H S_active s₀`
via `blockPasteHomeo`, matching `peelCollarL5Homeo` on active handle tubes and `(m₁, t) ↦ (m₁, s₀ * t)`
outside `⋃ j ∈ S_active, U_top H j`! -/
def peelCollarHomeo_upperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    (UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ
    UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le := by
  let X := UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)
  let Y := UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le
  let K : S_active → Set X := fun j =>
    (Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (H.hiTube j.1))) ×ˢ Set.univ
  let U : S_active → Set X := fun j =>
    (Subtype.val ⁻¹' (H.hi.botEmb '' (H.hiTube j.1 '' {q | ‖q.2.1‖ < 2}))) ×ˢ Set.univ
  let L : S_active → Set Y := fun j =>
    Subtype.val ⁻¹' (embL5UpperHalf H j.1 hs₀0 hs₀1.le '' {p : L5 | p.1 ∈ L5Collar})
  let V : S_active → Set Y := fun j =>
    Subtype.val ⁻¹' (embL5UpperHalf H j.1 hs₀0 hs₀1.le '' {p : L5 | p.1 ∈ L5Collar ∧ ‖p.1.1‖ < 2})
  have hK_cl : ∀ j : S_active, IsClosed (K j) := fun j => by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    exact (((isCompact_range (H.continuous_hiTube j.1)).image H.hi.continuous_botEmb).isClosed.preimage
      continuous_subtype_val).prod isClosed_univ
  have hL_cl : ∀ j : S_active, IsClosed (L j) := fun j => by
    have hcomp : IsCompact ({p : L5 | p.1 ∈ L5Collar} : Set L5) := by
      haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
      have heq : ({p : L5 | p.1 ∈ L5Collar} : Set L5) =
          {p : L5 | 3 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.2‖ ≤ 5 / 4} := by
        ext p; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨p.2, h.1, h.2⟩⟩
      rw [heq]
      exact ((isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm).inter
        (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)).isCompact
    exact ((hcomp.image (continuous_embL5UpperHalf H j.1 hs₀0 hs₀1.le)).isClosed).preimage continuous_subtype_val
  have hU_op : ∀ j : S_active, IsOpen (U j) := fun j => by
    -- Complement of `botEmb '' (hiTube j '' {‖w‖ < 2})` in `UpperHalfPeeledSlice` is closed!
    let Cj : Set W_hi :=
      (⋃ k : {k : S_active // k ≠ j}, H.hi.botEmb '' Set.range (H.hiTube k.1.1)) ∪
      ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ k ∈ S_active, U_top H k)ᶜ)
    have hCj_cl : IsClosed Cj := by
      have h1 : IsClosed (⋃ k : {k : S_active // k ≠ j}, H.hi.botEmb '' Set.range (H.hiTube k.1.1)) :=
        ((locallyFinite_botEmb_hiTube H).comp_injective
          (fun _ _ h => Subtype.ext (Subtype.ext h))).isClosed_iUnion fun k => by
          haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
          haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
            isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
          exact ((isCompact_range (H.continuous_hiTube k.1.1)).image H.hi.continuous_botEmb).isClosed
      exact h1.union (isClosed_collarZero_image H (isOpen_biUnion fun k _ => isOpen_U_top H k).isClosed_compl)
    have hcompl : (Subtype.val ⁻¹' (H.hi.botEmb '' (H.hiTube j.1 '' {q | ‖q.2.1‖ < 2})) :
        Set (UpperHalfPeeledSlice H S_active))ᶜ = Subtype.val ⁻¹' Cj := by
      ext z; constructor
      · intro hznot
        rcases z.2 with hbot | hcol
        · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨q, rfl⟩, hqEq⟩
          by_cases hkj : k = j.1
          · subst hkj
            have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
              (le_of_not_gt fun hlt => hznot ⟨H.hiTube j.1 q, ⟨q, hlt, rfl⟩, hqEq⟩)
            right
            have hge1 : 1 ≤ ‖q.2.1‖ := by linarith
            set m₁ := (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).1
            have hm₁_out : m₁ ∈ (⋃ r ∈ S_active, U_top H r)ᶜ := by
              intro hmem
              rcases mem_iUnion₂.mp hmem with ⟨r, _, ⟨p, hp_lt, hpEq⟩⟩
              have hw_pos : 0 < ‖q.2.1‖ := by linarith
              have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one, hw2]
              have hm₁_top := topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1
              have hrk : r = j.1 := by
                by_contra hne
                exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨p, rfl⟩ ⟨_, hm₁_top.trans hpEq.symm⟩
              subst hrk
              have hp_eq := injective_topSliceUpperHalf H j.1 (hpEq.trans hm₁_top.symm)
              have hx_eq : p.1.1 = ‖q.2.1‖ • q.1.1 := congrArg (fun z => z.1.1) hp_eq
              have hplt : ‖p.1.1‖ < 2 := hp_lt
              rw [hx_eq, hx_norm] at hplt; linarith
            exact ⟨m₁, hm₁_out, (H.hiFlow_collar ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).trans hqEq⟩
          · left; exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, fun h => hkj (congrArg Subtype.val h)⟩, _, ⟨q, rfl⟩, hqEq⟩
        · exact Or.inr hcol
      · rintro (hother | ⟨m₁, hm₁_out, hm₁_eq⟩) ⟨_, ⟨q, hq_lt, rfl⟩, hqEq⟩
        · rcases mem_iUnion.mp hother with ⟨⟨k, hne⟩, _, ⟨r, rfl⟩, hrEq⟩
          have hne' : k.1 ≠ j.1 := fun h => hne (Subtype.ext h)
          exact Set.disjoint_left.mp (H.disjoint_hiTube hne') ⟨r, rfl⟩
            ⟨q, (injective_botEmb_upperHalf H (hrEq.trans hqEq.symm)).symm⟩
        · obtain ⟨hge1, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q m₁).mp (hqEq.trans hm₁_eq.symm)
          have hw_pos : 0 < ‖q.2.1‖ := by linarith
          have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
          have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
          exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)
    have hopen1 : IsOpen (Subtype.val ⁻¹' (H.hi.botEmb '' (H.hiTube j.1 '' {q | ‖q.2.1‖ < 2})) :
        Set (UpperHalfPeeledSlice H S_active)) := by
      rw [← isClosed_compl_iff, hcompl]; exact hCj_cl.preimage continuous_subtype_val
    exact hopen1.prod isOpen_univ
  have hV_op : ∀ j : S_active, IsOpen (V j) := fun j => by
    let Dj : Set W_hi :=
      (⋃ k : {k : S_active // k ≠ j}, embL5UpperHalf H k.1.1 hs₀0 hs₀1.le '' {p : L5 | p.1 ∈ L5Collar}) ∪
      ((fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
        ((⋃ k ∈ S_active, U_top H k)ᶜ ×ˢ Set.Icc 0 ⟨s₀ / 4, by linarith, by linarith⟩))
    have hDj_cl : IsClosed Dj := by
      have h1 : IsClosed (⋃ k : {k : S_active // k ≠ j},
          embL5UpperHalf H k.1.1 hs₀0 hs₀1.le '' {p : L5 | p.1 ∈ L5Collar}) := by
        have hlf : LocallyFinite (fun k : {k : S_active // k ≠ j} =>
            embL5UpperHalf H k.1.1 hs₀0 hs₀1.le '' {p : L5 | p.1 ∈ L5Collar}) :=
          ((locallyFinite_embL5UpperHalf H hs₀0 hs₀1.le).comp_injective
            (fun _ _ h => Subtype.ext (Subtype.ext h))).subset fun _ _ ⟨p, _, hp⟩ => ⟨p, hp⟩
        refine hlf.isClosed_iUnion fun k => ?_
        have hcomp : IsCompact ({p : L5 | p.1 ∈ L5Collar} : Set L5) := by
          haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
          have heq : ({p : L5 | p.1 ∈ L5Collar} : Set L5) =
              {p : L5 | 3 / 4 ≤ ‖p.1.1‖ ∧ ‖p.1.2‖ ≤ 5 / 4} := by
            ext p; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨p.2, h.1, h.2⟩⟩
          rw [heq]
          exact ((isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm).inter
            (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)).isCompact
        exact (hcomp.image (continuous_embL5UpperHalf H k.1.1 hs₀0 hs₀1.le)).isClosed
      have h2 : IsClosed ((fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
          ((⋃ k ∈ S_active, U_top H k)ᶜ ×ˢ Set.Icc 0 ⟨s₀ / 4, by linarith, by linarith⟩)) :=
        (H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp H.hi.collarHiHomeo.symm.isClosedEmbedding).isClosedMap _
          ((isOpen_biUnion fun k _ => isOpen_U_top H k).isClosed_compl.prod isClosed_Icc)
      exact h1.union h2
    have hcompl : (V j)ᶜ = Subtype.val ⁻¹' Dj := by
      ext y; constructor
      · intro hynot
        rcases y.2 with hcolL5 | hcolOut
        · rcases mem_iUnion₂.mp hcolL5 with ⟨k, hk, p, hpC, hpEq⟩
          by_cases hkj : k = j.1
          · subst hkj
            have hx2 : ‖p.1.1‖ = 2 := le_antisymm p.2.1
              (le_of_not_gt fun hlt => hynot ⟨p, ⟨hpC, hlt⟩, hpEq⟩)
            have hy1 : 1 ≤ ‖p.1.2‖ := by
              rcases p.2.2.2 with h1 | h2
              · linarith
              · exact h2
            right
            rw [embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le p hy1] at hpEq
            set m₁ := topSliceUpperHalf H j.1
              (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
               ⟨‖p.1.2‖⁻¹ • p.1.2, by
                 have hpos : 0 < ‖p.1.2‖ := by linarith
                 change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                   abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)
            have hm₁_out : m₁ ∈ (⋃ r ∈ S_active, U_top H r)ᶜ := by
              intro hmem
              rcases mem_iUnion₂.mp hmem with ⟨r, _, ⟨q, hq_lt, hqEq⟩⟩
              have hrk : r = j.1 := by
                by_contra hne
                exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨q, rfl⟩ ⟨_, hqEq.symm⟩
              subst hrk
              have hqp := injective_topSliceUpperHalf H j.1 hqEq
              have : q.1.1 = p.1.1 := congrArg (fun z => z.1.1) hqp
              have hqlt : ‖q.1.1‖ < 2 := hq_lt
              rw [this] at hqlt; linarith
            refine ⟨(m₁, ⟨s₀ * (‖p.1.2‖ - 1), mul_nonneg hs₀0.le (by linarith), by nlinarith [p.2.2.1]⟩),
              ⟨hm₁_out, mul_nonneg hs₀0.le (by linarith), ?_⟩, hpEq⟩
            change s₀ * (‖p.1.2‖ - 1) ≤ s₀ / 4
            nlinarith [hpC.2.2]
          · left; exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, fun h => hkj (congrArg Subtype.val h)⟩, p, hpC, hpEq⟩
        · exact Or.inr hcolOut
      · rintro (hother | ⟨⟨m₁, s⟩, ⟨hm₁_out, _, _⟩, hcolEq⟩) ⟨p, ⟨hpC, hp1_lt⟩, hpEq⟩
        · rcases mem_iUnion.mp hother with ⟨⟨k, hne⟩, q, _, hqEq⟩
          exact Set.disjoint_left.mp (disjoint_embL5UpperHalf H hs₀0 hs₀1.le (fun h => hne (Subtype.ext h)))
            ⟨q, rfl⟩ ⟨p, hpEq.trans hqEq.symm⟩
        · by_cases hH3 : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
          · rw [embL5UpperHalf_on_H3 H j.1 hs₀0 hs₀1.le p hH3] at hpEq
            obtain ⟨_, _, hm₁⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ (hcolEq.trans hpEq.symm)
            exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, range_hiBelt3_subset_U_top H j.1 ⟨_, hm₁.symm⟩⟩)
          · have hy1 : 1 ≤ ‖p.1.2‖ := by
              rcases p.2.2.2 with h1 | h2
              · by_contra hlt; push Not at hlt; exact hH3 ⟨h1, hlt.le⟩
              · exact h2
            rw [embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le p hy1] at hpEq
            have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext (hcolEq.trans hpEq.symm))
            have hm₁ : m₁ = topSliceUpperHalf H j.1 (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
                ⟨‖p.1.2‖⁻¹ • p.1.2, by
                  have hpos : 0 < ‖p.1.2‖ := by linarith
                  change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                    abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩) := congrArg Prod.fst hc
            exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩, _), hp1_lt, hm₁.symm⟩)
    rw [← isClosed_compl_iff, hcompl]
    exact hDj_cl.preimage continuous_subtype_val
  have hUK : ∀ j : S_active, U j ⊆ K j := fun j _ ⟨⟨m, ⟨q, _, hm⟩, hEq⟩, _⟩ => ⟨⟨m, ⟨q, hm⟩, hEq⟩, trivial⟩
  have hVL : ∀ j : S_active, V j ⊆ L j := fun j _ ⟨p, ⟨hpC, _⟩, hp⟩ => ⟨p, hpC, hp⟩
  have hK_lf : LocallyFinite K := by
    have h1 := (locallyFinite_botEmb_hiTube H).comp_injective (Subtype.val_injective (p := (· ∈ S_active)))
    exact (h1.preimage_continuous (continuous_subtype_val.comp continuous_fst)).subset fun j _ hx => hx.1
  have hL_lf : LocallyFinite L := by
    have h1 := (locallyFinite_embL5UpperHalf H hs₀0 hs₀1.le).comp_injective (Subtype.val_injective (p := (· ∈ S_active)))
    exact (h1.preimage_continuous continuous_subtype_val).subset fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hK_disj : Pairwise (Disjoint on K) := fun j₁ j₂ hne => by
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨⟨_, ⟨q₁, rfl⟩, h1⟩, _⟩ ⟨⟨_, ⟨q₂, rfl⟩, h2⟩, _⟩
    exact Set.disjoint_left.mp (H.disjoint_hiTube (mt Subtype.ext hne))
      ⟨q₁, rfl⟩ ⟨q₂, (injective_botEmb_upperHalf H (h1.trans h2.symm)).symm⟩
  have hL_disj : Pairwise (Disjoint on L) := fun j₁ j₂ hne => by
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨p₁, _, h1⟩ ⟨p₂, _, h2⟩
    exact Set.disjoint_left.mp (disjoint_embL5UpperHalf H hs₀0 hs₀1.le (mt Subtype.ext hne))
      ⟨p₁, rfl⟩ ⟨p₂, h2.trans h1.symm⟩
  -- Build `eBlock j : K j ≃ₜ L j` via `peelCollarL5Homeo`!
  let eK_blk : ∀ j : S_active,
      ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ K j := fun j => by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    haveI : CompactSpace (Set.Icc (0 : ℝ) (1 / 4)) := isCompact_iff_compactSpace.mp isCompact_Icc
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun qt => ⟨(⟨H.hi.botEmb (H.hiTube j.1 qt.1), botEmb_hiTube_mem_peeledSlice H S_active j.2 qt.1⟩, qt.2),
          ⟨⟨H.hiTube j.1 qt.1, ⟨qt.1, rfl⟩, rfl⟩, trivial⟩⟩)
        ⟨fun a b h => by
           have h1 : H.hi.botEmb (H.hiTube j.1 a.1) = H.hi.botEmb (H.hiTube j.1 b.1) :=
             congrArg (fun z : K j => z.1.1.1) h
           have h2 : a.2 = b.2 := congrArg (fun z : K j => z.1.2) h
           exact Prod.ext (H.injective_hiTube j.1 (injective_botEmb_upperHalf H h1)) h2,
         fun ⟨⟨⟨w, hw⟩, t⟩, ⟨⟨_, ⟨q, rfl⟩, hq⟩, _⟩⟩ =>
           ⟨(q, t), Subtype.ext (Prod.ext (Subtype.ext hq) rfl)⟩⟩)
      ((((H.hi.continuous_botEmb.comp ((H.continuous_hiTube j.1).comp continuous_fst)).subtype_mk _).prodMk
        continuous_snd).subtype_mk _)
  let eL_blk : ∀ j : S_active, L5Collar ≃ₜ L j := fun j => by
    haveI : CompactSpace L5Collar := isCompact_iff_compactSpace.mp isCompact_L5Collar
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun p => ⟨⟨embL5UpperHalf H j.1 hs₀0 hs₀1.le ⟨p.1, p.2.1⟩,
          Or.inl (mem_biUnion j.2 ⟨⟨p.1, p.2.1⟩, p.2, rfl⟩)⟩, ⟨⟨p.1, p.2.1⟩, p.2, rfl⟩⟩)
        ⟨fun a b h => Subtype.ext (congrArg (fun z : L5 => z.1)
           (injective_embL5UpperHalf H j.1 hs₀0 hs₀1.le (congrArg (fun z : L j => z.1.1) h))),
         fun ⟨⟨w, hw⟩, ⟨p, hpC, hpEq⟩⟩ => ⟨⟨p.1, hpC⟩, Subtype.ext (Subtype.ext hpEq)⟩⟩)
      ((((continuous_embL5UpperHalf H j.1 hs₀0 hs₀1.le).comp
        (continuous_subtype_val.subtype_mk _)).subtype_mk _).subtype_mk _)
  let eBlock : ∀ j : S_active, K j ≃ₜ L j := fun j =>
    ((eK_blk j).symm.trans peelCollarL5Homeo).trans (eL_blk j)
  -- Build `eOut : (⋃ j, U j)ᶜ ≃ₜ (⋃ j, V j)ᶜ` via `(m₁, t) ↦ (m₁, s₀ * t)`!
  have hOut_X : ∀ x : ((⋃ j : S_active, U j)ᶜ : Set X),
      ∃ m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ, x.1.1.1 = (H.hi.collarHiHomeo.symm (m₁, 0)).1 := fun x => by
    rcases x.1.1.2 with hbot | hcol
    · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
      have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
        (le_of_not_gt fun hlt => x.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, ⟨H.hiTube j q, ⟨q, hlt, rfl⟩, hqEq⟩, trivial⟩))
      have hge1 : 1 ≤ ‖q.2.1‖ := by linarith
      set m₁ := (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).1
      have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨k, _, ⟨p, hp_lt, hpEq⟩⟩
        have hw_pos : 0 < ‖q.2.1‖ := by linarith
        have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one, hw2]
        have hm₁_top := topSliceUpperHalf_of_hiTube_ge_one H j q hge1
        have hkj : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨p, rfl⟩ ⟨_, hm₁_top.trans hpEq.symm⟩
        subst hkj
        have hpx := injective_topSliceUpperHalf H k (hpEq.trans hm₁_top.symm)
        have : p.1.1 = ‖q.2.1‖ • q.1.1 := congrArg (fun z => z.1.1) hpx
        have hplt : ‖p.1.1‖ < 2 := hp_lt
        rw [this, hx_norm] at hplt; linarith
      exact ⟨m₁, hm₁_out, hqEq.symm.trans (H.hiFlow_collar ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).symm⟩
    · rcases hcol with ⟨m₁, hm₁, hm₁_eq⟩; exact ⟨m₁, hm₁, hm₁_eq.symm⟩
  have hOut_Y : ∀ y : ((⋃ j : S_active, V j)ᶜ : Set Y),
      ∃ m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ, ∃ s : Set.Icc (0 : ℝ) (s₀ / 4),
        y.1.1 = (H.hi.collarHiHomeo.symm (m₁, ⟨s.1, s.2.1, by linarith [s.2.2]⟩)).1 := fun y => by
    rcases y.1.2 with hcolL5 | hcolOut
    · rcases mem_iUnion₂.mp hcolL5 with ⟨j, hj, p, hpC, hpEq⟩
      have hx2 : ‖p.1.1‖ = 2 := le_antisymm p.2.1
        (le_of_not_gt fun hlt => y.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, p, ⟨hpC, hlt⟩, hpEq⟩))
      have hy1 : 1 ≤ ‖p.1.2‖ := by rcases p.2.2.2 with h1 | h2 <;> [linarith; exact h2]
      rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le p hy1] at hpEq
      set m₁ := topSliceUpperHalf H j
        (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
         ⟨‖p.1.2‖⁻¹ • p.1.2, by
           have hpos : 0 < ‖p.1.2‖ := by linarith
           change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
             abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)
      have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨k, _, ⟨q, hq_lt, hqEq⟩⟩
        have hkj : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨q, rfl⟩ ⟨_, hqEq.symm⟩
        subst hkj
        have hqp := injective_topSliceUpperHalf H k hqEq
        have : q.1.1 = p.1.1 := congrArg (fun z => z.1.1) hqp
        have hqlt : ‖q.1.1‖ < 2 := hq_lt
        rw [this] at hqlt; linarith
      refine ⟨m₁, hm₁_out, ⟨s₀ * (‖p.1.2‖ - 1), mul_nonneg hs₀0.le (by linarith), by nlinarith [hpC.2.2]⟩, hpEq.symm⟩
    · rcases hcolOut with ⟨⟨m₁, s⟩, ⟨hm₁, hs0, hs4⟩, hcolEq⟩
      exact ⟨m₁, hm₁, ⟨s.1, hs0, hs4⟩, hcolEq.symm⟩
  let eOut : ((⋃ j : S_active, U j)ᶜ : Set X) ≃ₜ ((⋃ j : S_active, V j)ᶜ : Set Y) := by
    have hXcol : ∀ x : ((⋃ j : S_active, U j)ᶜ : Set X), x.1.1.1 ∈ H.hi.collarHi := fun x => by
      rcases hOut_X x with ⟨m₁, _, hm₁⟩; exact hm₁ ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
    have hYcol : ∀ y : ((⋃ j : S_active, V j)ᶜ : Set Y), y.1.1 ∈ H.hi.collarHi := fun y => by
      rcases hOut_Y y with ⟨m₁, _, s, hs⟩; exact hs ▸ (H.hi.collarHiHomeo.symm _).2
    let fwd : ((⋃ j : S_active, U j)ᶜ : Set X) → ((⋃ j : S_active, V j)ᶜ : Set Y) := fun x =>
      let m₁ := (H.hi.collarHiHomeo ⟨x.1.1.1, hXcol x⟩).1
      let s : unitInterval := ⟨s₀ * x.1.2.1, mul_nonneg hs₀0.le x.1.2.2.1, by nlinarith [x.1.2.2.2]⟩
      have hm₁_out : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := by
        rcases hOut_X x with ⟨m₁', hm₁', hmEq⟩
        have h1 : (⟨x.1.1.1, hXcol x⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) := Subtype.ext hmEq
        have : m₁ = m₁' := by change (H.hi.collarHiHomeo ⟨x.1.1.1, hXcol x⟩).1 = m₁'; rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
        exact this ▸ hm₁'
      have hy_mem : (H.hi.collarHiHomeo.symm (m₁, s)).1 ∈ Y :=
        Or.inr ⟨(m₁, s), ⟨hm₁_out, mul_nonneg hs₀0.le x.1.2.2.1, by change s₀ * x.1.2.1 ≤ s₀ / 4; nlinarith [x.1.2.2.2]⟩, rfl⟩
      have hy_notV : (⟨(H.hi.collarHiHomeo.symm (m₁, s)).1, hy_mem⟩ : Y) ∈ (⋃ j : S_active, V j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨j, p, ⟨_, hp1_lt⟩, hpEq⟩
        by_cases hH3 : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
        · rw [embL5UpperHalf_on_H3 H j.1 hs₀0 hs₀1.le p hH3] at hpEq
          obtain ⟨_, _, hm₁_b⟩ := H.hi_inter_collar_H3 j.1 m₁ s _ hpEq.symm
          exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, range_hiBelt3_subset_U_top H j.1 ⟨_, hm₁_b.symm⟩⟩)
        · have hy1 : 1 ≤ ‖p.1.2‖ := by
            rcases p.2.2.2 with h1 | h2
            · by_contra hlt; push Not at hlt; exact hH3 ⟨h1, hlt.le⟩
            · exact h2
          rw [embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le p hy1] at hpEq
          have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hpEq.symm)
          have hm₁_top : m₁ = topSliceUpperHalf H j.1 (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
              ⟨‖p.1.2‖⁻¹ • p.1.2, by
                have hpos : 0 < ‖p.1.2‖ := by linarith
                change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                  abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩) := congrArg Prod.fst hc
          exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩, _), hp1_lt, hm₁_top.symm⟩)
      ⟨⟨(H.hi.collarHiHomeo.symm (m₁, s)).1, hy_mem⟩, hy_notV⟩
    let bwd : ((⋃ j : S_active, V j)ᶜ : Set Y) → ((⋃ j : S_active, U j)ᶜ : Set X) := fun y =>
      let p := H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩
      have hm₁_out : p.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := by
        rcases hOut_Y y with ⟨m₁', hm₁', s', hmEq⟩
        have h1 : (⟨y.1.1, hYcol y⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', _) := Subtype.ext hmEq
        have : p.1 = m₁' := by change (H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).1 = m₁'; rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
        exact this ▸ hm₁'
      have hs_le : p.2.1 ≤ s₀ / 4 := by
        rcases hOut_Y y with ⟨m₁', _, s', hmEq⟩
        have h1 : (⟨y.1.1, hYcol y⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', _) := Subtype.ext hmEq
        have : p.2.1 = s'.1 := by change (H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).2.1 = s'.1; rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
        rw [this]; exact s'.2.2
      let t : Set.Icc (0 : ℝ) (1 / 4) := ⟨p.2.1 / s₀, div_nonneg p.2.2.1 hs₀0.le,
        (div_le_iff₀ hs₀0).mpr (by linarith)⟩
      have hx_notU : ((⟨(H.hi.collarHiHomeo.symm (p.1, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩, t) : X) ∈
          (⋃ j : S_active, U j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨j, ⟨_, ⟨q, hq_lt, rfl⟩, hqEq⟩, _⟩
        obtain ⟨hge1, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q p.1).mp hqEq
        have hw_pos : 0 < ‖q.2.1‖ := by linarith
        have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
        have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
        exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)
      ⟨(⟨(H.hi.collarHiHomeo.symm (p.1, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩, t), hx_notU⟩
    refine
      { toFun := fwd
        invFun := bwd
        left_inv := fun x => by
          apply Subtype.ext; apply Prod.ext
          · apply Subtype.ext
            rcases hOut_X x with ⟨m₁', _, hmEq⟩
            have h1 : (⟨x.1.1.1, hXcol x⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) := Subtype.ext hmEq
            change (H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm _)).1, 0)).1 = x.1.1.1
            rw [H.hi.collarHiHomeo.apply_symm_apply]; dsimp only
            rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; exact hmEq.symm
          · apply Subtype.ext
            change (H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm _)).2.1 / s₀ = x.1.2.1
            rw [H.hi.collarHiHomeo.apply_symm_apply]; dsimp only
            exact mul_div_cancel_left₀ x.1.2.1 hs₀0.ne'
        right_inv := fun y => by
          apply Subtype.ext; apply Subtype.ext
          dsimp only [fwd, bwd]
          have h1 : (⟨(H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).1, 0)).1,
              hXcol (bwd y)⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).1, 0) := rfl
          rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; dsimp only
          have hs_eq : (⟨s₀ * ((H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).2.1 / s₀),
              mul_nonneg hs₀0.le (div_nonneg (H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).2.2.1 hs₀0.le),
              by rw [mul_div_cancel₀ _ hs₀0.ne']; exact (H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).2.2.2⟩ : unitInterval) =
              (H.hi.collarHiHomeo ⟨y.1.1, hYcol y⟩).2 :=
            Subtype.ext (mul_div_cancel₀ _ hs₀0.ne')
          rw [hs_eq]
          exact congrArg Subtype.val (H.hi.collarHiHomeo.symm_apply_apply ⟨y.1.1, hYcol y⟩)
        continuous_toFun := by
          refine ((continuous_subtype_val.comp (H.hi.collarHiHomeo.symm.continuous.comp ?_)).subtype_mk _).subtype_mk _
          refine (continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
            ((continuous_subtype_val.comp (continuous_fst.comp continuous_subtype_val)).subtype_mk hXcol))).prodMk ?_
          exact (continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))).subtype_mk _
        continuous_invFun := by
          refine (((continuous_subtype_val.comp (H.hi.collarHiHomeo.symm.continuous.comp
            ((continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
              ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hYcol))).prodMk continuous_const))).subtype_mk _).prodMk ?_).subtype_mk _
          exact ((continuous_subtype_val.comp (continuous_snd.comp (H.hi.collarHiHomeo.continuous.comp
            ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk hYcol)))).div_const s₀).subtype_mk _ }
  have hmaps_UV : ∀ (j : S_active) (x : K j), x.1 ∈ U j ↔ (eBlock j x).1 ∈ V j := fun j x => by
    rcases x.2.1 with ⟨_, ⟨q, rfl⟩, hqEq⟩
    have hx_val : x.1.1.1 = H.hi.botEmb (H.hiTube j.1 q) := hqEq.symm
    have he_val : (eBlock j x).1.1 = embL5UpperHalf H j.1 hs₀0 hs₀1.le
        ⟨(peelCollarL5Homeo (q, x.1.2)).1, (peelCollarL5Homeo (q, x.1.2)).2.1⟩ := by
      have hsym : (eK_blk j).symm x = (q, x.1.2) := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]
        exact Subtype.ext (Prod.ext (Subtype.ext hqEq.symm) rfl)
      change (eL_blk j (peelCollarL5Homeo ((eK_blk j).symm x))).1.1 = _
      rw [hsym]; rfl
    have hnorm_iff : ‖q.2.1‖ < 2 ↔ ‖(peelCollarL5Homeo (q, x.1.2)).1.1‖ < 2 := by
      change ‖q.2.1‖ < 2 ↔ ‖(peelCollarL5Fun (q, x.1.2)).1‖ < 2
      unfold peelCollarL5Fun; dsimp only; split_ifs with hw1
      · have h1 : ‖(1 - x.1.2.1) • q.1.1‖ = 1 - x.1.2.1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [x.1.2.2.2]),
            mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
        rw [h1]; constructor <;> intro <;> linarith [x.1.2.2.1]
      · push Not at hw1
        have hc : 0 < ‖q.2.1‖ - x.1.2.1 * (2 - ‖q.2.1‖) := by nlinarith [mem_closedBall_zero_iff.mp q.2.2, x.1.2.2.1, x.1.2.2.2]
        have h1 : ‖(‖q.2.1‖ - x.1.2.1 * (2 - ‖q.2.1‖)) • q.1.1‖ = ‖q.2.1‖ - x.1.2.1 * (2 - ‖q.2.1‖) := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
        rw [h1]; constructor <;> intro h <;> nlinarith [x.1.2.2.1]
    constructor
    · rintro ⟨⟨_, ⟨q', hq'_lt, rfl⟩, hq'Eq⟩, _⟩
      have hqq' : q' = q := H.injective_hiTube j.1 (injective_botEmb_upperHalf H (hq'Eq.trans hx_val))
      refine ⟨⟨(peelCollarL5Homeo (q, x.1.2)).1, (peelCollarL5Homeo (q, x.1.2)).2.1⟩,
        ⟨(peelCollarL5Homeo (q, x.1.2)).2, hnorm_iff.mp (hqq' ▸ hq'_lt)⟩, he_val.symm⟩
    · rintro ⟨p, ⟨_, hp1_lt⟩, hpEq⟩
      have hpeq := injective_embL5UpperHalf H j.1 hs₀0 hs₀1.le (hpEq.trans he_val)
      have hq_lt : ‖q.2.1‖ < 2 := hnorm_iff.mpr (by rw [← congrArg Subtype.val hpeq]; exact hp1_lt)
      exact ⟨⟨H.hiTube j.1 q, ⟨q, hq_lt, rfl⟩, hx_val.symm⟩, trivial⟩
  have hagree : ∀ (j : S_active) (x : X) (hxK : x ∈ K j) (hxOut : x ∈ (⋃ k, U k)ᶜ),
      (eBlock j ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1 := fun j x hxK hxOut => by
    obtain ⟨_, ⟨q, rfl⟩, hqEq⟩ := hxK.1
    have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
      (le_of_not_gt fun hlt => hxOut (mem_iUnion.mpr ⟨j, ⟨H.hiTube j.1 q, ⟨q, hlt, rfl⟩, hqEq⟩, trivial⟩))
    have he_val : (eBlock j ⟨x, hxK⟩).1.1 = embL5UpperHalf H j.1 hs₀0 hs₀1.le
        ⟨(peelCollarL5Homeo (q, x.2)).1, (peelCollarL5Homeo (q, x.2)).2.1⟩ := by
      have hsym : (eK_blk j).symm ⟨x, hxK⟩ = (q, x.2) := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]
        exact Subtype.ext (Prod.ext (Subtype.ext hqEq.symm) rfl)
      change (eL_blk j (peelCollarL5Homeo ((eK_blk j).symm ⟨x, hxK⟩))).1.1 = _
      rw [hsym]; rfl
    apply Subtype.ext; rw [he_val]
    have hout := peelCollarL5Homeo_outer q.1 q.2 hw2 x.2
    have hny : ‖(peelCollarL5Homeo (q, x.2)).1.2‖ = 1 + x.2.1 := by
      rw [hout]; dsimp only
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [x.2.2.1]), hw2]; ring
    rw [embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le _ (by rw [hny]; linarith [x.2.2.1])]
    have hge1 : 1 ≤ ‖q.2.1‖ := by linarith
    set m₁ := (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).1
    have htop_eq : topSliceUpperHalf H j.1
        (⟨(peelCollarL5Homeo (q, x.2)).1.1, mem_closedBall_zero_iff.mpr (peelCollarL5Homeo (q, x.2)).2.1.1⟩,
         ⟨‖(peelCollarL5Homeo (q, x.2)).1.2‖⁻¹ • (peelCollarL5Homeo (q, x.2)).1.2, by
           change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
             abs_of_pos (by linarith [x.2.2.1]), inv_mul_cancel₀ (by linarith [x.2.2.1])]⟩) = m₁ := by
      have hnx : ‖(peelCollarL5Homeo (q, x.2)).1.1‖ = 2 := by
        rw [hout]; dsimp only
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
      rw [topSliceUpperHalf_ge_one H j.1 _ (by change 1 ≤ ‖(peelCollarL5Homeo (q, x.2)).1.1‖; rw [hnx]; norm_num)]
      apply congrArg (fun z => (H.hiFlow z).1); apply Subtype.ext; apply congrArg (H.hiTube j.1); apply Prod.ext <;> apply Subtype.ext
      · change ‖(peelCollarL5Homeo (q, x.2)).1.1‖⁻¹ • (peelCollarL5Homeo (q, x.2)).1.1 = q.1.1
        rw [hnx, hout]; dsimp only; rw [smul_smul]; norm_num
      · change ‖(peelCollarL5Homeo (q, x.2)).1.1‖ • (‖(peelCollarL5Homeo (q, x.2)).1.2‖⁻¹ • (peelCollarL5Homeo (q, x.2)).1.2) = q.2.1
        rw [hnx, hny, hout]; dsimp only; rw [smul_smul, smul_smul]
        have hne : (1 : ℝ) + x.2.1 ≠ 0 := by linarith [x.2.2.1]
        rw [show (2 : ℝ) * (1 + x.2.1)⁻¹ * ((1 + x.2.1) / 2) = 1 by field_simp [hne], one_smul]
    have hs_eq : (⟨s₀ * (‖(peelCollarL5Homeo (q, x.2)).1.2‖ - 1),
        mul_nonneg hs₀0.le (by rw [hny]; linarith [x.2.2.1]),
        by rw [hny]; nlinarith [x.2.2.2]⟩ : unitInterval) =
        ⟨s₀ * x.2.1, mul_nonneg hs₀0.le x.2.2.1, by nlinarith [x.2.2.2]⟩ := by
      apply Subtype.ext; change s₀ * (‖(peelCollarL5Homeo (q, x.2)).1.2‖ - 1) = s₀ * x.2.1
      rw [hny]; ring
    have hx_col : x.1.1 = (H.hi.collarHiHomeo.symm (m₁, 0)).1 :=
      hqEq.symm.trans (H.hiFlow_collar ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).symm
    have hx_col_mem : x.1.1 ∈ H.hi.collarHi := hx_col ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
    have hm₁_x : (H.hi.collarHiHomeo ⟨x.1.1, hx_col_mem⟩).1 = m₁ := by
      have h1 : (⟨x.1.1, hx_col_mem⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hx_col
      rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
    dsimp only [eOut]
    change (H.hi.collarHiHomeo.symm (_, _)).1 = (H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo ⟨x.1.1, hx_col_mem⟩).1, _)).1
    rw [htop_eq, hs_eq, hm₁_x]
  exact blockPasteHomeo K U L V hK_cl hL_cl hU_op hV_op hUK hVL hK_lf hL_lf hK_disj hL_disj
    eOut eBlock hmaps_UV hagree

lemma peelCollarHomeo_upperHalf_apply_tube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {j : κ} (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2)
    (t : Set.Icc (0 : ℝ) (1 / 4)) :
    (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1
      (⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, t)).1 =
    embL5UpperHalf H j hs₀0 hs₀1.le ⟨(peelCollarL5Homeo (q, t)).1, (peelCollarL5Homeo (q, t)).2.1⟩ := by
  unfold peelCollarHomeo_upperHalf; dsimp only
  have hxK : (⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, t) ∈
      (Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (H.hiTube j))) ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) (1 / 4))) :=
    ⟨⟨H.hiTube j q, ⟨q, rfl⟩, rfl⟩, trivial⟩
  erw [blockPasteHomeo_apply_K (i := ⟨j, hj⟩) hxK]
  dsimp only [Homeomorph.trans_apply]
  have hsym : ∀ (e : ((unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ
        (((Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (H.hiTube j))) ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) (1 / 4)))) :
          Set (UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)))),
      e (q, t) = ⟨(⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, t), hxK⟩ →
      e.symm ⟨(⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, t), hxK⟩ = (q, t) :=
    fun e h => e.injective (by rw [e.apply_symm_apply, h])
  rw [hsym _ rfl]; rfl

lemma peelCollarHomeo_upperHalf_apply_collar (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ) (t : Set.Icc (0 : ℝ) (1 / 4)) :
    (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1
      (⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩, t)).1 =
    (H.hi.collarHiHomeo.symm (m₁, ⟨s₀ * t.1, mul_nonneg hs₀0.le t.2.1, by nlinarith [t.2.2]⟩)).1 := by
  unfold peelCollarHomeo_upperHalf; dsimp only
  have hout : (⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩, t) ∈
      (⋃ j : S_active, (Subtype.val ⁻¹' (H.hi.botEmb '' (H.hiTube j.1 '' {q | ‖q.2.1‖ < 2}))) ×ˢ Set.univ)ᶜ := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨j, ⟨_, ⟨q, hq_lt, rfl⟩, hqEq⟩, _⟩
    obtain ⟨hge1, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q m₁).mp hqEq
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
    exact hm₁ (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)
  erw [blockPasteHomeo_apply_out hout]
  change (H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm (m₁, 0))).1, _)).1 = _
  rw [H.hi.collarHiHomeo.apply_symm_apply]

lemma peelCollarHomeo_upperHalf_zero (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (x : UpperHalfPeeledSlice H S_active) :
    (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (x, ⟨0, le_rfl, by norm_num⟩)).1 = x.1 := by
  rcases x.2 with hbot | ⟨m₁, hm₁, hmEq⟩
  · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
    have hx : x = ⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩ := Subtype.ext hqEq.symm
    rw [hx, peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hj q ⟨0, le_rfl, by norm_num⟩]
    have h0 : (⟨(peelCollarL5Homeo (q, ⟨0, le_rfl, by norm_num⟩)).1,
        (peelCollarL5Homeo (q, ⟨0, le_rfl, by norm_num⟩)).2.1⟩ : L5) =
        ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ :=
      Subtype.ext (peelCollarL5Homeo_zero q)
    rw [h0, embL5UpperHalf_tubeToL5Bot]
  · have hx : x = ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ := Subtype.ext hmEq.symm
    rw [hx, peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁ ⟨0, le_rfl, by norm_num⟩]
    have hs0 : (⟨s₀ * (0 : ℝ), mul_nonneg hs₀0.le le_rfl, by nlinarith⟩ : unitInterval) = 0 := Subtype.ext (mul_zero s₀)
    rw [hs0]

set_option maxHeartbeats 800000 in
/-- **Canonical Homeomorphism from the Punctured Peeled Slice to `M₁ \ ⋃ j ∈ S_active, int(hiBelt3 j)`**:
Maps `botEmb (hiTube j (θ, w))` (`1 ≤ ‖w‖ ≤ 2`, `j ∈ S_active`) to `H.hiFlow (hiTube j (θ, w))`
and `collarHiHomeo.symm (m₁, 0)` (`m₁ ∉ ⋃ j ∈ S_active, U_top H j`) to `m₁`! -/
def peeledSliceToM1Part (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ) :
    ((Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {q | ‖q.2.1‖ < 1})))ᶜ :
      Set (UpperHalfPeeledSlice H S_active)) ≃ₜ
    ((⋃ j ∈ S_active, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
  let X := ((Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {q | ‖q.2.1‖ < 1})))ᶜ :
    Set (UpperHalfPeeledSlice H S_active))
  let Y := ((⋃ j ∈ S_active, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁)
  -- Express as `blockPasteHomeo` with blocks `1 ≤ ‖w‖ ≤ 2` (`j ∈ S_active`) and exterior `(⋃ j ∈ S_active, U_top H j)ᶜ`!
  let K : S_active → Set X := fun j =>
    {x | x.1.1 ∈ H.hi.botEmb '' (H.hiTube j.1 '' {q | 1 ≤ ‖q.2.1‖})}
  let U : S_active → Set X := fun j =>
    {x | x.1.1 ∈ H.hi.botEmb '' (H.hiTube j.1 '' {q | 1 ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ < 2})}
  let L : S_active → Set Y := fun j =>
    {y | y.1 ∈ topSliceUpperHalf H j.1 '' {p | 1 ≤ ‖p.1.1‖}}
  let V : S_active → Set Y := fun j =>
    {y | y.1 ∈ topSliceUpperHalf H j.1 '' {p | 1 ≤ ‖p.1.1‖ ∧ ‖p.1.1‖ < 2}}
  have hcomp_ann : IsCompact ({q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | 1 ≤ ‖q.2.1‖} : Set _) := by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd).norm).isCompact
  have hcomp_top : IsCompact ({p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 | 1 ≤ ‖p.1.1‖} : Set _) := by
    haveI : CompactSpace (Metric.closedBall (0 : Euc 3) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 2)
    haveI : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    exact (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hK_cl : ∀ j : S_active, IsClosed (K j) := fun j => by
    have heq : K j = (fun x : X => x.1.1) ⁻¹' ((H.hi.botEmb ∘ H.hiTube j.1) '' {q | 1 ≤ ‖q.2.1‖}) := by
      ext x; simp [K, Set.image_comp]
    rw [heq]
    exact ((hcomp_ann.image (H.hi.continuous_botEmb.comp (H.continuous_hiTube j.1))).isClosed).preimage
      (continuous_subtype_val.comp continuous_subtype_val)
  have hL_cl : ∀ j : S_active, IsClosed (L j) := fun j =>
    ((hcomp_top.image (continuous_topSliceUpperHalf H j.1)).isClosed).preimage continuous_subtype_val
  have hU_op : ∀ j : S_active, IsOpen (U j) := fun j => by
    -- Open in `X` because `U j = X ∩ {botEmb '' (hiTube j '' {‖w‖ < 2})}` and `1 ≤ ‖w‖` is automatic on `X`!
    let Cj : Set W_hi :=
      (⋃ k : {k : S_active // k ≠ j}, H.hi.botEmb '' Set.range (H.hiTube k.1.1)) ∪
      ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ k ∈ S_active, U_top H k)ᶜ)
    have hCj_cl : IsClosed Cj := by
      have h1 : IsClosed (⋃ k : {k : S_active // k ≠ j}, H.hi.botEmb '' Set.range (H.hiTube k.1.1)) :=
        ((locallyFinite_botEmb_hiTube H).comp_injective
          (fun _ _ h => Subtype.ext (Subtype.ext h))).isClosed_iUnion fun k => by
          haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
          haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
            isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
          exact ((isCompact_range (H.continuous_hiTube k.1.1)).image H.hi.continuous_botEmb).isClosed
      exact h1.union (isClosed_collarZero_image H (isOpen_biUnion fun k _ => isOpen_U_top H k).isClosed_compl)
    have hcompl : (U j)ᶜ = (fun x : X => x.1.1) ⁻¹' Cj := by
      ext x; constructor
      · intro hxnot
        rcases x.1.2 with hbot | hcol
        · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨q, rfl⟩, hqEq⟩
          by_cases hkj : k = j.1
          · subst hkj
            have hge1 : 1 ≤ ‖q.2.1‖ := le_of_not_gt fun hlt =>
              x.2 (mem_iUnion₂.mpr ⟨j.1, hk, H.hiTube j.1 q, ⟨q, hlt, rfl⟩, hqEq⟩)
            have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
              (le_of_not_gt fun hlt => hxnot ⟨H.hiTube j.1 q, ⟨q, ⟨hge1, hlt⟩, rfl⟩, hqEq⟩)
            right
            set m₁ := (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).1
            have hm₁_out : m₁ ∈ (⋃ r ∈ S_active, U_top H r)ᶜ := by
              intro hmem
              rcases mem_iUnion₂.mp hmem with ⟨r, _, ⟨p, hp_lt, hpEq⟩⟩
              have hw_pos : 0 < ‖q.2.1‖ := by linarith
              have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = 2 := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one, hw2]
              have hm₁_top := topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1
              have hrk : r = j.1 := by
                by_contra hne
                exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨p, rfl⟩ ⟨_, hm₁_top.trans hpEq.symm⟩
              subst hrk
              have hp_eq := injective_topSliceUpperHalf H j.1 (hpEq.trans hm₁_top.symm)
              have : p.1.1 = ‖q.2.1‖ • q.1.1 := congrArg (fun z => z.1.1) hp_eq
              have hplt : ‖p.1.1‖ < 2 := hp_lt
              rw [this, hx_norm] at hplt; linarith
            exact ⟨m₁, hm₁_out, (H.hiFlow_collar ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1⟩).trans hqEq⟩
          · left; exact mem_iUnion.mpr ⟨⟨⟨k, hk⟩, fun h => hkj (congrArg Subtype.val h)⟩, _, ⟨q, rfl⟩, hqEq⟩
        · exact Or.inr hcol
      · rintro (hother | ⟨m₁, hm₁_out, hm₁_eq⟩) ⟨_, ⟨q, ⟨hge1, hq_lt⟩, rfl⟩, hqEq⟩
        · rcases mem_iUnion.mp hother with ⟨⟨k, hne⟩, _, ⟨r, rfl⟩, hrEq⟩
          exact Set.disjoint_left.mp (H.disjoint_hiTube (fun h => hne (Subtype.ext h))) ⟨r, rfl⟩
            ⟨q, (injective_botEmb_upperHalf H (hrEq.trans hqEq.symm)).symm⟩
        · obtain ⟨_, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q m₁).mp (hqEq.trans hm₁_eq.symm)
          have hw_pos : 0 < ‖q.2.1‖ := by linarith
          have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
          have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
          exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)
    rw [← isClosed_compl_iff, hcompl]
    exact hCj_cl.preimage (continuous_subtype_val.comp continuous_subtype_val)
  have hV_op : ∀ j : S_active, IsOpen (V j) := fun j => by
    have heq : V j = Subtype.val ⁻¹' U_top H j.1 := by
      ext y; constructor
      · rintro ⟨p, ⟨_, hp2⟩, hpEq⟩; exact ⟨p, hp2, hpEq⟩
      · rintro ⟨p, hp2, hpEq⟩
        have hge1 : 1 ≤ ‖p.1.1‖ := le_of_not_gt fun hlt => by
          rw [topSliceUpperHalf_le_one H j.1 p hlt.le] at hpEq
          let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
          let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j.1)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hlt.le⟩, d2)
          have hB : qH3.1 ∈ ModelBelt3 := by
            rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j.1),
              (modelH3ToDiskCap (H.hi_r₀_pos j.1)).apply_symm_apply]; exact p.2.2
          have hnotA : qH3.1 ∉ ModelAttach3 := by
            rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j.1),
              (modelH3ToDiskCap (H.hi_r₀_pos j.1)).apply_symm_apply]
            intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
          exact y.2 (mem_iUnion₂.mpr ⟨j.1, j.2, ⟨qH3.1, hB⟩, hnotA, hpEq⟩)
        exact ⟨p, ⟨hge1, hp2⟩, hpEq⟩
    rw [heq]; exact (isOpen_U_top H j.1).preimage continuous_subtype_val
  have hUK : ∀ j : S_active, U j ⊆ K j := fun j _ ⟨m, ⟨q, ⟨h1, _⟩, hm⟩, hEq⟩ => ⟨m, ⟨q, h1, hm⟩, hEq⟩
  have hVL : ∀ j : S_active, V j ⊆ L j := fun j _ ⟨p, ⟨h1, _⟩, hp⟩ => ⟨p, h1, hp⟩
  have hK_lf : LocallyFinite K :=
    (((locallyFinite_botEmb_hiTube H).comp_injective (Subtype.val_injective (p := (· ∈ S_active)))).preimage_continuous
      (continuous_subtype_val.comp continuous_subtype_val)).subset fun j _ ⟨m, ⟨q, _, hm⟩, hEq⟩ => ⟨m, ⟨q, hm⟩, hEq⟩
  have hL_lf : LocallyFinite L :=
    (((locallyFinite_topSliceUpperHalf H).comp_injective (Subtype.val_injective (p := (· ∈ S_active)))).preimage_continuous
      continuous_subtype_val).subset fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hK_disj : Pairwise (Disjoint on K) := fun j₁ j₂ hne => by
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro x ⟨_, ⟨q₁, _, rfl⟩, h1⟩ ⟨_, ⟨q₂, _, rfl⟩, h2⟩
    exact Set.disjoint_left.mp (H.disjoint_hiTube (mt Subtype.ext hne))
      ⟨q₁, rfl⟩ ⟨q₂, (injective_botEmb_upperHalf H (h1.trans h2.symm)).symm⟩
  have hL_disj : Pairwise (Disjoint on L) := fun j₁ j₂ hne => by
    change Disjoint _ _
    rw [Set.disjoint_left]
    rintro y ⟨p₁, _, h1⟩ ⟨p₂, _, h2⟩
    exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H (mt Subtype.ext hne))
      ⟨p₁, rfl⟩ ⟨p₂, h2.trans h1.symm⟩
  let Ann : Set (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := {q | 1 ≤ ‖q.2.1‖}
  let eK_blk : ∀ j : S_active, Ann ≃ₜ K j := fun j => by
    haveI : CompactSpace Ann := isCompact_iff_compactSpace.mp hcomp_ann
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun q => ⟨⟨⟨H.hi.botEmb (H.hiTube j.1 q.1), botEmb_hiTube_mem_peeledSlice H S_active j.2 q.1⟩, fun hmem => by
            rcases mem_iUnion₂.mp hmem with ⟨k, _, _, ⟨r, hr_lt, rfl⟩, hrEq⟩
            have hkj : k = j.1 := by
              by_contra hne
              exact Set.disjoint_left.mp (H.disjoint_hiTube hne) ⟨r, rfl⟩
                ⟨q.1, (injective_botEmb_upperHalf H hrEq).symm⟩
            subst hkj
            have hrq := H.injective_hiTube j.1 (injective_botEmb_upperHalf H hrEq)
            have hrlt : ‖r.2.1‖ < 1 := hr_lt
            rw [hrq] at hrlt; linarith [show (1 : ℝ) ≤ ‖q.1.2.1‖ from q.2]⟩,
          ⟨H.hiTube j.1 q.1, ⟨q.1, q.2, rfl⟩, rfl⟩⟩)
        ⟨fun a b h => Subtype.ext (H.injective_hiTube j.1 (injective_botEmb_upperHalf H
            (congrArg (fun z : K j => z.1.1.1) h))),
         fun ⟨⟨⟨_, _⟩, _⟩, ⟨_, ⟨q, hq, rfl⟩, hqEq⟩⟩ => ⟨⟨q, hq⟩, Subtype.ext (Subtype.ext (Subtype.ext hqEq))⟩⟩)
      ((((H.hi.continuous_botEmb.comp ((H.continuous_hiTube j.1).comp continuous_subtype_val)).subtype_mk _).subtype_mk _).subtype_mk _)
  let eL_blk : ∀ j : S_active, Ann ≃ₜ L j := fun j => by
    haveI : CompactSpace Ann := isCompact_iff_compactSpace.mp hcomp_ann
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun q =>
          have hpos : 0 < ‖q.1.2.1‖ := by linarith [show (1 : ℝ) ≤ ‖q.1.2.1‖ from q.2]
          have hxn : ‖‖q.1.2.1‖ • q.1.1.1‖ = ‖q.1.2.1‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos hpos, mem_sphere_zero_iff_norm.mp q.1.1.2, mul_one]
          let p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
            (⟨‖q.1.2.1‖ • q.1.1.1, mem_closedBall_zero_iff.mpr (by rw [hxn]; exact mem_closedBall_zero_iff.mp q.1.2.2)⟩,
             ⟨‖q.1.2.1‖⁻¹ • q.1.2.1, by
               change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                 abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)
          have hfl_eq : topSliceUpperHalf H j.1 p =
              (H.hiFlow ⟨H.hiTube j.1 q.1, (hiTube_mem_hiFlowDom_iff H j.1 q.1).mpr q.2⟩).1 :=
            topSliceUpperHalf_of_hiTube_ge_one H j.1 q.1 q.2
          ⟨⟨(H.hiFlow ⟨H.hiTube j.1 q.1, (hiTube_mem_hiFlowDom_iff H j.1 q.1).mpr q.2⟩).1, fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨k, _, r, hrnot, hrEq⟩
              exact (H.hiFlow ⟨H.hiTube j.1 q.1, _⟩).2 (mem_iUnion.mpr ⟨k, r, hrnot, hrEq⟩)⟩,
            ⟨p, by change 1 ≤ ‖‖q.1.2.1‖ • q.1.1.1‖; rw [hxn]; exact q.2, hfl_eq⟩⟩)
        ⟨fun a b h => Subtype.ext (H.injective_hiTube j.1 (congrArg Subtype.val
            (H.hiFlow.injective (Subtype.ext (congrArg (fun z : L j => z.1.1) h))))),
         fun ⟨y, ⟨p, hp1, hpEq⟩⟩ => by
           have hp1' : 1 ≤ ‖p.1.1‖ := hp1
           have hx_pos : 0 < ‖p.1.1‖ := by linarith
           let q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
             (⟨‖p.1.1‖⁻¹ • p.1.1, by
               change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                 abs_of_pos hx_pos, inv_mul_cancel₀ hx_pos.ne']⟩,
              ⟨‖p.1.1‖ • p.2.1, by
               rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos,
                 mem_sphere_zero_iff_norm.mp p.2.2, mul_one]; exact mem_closedBall_zero_iff.mp p.1.2⟩)
           have hq1 : 1 ≤ ‖q.2.1‖ := by
             change 1 ≤ ‖‖p.1.1‖ • p.2.1‖
             rw [norm_smul, Real.norm_eq_abs, abs_of_pos hx_pos, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]; exact hp1'
           refine ⟨⟨q, hq1⟩, Subtype.ext (Subtype.ext ?_)⟩
           rw [← hpEq, topSliceUpperHalf_ge_one H j.1 p hp1']⟩)
      ((continuous_subtype_val.comp (H.hiFlow.continuous.comp
        (((H.continuous_hiTube j.1).comp continuous_subtype_val).subtype_mk
          fun q => (hiTube_mem_hiFlowDom_iff H j.1 q.1).mpr q.2))).subtype_mk _ |>.subtype_mk _)
  let eBlock : ∀ j : S_active, K j ≃ₜ L j := fun j => (eK_blk j).symm.trans (eL_blk j)
  -- Exterior homeomorphism `eOut`: `(⋃ j, U j)ᶜ ≃ₜ (⋃ j, V j)ᶜ` via `collarHiHomeo.symm (m₁, 0) ↔ m₁`!
  have hOut_X : ∀ x : ((⋃ j : S_active, U j)ᶜ : Set X),
      ∃ m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ, x.1.1.1 = (H.hi.collarHiHomeo.symm (m₁, 0)).1 := fun x => by
    rcases x.1.1.2 with hbot | hcol
    · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
      have hge1 : 1 ≤ ‖q.2.1‖ := le_of_not_gt fun hlt =>
        x.1.2 (mem_iUnion₂.mpr ⟨j, hj, H.hiTube j q, ⟨q, hlt, rfl⟩, hqEq⟩)
      have hw2 : ‖q.2.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp q.2.2)
        (le_of_not_gt fun hlt => x.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, H.hiTube j q, ⟨q, ⟨hge1, hlt⟩, rfl⟩, hqEq⟩))
      set m₁ := (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).1
      have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := by
        intro hmem
        rcases mem_iUnion₂.mp hmem with ⟨k, _, ⟨p, hp_lt, hpEq⟩⟩
        have hw_pos : 0 < ‖q.2.1‖ := by linarith
        have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = 2 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one, hw2]
        have hm₁_top := topSliceUpperHalf_of_hiTube_ge_one H j q hge1
        have hkj : k = j := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨p, rfl⟩ ⟨_, hm₁_top.trans hpEq.symm⟩
        subst hkj
        have hpx := injective_topSliceUpperHalf H k (hpEq.trans hm₁_top.symm)
        have : p.1.1 = ‖q.2.1‖ • q.1.1 := congrArg (fun z => z.1.1) hpx
        have hplt : ‖p.1.1‖ < 2 := hp_lt
        rw [this, hx_norm] at hplt; linarith
      exact ⟨m₁, hm₁_out, hqEq.symm.trans (H.hiFlow_collar ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).symm⟩
    · rcases hcol with ⟨m₁, hm₁, hmEq⟩; exact ⟨m₁, hm₁, hmEq.symm⟩
  have hOut_Y : ∀ y : ((⋃ j : S_active, V j)ᶜ : Set Y), y.1.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := fun y hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, p, hp2, hpEq⟩
    have hge1 : 1 ≤ ‖p.1.1‖ := le_of_not_gt fun hlt => by
      rw [topSliceUpperHalf_le_one H j p hlt.le] at hpEq
      let d2 : unitDisk 2 := ⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩
      let qH3 : ModelH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (⟨p.1.1, mem_closedBall_zero_iff.mpr hlt.le⟩, d2)
      have hB : qH3.1 ∈ ModelBelt3 := by
        rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j),
          (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]; exact p.2.2
      have hnotA : qH3.1 ∉ ModelAttach3 := by
        rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j),
          (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
        intro h; exact ne_of_lt hlt (mem_sphere_zero_iff_norm.mp h)
      exact y.1.2 (mem_iUnion₂.mpr ⟨j, hj, ⟨qH3.1, hB⟩, hnotA, hpEq⟩)
    exact y.2 (mem_iUnion.mpr ⟨⟨j, hj⟩, p, ⟨hge1, hp2⟩, hpEq⟩)
  let eOut : ((⋃ j : S_active, U j)ᶜ : Set X) ≃ₜ ((⋃ j : S_active, V j)ᶜ : Set Y) := by
    have hXcol : ∀ x : ((⋃ j : S_active, U j)ᶜ : Set X), x.1.1.1 ∈ H.hi.collarHi := fun x => by
      rcases hOut_X x with ⟨m₁, _, hmEq⟩; exact hmEq ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
    refine
      { toFun := fun x =>
          let m₁ := (H.hi.collarHiHomeo ⟨x.1.1.1, hXcol x⟩).1
          have hm₁_out : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := by
            rcases hOut_X x with ⟨m₁', hm₁', hmEq⟩
            have h1 : (⟨x.1.1.1, hXcol x⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) := Subtype.ext hmEq
            have : m₁ = m₁' := by change (H.hi.collarHiHomeo ⟨x.1.1.1, hXcol x⟩).1 = m₁'; rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
            exact this ▸ hm₁'
          ⟨⟨m₁, fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨j, hj, q, _, hqEq⟩
              exact hm₁_out (mem_iUnion₂.mpr ⟨j, hj, range_hiBelt3_subset_U_top H j ⟨q, hqEq⟩⟩)⟩,
            fun hmem => by
              rcases mem_iUnion.mp hmem with ⟨j, p, ⟨_, hp2⟩, hpEq⟩
              exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, p, hp2, hpEq⟩)⟩
        invFun := fun y =>
          have hy_out : y.1.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := hOut_Y y
          ⟨⟨⟨(H.hi.collarHiHomeo.symm (y.1.1, 0)).1, collarZero_mem_peeledSlice H S_active hy_out⟩, fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨j, hj, _, ⟨q, hq_lt, rfl⟩, hqEq⟩
              obtain ⟨hge1, _⟩ := (botEmb_hiTube_eq_collarZero_iff H j q y.1.1).mp hqEq
              have hqlt : ‖q.2.1‖ < 1 := hq_lt
              linarith⟩,
            fun hmem => by
              rcases mem_iUnion.mp hmem with ⟨j, _, ⟨q, ⟨hge1, hq_lt⟩, rfl⟩, hqEq⟩
              obtain ⟨_, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q y.1.1).mp hqEq
              have hw_pos : 0 < ‖q.2.1‖ := by linarith
              have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
                rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
              have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
              exact hy_out (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)⟩
        left_inv := fun x => by
          apply Subtype.ext; apply Subtype.ext; apply Subtype.ext
          rcases hOut_X x with ⟨m₁', _, hmEq⟩
          have h1 : (⟨x.1.1.1, hXcol x⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) := Subtype.ext hmEq
          change (H.hi.collarHiHomeo.symm ((H.hi.collarHiHomeo ⟨x.1.1.1, hXcol x⟩).1, 0)).1 = x.1.1.1
          rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; exact hmEq.symm
        right_inv := fun y => by
          apply Subtype.ext; apply Subtype.ext
          change (H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm (y.1.1, 0))).1 = y.1.1
          rw [H.hi.collarHiHomeo.apply_symm_apply]
        continuous_toFun :=
          ((continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hXcol))).subtype_mk _).subtype_mk _
        continuous_invFun :=
          ((((isClosedEmbedding_collarZero H).continuous.comp
            (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk _).subtype_mk _).subtype_mk _ }
  have hmaps_UV : ∀ (j : S_active) (x : K j), x.1 ∈ U j ↔ (eBlock j x).1 ∈ V j := fun j x => by
    obtain ⟨_, ⟨q, hge1, rfl⟩, hqEq⟩ := x.2
    have hge1' : 1 ≤ ‖q.2.1‖ := hge1
    have he_val : (eBlock j x).1.1 = (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1'⟩).1 := by
      have hsym : (eK_blk j).symm x = ⟨q, hge1'⟩ := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]; exact Subtype.ext (Subtype.ext (Subtype.ext hqEq.symm))
      change (eL_blk j ((eK_blk j).symm x)).1.1 = _
      rw [hsym]; rfl
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
      (⟨‖q.2.1‖ • q.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; exact mem_closedBall_zero_iff.mp q.2.2)⟩,
       ⟨‖q.2.1‖⁻¹ • q.2.1, by
         change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
           abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩)
    have htop_eq : topSliceUpperHalf H j.1 pj = (eBlock j x).1.1 :=
      (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1').trans he_val.symm
    constructor
    · rintro ⟨_, ⟨q', ⟨_, hq'_lt⟩, rfl⟩, hq'Eq⟩
      have hqq' : q' = q := H.injective_hiTube j.1 (injective_botEmb_upperHalf H (hq'Eq.trans hqEq.symm))
      exact ⟨pj, ⟨by change 1 ≤ ‖‖q.2.1‖ • q.1.1‖; rw [hx_norm]; exact hge1',
        by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm, ← hqq']; exact hq'_lt⟩, htop_eq⟩
    · rintro ⟨p, ⟨_, hp2⟩, hpEq⟩
      have hppj := injective_topSliceUpperHalf H j.1 (hpEq.trans htop_eq.symm)
      have hx_eq : p.1.1 = ‖q.2.1‖ • q.1.1 := congrArg (fun z => z.1.1) hppj
      have hq_lt : ‖q.2.1‖ < 2 := by rw [← hx_norm, ← hx_eq]; exact hp2
      exact ⟨H.hiTube j.1 q, ⟨q, ⟨hge1', hq_lt⟩, rfl⟩, hqEq⟩
  have hagree : ∀ (j : S_active) (x : X) (hxK : x ∈ K j) (hxOut : x ∈ (⋃ k, U k)ᶜ),
      (eBlock j ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1 := fun j x hxK hxOut => by
    have ⟨_, ⟨q, hge1, rfl⟩, hqEq⟩ := hxK
    have hge1' : 1 ≤ ‖q.2.1‖ := hge1
    have he_val : (eBlock j ⟨x, hxK⟩).1.1 = (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1'⟩).1 := by
      have hsym : (eK_blk j).symm ⟨x, hxK⟩ = ⟨q, hge1'⟩ := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]; exact Subtype.ext (Subtype.ext (Subtype.ext hqEq.symm))
      change (eL_blk j ((eK_blk j).symm ⟨x, hxK⟩)).1.1 = _
      rw [hsym]; rfl
    apply Subtype.ext; rw [he_val]
    set m₁ := (H.hiFlow ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1'⟩).1
    have hx_col : x.1.1 = (H.hi.collarHiHomeo.symm (m₁, 0)).1 :=
      hqEq.symm.trans (H.hiFlow_collar ⟨H.hiTube j.1 q, (hiTube_mem_hiFlowDom_iff H j.1 q).mpr hge1'⟩).symm
    have hx_col_mem : x.1.1 ∈ H.hi.collarHi := hx_col ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
    have h1 : (⟨x.1.1, hx_col_mem⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hx_col
    dsimp only [eOut]
    change m₁ = (H.hi.collarHiHomeo ⟨x.1.1, hx_col_mem⟩).1
    rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
  exact blockPasteHomeo K U L V hK_cl hL_cl hU_op hV_op hUK hVL hK_lf hL_lf hK_disj hL_disj
    eOut eBlock hmaps_UV hagree

lemma peeledSliceToM1Part_apply_tube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {j : κ} (hj : j ∈ S_active)
    (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (hge1 : 1 ≤ ‖q.2.1‖)
    (hx : (⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩ :
      UpperHalfPeeledSlice H S_active) ∈
      (Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ) :
    (peeledSliceToM1Part H S_active ⟨⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, hx⟩).1 =
    (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).1 := by
  unfold peeledSliceToM1Part; dsimp only
  have hxK : (⟨⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, hx⟩ :
        ((Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ :
          Set (UpperHalfPeeledSlice H S_active))) ∈
      {x | x.1.1 ∈ H.hi.botEmb '' (H.hiTube j '' {r | 1 ≤ ‖r.2.1‖})} :=
    ⟨H.hiTube j q, ⟨q, hge1, rfl⟩, rfl⟩
  erw [blockPasteHomeo_apply_K (i := ⟨j, hj⟩) hxK]
  dsimp only [Homeomorph.trans_apply]
  have hsym : ∀ (e : ({q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | 1 ≤ ‖q.2.1‖} : Set _) ≃ₜ
        ({x : ((Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ :
            Set (UpperHalfPeeledSlice H S_active)) |
          x.1.1 ∈ H.hi.botEmb '' (H.hiTube j '' {r | 1 ≤ ‖r.2.1‖})} : Set _)),
      e ⟨q, hge1⟩ = ⟨⟨⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, hx⟩, hxK⟩ →
      e.symm ⟨⟨⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, hx⟩, hxK⟩ = ⟨q, hge1⟩ :=
    fun e h => e.injective (by rw [e.apply_symm_apply, h])
  rw [hsym _ rfl]; rfl

lemma peeledSliceToM1Part_apply_collar (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ)
    (hx : (⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩ :
      UpperHalfPeeledSlice H S_active) ∈
      (Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ) :
    (peeledSliceToM1Part H S_active
      ⟨⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩, hx⟩).1 = m₁ := by
  unfold peeledSliceToM1Part; dsimp only
  have hout : (⟨⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩, hx⟩ :
        ((Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {q | ‖q.2.1‖ < 1})))ᶜ :
          Set (UpperHalfPeeledSlice H S_active))) ∈
      (⋃ j : S_active, {x | x.1.1 ∈ H.hi.botEmb '' (H.hiTube j.1 '' {q | 1 ≤ ‖q.2.1‖ ∧ ‖q.2.1‖ < 2})})ᶜ := by
    intro hmem
    rcases mem_iUnion.mp hmem with ⟨j, _, ⟨q, ⟨hge1, hq_lt⟩, rfl⟩, hqEq⟩
    obtain ⟨_, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 q m₁).mp hqEq
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
    have hm₁_top := (topSliceUpperHalf_of_hiTube_ge_one H j.1 q hge1).trans hm₁_fl.symm
    exact hm₁ (mem_iUnion₂.mpr ⟨j.1, j.2, _, by change ‖‖q.2.1‖ • q.1.1‖ < 2; rw [hx_norm]; exact hq_lt, hm₁_top⟩)
  erw [blockPasteHomeo_apply_out hout]
  change (H.hi.collarHiHomeo (H.hi.collarHiHomeo.symm (m₁, 0))).1 = m₁
  rw [H.hi.collarHiHomeo.apply_symm_apply]

end Part4APeeledSliceAndCollar

/-! ## Part 4B — Twisted Peeled Collar, Slid `L5` Embeddings, & Slid Collar Homeomorphism -/

section Part4BSlideHelpers

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

lemma peelCollarL5Homeo_mem_L5Inner_iff
    (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) (t : Set.Icc (0 : ℝ) (1 / 4)) :
    (peelCollarL5Homeo (q, t)).1 ∈ L5Inner ↔ t.1 = 1 / 4 := by
  have hθ : ‖q.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp q.1.2
  have hw2 : ‖q.2.1‖ ≤ 2 := mem_closedBall_zero_iff.mp q.2.2
  have ht0 : 0 ≤ t.1 := t.2.1
  have ht14 : t.1 ≤ 1 / 4 := t.2.2
  change ((peelCollarL5Fun (q, t) ∈ L5) ∧
    (‖(peelCollarL5Fun (q, t)).1‖ ≤ 3 / 4 ∨ 5 / 4 ≤ ‖(peelCollarL5Fun (q, t)).2‖)) ↔ t.1 = 1 / 4
  have hmem : peelCollarL5Fun (q, t) ∈ L5 := (peelCollarL5Fun_mem (q, t)).1
  simp only [hmem, true_and]
  unfold peelCollarL5Fun; dsimp only
  split_ifs with hw1
  · have hn1 : ‖(1 - t.1) • q.1.1‖ = 1 - t.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), hθ, mul_one]
    have hn2 : ‖(1 + t.1) • q.2.1‖ = (1 + t.1) * ‖q.2.1‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith)]
    rw [hn1, hn2]; constructor
    · rintro (h | h)
      · linarith
      · nlinarith [norm_nonneg q.2.1]
    · intro ht; left; linarith
  · push Not at hw1
    have hw_pos : 0 < ‖q.2.1‖ := by linarith
    have hn1 : ‖(‖q.2.1‖ - t.1 * (2 - ‖q.2.1‖)) • q.1.1‖ = ‖q.2.1‖ - t.1 * (2 - ‖q.2.1‖) := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by nlinarith), hθ, mul_one]
    have hn2 : ‖((1 + t.1) / ‖q.2.1‖) • q.2.1‖ = 1 + t.1 := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith) hw_pos), div_mul_cancel₀ _ hw_pos.ne']
    rw [hn1, hn2]; constructor
    · rintro (h | h) <;> nlinarith
    · intro ht; right; linarith

lemma embL5UpperHalf_mem_peeledCollar_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    {j : κ} (hj : j ∈ S_active) (p : L5) :
    embL5UpperHalf H j hs₀0 hs₀1.le p ∈ UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le ↔ p.1 ∈ L5Collar := by
  constructor
  · rintro (hL5 | ⟨⟨m₁, s⟩, ⟨hm₁_out, _, hs4⟩, hcolEq⟩)
    · rcases mem_iUnion₂.mp hL5 with ⟨k, _, q, hqC, hqEq⟩
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_embL5UpperHalf H hs₀0 hs₀1.le hne) ⟨q, rfl⟩ ⟨p, hqEq.symm⟩
      subst hkj
      have hqp := injective_embL5UpperHalf H k hs₀0 hs₀1.le hqEq
      exact hqp ▸ hqC
    · by_cases hH3 : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
      · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le p hH3] at hcolEq
        obtain ⟨_, _, hm₁⟩ := H.hi_inter_collar_H3 j m₁ s _ hcolEq
        exact absurd (mem_iUnion₂.mpr ⟨j, hj, range_hiBelt3_subset_U_top H j ⟨_, hm₁.symm⟩⟩) hm₁_out
      · have hy1 : 1 ≤ ‖p.1.2‖ := by
          rcases p.2.2.2 with h1 | h2
          · by_contra hlt; push Not at hlt; exact hH3 ⟨h1, hlt.le⟩
          · exact h2
        rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le p hy1] at hcolEq
        have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hcolEq)
        let q0 : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
          (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
           ⟨‖p.1.2‖⁻¹ • p.1.2, by
             have hpos : 0 < ‖p.1.2‖ := by linarith
             change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
               abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)
        have hm₁ : m₁ = topSliceUpperHalf H j q0 := congrArg Prod.fst hc
        have hs : s.1 = s₀ * (‖p.1.2‖ - 1) := congrArg (fun z : M₁ × unitInterval => z.2.1) hc
        have hx2 : ‖p.1.1‖ = 2 := le_antisymm p.2.1 (le_of_not_gt fun hlt =>
          hm₁_out (mem_iUnion₂.mpr ⟨j, hj, q0, hlt, hm₁.symm⟩))
        exact ⟨p.2, by linarith, by nlinarith [show s.1 ≤ s₀ / 4 from hs4]⟩
  · intro hpC
    exact Or.inl (mem_biUnion hj ⟨p, hpC, rfl⟩)

/-- **Isotopy-twisted peeled collar homeomorphism**:
`twistCollarHomeo_upperHalf (x, t) = peelCollarHomeo_upperHalf (Φ.homeo (4*t) x, t)`. -/
def twistCollarHomeo_upperHalf (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) :
    (UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ
    UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le :=
  let scale4 : Set.Icc (0 : ℝ) (1 / 4) → unitInterval :=
    fun t => ⟨4 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
  have hscale4_cont : Continuous scale4 :=
    (continuous_const.mul continuous_subtype_val).subtype_mk _
  let tw : (UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)) ≃ₜ
      (UpperHalfPeeledSlice H S_active × Set.Icc (0 : ℝ) (1 / 4)) :=
    { toFun := fun p => (Φ.homeo (scale4 p.2) p.1, p.2)
      invFun := fun p => ((Φ.homeo (scale4 p.2)).symm p.1, p.2)
      left_inv := fun p => Prod.ext ((Φ.homeo (scale4 p.2)).symm_apply_apply p.1) rfl
      right_inv := fun p => Prod.ext ((Φ.homeo (scale4 p.2)).apply_symm_apply p.1) rfl
      continuous_toFun :=
        (Φ.continuous_fwd.comp ((hscale4_cont.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd
      continuous_invFun :=
        (Φ.continuous_bwd.comp ((hscale4_cont.comp continuous_snd).prodMk continuous_fst)).prodMk continuous_snd }
  tw.trans (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1)

lemma twistCollarHomeo_upperHalf_zero (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) (x : UpperHalfPeeledSlice H S_active) :
    (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ (x, ⟨0, le_rfl, by norm_num⟩)).1 = x.1 := by
  unfold twistCollarHomeo_upperHalf; dsimp only [Homeomorph.trans_apply]
  have h0 : (⟨4 * (0 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 0 := Subtype.ext (by norm_num)
  change (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo ⟨4 * (0 : ℝ), by norm_num, by norm_num⟩ x, ⟨0, le_rfl, by norm_num⟩)).1 = x.1
  rw [h0, Φ.homeo_zero]
  exact peelCollarHomeo_upperHalf_zero H S_active hs₀0 hs₀1 x

lemma twistCollarHomeo_upperHalf_quarter (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) (x : UpperHalfPeeledSlice H S_active) :
    (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ (x, ⟨1 / 4, by norm_num, le_rfl⟩)).1 =
    (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo 1 x, ⟨1 / 4, by norm_num, le_rfl⟩)).1 := by
  unfold twistCollarHomeo_upperHalf; dsimp only [Homeomorph.trans_apply]
  have h1 : (⟨4 * (1 / 4 : ℝ), by norm_num, by norm_num⟩ : unitInterval) = 1 := Subtype.ext (by norm_num)
  change (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (Φ.homeo ⟨4 * (1 / 4 : ℝ), by norm_num, by norm_num⟩ x, ⟨1 / 4, by norm_num, le_rfl⟩)).1 = _
  rw [h1]

/-- **Slid `L5` handle-neighborhood embedding `embL5Slide` for an active handle `j ∈ S_active`**:
Uses `twistCollarHomeo_upperHalf` on `L5Collar` (starting at `T_new j`) and `embL5UpperHalf H j`
directly on `L5Inner`! -/
def embL5Slide (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (j : κ) (hj : j ∈ S_active) (p : L5) : W_hi :=
  open Classical in
  if hp : p.1 ∈ L5Collar then
    let qt := peelCollarL5Homeo.symm ⟨p.1, hp⟩
    (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
      (⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩, qt.2)).1
  else
    embL5UpperHalf H j hs₀0 hs₀1.le p

lemma embL5Slide_on_L5Collar (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (j : κ) (hj : j ∈ S_active) (p : L5) (hp : p.1 ∈ L5Collar) :
    let qt := peelCollarL5Homeo.symm ⟨p.1, hp⟩
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p =
      (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
        (⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩, qt.2)).1 := by
  classical
  unfold embL5Slide; rw [dif_pos hp]

lemma embL5Slide_on_L5Inner (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (j : κ) (hj : j ∈ S_active) (p : L5) (hpI : p.1 ∈ L5Inner) :
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p =
      embL5UpperHalf H j hs₀0 hs₀1.le p := by
  classical
  unfold embL5Slide
  split_ifs with hpC
  · set qt := peelCollarL5Homeo.symm ⟨p.1, hpC⟩
    have hpeel : peelCollarL5Homeo qt = ⟨p.1, hpC⟩ := peelCollarL5Homeo.apply_symm_apply ⟨p.1, hpC⟩
    have ht14 : qt.2 = ⟨1 / 4, by norm_num, le_rfl⟩ := by
      apply Subtype.ext
      exact (peelCollarL5Homeo_mem_L5Inner_iff qt.1 qt.2).mp (by rw [hpeel]; exact hpI)
    have hqt : qt = (qt.1, ⟨1 / 4, by norm_num, le_rfl⟩) := Prod.ext rfl ht14
    dsimp only
    rw [ht14, twistCollarHomeo_upperHalf_quarter]
    have hΦ : Φ.homeo 1 ⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩ =
        ⟨H.hi.botEmb (H.hiTube j qt.1), botEmb_hiTube_mem_peeledSlice H S_active hj qt.1⟩ :=
      Subtype.ext (hΦ_tubes j hj qt.1)
    rw [hΦ, peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hj qt.1]
    congr 1; apply Subtype.ext
    change (peelCollarL5Homeo (qt.1, ⟨1 / 4, by norm_num, le_rfl⟩)).1 = p.1
    rw [← hqt, hpeel]
  · rfl

set_option maxHeartbeats 800000 in
lemma embL5Slide_tubeToL5Bot (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) :
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ =
      H.hi.botEmb (T_new j q) := by
  have hpC : (tubeToL5Bot q).1 ∈ L5Collar := by
    rw [← peelCollarL5Homeo_zero q]; exact (peelCollarL5Homeo (q, ⟨0, le_rfl, by norm_num⟩)).2
  rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ hpC]
  set qt := peelCollarL5Homeo.symm ⟨(tubeToL5Bot q).1, hpC⟩
  have hsym : qt = (q, ⟨0, le_rfl, by norm_num⟩) := by
    apply peelCollarL5Homeo.injective; rw [peelCollarL5Homeo.apply_symm_apply]
    exact Subtype.ext (peelCollarL5Homeo_zero q).symm
  have h1 : qt.1 = q := congrArg Prod.fst hsym
  have h2 : qt.2 = ⟨0, le_rfl, by norm_num⟩ := congrArg Prod.snd hsym
  rw [h2, twistCollarHomeo_upperHalf_zero, h1]

lemma continuous_embL5Slide (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (j : κ) (hj : j ∈ S_active) :
    Continuous (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj) := by
  let S1 : Set L5 := {p | p.1 ∈ L5Collar}
  let S2 : Set L5 := {p | p.1 ∈ L5Inner}
  have hcl1 : IsClosed S1 := by
    have hS1 : S1 = {p : L5 | (3 / 4 : ℝ) ≤ ‖p.1.1‖ ∧ ‖p.1.2‖ ≤ (5 / 4 : ℝ)} := by
      ext p; exact ⟨fun h => ⟨h.2.1, h.2.2⟩, fun h => ⟨p.2, h.1, h.2⟩⟩
    rw [hS1]
    exact (isClosed_le continuous_const (continuous_fst.comp continuous_subtype_val).norm).inter
      (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)
  have hcl2 : IsClosed S2 := by
    have hS2 : S2 = {p : L5 | ‖p.1.1‖ ≤ (3 / 4 : ℝ) ∨ (5 / 4 : ℝ) ≤ ‖p.1.2‖} := by
      ext p; exact ⟨fun h => h.2, fun h => ⟨p.2, h⟩⟩
    rw [hS2]
    exact (isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const).union
      (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm)
  have hcov : S1 ∪ S2 = Set.univ := by
    ext p; simp only [S1, S2, L5Collar, L5Inner, mem_union, mem_setOf_eq, mem_univ, iff_true]
    by_cases h1 : 3 / 4 ≤ ‖p.1.1‖
    · by_cases h2 : ‖p.1.2‖ ≤ 5 / 4
      · exact Or.inl ⟨p.2, h1, h2⟩
      · exact Or.inr ⟨p.2, Or.inr (le_of_not_ge h2)⟩
    · exact Or.inr ⟨p.2, Or.inl (le_of_not_ge h1)⟩
  rw [← continuousOn_univ, ← hcov]
  refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
  · rw [continuousOn_iff_continuous_domRestrict]
    have hqt : Continuous (fun p : S1 => peelCollarL5Homeo.symm ⟨p.1.1, p.2⟩) :=
      peelCollarL5Homeo.symm.continuous.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun p => p.2)
    have hcont : Continuous (fun p : S1 =>
        (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
          (⟨H.hi.botEmb (T_new j (peelCollarL5Homeo.symm ⟨p.1.1, p.2⟩).1), hT_slice j hj _⟩,
           (peelCollarL5Homeo.symm ⟨p.1.1, p.2⟩).2)).1) :=
      continuous_subtype_val.comp ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).continuous.comp
        (((H.hi.continuous_botEmb.comp ((hT_cont j).comp (continuous_fst.comp hqt))).subtype_mk _).prodMk
          (continuous_snd.comp hqt)))
    exact hcont.congr fun p => (embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p.1 p.2).symm
  · rw [continuousOn_iff_continuous_domRestrict]
    exact ((continuous_embL5UpperHalf H j hs₀0 hs₀1.le).comp continuous_subtype_val).congr
      fun p => (embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p.1 p.2).symm

lemma embL5Slide_mem_peeledCollar_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (j : κ) (hj : j ∈ S_active) (p : L5) :
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p ∈ UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le ↔
      p.1 ∈ L5Collar := by
  by_cases hpC : p.1 ∈ L5Collar
  · simp only [hpC, iff_true]
    rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p hpC]
    exact (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ _).2
  · simp only [hpC, iff_false]
    have hpI : p.1 ∈ L5Inner := by
      refine ⟨p.2, ?_⟩
      by_cases h1 : ‖p.1.1‖ ≤ 3 / 4
      · exact Or.inl h1
      · right; by_contra hlt; push Not at h1 hlt; exact hpC ⟨p.2, h1.le, hlt.le⟩
    rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p hpI,
      embL5UpperHalf_mem_peeledCollar_iff H S_active hs₀0 hs₀1 hj p]
    exact hpC

lemma injective_embL5Slide (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (j : κ) (hj : j ∈ S_active) :
    Function.Injective (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj) := by
  intro p₁ p₂ hEq
  by_cases h1 : p₁.1 ∈ L5Collar
  · have h2 : p₂.1 ∈ L5Collar :=
      (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₂).mp
        (hEq ▸ (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₁).mpr h1)
    rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p₁ h1,
      embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p₂ h2] at hEq
    have htw := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective (Subtype.ext hEq)
    have hq := hT_inj j (injective_botEmb_upperHalf H (congrArg (fun z => z.1.1) htw))
    have ht := congrArg Prod.snd htw
    have hqt : peelCollarL5Homeo.symm ⟨p₁.1, h1⟩ = peelCollarL5Homeo.symm ⟨p₂.1, h2⟩ := Prod.ext hq ht
    exact Subtype.ext (congrArg (fun z : L5Collar => z.1) (peelCollarL5Homeo.symm.injective hqt))
  · have h2 : p₂.1 ∉ L5Collar := fun h2C => h1
      ((embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₁).mp
        (hEq.symm ▸ (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₂).mpr h2C))
    have h1I : p₁.1 ∈ L5Inner := ⟨p₁.2, by by_cases h : ‖p₁.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact h1 ⟨p₁.2, h.le, h'.le⟩⟩
    have h2I : p₂.1 ∈ L5Inner := ⟨p₂.2, by by_cases h : ‖p₂.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact h2 ⟨p₂.2, h.le, h'.le⟩⟩
    rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₁ h1I,
      embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p₂ h2I] at hEq
    exact injective_embL5UpperHalf H j hs₀0 hs₀1.le hEq

lemma disjoint_embL5Slide (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {j₁ j₂ : κ} (hj₁ : j₁ ∈ S_active) (hj₂ : j₂ ∈ S_active) (hne : j₁ ≠ j₂) :
    Disjoint (Set.range (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j₁ hj₁))
      (Set.range (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j₂ hj₂)) := by
  rw [Set.disjoint_left]
  rintro x ⟨p₁, rfl⟩ ⟨p₂, hEq⟩
  by_cases h1 : p₁.1 ∈ L5Collar
  · have h2 : p₂.1 ∈ L5Collar :=
      (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₂ hj₂ p₂).mp
        (hEq.symm ▸ (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₁ hj₁ p₁).mpr h1)
    rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j₁ hj₁ p₁ h1,
      embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j₂ hj₂ p₂ h2] at hEq
    have htw := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective (Subtype.ext hEq)
    have htm := injective_botEmb_upperHalf H (congrArg (fun z => z.1.1) htw)
    exact Set.disjoint_left.mp (hT_disj hne) ⟨_, rfl⟩ ⟨_, htm⟩
  · have h2 : p₂.1 ∉ L5Collar := fun h2C => h1
      ((embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₁ hj₁ p₁).mp
        (hEq ▸ (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₂ hj₂ p₂).mpr h2C))
    have h1I : p₁.1 ∈ L5Inner := ⟨p₁.2, by by_cases h : ‖p₁.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact h1 ⟨p₁.2, h.le, h'.le⟩⟩
    have h2I : p₂.1 ∈ L5Inner := ⟨p₂.2, by by_cases h : ‖p₂.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact h2 ⟨p₂.2, h.le, h'.le⟩⟩
    rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₁ hj₁ p₁ h1I,
      embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j₂ hj₂ p₂ h2I] at hEq
    exact Set.disjoint_left.mp (disjoint_embL5UpperHalf H hs₀0 hs₀1.le hne) ⟨p₁, rfl⟩ ⟨p₂, hEq⟩

lemma embL5Slide_disjoint_H3_inactive (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {j b : κ} (hj : j ∈ S_active) (hb : b ∉ S_active) :
    Disjoint (Set.range (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj)) (H.hi.H3 b) := by
  have hne : j ≠ b := fun h => hb (h ▸ hj)
  rw [Set.disjoint_left]
  rintro x ⟨p, rfl⟩ hxb
  by_cases hpC : p.1 ∈ L5Collar
  · rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p hpC] at hxb
    set qt := peelCollarL5Homeo.symm ⟨p.1, hpC⟩
    -- Any point of `H.hi.H3 b ∩ UpperHalfPeeledCollar` lies at `t = 0`!
    set z := Φ.homeo ⟨4 * qt.2.1, by linarith [qt.2.2.1], by linarith [qt.2.2.2]⟩
      ⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩
    have hz_eq : (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, qt.2)).1 ∈ H.hi.H3 b := hxb
    have ht0 : qt.2 = ⟨0, le_rfl, by norm_num⟩ := by
      rcases z.2 with hbot | ⟨m₁, hm₁_out, hmEq⟩
      · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r, rfl⟩, hrEq⟩
        have hz' : z = ⟨H.hi.botEmb (H.hiTube k r), botEmb_hiTube_mem_peeledSlice H S_active hk r⟩ := Subtype.ext hrEq.symm
        rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hk r] at hz_eq
        exact absurd hz_eq (Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1.le (fun h : k = b => hb (h ▸ hk))) ⟨_, rfl⟩)
      · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ := Subtype.ext hmEq.symm
        rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁_out] at hz_eq
        have hq : (H.hi.collarHiHomeo.symm (m₁, ⟨s₀ * qt.2.1, _⟩)).1 =
            ((H.hi.h3Chart b).symm (H.hi.h3Chart b ⟨_, hz_eq⟩)).1 :=
          (congrArg Subtype.val ((H.hi.h3Chart b).symm_apply_apply ⟨_, hz_eq⟩)).symm
        obtain ⟨_, hs0', _⟩ := H.hi_inter_collar_H3 b m₁ _ _ hq
        apply Subtype.ext; have : s₀ * qt.2.1 = 0 := congrArg Subtype.val hs0'; nlinarith
    have hbot_in : H.hi.botEmb (T_new j qt.1) ∈ H.hi.H3 b := by
      have h0 := twistCollarHomeo_upperHalf_zero H S_active hs₀0 hs₀1 Φ
        ⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩
      have hxb' : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
          (⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩, qt.2)).1 ∈ H.hi.H3 b := hxb
      rw [ht0, h0] at hxb'; exact hxb'
    have hq : H.hi.botEmb (T_new j qt.1) = ((H.hi.h3Chart b).symm (H.hi.h3Chart b ⟨_, hbot_in⟩)).1 :=
      (congrArg Subtype.val ((H.hi.h3Chart b).symm_apply_apply ⟨_, hbot_in⟩)).symm
    obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 b (T_new j qt.1) _ hq
    rw [H.hiAtt_eq_hiTube b ⟨_, hA⟩, ← hT_inact b hb] at hm
    exact Set.disjoint_left.mp (hT_disj hne) ⟨qt.1, rfl⟩ ⟨_, hm.symm⟩
  · have hpI : p.1 ∈ L5Inner := ⟨p.2, by by_cases h : ‖p.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpC ⟨p.2, h.le, h'.le⟩⟩
    rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j hj p hpI] at hxb
    exact Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1.le hne) ⟨p, rfl⟩ hxb

lemma locallyFinite_embL5Slide (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    LocallyFinite (fun j : S_active => Set.range (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2)) := by
  have h1 : LocallyFinite (fun j : S_active => Set.range (embL5UpperHalf H j.1 hs₀0 hs₀1.le)) :=
    (locallyFinite_embL5UpperHalf H hs₀0 hs₀1.le).comp_injective Subtype.val_injective
  have h2 : LocallyFinite (fun j : S_active =>
      Subtype.val '' ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ) ''
        ((Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (T_new j.1))) ×ˢ Set.univ))) := by
    -- Pull back local finiteness of `H.hi.botEmb '' range (H.hiTube j)` through `Φ.homeo 1` and `twistCollarHomeo_upperHalf.symm`!
    have hlf_hi : LocallyFinite (fun j : S_active =>
        (Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (H.hiTube j.1)) : Set (UpperHalfPeeledSlice H S_active))) :=
      ((locallyFinite_botEmb_hiTube H).comp_injective Subtype.val_injective).preimage_continuous continuous_subtype_val
    have hlf_T : LocallyFinite (fun j : S_active =>
        (Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (T_new j.1)) : Set (UpperHalfPeeledSlice H S_active))) := by
      refine (hlf_hi.preimage_continuous (Φ.homeo 1).continuous).subset fun j z hz => ?_
      rcases hz with ⟨_, ⟨q, rfl⟩, hqEq⟩
      have hz' : z = ⟨H.hi.botEmb (T_new j.1 q), hT_slice j.1 j.2 q⟩ := Subtype.ext hqEq.symm
      change (Φ.homeo 1 z).1 ∈ H.hi.botEmb '' Set.range (H.hiTube j.1); rw [hz', hΦ_tubes j.1 j.2 q]
      exact ⟨H.hiTube j.1 q, ⟨q, rfl⟩, rfl⟩
    have hlf_prod : LocallyFinite (fun j : S_active =>
        ((Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (T_new j.1)) : Set (UpperHalfPeeledSlice H S_active)) ×ˢ
          (Set.univ : Set (Set.Icc (0 : ℝ) (1 / 4))))) :=
      (hlf_T.preimage_continuous continuous_fst).subset fun j _ hx => hx.1
    have hlf_col : LocallyFinite (fun j : S_active =>
        ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ) ''
          ((Subtype.val ⁻¹' (H.hi.botEmb '' Set.range (T_new j.1))) ×ˢ Set.univ))) := by
      refine (hlf_prod.preimage_continuous (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm.continuous).subset fun j => ?_
      rintro y ⟨x, hx, rfl⟩; simpa [Homeomorph.symm_apply_apply] using hx
    intro w
    by_cases hw : w ∈ UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le
    · obtain ⟨O, hOnhds, hOfin⟩ := hlf_col ⟨w, hw⟩
      rw [nhds_induced] at hOnhds
      rcases hOnhds with ⟨G, hGnhds, hGsub⟩
      refine ⟨G, hGnhds, hOfin.subset ?_⟩
      rintro j ⟨y, ⟨z, hz, rfl⟩, hyG⟩
      exact ⟨z, hz, hGsub hyG⟩
    · refine ⟨(UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le)ᶜ,
        (isClosed_peeledCollar H S_active hs₀0 hs₀1.le).isOpen_compl.mem_nhds hw, Set.finite_empty.subset ?_⟩
      rintro j ⟨y, ⟨z, _, rfl⟩, hyc⟩
      exact hyc z.2
  intro w
  obtain ⟨O1, hO1, hf1⟩ := h1 w
  obtain ⟨O2, hO2, hf2⟩ := h2 w
  refine ⟨O1 ∩ O2, Filter.inter_mem hO1 hO2, (hf1.union hf2).subset ?_⟩
  rintro j ⟨x, ⟨p, rfl⟩, hx1, hx2⟩
  by_cases hpC : p.1 ∈ L5Collar
  · right
    rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 p hpC] at hx2
    exact ⟨_, ⟨_, ⟨_, ⟨⟨T_new j.1 _, ⟨_, rfl⟩, rfl⟩, trivial⟩, rfl⟩, rfl⟩, hx2⟩
  · left
    have hpI : p.1 ∈ L5Inner := ⟨p.2, by by_cases h : ‖p.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpC ⟨p.2, h.le, h'.le⟩⟩
    rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.1 j.2 p hpI] at hx1
    exact ⟨_, ⟨p, rfl⟩, hx1⟩

lemma embL5Slide_outer_eq (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {j : κ} (hj : j ∈ S_active) (p : L5) (hx2 : ‖p.1.1‖ = 2) (hy_le : ‖p.1.2‖ ≤ 5 / 4) :
    have hy1 : 1 ≤ ‖p.1.2‖ := by rcases p.2.2.2 with h1 | h2 <;> [linarith; exact h2]
    have hy_pos : 0 < ‖p.1.2‖ := by linarith
    let m₁ : M₁ := topSliceUpperHalf H j
      (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
       ⟨‖p.1.2‖⁻¹ • p.1.2, by
         change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
           abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩)
    have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨k, _, ⟨r, hr_lt, hrEq⟩⟩
      have hkj : k = j := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨r, rfl⟩ ⟨_, hrEq.symm⟩
      subst hkj
      have hrp := injective_topSliceUpperHalf H k hrEq
      have : r.1.1 = p.1.1 := congrArg (fun z => z.1.1) hrp
      have hrlt : ‖r.1.1‖ < 2 := hr_lt
      rw [this] at hrlt; linarith
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p =
      (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
        ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩,
         ⟨‖p.1.2‖ - 1, by linarith, by linarith⟩)).1 := by
  intro hy1 hy_pos m₁ hm₁_out
  have hpC : p.1 ∈ L5Collar := ⟨p.2, by linarith, hy_le⟩
  rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p hpC]
  let θ : unitSphere 3 := ⟨(1 / 2 : ℝ) • p.1.1, by
    change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hx2]; norm_num⟩
  let w : Metric.closedBall (0 : Euc 2) 2 := ⟨(2 / ‖p.1.2‖) • p.1.2, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hy_pos),
      div_mul_cancel₀ _ hy_pos.ne']⟩
  have hw2 : ‖w.1‖ = 2 := by
    change ‖(2 / ‖p.1.2‖) • p.1.2‖ = 2
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by norm_num) hy_pos), div_mul_cancel₀ _ hy_pos.ne']
  let t : Set.Icc (0 : ℝ) (1 / 4) := ⟨‖p.1.2‖ - 1, by linarith, by linarith⟩
  have hpeel : peelCollarL5Homeo ((θ, w), t) = ⟨p.1, hpC⟩ := by
    apply Subtype.ext
    rw [peelCollarL5Homeo_outer θ w hw2 t]
    apply Prod.ext
    · change (2 : ℝ) • ((1 / 2 : ℝ) • p.1.1) = p.1.1; rw [smul_smul]; norm_num
    · change ((1 + (‖p.1.2‖ - 1)) / 2) • ((2 / ‖p.1.2‖) • p.1.2) = p.1.2
      rw [smul_smul, show (1 + (‖p.1.2‖ - 1)) / 2 * (2 / ‖p.1.2‖) = 1 by field_simp [hy_pos.ne']; ring, one_smul]
  have hsym : peelCollarL5Homeo.symm ⟨p.1, hpC⟩ = ((θ, w), t) := by
    apply peelCollarL5Homeo.injective; rw [peelCollarL5Homeo.apply_symm_apply, hpeel]
  rw [hsym]
  apply congrArg (fun z => (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ z).1)
  refine Prod.ext ?_ (Subtype.ext rfl)
  apply (Φ.homeo 1).injective; rw [(Φ.homeo 1).apply_symm_apply]
  apply Subtype.ext
  change (Φ.homeo 1 ⟨H.hi.botEmb (T_new j (θ, w)), hT_slice j hj (θ, w)⟩).1 = _
  rw [hΦ_tubes j hj (θ, w)]
  have hfl : m₁ = (H.hiFlow ⟨H.hiTube j (θ, w), (hiTube_mem_hiFlowDom_iff H j (θ, w)).mpr (by rw [hw2]; norm_num)⟩).1 := by
    dsimp only [m₁]; rw [topSliceUpperHalf_ge_one H j _ (by change 1 ≤ ‖p.1.1‖; linarith)]
    apply congrArg (fun x => (H.hiFlow x).1); apply Subtype.ext; apply congrArg (H.hiTube j)
    apply Prod.ext <;> apply Subtype.ext
    · change ‖p.1.1‖⁻¹ • p.1.1 = (1 / 2 : ℝ) • p.1.1; rw [hx2]; norm_num
    · change ‖p.1.1‖ • (‖p.1.2‖⁻¹ • p.1.2) = (2 / ‖p.1.2‖) • p.1.2
      rw [hx2, smul_smul, div_eq_mul_inv]
  change H.hi.botEmb (H.hiTube j (θ, w)) = (H.hi.collarHiHomeo.symm (m₁, 0)).1
  rw [hfl, H.hiFlow_collar]

end Part4BSlideHelpers

/-! ## Part 4C — Slid Collar Homeomorphism (`slideCollarHomeo`) -/

section Part4CSlideCollar

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Exterior domain in `M₁ × [0, 1]` outside the active handle neighborhoods `U_top H j × [0, s₀)`. -/
def slideCollarOutDom (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) : Set (M₁ × unitInterval) :=
  (⋃ j ∈ S_active, U_top H j ×ˢ Set.Ico 0 ⟨s₀, hs₀0.le, hs₀1.le⟩)ᶜ

/-- Low exterior collar piece (`t ∈ [0, 1/4]`, twisted by `Φ`). -/
def slideCollarLoOut (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) : Set W_hi :=
  Subtype.val '' ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ) ''
    (((Φ.homeo 1).symm '' (Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
      (⋃ j ∈ S_active, U_top H j)ᶜ))) ×ˢ Set.univ))

/-- High exterior collar piece (`s ∈ [s₀/4, 1]`, untouched from `H.hi.collarHi`). -/
def slideCollarHiOut (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) : Set W_hi :=
  (fun q : M₁ × unitInterval => (H.hi.collarHiHomeo.symm q).1) ''
    (slideCollarOutDom H S_active hs₀0 hs₀1 ∩ {q | s₀ / 4 ≤ q.2.1})

/-- Full slid collar subset `slideCollarSet ⊆ W_hi`. -/
def slideCollarSet (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) : Set W_hi :=
  (⋃ j : S_active, embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) ∪
  (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1)

lemma isClosed_slideCollarOutDom (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    IsClosed (slideCollarOutDom H S_active hs₀0 hs₀1) := by
  refine (isOpen_biUnion fun j _ => (isOpen_U_top H j).prod ?_).isClosed_compl
  have heq : Set.Ico (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩ = {s : unitInterval | s.1 < s₀} := by
    ext s; simp only [Set.mem_Ico, Set.mem_setOf_eq, Subtype.mk_le_mk, Subtype.mk_lt_mk]
    exact and_iff_right s.2.1
  rw [heq]; exact isOpen_lt continuous_subtype_val continuous_const

lemma isClosed_slideCollarLoOut (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) :
    IsClosed (slideCollarLoOut H S_active hs₀0 hs₀1 Φ) := by
  have hcl_A : IsClosed ((Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
      (⋃ j ∈ S_active, U_top H j)ᶜ)) : Set (UpperHalfPeeledSlice H S_active)) :=
    (isClosed_collarZero_image H (isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl).preimage continuous_subtype_val
  have hcl_pre : IsClosed (((Φ.homeo 1).symm '' (Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
      (⋃ j ∈ S_active, U_top H j)ᶜ))) ×ˢ (Set.univ : Set (Set.Icc (0 : ℝ) (1 / 4)))) :=
    ((Φ.homeo 1).symm.isClosedMap _ hcl_A).prod isClosed_univ
  have hemb : Topology.IsClosedEmbedding
      (Subtype.val ∘ (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ)) :=
    (isClosed_peeledCollar H S_active hs₀0 hs₀1.le).isClosedEmbedding_subtypeVal.comp
      (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).isClosedEmbedding
  simpa only [slideCollarLoOut, Set.image_comp] using hemb.isClosedMap _ hcl_pre

lemma isClosed_slideCollarHiOut (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1) :
    IsClosed (slideCollarHiOut H S_active hs₀0 hs₀1) :=
  (H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp H.hi.collarHiHomeo.symm.isClosedEmbedding).isClosedMap _
    ((isClosed_slideCollarOutDom H S_active hs₀0 hs₀1).inter
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_snd)))

lemma isClosed_slideCollarSet (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    IsClosed (slideCollarSet H S_active hs₀0 hs₀1 T_new hT_slice Φ) := by
  have h1 : IsClosed (⋃ j : S_active,
      embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) := by
    have hlf : LocallyFinite (fun j : S_active =>
        embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) :=
      (locallyFinite_embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes).subset fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
    refine hlf.isClosed_iUnion fun j => ?_
    have hcomp : IsCompact ({p : L5 | 1 ≤ ‖p.1.2‖} : Set L5) := by
      haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
      exact (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm).isCompact
    exact (hcomp.image (continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_tubes j.1 j.2)).isClosed
  exact h1.union ((isClosed_slideCollarLoOut H S_active hs₀0 hs₀1 Φ).union
    (isClosed_slideCollarHiOut H S_active hs₀0 hs₀1))

/-- Key seam lemma: `slideCollarLoOut ∩ slideCollarHiOut` consists ONLY of `s = s₀ / 4` (`t = 1/4`)! -/
lemma inter_slideCollarLoOut_HiOut (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    {x : UpperHalfPeeledSlice H S_active} {t : Set.Icc (0 : ℝ) (1 / 4)}
    {m₁ : M₁} {s : unitInterval} (hs_ge : s₀ / 4 ≤ s.1)
    (hEq : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ (x, t)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) :
    t.1 = 1 / 4 ∧ s.1 = s₀ / 4 := by
  set z := Φ.homeo ⟨4 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩ x
  have hz_eq : (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, t)).1 =
      (H.hi.collarHiHomeo.symm (m₁, s)).1 := hEq
  rcases z.2 with hbot | ⟨m₁', hm₁'_out, hmEq⟩
  · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
    have hz' : z = ⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩ := Subtype.ext hqEq.symm
    rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hj q] at hz_eq
    set p : L5 := ⟨(peelCollarL5Homeo (q, t)).1, (peelCollarL5Homeo (q, t)).2.1⟩
    by_cases hH3 : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
    · rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le p hH3] at hz_eq
      obtain ⟨_, hs0', _⟩ := H.hi_inter_collar_H3 j m₁ s _ hz_eq.symm
      have : s.1 = 0 := congrArg Subtype.val hs0'; linarith
    · have hy1 : 1 ≤ ‖p.1.2‖ := by
        rcases p.2.2.2 with h1 | h2
        · by_contra hlt; push Not at hlt; exact hH3 ⟨h1, hlt.le⟩
        · exact h2
      rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le p hy1] at hz_eq
      have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hz_eq)
      have hs_eq : s₀ * (‖p.1.2‖ - 1) = s.1 := congrArg (fun u : M₁ × unitInterval => u.2.1) hc
      have hpC : ‖p.1.2‖ ≤ 5 / 4 := (peelCollarL5Homeo (q, t)).2.2.2
      have hny54 : ‖p.1.2‖ = 5 / 4 := by nlinarith
      have hpI : (peelCollarL5Homeo (q, t)).1 ∈ L5Inner := ⟨p.2, Or.inr hny54.ge⟩
      have ht14 : t.1 = 1 / 4 := (peelCollarL5Homeo_mem_L5Inner_iff q t).mp hpI
      exact ⟨ht14, by nlinarith⟩
  · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := Subtype.ext hmEq.symm
    rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at hz_eq
    have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hz_eq)
    have hs_eq : s₀ * t.1 = s.1 := congrArg (fun u : M₁ × unitInterval => u.2.1) hc
    have ht14 : t.1 = 1 / 4 := by nlinarith [t.2.2]
    exact ⟨ht14, by nlinarith⟩

/-- Forward map of `slideCollarOutHomeo`, exposed at top level so evaluation lemmas reduce directly. -/
noncomputable def slideCollarOutFwd (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (q : slideCollarOutDom H S_active hs₀0 hs₀1) :
    ((slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1 : Set W_hi)) :=
  open Classical in
  if hle : q.1.2.1 ≤ s₀ / 4 then
    have hm₁ : q.1.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU⟩
      exact q.2 (mem_iUnion₂.mpr ⟨j, hj, hU, q.1.2.2.1, show q.1.2.1 < s₀ by linarith⟩)
    let x := (Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (q.1.1, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩
    let t : Set.Icc (0 : ℝ) (1 / 4) := ⟨q.1.2.1 / s₀, div_nonneg q.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩
    ⟨(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ (x, t)).1,
      Or.inl ⟨_, ⟨(x, t), ⟨⟨_, ⟨q.1.1, hm₁, rfl⟩, rfl⟩, trivial⟩, rfl⟩, rfl⟩⟩
  else
    ⟨(H.hi.collarHiHomeo.symm q.1).1, Or.inr ⟨q.1, ⟨q.2, le_of_not_ge hle⟩, rfl⟩⟩

set_option maxHeartbeats 800000 in
/-- Exterior homeomorphism `slideCollarOutDom ≃ₜ (slideCollarLoOut ∪ slideCollarHiOut)`. -/
def slideCollarOutHomeo (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) :
    slideCollarOutDom H S_active hs₀0 hs₀1 ≃ₜ
    ((slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1 : Set W_hi)) := by
  open Classical in
  let D := slideCollarOutDom H S_active hs₀0 hs₀1
  let C := slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1
  have hm₁_of_le : ∀ (q : D), q.1.2.1 ≤ s₀ / 4 → q.1.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := fun q hle hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU⟩
    exact q.2 (mem_iUnion₂.mpr ⟨j, hj, hU, q.1.2.2.1, show q.1.2.1 < s₀ by linarith⟩)
  let fwd : D → C := slideCollarOutFwd H S_active hs₀0 hs₀1 Φ
  have hfwd_le : ∀ (q : D) (hle : q.1.2.1 ≤ s₀ / 4),
      (fwd q).1 = (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
        ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (q.1.1, 0)).1, collarZero_mem_peeledSlice H S_active (hm₁_of_le q hle)⟩,
         ⟨q.1.2.1 / s₀, div_nonneg q.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩)).1 := fun q hle => by
    dsimp only [fwd, slideCollarOutFwd]; rw [dite_eq_left hle]
  have hfwd_ge : ∀ (q : D) (hge : s₀ / 4 ≤ q.1.2.1), (fwd q).1 = (H.hi.collarHiHomeo.symm q.1).1 := fun q hge => by
    by_cases hle : q.1.2.1 ≤ s₀ / 4
    · rw [hfwd_le q hle]
      have hseq : q.1.2.1 = s₀ / 4 := le_antisymm hle hge
      have ht14 : (⟨q.1.2.1 / s₀, div_nonneg q.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩ : Set.Icc (0 : ℝ) (1 / 4)) =
          ⟨1 / 4, by norm_num, le_rfl⟩ := by
        apply Subtype.ext; change q.1.2.1 / s₀ = 1 / 4; rw [hseq]; field_simp [hs₀0.ne']
      rw [ht14, twistCollarHomeo_upperHalf_quarter, (Φ.homeo 1).apply_symm_apply,
        peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 (hm₁_of_le q hle)]
      apply congrArg (fun z => (H.hi.collarHiHomeo.symm z).1); refine Prod.ext rfl (Subtype.ext ?_)
      change s₀ * (1 / 4) = q.1.2.1; linarith
    · dsimp only [fwd, slideCollarOutFwd]; rw [dite_eq_right hle]
  have hLo_sub : ∀ y : W_hi, y ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ →
      y ∈ UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le := fun y hy => by
    rcases hy with ⟨z, _, rfl⟩; exact z.2
  have hLo_col : ∀ (y : W_hi) (hy : y ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ),
      (Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩).1).1 ∈ H.hi.collarHi ∧
      (H.hi.collarHiHomeo ⟨(Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩).1).1, by
        have ⟨w, ⟨⟨x, t⟩, ⟨⟨z, ⟨m₁, _, hmEq⟩, hxEq⟩, _⟩, hwEq⟩, hyEq⟩ := hy
        dsimp only at hxEq
        have hsym : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩ = (x, t) := by
          apply (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective
          rw [(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply]
          exact Subtype.ext (hyEq.symm.trans (congrArg Subtype.val hwEq).symm)
        rw [hsym]; dsimp only; rw [← hxEq, (Φ.homeo 1).apply_symm_apply]; exact hmEq ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2⟩).1 ∈
        (⋃ j ∈ S_active, U_top H j)ᶜ := fun y hy => by
    have ⟨w, ⟨⟨x, t⟩, ⟨⟨z, ⟨m₁, hm₁_out, hmEq⟩, hxEq⟩, _⟩, hwEq⟩, hyEq⟩ := hy
    dsimp only at hxEq
    have hsym : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩ = (x, t) := by
      apply (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective
      rw [(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply]
      exact Subtype.ext (hyEq.symm.trans (congrArg Subtype.val hwEq).symm)
    have hcol_mem : (Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩).1).1 ∈
        H.hi.collarHi := by
      rw [hsym]; dsimp only; rw [← hxEq, (Φ.homeo 1).apply_symm_apply]; exact hmEq ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
    refine ⟨hcol_mem, ?_⟩
    have h1 : (Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩).1).1 =
        (H.hi.collarHiHomeo.symm (m₁, 0)).1 := by
      rw [hsym]; dsimp only; rw [← hxEq, (Φ.homeo 1).apply_symm_apply]; exact hmEq.symm
    have h2 : (⟨(Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y, hLo_sub y hy⟩).1).1, hcol_mem⟩ :
        H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext h1
    rw [h2, H.hi.collarHiHomeo.apply_symm_apply]; exact hm₁_out
  have hHi_sub : ∀ y : W_hi, y ∈ slideCollarHiOut H S_active hs₀0 hs₀1 → y ∈ H.hi.collarHi := fun y hy => by
    rcases hy with ⟨q, _, rfl⟩; exact (H.hi.collarHiHomeo.symm q).2
  let bwd : C → D := fun y =>
    if hlo : y.1 ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ then
      let xt := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1, hLo_sub y.1 hlo⟩
      let m₁ := (H.hi.collarHiHomeo ⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩).1
      let s : unitInterval := ⟨s₀ * xt.2.1, mul_nonneg hs₀0.le xt.2.2.1, by nlinarith [xt.2.2.2]⟩
      ⟨(m₁, s), fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU, _⟩
        exact (hLo_col y.1 hlo).2 (mem_iUnion₂.mpr ⟨j, hj, hU⟩)⟩
    else
      have hhi : y.1 ∈ slideCollarHiOut H S_active hs₀0 hs₀1 := y.2.resolve_left hlo
      ⟨H.hi.collarHiHomeo ⟨y.1, hHi_sub y.1 hhi⟩, by
        have ⟨q, ⟨hqD, _⟩, hqEq⟩ := hhi
        have h1 : (⟨y.1, hHi_sub y.1 hhi⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm q := Subtype.ext hqEq.symm
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; exact hqD⟩
  have hbwd_lo : ∀ (y : C) (hlo : y.1 ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ),
      let xt := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1, hLo_sub y.1 hlo⟩
      (bwd y).1 = ((H.hi.collarHiHomeo ⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩).1,
        ⟨s₀ * xt.2.1, mul_nonneg hs₀0.le xt.2.2.1, by nlinarith [xt.2.2.2]⟩) := fun y hlo => by
    dsimp only [bwd]; rw [dif_pos hlo]
  have hbwd_hi : ∀ (y : C) (hhi : y.1 ∈ slideCollarHiOut H S_active hs₀0 hs₀1),
      (bwd y).1 = H.hi.collarHiHomeo ⟨y.1, hHi_sub y.1 hhi⟩ := fun y hhi => by
    dsimp only [bwd]; split_ifs with hlo
    · rcases hhi with ⟨⟨m₁, s⟩, ⟨hdom_ms, hs_ge⟩, hcolEq⟩
      set xt := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1, hLo_sub y.1 hlo⟩
      have htw : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ xt).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 :=
        (congrArg Subtype.val ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply _)).trans hcolEq.symm
      obtain ⟨ht14, hs4⟩ := inter_slideCollarLoOut_HiOut H S_active hs₀0 hs₀1 Φ hs_ge htw
      have hxt : xt = (xt.1, ⟨1 / 4, by norm_num, le_rfl⟩) := Prod.ext rfl (Subtype.ext ht14)
      rw [hxt, twistCollarHomeo_upperHalf_quarter] at htw
      -- Obtain `m₁'` such that `(Φ.homeo 1 xt.1).1 = collarHiHomeo.symm (m₁', 0)`:
      have ⟨w₀, ⟨⟨x₀, t₀⟩, ⟨⟨z₀, ⟨m₁', hm₁'_out, hmEq⟩, hx₀Eq⟩, _⟩, hw₀Eq⟩, hyEq⟩ := hlo
      dsimp only at hx₀Eq
      have hxt_eq : xt = (x₀, t₀) := by
        apply (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective
        rw [(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply]
        exact Subtype.ext (hyEq.symm.trans (congrArg Subtype.val hw₀Eq).symm)
      have hΦz : Φ.homeo 1 xt.1 = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := by
        rw [hxt_eq]; dsimp only; rw [← hx₀Eq, (Φ.homeo 1).apply_symm_apply]; exact Subtype.ext hmEq.symm
      rw [hΦz, peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at htw
      have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext htw)
      have hm_eq : m₁' = m₁ := congrArg Prod.fst hc
      have hcol_y : H.hi.collarHiHomeo ⟨y.1, hHi_sub y.1 ⟨(m₁, s), ⟨hdom_ms, hs_ge⟩, hcolEq⟩⟩ = (m₁, s) := by
        have h1 : (⟨y.1, hHi_sub y.1 ⟨(m₁, s), ⟨hdom_ms, hs_ge⟩, hcolEq⟩⟩ : H.hi.collarHi) =
            H.hi.collarHiHomeo.symm (m₁, s) := Subtype.ext hcolEq.symm
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
      rw [hcol_y]; apply Prod.ext
      · have h1 : (⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) :=
          Subtype.ext (congrArg (fun z : UpperHalfPeeledSlice H S_active => z.1) hΦz)
        change (H.hi.collarHiHomeo ⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩).1 = m₁
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply, hm_eq]
      · apply Subtype.ext; change s₀ * xt.2.1 = s.1
        have hxt2 : xt.2.1 = 1 / 4 := congrArg (fun p => p.2.1) hxt
        have hs4' : s.1 = s₀ / 4 := hs4
        rw [hxt2, hs4']; ring
    · rfl
  have hleft : Function.LeftInverse bwd fwd := fun q => by
    apply Subtype.ext
    by_cases hle : q.1.2.1 ≤ s₀ / 4
    · have hlo : (fwd q).1 ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ := by
        rw [hfwd_le q hle]
        exact ⟨_, ⟨_, ⟨⟨_, ⟨q.1.1, hm₁_of_le q hle, rfl⟩, rfl⟩, trivial⟩, rfl⟩, rfl⟩
      rw [hbwd_lo (fwd q) hlo]
      have hsym : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨(fwd q).1, hLo_sub _ hlo⟩ =
          ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (q.1.1, 0)).1, collarZero_mem_peeledSlice H S_active (hm₁_of_le q hle)⟩,
           ⟨q.1.2.1 / s₀, div_nonneg q.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩) := by
        apply (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective
        rw [(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply]
        exact Subtype.ext (hfwd_le q hle)
      apply Prod.ext
      · have h1 : (⟨(Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨(fwd q).1, hLo_sub _ hlo⟩).1).1,
            (hLo_col _ hlo).1⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (q.1.1, 0) := by
          apply Subtype.ext
          change (Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨(fwd q).1, hLo_sub _ hlo⟩).1).1 = _
          rw [hsym]; dsimp only; rw [(Φ.homeo 1).apply_symm_apply]
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
      · apply Subtype.ext; change s₀ * ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨(fwd q).1, hLo_sub _ hlo⟩).2.1 = q.1.2.1
        rw [hsym]; dsimp only; exact mul_div_cancel₀ q.1.2.1 hs₀0.ne'
    · have hge : s₀ / 4 ≤ q.1.2.1 := le_of_not_ge hle
      have hhi : (fwd q).1 ∈ slideCollarHiOut H S_active hs₀0 hs₀1 := by
        rw [hfwd_ge q hge]; exact ⟨q.1, ⟨q.2, hge⟩, rfl⟩
      rw [hbwd_hi (fwd q) hhi]
      have h1 : (⟨(fwd q).1, hHi_sub _ hhi⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm q.1 := Subtype.ext (hfwd_ge q hge)
      rw [h1, H.hi.collarHiHomeo.apply_symm_apply]
  have hright : Function.RightInverse bwd fwd := fun y => by
    apply Subtype.ext
    rcases y.2 with hlo | hhi
    · have hle : (bwd y).1.2.1 ≤ s₀ / 4 := by
        rw [hbwd_lo y hlo]; dsimp only
        nlinarith [((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1, hLo_sub y.1 hlo⟩).2.2.2]
      rw [hfwd_le (bwd y) hle]
      set xt := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1, hLo_sub y.1 hlo⟩
      have hval : (bwd y).1 = ((H.hi.collarHiHomeo ⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩).1,
          ⟨s₀ * xt.2.1, mul_nonneg hs₀0.le xt.2.2.1, by nlinarith [xt.2.2.2]⟩) := hbwd_lo y hlo
      have hm₁_eq : (bwd y).1.1 = (H.hi.collarHiHomeo ⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩).1 := by
        rw [hval]
      have hs_eq : (bwd y).1.2.1 = s₀ * xt.2.1 := congrArg (fun p : M₁ × unitInterval => p.2.1) hval
      have hΦ_eq : (H.hi.collarHiHomeo.symm ((bwd y).1.1, 0)).1 = (Φ.homeo 1 xt.1).1 := by
        have ⟨w₀, ⟨⟨x₀, t₀⟩, ⟨⟨z₀, ⟨m₁', _, hmEq⟩, hx₀Eq⟩, _⟩, hw₀Eq⟩, hyEq⟩ := hlo
        dsimp only at hx₀Eq
        have hxt_eq : xt = (x₀, t₀) := by
          apply (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective
          rw [(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply]
          exact Subtype.ext (hyEq.symm.trans (congrArg Subtype.val hw₀Eq).symm)
        have hz_eq : (Φ.homeo 1 xt.1).1 = (H.hi.collarHiHomeo.symm (m₁', 0)).1 := by
          rw [hxt_eq]; dsimp only; rw [← hx₀Eq, (Φ.homeo 1).apply_symm_apply]; exact hmEq.symm
        have h1 : (⟨(Φ.homeo 1 xt.1).1, (hLo_col y.1 hlo).1⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁', 0) :=
          Subtype.ext hz_eq
        rw [hm₁_eq, h1, H.hi.collarHiHomeo.apply_symm_apply, hz_eq]
      have hmem_slice : (H.hi.collarHiHomeo.symm ((bwd y).1.1, 0)).1 ∈ UpperHalfPeeledSlice H S_active := by
        rw [hΦ_eq]; exact (Φ.homeo 1 xt.1).2
      have hdiv_mem : (bwd y).1.2.1 / s₀ ∈ Set.Icc (0 : ℝ) (1 / 4) :=
        ⟨div_nonneg (bwd y).1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩
      have hprod : ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm ((bwd y).1.1, 0)).1, hmem_slice⟩,
          ⟨(bwd y).1.2.1 / s₀, hdiv_mem⟩) = xt := by
        apply Prod.ext
        · apply (Φ.homeo 1).injective; rw [(Φ.homeo 1).apply_symm_apply]; exact Subtype.ext hΦ_eq
        · apply Subtype.ext; change (bwd y).1.2.1 / s₀ = xt.2.1
          rw [hs_eq]; exact mul_div_cancel_left₀ xt.2.1 hs₀0.ne'
      exact (congrArg (fun z => (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ z).1) hprod).trans
        (congrArg Subtype.val ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply ⟨y.1, hLo_sub y.1 hlo⟩))
    · have hge : s₀ / 4 ≤ (bwd y).1.2.1 := by
        rw [hbwd_hi y hhi]
        have hhi_save := hhi
        rcases hhi with ⟨q, ⟨_, hq_ge⟩, hqEq⟩
        have h1 : (⟨y.1, hHi_sub y.1 hhi_save⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm q := Subtype.ext hqEq.symm
        rw [h1, H.hi.collarHiHomeo.apply_symm_apply]; exact hq_ge
      rw [hfwd_ge (bwd y) hge, hbwd_hi y hhi]
      exact congrArg Subtype.val (H.hi.collarHiHomeo.symm_apply_apply ⟨y.1, hHi_sub y.1 hhi⟩)
  have hcont_fwd : Continuous fwd := by
    let D1 : Set D := {q | q.1.2.1 ≤ s₀ / 4}
    let D2 : Set D := {q | s₀ / 4 ≤ q.1.2.1}
    have hcl1 : IsClosed D1 := isClosed_le (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val)) continuous_const
    have hcl2 : IsClosed D2 := isClosed_le continuous_const (continuous_subtype_val.comp (continuous_snd.comp continuous_subtype_val))
    have hcov : D1 ∪ D2 = Set.univ := by ext q; simp [D1, D2]; exact le_total _ _
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun q : D1 =>
          (⟨(twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
            ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (q.1.1.1, 0)).1, collarZero_mem_peeledSlice H S_active (hm₁_of_le q.1 q.2)⟩,
             ⟨q.1.1.2.1 / s₀, div_nonneg q.1.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith [show q.1.1.2.1 ≤ s₀ / 4 from q.2])⟩)).1,
            (hfwd_le q.1 q.2 ▸ (fwd q.1).2)⟩ : C)) :=
        (continuous_subtype_val.comp ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).continuous.comp
          (((Φ.homeo 1).symm.continuous.comp
            (((isClosedEmbedding_collarZero H).continuous.comp
              (continuous_fst.comp (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _)).prodMk
            (((continuous_subtype_val.comp (continuous_snd.comp (continuous_subtype_val.comp continuous_subtype_val))).div_const s₀).subtype_mk _)))).subtype_mk _
      exact hcont.congr fun q => Subtype.ext (hfwd_le q.1 q.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun q : D2 => (⟨(H.hi.collarHiHomeo.symm q.1.1).1, hfwd_ge q.1 q.2 ▸ (fwd q.1).2⟩ : C)) :=
        (continuous_subtype_val.comp (H.hi.collarHiHomeo.symm.continuous.comp
          (continuous_subtype_val.comp continuous_subtype_val))).subtype_mk _
      exact hcont.congr fun q => Subtype.ext (hfwd_ge q.1 q.2).symm
  have hcont_bwd : Continuous bwd := by
    let C1 : Set C := {y | y.1 ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ}
    let C2 : Set C := {y | y.1 ∈ slideCollarHiOut H S_active hs₀0 hs₀1}
    have hcl1 : IsClosed C1 := (isClosed_slideCollarLoOut H S_active hs₀0 hs₀1 Φ).preimage continuous_subtype_val
    have hcl2 : IsClosed C2 := (isClosed_slideCollarHiOut H S_active hs₀0 hs₀1).preimage continuous_subtype_val
    have hcov : C1 ∪ C2 = Set.univ := by ext y; simp only [C1, C2, mem_union, mem_setOf_eq, mem_univ, iff_true]; exact y.2
    rw [← continuousOn_univ, ← hcov]
    refine ContinuousOn.union_of_isClosed ?_ ?_ hcl1 hcl2
    · rw [continuousOn_iff_continuous_domRestrict]
      have hxt : Continuous (fun y : C1 =>
          (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1.1, hLo_sub y.1.1 y.2⟩) :=
        (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => hLo_sub y.1.1 y.2)
      have hcont : Continuous (fun y : C1 =>
          (⟨((H.hi.collarHiHomeo ⟨(Φ.homeo 1 ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1.1, hLo_sub y.1.1 y.2⟩).1).1,
              (hLo_col y.1.1 y.2).1⟩).1,
            ⟨s₀ * ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1.1, hLo_sub y.1.1 y.2⟩).2.1,
              mul_nonneg hs₀0.le ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1.1, hLo_sub y.1.1 y.2⟩).2.2.1,
              by nlinarith [((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨y.1.1, hLo_sub y.1.1 y.2⟩).2.2.2]⟩),
            (hbwd_lo y.1 y.2 ▸ (bwd y.1).2)⟩ : D)) :=
        ((continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
            ((continuous_subtype_val.comp ((Φ.homeo 1).continuous.comp (continuous_fst.comp hxt))).subtype_mk
              fun y => (hLo_col y.1.1 y.2).1))).prodMk
          ((continuous_const.mul (continuous_subtype_val.comp (continuous_snd.comp hxt))).subtype_mk _)).subtype_mk _
      exact hcont.congr fun y => Subtype.ext (hbwd_lo y.1 y.2).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have hcont : Continuous (fun y : C2 => (⟨H.hi.collarHiHomeo ⟨y.1.1, hHi_sub y.1.1 y.2⟩, hbwd_hi y.1 y.2 ▸ (bwd y.1).2⟩ : D)) :=
        (H.hi.collarHiHomeo.continuous.comp
          ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk fun y => hHi_sub y.1.1 y.2)).subtype_mk _
      exact hcont.congr fun y => Subtype.ext (hbwd_hi y.1 y.2).symm
  exact
    { toFun := fwd
      invFun := bwd
      left_inv := hleft
      right_inv := hright
      continuous_toFun := hcont_fwd
      continuous_invFun := hcont_bwd }

lemma slideCollarOutHomeo_apply_le (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (q : slideCollarOutDom H S_active hs₀0 hs₀1) (hle : q.1.2.1 ≤ s₀ / 4)
    (hm₁ : q.1.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ) :
    (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ q).1 =
    (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
      ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (q.1.1, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩,
       ⟨q.1.2.1 / s₀, div_nonneg q.1.2.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩)).1 := by
  change (slideCollarOutFwd H S_active hs₀0 hs₀1 Φ q).1 = _
  unfold slideCollarOutFwd
  rw [dite_eq_left hle]

lemma slideCollarOutHomeo_apply_gt (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (q : slideCollarOutDom H S_active hs₀0 hs₀1) (hgt : ¬(q.1.2.1 ≤ s₀ / 4)) :
    (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ q).1 = (H.hi.collarHiHomeo.symm q.1).1 := by
  change (slideCollarOutFwd H S_active hs₀0 hs₀1 Φ q).1 = _
  unfold slideCollarOutFwd
  rw [dite_eq_right hgt]

set_option maxHeartbeats 800000 in
/-- **Full Slid Collar Homeomorphism `(M₁ × [0, 1]) ≃ₜ slideCollarSet`** via `blockPasteHomeo`! -/
def slideCollarHomeo (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    (M₁ × unitInterval) ≃ₜ slideCollarSet H S_active hs₀0 hs₀1 T_new hT_slice Φ := by
  let Y := slideCollarSet H S_active hs₀0 hs₀1 T_new hT_slice Φ
  let K : S_active → Set (M₁ × unitInterval) := fun j =>
    Set.range (topSliceUpperHalf H j.1) ×ˢ Set.Icc 0 ⟨s₀, hs₀0.le, hs₀1.le⟩
  let U : S_active → Set (M₁ × unitInterval) := fun j =>
    U_top H j.1 ×ˢ Set.Ico 0 ⟨s₀, hs₀0.le, hs₀1.le⟩
  let L : S_active → Set Y := fun j =>
    Subtype.val ⁻¹' (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 '' {p : L5 | 1 ≤ ‖p.1.2‖})
  let V : S_active → Set Y := fun j =>
    Subtype.val ⁻¹' (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 ''
      {p : L5 | 1 ≤ ‖p.1.2‖ ∧ ‖p.1.1‖ < 2 ∧ ‖p.1.2‖ < 2})
  have hK_cl : ∀ j : S_active, IsClosed (K j) := fun j => by
    haveI : CompactSpace (Metric.closedBall (0 : Euc 3) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 2)
    haveI : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    exact (isCompact_range (continuous_topSliceUpperHalf H j.1)).isClosed.prod isClosed_Icc
  have hL_cl : ∀ j : S_active, IsClosed (L j) := fun j => by
    have hcomp : IsCompact ({p : L5 | 1 ≤ ‖p.1.2‖} : Set L5) := by
      haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
      exact (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm).isCompact
    exact ((hcomp.image (continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_tubes j.1 j.2)).isClosed).preimage
      continuous_subtype_val
  have hU_op : ∀ j : S_active, IsOpen (U j) := fun j => by
    refine (isOpen_U_top H j.1).prod ?_
    have heq : Set.Ico (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩ = {s : unitInterval | s.1 < s₀} := by
      ext s; simp only [Set.mem_Ico, Set.mem_setOf_eq, Subtype.mk_le_mk, Subtype.mk_lt_mk]
      exact and_iff_right s.2.1
    rw [heq]; exact isOpen_lt continuous_subtype_val continuous_const
  -- Key helper: `embL5Slide j p ∈ (slideCollarLoOut ∪ slideCollarHiOut)` forces `‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2`!
  have hdisj_V_out : ∀ (j : S_active) (p : L5),
      1 ≤ ‖p.1.2‖ → ‖p.1.1‖ < 2 → ‖p.1.2‖ < 2 →
      embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 p ∉
        (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1) := by
    intro j p hy1 hx2 hy2 hmem
    rcases hmem with hlo | hhi
    · have hpC : p.1 ∈ L5Collar :=
        (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.1 j.2 p).mp
          (by rcases hlo with ⟨z, _, hzEq⟩; exact hzEq ▸ z.2)
      rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 p hpC] at hlo
      rcases hlo with ⟨_, ⟨⟨x₀, t₀⟩, ⟨⟨z₀, ⟨m₁, hm₁_out, hmEq⟩, rfl⟩, _⟩, rfl⟩, hEq⟩
      have htw := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective (Subtype.ext hEq)
      set qt := peelCollarL5Homeo.symm ⟨p.1, hpC⟩
      have hx_eq : (⟨H.hi.botEmb (T_new j.1 qt.1), hT_slice j.1 j.2 qt.1⟩ : UpperHalfPeeledSlice H S_active) =
          (Φ.homeo 1).symm z₀ := (congrArg Prod.fst htw).symm
      have hΦ_eq := congrArg (fun u => (Φ.homeo 1 u).1) hx_eq
      rw [hΦ_tubes j.1 j.2 qt.1, (Φ.homeo 1).apply_symm_apply, ← hmEq] at hΦ_eq
      obtain ⟨hge1, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j.1 qt.1 m₁).mp hΦ_eq
      have hqt_lt : ‖qt.1.2.1‖ < 2 := by
        have hpeel : peelCollarL5Homeo qt = ⟨p.1, hpC⟩ := peelCollarL5Homeo.apply_symm_apply ⟨p.1, hpC⟩
        have hpx : ‖(peelCollarL5Fun qt).1‖ < 2 := by
          change ‖(peelCollarL5Homeo qt).1.1‖ < 2; rw [hpeel]; exact hx2
        unfold peelCollarL5Fun at hpx; dsimp only at hpx; split_ifs at hpx with hw1
        · linarith
        · push Not at hw1
          have hc : 0 < ‖qt.1.2.1‖ - qt.2.1 * (2 - ‖qt.1.2.1‖) := by
            nlinarith [mem_closedBall_zero_iff.mp qt.1.2.2, qt.2.2.1, qt.2.2.2]
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp qt.1.1.2, mul_one] at hpx
          nlinarith [qt.2.2.1]
      have hw_pos : 0 < ‖qt.1.2.1‖ := by linarith
      have hx_norm : ‖‖qt.1.2.1‖ • qt.1.1.1‖ = ‖qt.1.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp qt.1.1.2, mul_one]
      let xj : Metric.closedBall (0 : Euc 3) 2 := ⟨‖qt.1.2.1‖ • qt.1.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; linarith)⟩
      let uj : unitSphere 2 := ⟨‖qt.1.2.1‖⁻¹ • qt.1.2.1, by
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩
      have hm₁_top : topSliceUpperHalf H j.1 (xj, uj) = m₁ := by
        rw [hm₁_fl, topSliceUpperHalf_ge_one H j.1 (xj, uj) (by rw [hx_norm]; exact hge1)]
        apply congrArg (fun z => (H.hiFlow z).1); apply Subtype.ext; apply congrArg (H.hiTube j.1); apply Prod.ext <;> apply Subtype.ext
        · change ‖‖qt.1.2.1‖ • qt.1.1.1‖⁻¹ • (‖qt.1.2.1‖ • qt.1.1.1) = qt.1.1.1
          rw [hx_norm, smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
        · change ‖‖qt.1.2.1‖ • qt.1.1.1‖ • (‖qt.1.2.1‖⁻¹ • qt.1.2.1) = qt.1.2.1
          rw [hx_norm, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      exact hm₁_out (mem_iUnion₂.mpr ⟨j.1, j.2, (xj, uj), by change ‖‖qt.1.2.1‖ • qt.1.1.1‖ < 2; rw [hx_norm]; exact hqt_lt, hm₁_top⟩)
    · rcases hhi with ⟨⟨m₁, s⟩, ⟨hqD, hs_ge⟩, hcolEq⟩
      have hpI : p.1 ∈ L5Inner := by
        by_cases hpC : p.1 ∈ L5Collar
        · rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 p hpC] at hcolEq
          obtain ⟨ht14, _⟩ := inter_slideCollarLoOut_HiOut H S_active hs₀0 hs₀1 Φ hs_ge hcolEq.symm
          have hpeel : peelCollarL5Homeo (peelCollarL5Homeo.symm ⟨p.1, hpC⟩) = ⟨p.1, hpC⟩ :=
            peelCollarL5Homeo.apply_symm_apply _
          have := (peelCollarL5Homeo_mem_L5Inner_iff
            (peelCollarL5Homeo.symm ⟨p.1, hpC⟩).1 (peelCollarL5Homeo.symm ⟨p.1, hpC⟩).2).mpr ht14
          rwa [hpeel] at this
        · exact ⟨p.2, by by_cases h : ‖p.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpC ⟨p.2, h.le, h'.le⟩⟩
      rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.1 j.2 p hpI,
        embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le p hy1] at hcolEq
      have hc := H.hi.collarHiHomeo.symm.injective (Subtype.ext hcolEq)
      let q0 : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
         ⟨‖p.1.2‖⁻¹ • p.1.2, by
           have hpos : 0 < ‖p.1.2‖ := by linarith
           change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
             abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩)
      have hm₁_eq : m₁ = topSliceUpperHalf H j.1 q0 := congrArg Prod.fst hc
      have hs_eq : s.1 = s₀ * (‖p.1.2‖ - 1) := congrArg (fun u : M₁ × unitInterval => u.2.1) hc
      exact hqD (mem_iUnion₂.mpr ⟨j.1, j.2, ⟨q0, hx2, hm₁_eq.symm⟩, s.2.1, by change s.1 < s₀; nlinarith⟩)
  -- Helper: any `p ∈ L5` with `1 ≤ ‖p.1.2‖` and `(‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2)` maps into `slideCollarLoOut ∪ slideCollarHiOut`!
  have hbdry_in_out : ∀ (j : S_active) (p : L5),
      1 ≤ ‖p.1.2‖ → (‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2) →
      embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 p ∈
        (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1) := by
    intro j p hy1 hbdry
    by_cases hy54 : ‖p.1.2‖ ≤ 5 / 4
    · have hx2 : ‖p.1.1‖ = 2 := hbdry.resolve_right (by linarith)
      left
      rw [embL5Slide_outer_eq H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.2 p hx2 hy54]
      have hy_pos : 0 < ‖p.1.2‖ := by linarith
      let m₁ := topSliceUpperHalf H j.1 (⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩,
        ⟨‖p.1.2‖⁻¹ • p.1.2, by
          change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
            abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩)
      have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, _, r, hr_lt, hrEq⟩
        have hkj : k = j.1 := by
          by_contra hne
          exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨r, rfl⟩ ⟨_, hrEq.symm⟩
        subst hkj
        have hrp := injective_topSliceUpperHalf H j.1 hrEq
        have hr1 : r.1.1 = p.1.1 := congrArg (fun z => z.1.1) hrp
        have hrlt : ‖r.1.1‖ < 2 := hr_lt
        rw [hr1] at hrlt; linarith
      exact ⟨_, ⟨_, ⟨⟨_, ⟨m₁, hm₁_out, rfl⟩, rfl⟩, trivial⟩, rfl⟩, rfl⟩
    · push Not at hy54
      have hpI : p.1 ∈ L5Inner := ⟨p.2, Or.inr hy54.le⟩
      right
      rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.1 j.2 p hpI,
        embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le p hy1]
      set x : Metric.closedBall (0 : Euc 3) 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩
      set u : unitSphere 2 := ⟨‖p.1.2‖⁻¹ • p.1.2, by
        have hpos : 0 < ‖p.1.2‖ := by linarith
        change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
          abs_of_pos hpos, inv_mul_cancel₀ hpos.ne']⟩
      set s : unitInterval := ⟨s₀ * (‖p.1.2‖ - 1), mul_nonneg hs₀0.le (by linarith), by nlinarith [p.2.2.1]⟩
      refine ⟨(topSliceUpperHalf H j.1 (x, u), s), ⟨fun hmem => ?_, by change s₀ / 4 ≤ s₀ * (‖p.1.2‖ - 1); nlinarith⟩, rfl⟩
      rcases mem_iUnion₂.mp hmem with ⟨k, _, ⟨⟨q, hq2, hqEq⟩, _, hs_lt⟩⟩
      have hkj : k = j.1 := by
        by_contra hne
        exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨q, rfl⟩ ⟨(x, u), hqEq.symm⟩
      subst hkj
      have hqx := injective_topSliceUpperHalf H j.1 hqEq
      have hx_eq : q.1.1 = p.1.1 := congrArg (fun z => z.1.1) hqx
      rcases hbdry with hx2 | hy2
      · change ‖q.1.1‖ < 2 at hq2; rw [hx_eq] at hq2; linarith
      · change s₀ * (‖p.1.2‖ - 1) < s₀ at hs_lt; nlinarith
  have hV_op : ∀ j : S_active, IsOpen (V j) := fun j => by
    let Cj : Set W_hi :=
      (⋃ k : {k : S_active // k ≠ j},
        embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ k.1.1 k.1.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) ∪
      (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1)
    have hCj_cl : IsClosed Cj := by
      have h1 : IsClosed (⋃ k : {k : S_active // k ≠ j},
          embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ k.1.1 k.1.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) := by
        have hlf : LocallyFinite (fun k : {k : S_active // k ≠ j} =>
            embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ k.1.1 k.1.2 '' {p : L5 | 1 ≤ ‖p.1.2‖}) :=
          ((locallyFinite_embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes).comp_injective
            Subtype.val_injective).subset fun _ _ ⟨p, _, hp⟩ => ⟨p, hp⟩
        refine hlf.isClosed_iUnion fun k => ?_
        have hcomp : IsCompact ({p : L5 | 1 ≤ ‖p.1.2‖} : Set L5) := by
          haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
          exact (isClosed_le continuous_const (continuous_snd.comp continuous_subtype_val).norm).isCompact
        exact (hcomp.image (continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_tubes k.1.1 k.1.2)).isClosed
      exact h1.union ((isClosed_slideCollarLoOut H S_active hs₀0 hs₀1 Φ).union
        (isClosed_slideCollarHiOut H S_active hs₀0 hs₀1))
    have hcompl : (V j)ᶜ = Subtype.val ⁻¹' Cj := by
      ext y; constructor
      · intro hynot
        rcases y.2 with hL5 | hout
        · rcases mem_iUnion.mp hL5 with ⟨k, p, hp1, hpEq⟩
          by_cases hkj : k = j
          · subst hkj
            have hbdry : ‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2 := by
              by_contra hnot; push Not at hnot
              exact hynot ⟨p, ⟨hp1, lt_of_le_of_ne p.2.1 hnot.1, lt_of_le_of_ne p.2.2.1 hnot.2⟩, hpEq⟩
            exact Or.inr (hpEq ▸ hbdry_in_out k p hp1 hbdry)
          · exact Or.inl (mem_iUnion.mpr ⟨⟨k, hkj⟩, p, hp1, hpEq⟩)
        · exact Or.inr hout
      · rintro (hother | hout) ⟨p, ⟨hy1, hx2, hy2⟩, hpEq⟩
        · rcases mem_iUnion.mp hother with ⟨⟨k, hne⟩, q, _, hqEq⟩
          exact Set.disjoint_left.mp (disjoint_embL5Slide H S_active hs₀0 hs₀1 T_new hT_disj hT_slice Φ hΦ_tubes
            k.2 j.2 (mt Subtype.ext hne)) ⟨q, rfl⟩ ⟨p, hpEq.trans hqEq.symm⟩
        · exact hdisj_V_out j p hy1 hx2 hy2 (hpEq.symm ▸ hout)
    rw [← isClosed_compl_iff, hcompl]
    exact hCj_cl.preimage continuous_subtype_val
  have hUK : ∀ j : S_active, U j ⊆ K j := fun j _ ⟨⟨p, _, hp⟩, hs0, hs1⟩ => ⟨⟨p, hp⟩, hs0, hs1.le⟩
  have hVL : ∀ j : S_active, V j ⊆ L j := fun j _ ⟨p, ⟨hy1, _, _⟩, hp⟩ => ⟨p, hy1, hp⟩
  have hK_lf : LocallyFinite K :=
    (((locallyFinite_topSliceUpperHalf H).comp_injective (Subtype.val_injective (p := (· ∈ S_active)))).preimage_continuous
      continuous_fst).subset fun j _ hx => hx.1
  have hL_lf : LocallyFinite L :=
    ((locallyFinite_embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes).preimage_continuous
      continuous_subtype_val).subset fun j _ ⟨p, _, hp⟩ => ⟨p, hp⟩
  have hK_disj : Pairwise (Disjoint on K) := fun j₁ j₂ hne => by
    change Disjoint _ _; rw [Set.disjoint_left]; rintro x ⟨h1, _⟩ ⟨h2, _⟩
    exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H (mt Subtype.ext hne)) h1 h2
  have hL_disj : Pairwise (Disjoint on L) := fun j₁ j₂ hne => by
    change Disjoint _ _; rw [Set.disjoint_left]; rintro y ⟨p₁, _, h1⟩ ⟨p₂, _, h2⟩
    exact Set.disjoint_left.mp (disjoint_embL5Slide H S_active hs₀0 hs₀1 T_new hT_disj hT_slice Φ hΦ_tubes
      j₁.2 j₂.2 (mt Subtype.ext hne)) ⟨p₁, rfl⟩ ⟨p₂, h2.trans h1.symm⟩
  -- Build `eBlock j : K j ≃ₜ L j`:
  let DomBlk := (Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) × Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩
  let toL5Blk : DomBlk → L5 := fun q =>
    have hr1 : 1 ≤ 1 + q.2.1.1 / s₀ := by linarith [div_nonneg q.2.1.2.1 hs₀0.le]
    have hr2 : 1 + q.2.1.1 / s₀ ≤ 2 := by
      have : q.2.1.1 / s₀ ≤ 1 := (div_le_one hs₀0).mpr q.2.2.2
      linarith
    have hnorm : ‖(1 + q.2.1.1 / s₀) • q.1.2.1‖ = 1 + q.2.1.1 / s₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp q.1.2.2, mul_one]
    ⟨(q.1.1.1, (1 + q.2.1.1 / s₀) • q.1.2.1),
      ⟨mem_closedBall_zero_iff.mp q.1.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩
  have htoL5_cont : Continuous toL5Blk :=
    ((continuous_subtype_val.comp (continuous_fst.comp continuous_fst)).prodMk
      ((continuous_const.add ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_snd)).div_const s₀)).smul
        (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)))).subtype_mk _
  have htoL5_ge1 : ∀ q : DomBlk, 1 ≤ ‖(toL5Blk q).1.2‖ := fun q => by
    change 1 ≤ ‖(1 + q.2.1.1 / s₀) • q.1.2.1‖
    have hr1 : 1 ≤ 1 + q.2.1.1 / s₀ := by linarith [div_nonneg q.2.1.2.1 hs₀0.le]
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp q.1.2.2, mul_one]; exact hr1
  let eK_blk : ∀ j : S_active, DomBlk ≃ₜ K j := fun j => by
    haveI : CompactSpace (Metric.closedBall (0 : Euc 3) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 2)
    haveI : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    haveI : CompactSpace (Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun q => ⟨(topSliceUpperHalf H j.1 q.1, q.2.1), ⟨⟨q.1, rfl⟩, q.2.2⟩⟩)
        ⟨fun a b h => Prod.ext (injective_topSliceUpperHalf H j.1 (congrArg (fun z : K j => z.1.1) h))
           (Subtype.ext (congrArg (fun z : K j => z.1.2) h)),
         fun ⟨⟨m₁, s⟩, ⟨⟨p, hp⟩, hs⟩⟩ => ⟨(p, ⟨s, hs⟩), Subtype.ext (Prod.ext hp rfl)⟩⟩)
      ((((continuous_topSliceUpperHalf H j.1).comp continuous_fst).prodMk
        (continuous_subtype_val.comp continuous_snd)).subtype_mk _)
  let eL_blk : ∀ j : S_active, DomBlk ≃ₜ L j := fun j => by
    haveI : CompactSpace (Metric.closedBall (0 : Euc 3) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 2)
    haveI : CompactSpace (unitSphere 2) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 2) 1)
    haveI : CompactSpace (Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩) :=
      isCompact_iff_compactSpace.mp isCompact_Icc
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun q => ⟨⟨embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 (toL5Blk q),
          Or.inl (mem_iUnion.mpr ⟨j, toL5Blk q, htoL5_ge1 q, rfl⟩)⟩, ⟨toL5Blk q, htoL5_ge1 q, rfl⟩⟩)
        ⟨fun a b h => by
           have hp := injective_embL5Slide H S_active hs₀0 hs₀1 T_new hT_inj hT_slice Φ hΦ_tubes j.1 j.2
             (congrArg (fun z : L j => z.1.1) h)
           have h1 : a.1.1.1 = b.1.1.1 := congrArg (fun p : L5 => p.1.1) hp
           have h2 : (1 + a.2.1.1 / s₀) • a.1.2.1 = (1 + b.2.1.1 / s₀) • b.1.2.1 := congrArg (fun p : L5 => p.1.2) hp
           have ha_pos : 0 < 1 + a.2.1.1 / s₀ := by linarith [div_nonneg a.2.1.2.1 hs₀0.le]
           have hb_pos : 0 < 1 + b.2.1.1 / s₀ := by linarith [div_nonneg b.2.1.2.1 hs₀0.le]
           have hr_eq : 1 + a.2.1.1 / s₀ = 1 + b.2.1.1 / s₀ := by
             have := congrArg norm h2
             rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos ha_pos, abs_of_pos hb_pos,
               mem_sphere_zero_iff_norm.mp a.1.2.2, mem_sphere_zero_iff_norm.mp b.1.2.2, mul_one, mul_one] at this
             exact this
           have hs_eq : a.2.1.1 = b.2.1.1 := by
             have : a.2.1.1 / s₀ = b.2.1.1 / s₀ := by linarith
             exact (div_left_inj' hs₀0.ne').mp this
           have hu_eq : a.1.2.1 = b.1.2.1 := by
             rw [hr_eq] at h2; exact smul_right_injective _ hb_pos.ne' h2
           exact Prod.ext (Prod.ext (Subtype.ext h1) (Subtype.ext hu_eq)) (Subtype.ext (Subtype.ext hs_eq)),
         fun ⟨_, ⟨p, hp1, hpEq⟩⟩ => by
           have hp1' : 1 ≤ ‖p.1.2‖ := hp1
           have hy_pos : 0 < ‖p.1.2‖ := by linarith
           let x : Metric.closedBall (0 : Euc 3) 2 := ⟨p.1.1, mem_closedBall_zero_iff.mpr p.2.1⟩
           let u : unitSphere 2 := ⟨‖p.1.2‖⁻¹ • p.1.2, by
             change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
               abs_of_pos hy_pos, inv_mul_cancel₀ hy_pos.ne']⟩
           let s : unitInterval := ⟨s₀ * (‖p.1.2‖ - 1), mul_nonneg hs₀0.le (by linarith), by nlinarith [p.2.2.1]⟩
           have hs_mem : s ∈ Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩ :=
             ⟨s.2.1, show s₀ * (‖p.1.2‖ - 1) ≤ s₀ by nlinarith [p.2.2.1]⟩
           refine ⟨((x, u), ⟨s, hs_mem⟩), Subtype.ext (Subtype.ext ?_)⟩
           dsimp only; rw [← hpEq]; congr 1; apply Subtype.ext; apply Prod.ext
           · rfl
           · change (1 + s₀ * (‖p.1.2‖ - 1) / s₀) • (‖p.1.2‖⁻¹ • p.1.2) = p.1.2
             rw [mul_div_cancel_left₀ _ hs₀0.ne', show (1 : ℝ) + (‖p.1.2‖ - 1) = ‖p.1.2‖ by ring,
               smul_smul, mul_inv_cancel₀ hy_pos.ne', one_smul]⟩)
      ((((continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_tubes j.1 j.2).comp htoL5_cont).subtype_mk _).subtype_mk _)
  let eBlock : ∀ j : S_active, K j ≃ₜ L j := fun j => (eK_blk j).symm.trans (eL_blk j)
  -- Exterior homeomorphism via `slideCollarOutHomeo`!
  have hdom_eq : ((⋃ j : S_active, U j)ᶜ : Set (M₁ × unitInterval)) = slideCollarOutDom H S_active hs₀0 hs₀1 := by
    ext q; simp [U, slideCollarOutDom]
  have hcod_eq : ((⋃ j : S_active, V j)ᶜ : Set Y) =
      Subtype.val ⁻¹' (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1) := by
    ext y; constructor
    · intro hynot
      rcases y.2 with hL5 | hout
      · rcases mem_iUnion.mp hL5 with ⟨j, p, hy1, hpEq⟩
        have hbdry : ‖p.1.1‖ = 2 ∨ ‖p.1.2‖ = 2 := by
          by_contra hnot; push Not at hnot
          exact hynot (mem_iUnion.mpr ⟨j, p, ⟨hy1, lt_of_le_of_ne p.2.1 hnot.1, lt_of_le_of_ne p.2.2.1 hnot.2⟩, hpEq⟩)
        show y.1 ∈ slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1
        rw [← hpEq]; exact hbdry_in_out j p hy1 hbdry
      · exact hout
    · intro hout hmem
      rcases mem_iUnion.mp hmem with ⟨j, p, ⟨hy1, hx2, hy2⟩, hpEq⟩
      exact hdisj_V_out j p hy1 hx2 hy2 (hpEq.symm ▸ hout)
  let eCod : ((slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1 : Set W_hi)) ≃ₜ
      ((⋃ j : S_active, V j)ᶜ : Set Y) :=
    { toFun := fun z => ⟨⟨z.1, Or.inr z.2⟩, (Set.ext_iff.mp hcod_eq ⟨z.1, Or.inr z.2⟩).mpr z.2⟩
      invFun := fun y => ⟨y.1.1, (Set.ext_iff.mp hcod_eq y.1).mp y.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      continuous_toFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)
      continuous_invFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _ }
  let eOut : ((⋃ j : S_active, U j)ᶜ : Set (M₁ × unitInterval)) ≃ₜ ((⋃ j : S_active, V j)ᶜ : Set Y) :=
    ((Homeomorph.setCongr hdom_eq).trans (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ)).trans eCod
  have hmaps_UV : ∀ (j : S_active) (x : K j), x.1 ∈ U j ↔ (eBlock j x).1 ∈ V j := fun j x => by
    rcases x.2 with ⟨⟨p, hpEq⟩, hs0, hs1⟩
    set r : ℝ := 1 + x.1.2.1 / s₀
    have hr1 : 1 ≤ r := by linarith [div_nonneg x.1.2.2.1 hs₀0.le]
    have hr2 : r ≤ 2 := by have : x.1.2.1 / s₀ ≤ 1 := (div_le_one hs₀0).mpr hs1; linarith
    have hnorm : ‖r • p.2.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    let pL5 : L5 := ⟨(p.1.1, r • p.2.1), ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩
    have he_val : (eBlock j x).1.1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 pL5 := by
      have hsym : (eK_blk j).symm x = (p, ⟨x.1.2, hs0, hs1⟩) := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]; exact Subtype.ext (Prod.ext hpEq.symm rfl)
      change (eL_blk j ((eK_blk j).symm x)).1.1 = _
      rw [hsym]; rfl
    constructor
    · rintro ⟨⟨p', hp'_lt, hp'Eq⟩, _, hs_lt⟩
      have hpp' : p' = p := injective_topSliceUpperHalf H j.1 (hp'Eq.trans hpEq.symm)
      refine ⟨pL5, ⟨by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1,
        by change ‖p.1.1‖ < 2; rw [← hpp']; exact hp'_lt, ?_⟩, he_val.symm⟩
      change ‖r • p.2.1‖ < 2; rw [hnorm]
      have : x.1.2.1 / s₀ < 1 := (div_lt_one hs₀0).mpr hs_lt
      linarith
    · rintro ⟨q, ⟨_, hq1, hq2⟩, hqEq⟩
      have hqp := injective_embL5Slide H S_active hs₀0 hs₀1 T_new hT_inj hT_slice Φ hΦ_tubes j.1 j.2 (hqEq.trans he_val)
      have hx1 : q.1.1 = p.1.1 := congrArg (fun z : L5 => z.1.1) hqp
      have hx2 : q.1.2 = r • p.2.1 := congrArg (fun z : L5 => z.1.2) hqp
      have hq2' : ‖q.1.2‖ < 2 := hq2
      rw [hx2, hnorm] at hq2'
      refine ⟨⟨p, by change ‖p.1.1‖ < 2; rw [← hx1]; exact hq1, hpEq⟩, hs0, ?_⟩
      change x.1.2.1 < s₀
      have : x.1.2.1 / s₀ < 1 := by linarith
      exact (div_lt_one hs₀0).mp this
  have hagree : ∀ (j : S_active) (x : M₁ × unitInterval) (hxK : x ∈ K j) (hxOut : x ∈ (⋃ k, U k)ᶜ),
      (eBlock j ⟨x, hxK⟩).1 = (eOut ⟨x, hxOut⟩).1 := fun j x hxK hxOut => by
    have ⟨⟨p, hpEq⟩, hs0, hs1⟩ := hxK
    set r : ℝ := 1 + x.2.1 / s₀
    have hr1 : 1 ≤ r := by linarith [div_nonneg x.2.2.1 hs₀0.le]
    have hr2 : r ≤ 2 := by have : x.2.1 / s₀ ≤ 1 := (div_le_one hs₀0).mpr hs1; linarith
    have hnorm : ‖r • p.2.1‖ = r := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    let pL5 : L5 := ⟨(p.1.1, r • p.2.1), ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩
    have he_val : (eBlock j ⟨x, hxK⟩).1.1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j.1 j.2 pL5 := by
      have hsym : (eK_blk j).symm ⟨x, hxK⟩ = (p, ⟨x.2, hs0, hs1⟩) := by
        apply (eK_blk j).injective
        rw [(eK_blk j).apply_symm_apply]; exact Subtype.ext (Prod.ext hpEq.symm rfl)
      change (eL_blk j ((eK_blk j).symm ⟨x, hxK⟩)).1.1 = _
      rw [hsym]; rfl
    apply Subtype.ext; rw [he_val]
    have hxD : x ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := hdom_eq ▸ hxOut
    have hout_eq : (eOut ⟨x, hxOut⟩).1.1 = (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨x, hxD⟩).1 := rfl
    rw [hout_eq]
    by_cases hle : x.2.1 ≤ s₀ / 4
    · have hr54 : ‖pL5.1.2‖ ≤ 5 / 4 := by
        change ‖r • p.2.1‖ ≤ 5 / 4; rw [hnorm]
        have : x.2.1 / s₀ ≤ 1 / 4 := (div_le_iff₀ hs₀0).mpr (by linarith)
        linarith
      have hx2 : ‖p.1.1‖ = 2 := le_antisymm (mem_closedBall_zero_iff.mp p.1.2)
        (le_of_not_gt fun hlt => hxOut (mem_iUnion.mpr ⟨j, ⟨p, hlt, hpEq⟩, hs0, show x.2.1 < s₀ by linarith⟩))
      rw [embL5Slide_outer_eq H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.2 pL5 hx2 hr54]
      have hxm₁ : x.1 ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := fun hmem => by
        rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
        exact hxD (mem_iUnion₂.mpr ⟨k, hk, hU, x.2.2.1, show x.2.1 < s₀ by linarith⟩)
      rw [slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨x, hxD⟩ hle hxm₁]
      apply congrArg (fun z => (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ z).1)
      refine Prod.ext ?_ ?_
      · apply congrArg (Φ.homeo 1).symm
        apply Subtype.ext
        apply congrArg (fun z => (H.hi.collarHiHomeo.symm z).1)
        refine Prod.ext ?_ rfl
        dsimp only
        rw [← hpEq]; congr 1; refine Prod.ext (Subtype.ext rfl) ?_
        apply Subtype.ext; change ‖r • p.2.1‖⁻¹ • (r • p.2.1) = p.2.1
        rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      · apply Subtype.ext; change ‖r • p.2.1‖ - 1 = x.2.1 / s₀; rw [hnorm]; ring
    · push Not at hle
      have hpI : pL5.1 ∈ L5Inner := ⟨pL5.2, Or.inr (by
        change 5 / 4 ≤ ‖r • p.2.1‖; rw [hnorm]
        have : 1 / 4 < x.2.1 / s₀ := (lt_div_iff₀ hs₀0).mpr (by linarith)
        linarith)⟩
      rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_tubes j.1 j.2 pL5 hpI,
        embL5UpperHalf_on_collar H j.1 hs₀0 hs₀1.le pL5 (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1)]
      rw [slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨x, hxD⟩ (not_le.mpr hle)]
      apply congrArg (fun z => (H.hi.collarHiHomeo.symm z).1)
      refine Prod.ext ?_ ?_
      · dsimp only
        rw [← hpEq]; congr 1; refine Prod.ext (Subtype.ext rfl) ?_
        apply Subtype.ext; change ‖r • p.2.1‖⁻¹ • (r • p.2.1) = p.2.1
        rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith), one_smul]
      · apply Subtype.ext; change s₀ * (‖r • p.2.1‖ - 1) = x.2.1
        rw [hnorm]; dsimp only [r]; field_simp [hs₀0.ne']; ring
  exact blockPasteHomeo K U L V hK_cl hL_cl hU_op hV_op hUK hVL hK_lf hL_lf hK_disj hL_disj
    eOut eBlock hmaps_UV hagree

lemma slideCollarHomeo_apply_active (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {j : κ} (hj : j ∈ S_active) (p : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2)
    (s : unitInterval) (hs : s.1 ≤ s₀) :
    have hr1 : 1 ≤ 1 + s.1 / s₀ := by linarith [div_nonneg s.2.1 hs₀0.le]
    have hr2 : 1 + s.1 / s₀ ≤ 2 := by have : s.1 / s₀ ≤ 1 := (div_le_one hs₀0).mpr hs; linarith
    have hnorm : ‖(1 + s.1 / s₀) • p.2.1‖ = 1 + s.1 / s₀ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
    (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes
      (topSliceUpperHalf H j p, s)).1 =
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj
      ⟨(p.1.1, (1 + s.1 / s₀) • p.2.1),
        ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩ := by
  intro hr1 hr2 hnorm
  unfold slideCollarHomeo; dsimp only
  let K_j : Set (M₁ × unitInterval) :=
    Set.range (topSliceUpperHalf H j) ×ˢ Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩
  have hxK : (topSliceUpperHalf H j p, s) ∈ K_j := ⟨⟨p, rfl⟩, s.2.1, hs⟩
  erw [blockPasteHomeo_apply_K (i := ⟨j, hj⟩) hxK]
  dsimp only [Homeomorph.trans_apply]
  have hsym : ∀ (e : ((Metric.closedBall (0 : Euc 3) 2 × unitSphere 2) × Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩) ≃ₜ K_j),
      e (p, ⟨s, s.2.1, hs⟩) = ⟨(topSliceUpperHalf H j p, s), hxK⟩ →
      e.symm ⟨(topSliceUpperHalf H j p, s), hxK⟩ = (p, ⟨s, s.2.1, hs⟩) :=
    fun e h => e.symm_apply_eq.mpr h.symm
  rw [hsym]
  · rfl
  · rfl

lemma slideCollarHomeo_apply_out (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {q : M₁ × unitInterval} (hq : q ∈ slideCollarOutDom H S_active hs₀0 hs₀1) :
    (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes q).1 =
    (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨q, hq⟩).1 := by
  unfold slideCollarHomeo; dsimp only
  have hnotU : q ∈ (⋃ j : S_active, U_top H j.1 ×ˢ Set.Ico 0 ⟨s₀, hs₀0.le, hs₀1.le⟩)ᶜ := fun hmem => by
    rcases mem_iUnion.mp hmem with ⟨j, hU⟩
    exact hq (mem_iUnion₂.mpr ⟨j.1, j.2, hU⟩)
  erw [blockPasteHomeo_apply_out hnotU]; rfl

lemma slideCollarHomeo_apply_out_lo (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    {m₁ : M₁} (hm₁ : m₁ ∈ (⋃ j ∈ S_active, U_top H j)ᶜ) (s : unitInterval) (hs : s.1 ≤ s₀ / 4) :
    (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes (m₁, s)).1 =
    (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
      ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁⟩,
       ⟨s.1 / s₀, div_nonneg s.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩)).1 := by
  have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU, _⟩
    exact hm₁ (mem_iUnion₂.mpr ⟨j, hj, hU⟩)
  rw [slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes hout]
  exact slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hs hm₁

lemma slideCollarHomeo_apply_high (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (m₁ : M₁) (s : unitInterval) (hs : s₀ ≤ s.1) :
    (slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes (m₁, s)).1 =
    (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, _, _, _, hs_lt⟩
    exact not_lt_of_ge hs hs_lt
  rw [slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_tubes hout]
  exact slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ (show ¬(s.1 ≤ s₀ / 4) by linarith)

end Part4CSlideCollar

/-! ## Part 4D — Simultaneous Parallel Handle Slide (`slideUpperHalf_5d`) & Dual 2/3-Handle Wrappers -/

section Part4DSlideMain

variable {W_hi M_mid M₁ κ : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Homeomorphism via `H.hi.botEmb` from `M_mid \ ⋃ b ∉ S_active, int(C b)` (INCLUDING corners!)
onto `UpperHalfPeeledSlice \ ⋃ b ∉ S_active, collarZero '' int(hiBelt3 b)`. -/
def botEmbPeeledDomHomeo (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S_active : Set κ) :
    ((⋃ b : {b : κ // b ∉ S_active},
      (fun q : ModelAttach3 => (H.hi.attach3 b.1 q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) ≃ₜ
    ((Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
      (⋃ b : {b : κ // b ∉ S_active}, H.hiBelt3 b.1 '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})))ᶜ :
      Set (UpperHalfPeeledSlice H S_active)) := by
  let Dom := ((⋃ b : {b : κ // b ∉ S_active},
    (fun q : ModelAttach3 => (H.hi.attach3 b.1 q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid)
  let Cod := ((Subtype.val ⁻¹' ((fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) ''
    (⋃ b : {b : κ // b ∉ S_active}, H.hiBelt3 b.1 '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})))ᶜ :
    Set (UpperHalfPeeledSlice H S_active))
  let fwd : Dom → Cod := fun m =>
    ⟨⟨H.hi.botEmb m.1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active m.2⟩, by
      rintro ⟨m₁, hm₁_belt, hm₁_eq⟩
      rcases mem_iUnion.mp hm₁_belt with ⟨⟨b, hb⟩, q, hnotA, rfl⟩
      dsimp only at hm₁_eq
      rw [H.hiBelt3_collar b q] at hm₁_eq
      obtain ⟨hA, _⟩ := H.hi_inter_bot_H3 b m.1 ⟨q.1, q.2.1⟩ hm₁_eq.symm
      exact hnotA hA⟩
  have hbij : Function.Bijective fwd := by
    refine ⟨fun m₁ m₂ h => Subtype.ext (injective_botEmb_upperHalf H (congrArg (fun z : Cod => z.1.1) h)), ?_⟩
    rintro ⟨z, hz⟩
    rcases z.2 with hbot | ⟨m₁, hm₁_out, hm₁_eq⟩
    · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
      have hm_dom : H.hiTube j q ∈ (⋃ b : {b : κ // b ∉ S_active},
          (fun r : ModelAttach3 => (H.hi.attach3 b.1 r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨⟨b, hb⟩, r, _, hrEq⟩
        dsimp only at hrEq
        rw [H.hiAtt_eq_hiTube b r] at hrEq
        exact Set.disjoint_left.mp (H.disjoint_hiTube (fun h : j = b => hb (h ▸ hj))) ⟨q, rfl⟩ ⟨_, hrEq⟩
      exact ⟨⟨H.hiTube j q, hm_dom⟩, Subtype.ext (Subtype.ext hqEq)⟩
    · have hm₁_cod : m₁ ∈ (⋃ k, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨k, q, hnotA, hqEq⟩
        by_cases hks : k ∈ S_active
        · exact hm₁_out (mem_iUnion₂.mpr ⟨k, hks, range_hiBelt3_subset_U_top H k ⟨q, hqEq⟩⟩)
        · exact hz ⟨m₁, mem_iUnion.mpr ⟨⟨k, hks⟩, q, hnotA, hqEq⟩, hm₁_eq⟩
      set m := (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).1
      have hm_dom : m ∈ (⋃ b : {b : κ // b ∉ S_active},
          (fun r : ModelAttach3 => (H.hi.attach3 b.1 r).1) '' {r : ModelAttach3 | r.1 ∉ ModelBelt3})ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨⟨b, _⟩, r, hnotB, hrEq⟩
        exact (H.hiFlow.symm ⟨m₁, hm₁_cod⟩).2 (mem_iUnion.mpr ⟨b, r, hnotB, hrEq⟩)
      refine ⟨⟨m, hm_dom⟩, Subtype.ext (Subtype.ext ?_)⟩
      change H.hi.botEmb m = z.1
      dsimp only at hm₁_eq
      rw [← H.hiFlow_collar (H.hiFlow.symm ⟨m₁, hm₁_cod⟩), H.hiFlow.apply_symm_apply]; exact hm₁_eq
  let eEquiv : Dom ≃ Cod := Equiv.ofBijective fwd hbij
  have hcont_inv : Continuous eEquiv.symm := by
    rw [continuous_iff_continuousAt]
    intro y
    obtain ⟨O, hOnhds, hOfin⟩ := (locallyFinite_botEmb_hiTube H).comp_injective
      (Subtype.val_injective (p := (· ∈ S_active))) y.1.1
    let F : Finset S_active := hOfin.toFinset
    let A_out : Set Cod := {z | z.1.1 ∈ (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ}
    let A_j : S_active → Set Cod := fun j => {z | z.1.1 ∈ H.hi.botEmb '' Set.range (H.hiTube j.1)}
    have hA_out_cl : IsClosed A_out :=
      (isClosed_collarZero_image H (isOpen_biUnion fun j _ => isOpen_U_top H j).isClosed_compl).preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hA_j_cl : ∀ j : S_active, IsClosed (A_j j) := fun j => by
      haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
      exact ((isCompact_range (H.continuous_hiTube j.1)).image H.hi.continuous_botEmb).isClosed.preimage
        (continuous_subtype_val.comp continuous_subtype_val)
    have hcont_out : ContinuousOn eEquiv.symm A_out := by
      rw [continuousOn_iff_continuous_domRestrict]
      have hsub_col : ∀ z : A_out, z.1.1.1 ∈ H.hi.collarHi := fun z => by
        rcases z.2 with ⟨m₁, _, hm₁⟩; exact hm₁ ▸ (H.hi.collarHiHomeo.symm (m₁, 0)).2
      have hsub_cod : ∀ z : A_out, (H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1 ∈
          (⋃ k, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun z => by
        rcases z.2 with ⟨m₁, hm₁_out, hm₁_eq⟩
        have hm₁' : (H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1 = m₁ := by
          have : (⟨z.1.1.1, hsub_col z⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hm₁_eq.symm
          rw [this, H.hi.collarHiHomeo.apply_symm_apply]
        rw [hm₁']
        intro hmem
        rcases mem_iUnion.mp hmem with ⟨k, q, hnotA, hqEq⟩
        by_cases hks : k ∈ S_active
        · exact hm₁_out (mem_iUnion₂.mpr ⟨k, hks, range_hiBelt3_subset_U_top H k ⟨q, hqEq⟩⟩)
        · exact z.1.2 ⟨m₁, mem_iUnion.mpr ⟨⟨k, hks⟩, q, hnotA, hqEq⟩, hm₁_eq⟩
      have heq_out : ∀ z : A_out,
          (H.hiFlow.symm ⟨(H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1, hsub_cod z⟩).1 = (eEquiv.symm z.1).1 := fun z => by
        apply injective_botEmb_upperHalf H
        rw [← H.hiFlow_collar, H.hiFlow.apply_symm_apply]
        have hz_bot : H.hi.botEmb (eEquiv.symm z.1).1 = z.1.1.1 :=
          congrArg (fun p : Cod => p.1.1) (eEquiv.apply_symm_apply z.1)
        rw [hz_bot]
        rcases z.2 with ⟨m₁, _, hm₁_eq⟩
        dsimp only at hm₁_eq ⊢
        have : (⟨z.1.1.1, hsub_col z⟩ : H.hi.collarHi) = H.hi.collarHiHomeo.symm (m₁, 0) := Subtype.ext hm₁_eq.symm
        rw [this, H.hi.collarHiHomeo.apply_symm_apply]; exact hm₁_eq
      let g : A_out → Dom := fun z =>
        ⟨(H.hiFlow.symm ⟨(H.hi.collarHiHomeo ⟨z.1.1.1, hsub_col z⟩).1, hsub_cod z⟩).1,
          (heq_out z).symm ▸ (eEquiv.symm z.1).2⟩
      have hg_cont : Continuous g :=
        (continuous_subtype_val.comp (H.hiFlow.symm.continuous.comp
          ((continuous_fst.comp (H.hi.collarHiHomeo.continuous.comp
            ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk hsub_col))).subtype_mk hsub_cod))).subtype_mk _
      exact hg_cont.congr fun z => Subtype.ext (heq_out z)
    have hcont_j : ∀ j : S_active, ContinuousOn eEquiv.symm (A_j j) := fun j => by
      rw [continuousOn_iff_continuous_domRestrict]
      haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
      haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
        isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
      let eTube : (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) ≃ₜ (H.hi.botEmb '' Set.range (H.hiTube j.1)) :=
        Continuous.homeoOfEquivCompactToT2
          (f := Equiv.ofBijective (fun q => ⟨H.hi.botEmb (H.hiTube j.1 q), ⟨H.hiTube j.1 q, ⟨q, rfl⟩, rfl⟩⟩)
            ⟨fun _ _ h => H.injective_hiTube j.1 (injective_botEmb_upperHalf H (congrArg Subtype.val h)),
             fun ⟨_, _, ⟨q, rfl⟩, hq⟩ => ⟨q, Subtype.ext hq⟩⟩)
          ((H.hi.continuous_botEmb.comp (H.continuous_hiTube j.1)).subtype_mk _)
      have heq_j : ∀ z : A_j j, H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩) = (eEquiv.symm z.1).1 := fun z => by
        apply injective_botEmb_upperHalf H
        have h1 : H.hi.botEmb (H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩)) = z.1.1.1 :=
          congrArg Subtype.val (eTube.apply_symm_apply ⟨z.1.1.1, z.2⟩)
        have h2 : H.hi.botEmb (eEquiv.symm z.1).1 = z.1.1.1 :=
          congrArg (fun p : Cod => p.1.1) (eEquiv.apply_symm_apply z.1)
        exact h1.trans h2.symm
      let g : A_j j → Dom := fun z =>
        ⟨H.hiTube j.1 (eTube.symm ⟨z.1.1.1, z.2⟩), (heq_j z).symm ▸ (eEquiv.symm z.1).2⟩
      have hg_cont : Continuous g :=
        ((H.continuous_hiTube j.1).comp (eTube.symm.continuous.comp
          ((continuous_subtype_val.comp (continuous_subtype_val.comp continuous_subtype_val)).subtype_mk fun z => z.2))).subtype_mk _
      exact hg_cont.congr fun z => Subtype.ext (heq_j z)
    have hcov : (fun z : Cod => z.1.1) ⁻¹' O ⊆ A_out ∪ ⋃ j ∈ F, A_j j := by
      intro z hzO
      rcases z.1.2 with hbot | hcol
      · right
        rcases mem_iUnion₂.mp hbot with ⟨j, hj, hzmem⟩
        have hmem_F : (⟨j, hj⟩ : S_active) ∈ F :=
          hOfin.mem_toFinset.mpr ⟨z.1.1, hzmem, hzO⟩
        exact mem_biUnion hmem_F hzmem
      · exact Or.inl hcol
    have hcont_u : ContinuousOn eEquiv.symm (A_out ∪ ⋃ j ∈ F, A_j j) := by
      classical
      refine hcont_out.union_of_isClosed ?_ hA_out_cl
        (F.finite_toSet.isClosed_biUnion fun j _ => hA_j_cl j)
      induction F using Finset.induction_on with
      | empty => simp [continuousOn_empty]
      | insert a s _ ih =>
        have heq : (⋃ j ∈ insert a s, A_j j) = A_j a ∪ ⋃ j ∈ s, A_j j := by simp
        rw [heq]
        exact (hcont_j a).union_of_isClosed ih (hA_j_cl a)
          (s.finite_toSet.isClosed_biUnion fun j _ => hA_j_cl j)
    have hO_pre : ((fun z : Cod => z.1.1) ⁻¹' O) ∈ 𝓝 y :=
      (continuous_subtype_val.comp continuous_subtype_val).continuousAt.preimage_mem_nhds hOnhds
    exact hcont_u.continuousAt (Filter.mem_of_superset hO_pre hcov)
  exact
    { toEquiv := eEquiv
      continuous_toFun := ((H.hi.continuous_botEmb.comp continuous_subtype_val).subtype_mk _).subtype_mk _
      continuous_invFun := hcont_inv }

/-- New 3-handle subsets `H3_new j ⊆ W_hi` used by `slideUpperHalf_5d`, exposed at top level for clean evaluation lemmas. -/
def slideH3New (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active)) (j : κ) : Set W_hi :=
  open Classical in
  if hj : j ∈ S_active then
    embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj '' {p : L5 | ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1}
  else H.hi.H3 j

/-- Packaged chart `slideH3New j ≃ₜ ModelH3` with exact active/inactive evaluation identities (avoiding dependent `dite` motives). -/
noncomputable def slideH3ChartPair (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_eq : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q))
    (j : κ) :
    { e : slideH3New H S_active hs₀0 hs₀1 T_new hT_slice Φ j ≃ₜ ModelH3 //
      (∀ (hj : j ∈ S_active) (q : ModelH3),
        let d := modelH3ToDiskCap (H.hi_r₀_pos j) q
        (e.symm q).1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj
          ⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
            by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩) ∧
      (∀ (hj : j ∉ S_active) (q : ModelH3), (e.symm q).1 = ((H.hi.h3Chart j).symm q).1) } := by
  open Classical in
  by_cases hj : j ∈ S_active
  · let toL5H3 : unitDisk 3 × unitDisk 2 → L5 := fun d =>
      ⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
        by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩
    have htoL5_cont : Continuous toL5H3 :=
      ((continuous_subtype_val.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd)).subtype_mk _
    haveI : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
    haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let eDisk : (unitDisk 3 × unitDisk 2) ≃ₜ slideH3New H S_active hs₀0 hs₀1 T_new hT_slice Φ j :=
      Continuous.homeoOfEquivCompactToT2
        (f := Equiv.ofBijective
          (fun d => ⟨embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj (toL5H3 d), by
            dsimp only [slideH3New]; rw [dite_eq_left hj]
            exact ⟨toL5H3 d, ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩, rfl⟩⟩)
          ⟨fun a b h => by
             have hp := injective_embL5Slide H S_active hs₀0 hs₀1 T_new hT_inj hT_slice Φ hΦ_eq j hj
               (congrArg Subtype.val h)
             exact Prod.ext (Subtype.ext (congrArg (fun p : L5 => p.1.1) hp))
               (Subtype.ext (congrArg (fun p : L5 => p.1.2) hp)),
           fun ⟨w, hw⟩ => by
             dsimp only [slideH3New] at hw; rw [dite_eq_left hj] at hw
             rcases hw with ⟨p, ⟨h1, h2⟩, hpEq⟩
             refine ⟨(⟨p.1.1, mem_closedBall_zero_iff.mpr h1⟩, ⟨p.1.2, mem_closedBall_zero_iff.mpr h2⟩),
               Subtype.ext ?_⟩
             exact hpEq⟩)
        (Continuous.subtype_mk
          ((continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_eq j hj).comp htoL5_cont)
          (fun d => by
            dsimp only [slideH3New]; rw [dite_eq_left hj]
            exact ⟨toL5H3 d, ⟨mem_closedBall_zero_iff.mp d.1.2, mem_closedBall_zero_iff.mp d.2.2⟩, rfl⟩))
    exact ⟨eDisk.symm.trans (modelH3ToDiskCap (H.hi_r₀_pos j)).symm,
      fun _ _ => rfl, fun hnot => False.elim (hnot hj)⟩
  · exact ⟨(Homeomorph.setCongr (show slideH3New H S_active hs₀0 hs₀1 T_new hT_slice Φ j = H.hi.H3 j by
        dsimp only [slideH3New]; rw [dite_eq_right hj])).trans (H.hi.h3Chart j),
      fun hact => False.elim (hj hact), fun _ _ => rfl⟩

set_option maxHeartbeats 1600000 in
/-- **Simultaneous In-Place 5D Parallel Handle Slide (`slideUpperHalf_5d`)**:
Given ANY active handle set `S_active : Set κ`, new tubes `T_new` (agreeing with `H.hiTube` outside
`S_active`), and a global ambient isotopy `Φ` of the zero-quotient peeled slice
`UpperHalfPeeledSlice H S_active` carrying `botEmb ∘ T_new j` onto `botEmb ∘ H.hiTube j` for all
`j ∈ S_active`, constructs a new `RegularUpper3Half5D W_hi M_mid M₁ κ` in place with:
- `botEmb` 100% UNCHANGED,
- `hiTube = T_new`,
- every inactive handle `H3 b` (`b ∉ S_active`) 100% UNCHANGED,
- the upper collar `s ∈ [s₀, 1]` 100% UNCHANGED! -/
def slideUpperHalf_5d (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j))
    (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    RegularUpper3Half5D W_hi M_mid M₁ κ := by
  open Classical in
  have hT_slice : ∀ j ∈ S_active, ∀ q, H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active :=
    fun j hj q => (hΦ_tubes j hj q).1
  have hΦ_eq : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩).1 = H.hi.botEmb (H.hiTube j q) :=
    fun j hj q => (hΦ_tubes j hj q).2
  let eCol := slideCollarHomeo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq
  let H3_new : κ → Set W_hi := slideH3New H S_active hs₀0 hs₀1 T_new hT_slice Φ
  have hH3_comp_act : ∀ (j : κ) (hj : j ∈ S_active),
      IsCompact (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj '' {p : L5 | ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1}) :=
    fun j hj => by
      have hcomp : IsCompact ({p : L5 | ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1} : Set L5) := by
        haveI : CompactSpace L5 := isCompact_iff_compactSpace.mp isCompact_L5
        exact ((isClosed_le (continuous_fst.comp continuous_subtype_val).norm continuous_const).inter
          (isClosed_le (continuous_snd.comp continuous_subtype_val).norm continuous_const)).isCompact
      exact hcomp.image (continuous_embL5Slide H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_eq j hj)
  have hH3_cl : ∀ j, IsClosed (H3_new j) := fun j => by
    dsimp only [H3_new, slideH3New]; split_ifs with hj
    · exact (hH3_comp_act j hj).isClosed
    · exact H.hi.isClosed_H3 j
  have hH3_disj : Pairwise (Disjoint on H3_new) := fun j₁ j₂ hne => by
    change Disjoint (H3_new j₁) (H3_new j₂)
    dsimp only [H3_new, slideH3New]
    by_cases h1 : j₁ ∈ S_active <;> by_cases h2 : j₂ ∈ S_active <;> simp only [h1, h2, ↓reduceDIte]
    · exact (disjoint_embL5Slide H S_active hs₀0 hs₀1 T_new hT_disj hT_slice Φ hΦ_eq h1 h2 hne).mono
        (Set.image_subset_range _ _) (Set.image_subset_range _ _)
    · exact (embL5Slide_disjoint_H3_inactive H S_active hs₀0 hs₀1 T_new hT_disj hT_inact hT_slice Φ hΦ_eq h1 h2).mono_left
        (Set.image_subset_range _ _)
    · exact (embL5Slide_disjoint_H3_inactive H S_active hs₀0 hs₀1 T_new hT_disj hT_inact hT_slice Φ hΦ_eq h2 h1).symm.mono_right
        (Set.image_subset_range _ _)
    · exact H.hi.disjoint_H3 hne
  have hH3_lf : LocallyFinite H3_new := by
    have hact_lf : LocallyFinite (fun j : κ =>
        if hj : j ∈ S_active then Set.range (embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj) else ∅) := by
      intro w
      obtain ⟨O, hOnhds, hOfin⟩ := locallyFinite_embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq w
      refine ⟨O, hOnhds, (hOfin.image Subtype.val).subset ?_⟩
      rintro j ⟨y, hyj, hyO⟩
      dsimp only at hyj
      by_cases hj : j ∈ S_active
      · rw [dif_pos hj] at hyj
        exact ⟨⟨j, hj⟩, ⟨y, hyj, hyO⟩, rfl⟩
      · rw [dif_neg hj] at hyj; exact hyj.elim
    intro w
    obtain ⟨O₁, hO₁, hfin₁⟩ := hact_lf w
    obtain ⟨O₂, hO₂, hfin₂⟩ := H.hi.locallyFinite_H3 w
    refine ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, (hfin₁.union hfin₂).subset fun j ⟨y, hyj, hy₁, hy₂⟩ => ?_⟩
    dsimp only [H3_new, slideH3New] at hyj; split_ifs at hyj with hj
    · left; exact ⟨y, by dsimp only; rw [dif_pos hj]; exact Set.image_subset_range _ _ hyj, hy₁⟩
    · right; exact ⟨y, hyj, hy₂⟩
  -- Charts `h3Chart_new j : H3_new j ≃ₜ ModelH3` packaged with exact evaluation lemmas:
  let h3Chart_pair := slideH3ChartPair H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_slice Φ hΦ_eq
  let h3Chart_new : ∀ j, H3_new j ≃ₜ ModelH3 := fun j => (h3Chart_pair j).1
  have hh3Chart_act : ∀ (j : κ) (hj : j ∈ S_active) (q : ModelH3),
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) q
      ((h3Chart_new j).symm q).1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj
        ⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
          by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩ :=
    fun j hj q => (h3Chart_pair j).2.1 hj q
  have hh3Chart_inact : ∀ (j : κ) (hj : j ∉ S_active) (q : ModelH3),
      ((h3Chart_new j).symm q).1 = ((H.hi.h3Chart j).symm q).1 :=
    fun j hj q => (h3Chart_pair j).2.2 hj q
  -- `cover_hi`: every `w : W_hi` lies in `slideCollarSet` or some `H3_new j`!
  have hcover_new : ∀ w : W_hi, w ∈ slideCollarSet H S_active hs₀0 hs₀1 T_new hT_slice Φ ∨ ∃ j, w ∈ H3_new j := fun w => by
    by_cases hwC : w ∈ UpperHalfPeeledCollar H S_active hs₀0 hs₀1.le
    · set xt := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).symm ⟨w, hwC⟩
      have hw_eq : w = (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ xt).1 :=
        (congrArg Subtype.val ((twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).apply_symm_apply ⟨w, hwC⟩)).symm
      by_cases hex : ∃ j ∈ S_active, xt.1.1 ∈ H.hi.botEmb '' Set.range (T_new j)
      · rcases hex with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
        let p : L5 := ⟨(peelCollarL5Homeo (q, xt.2)).1, (peelCollarL5Homeo (q, xt.2)).2.1⟩
        have hw_emb : w = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p := by
          rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj p (peelCollarL5Homeo (q, xt.2)).2]
          rw [peelCollarL5Homeo.symm_apply_apply, hw_eq]
          congr 2; exact Prod.ext (Subtype.ext hqEq.symm) rfl
        by_cases hH3 : ‖p.1.1‖ ≤ 1 ∧ ‖p.1.2‖ ≤ 1
        · right; refine ⟨j, ?_⟩; dsimp only [H3_new, slideH3New]; rw [dif_pos hj]; exact ⟨p, hH3, hw_emb.symm⟩
        · have hy1 : 1 ≤ ‖p.1.2‖ := by
            rcases p.2.2.2 with h1 | h2 <;> [by_contra hlt; exact h2]
            push Not at hlt; exact hH3 ⟨h1, hlt.le⟩
          left; exact Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, p, hy1, hw_emb.symm⟩)
      · left; right; left
        -- Show `Φ.homeo 1 xt.1` lies in `collarZero '' (⋃ j ∈ S_active, U_top H j)ᶜ`!
        have hΦ_col : (Φ.homeo 1 xt.1).1 ∈ (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ := by
          rcases (Φ.homeo 1 xt.1).2 with hbot | hcol
          · exfalso
            rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
            have h1 : Φ.homeo 1 xt.1 = Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩ :=
              Subtype.ext (hqEq.symm.trans (hΦ_eq j hj q).symm)
            have h2 := congrArg Subtype.val ((Φ.homeo 1).injective h1)
            exact hex ⟨j, hj, T_new j q, ⟨q, rfl⟩, h2.symm⟩
          · exact hcol
        refine ⟨⟨w, hwC⟩, ⟨xt, ⟨⟨Φ.homeo 1 xt.1, hΦ_col, (Φ.homeo 1).symm_apply_apply xt.1⟩, trivial⟩,
          Subtype.ext hw_eq.symm⟩, rfl⟩
    · have hcov : w ∈ H.hi.collarHi ∪ ⋃ j, H.hi.H3 j := by rw [H.hi.cover_hi]; trivial
      rcases hcov with hwcol | hH
      · set q := H.hi.collarHiHomeo ⟨w, hwcol⟩
        have hwq : w = (H.hi.collarHiHomeo.symm q).1 :=
          (congrArg Subtype.val (H.hi.collarHiHomeo.symm_apply_apply ⟨w, hwcol⟩)).symm
        by_cases hdom : q ∈ slideCollarOutDom H S_active hs₀0 hs₀1
        · left; right; right
          have hs_ge : s₀ / 4 ≤ q.2.1 := by
            by_contra hlt; push Not at hlt
            have hm₁_out : q.1 ∈ (⋃ j ∈ S_active, U_top H j)ᶜ := fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨j, hj, hU⟩
              exact hdom (mem_iUnion₂.mpr ⟨j, hj, hU, q.2.2.1, show q.2.1 < s₀ by linarith⟩)
            exact hwC (Or.inr ⟨q, ⟨hm₁_out, q.2.2.1, hlt.le⟩, hwq.symm⟩)
          exact ⟨q, ⟨hdom, hs_ge⟩, hwq.symm⟩
        · simp only [slideCollarOutDom, mem_compl_iff, not_not, mem_iUnion₂] at hdom
          rcases hdom with ⟨j, hj, ⟨p, hp2, hpEq⟩, _, hs_lt⟩
          let r : ℝ := 1 + q.2.1 / s₀
          have hr1 : 1 ≤ r := by linarith [div_nonneg q.2.2.1 hs₀0.le]
          have hr2 : r < 2 := by have : q.2.1 / s₀ < 1 := (div_lt_one hs₀0).mpr hs_lt; linarith
          have hnorm : ‖r • p.2.1‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
          let pL5 : L5 := ⟨(p.1.1, r • p.2.1), ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2.le,
            Or.inr (by rw [hnorm]; exact hr1)⟩⟩
          have hemp : embL5UpperHalf H j hs₀0 hs₀1.le pL5 = w := by
            rw [embL5UpperHalf_on_collar H j hs₀0 hs₀1.le pL5 (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1), hwq]
            apply congrArg (fun z => (H.hi.collarHiHomeo.symm z).1)
            apply Prod.ext
            · dsimp only; rw [← hpEq]
              exact congrArg (topSliceUpperHalf H j) (Prod.ext (Subtype.ext rfl) (Subtype.ext (by
                change ‖r • p.2.1‖⁻¹ • (r • p.2.1) = p.2.1
                rw [hnorm, smul_smul, inv_mul_cancel₀ (by linarith), one_smul])))
            · dsimp only; apply Subtype.ext; change s₀ * (‖r • p.2.1‖ - 1) = q.2.1
              rw [hnorm]; dsimp only [r]; field_simp [hs₀0.ne']; ring
          have hpnotC : pL5.1 ∉ L5Collar := fun hpC =>
            hwC (hemp ▸ (embL5UpperHalf_mem_peeledCollar_iff H S_active hs₀0 hs₀1 hj pL5).mpr hpC)
          have hpI : pL5.1 ∈ L5Inner := ⟨pL5.2, by by_cases h : ‖pL5.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpnotC ⟨pL5.2, h.le, h'.le⟩⟩
          left; exact Or.inl (mem_iUnion.mpr ⟨⟨j, hj⟩, pL5, by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1,
            (embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pL5 hpI).trans hemp⟩)
      · rcases mem_iUnion.mp hH with ⟨j, hwj⟩
        right; refine ⟨j, ?_⟩; dsimp only [H3_new, slideH3New]; split_ifs with hj
        · set d := modelH3ToDiskCap (H.hi_r₀_pos j) (H.hi.h3Chart j ⟨w, hwj⟩)
          have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
          have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
          let pL5 : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
          have hemp : embL5UpperHalf H j hs₀0 hs₀1.le pL5 = w := by
            rw [embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le pL5 ⟨hd1, hd2⟩]
            have hd_eq : ((⟨d.1.1, mem_closedBall_zero_iff.mpr hd1⟩ : unitDisk 3),
                (⟨d.2.1, mem_closedBall_zero_iff.mpr hd2⟩ : unitDisk 2)) = d := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
            rw [hd_eq, (modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply]
            exact congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨w, hwj⟩)
          have hpnotC : pL5.1 ∉ L5Collar := fun hpC =>
            hwC (hemp ▸ (embL5UpperHalf_mem_peeledCollar_iff H S_active hs₀0 hs₀1 hj pL5).mpr hpC)
          have hpI : pL5.1 ∈ L5Inner := ⟨pL5.2, by by_cases h : ‖pL5.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpnotC ⟨pL5.2, h.le, h'.le⟩⟩
          exact ⟨pL5, ⟨hd1, hd2⟩, (embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pL5 hpI).trans hemp⟩
        · exact hwj
  -- Uniform attaching tubes `C_new j := T_new j '' {‖w‖ ≤ 1}` and `attach3_new j : ModelAttach3 ≃ₜ C_new j`:
  let C_new : κ → Set M_mid := fun j => T_new j '' {q | ‖q.2.1‖ ≤ 1}
  have hC_comp : ∀ j, IsCompact (C_new j) := fun j => by
    haveI : CompactSpace (unitSphere 3) := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
    haveI : CompactSpace (Metric.closedBall (0 : Euc 2) 2) :=
      isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 2)
    have hcl : IsClosed ({q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 | ‖q.2.1‖ ≤ 1} : Set _) :=
      isClosed_le (continuous_subtype_val.comp continuous_snd).norm continuous_const
    exact hcl.isCompact.image (hT_cont j)
  let attach3_new : ∀ j, ModelAttach3 ≃ₜ C_new j := fun j => by
    have hA_comp : IsCompact ModelAttach3 := by
      haveI : CompactSpace (unitDisk 3) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 3) 1)
      haveI : CompactSpace (unitDisk 2) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
      haveI : CompactSpace ModelH3 := (modelH3ToDiskCap zero_lt_one).symm.compactSpace
      have hH3_comp : IsCompact ModelH3 := isCompact_iff_compactSpace.mpr inferInstance
      have hcl : IsClosed ModelAttach3 := by
        have hnorm : Continuous (fun p : ModelH3 => ‖(modelH3ToDiskCap zero_lt_one p).1.1‖) :=
          (continuous_subtype_val.comp (continuous_fst.comp (modelH3ToDiskCap zero_lt_one).continuous)).norm
        have heq : (Subtype.val ⁻¹' ModelAttach3 : Set ModelH3) = {p : ModelH3 | ‖(modelH3ToDiskCap zero_lt_one p).1.1‖ = 1} := by
          ext p
          exact (modelH3ToDiskCap_mem_ModelAttach3 zero_lt_one p).symm.trans mem_sphere_zero_iff_norm
        have hcl_sub : IsClosed (Subtype.val ⁻¹' ModelAttach3 : Set ModelH3) := by
          rw [heq]; exact isClosed_eq hnorm continuous_const
        have himg : ModelAttach3 = Subtype.val '' (Subtype.val ⁻¹' ModelAttach3 : Set ModelH3) := by
          ext x; constructor
          · intro hx; exact ⟨⟨x, hx.1⟩, hx, rfl⟩
          · rintro ⟨p, hp, rfl⟩; exact hp
        rw [himg]; exact hH3_comp.isClosed.isClosedEmbedding_subtypeVal.isClosedMap _ hcl_sub
      exact hH3_comp.of_isClosed_subset hcl fun _ h => h.1
    haveI : CompactSpace ModelAttach3 := isCompact_iff_compactSpace.mp hA_comp
    let toQ : ModelAttach3 → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) := fun q =>
      (⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).1.1,
        (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2⟩,
       ⟨(modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.1,
        mem_closedBall_zero_iff.mpr (by linarith [mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2])⟩)
    have htoQ_cont : Continuous toQ := by
      refine Continuous.prodMk ?_ ?_
      · exact continuous_mk_fst_of_comp (e := modelH3ToDiskCap (H.hi_r₀_pos j)) (modelH3ToDiskCap (H.hi_r₀_pos j)).continuous
          (continuous_subtype_val.subtype_mk _) _
      · exact continuous_mk_snd_of_comp (e := modelH3ToDiskCap (H.hi_r₀_pos j)) (modelH3ToDiskCap (H.hi_r₀_pos j)).continuous
          (continuous_subtype_val.subtype_mk _) _
    exact Continuous.homeoOfEquivCompactToT2
      (f := Equiv.ofBijective
        (fun q => ⟨T_new j (toQ q), ⟨toQ q, mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).2.2, rfl⟩⟩)
        ⟨fun q₁ q₂ h => by
           have hq := hT_inj j (congrArg Subtype.val h)
           have hd : modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q₁.1, q₁.2.1⟩ = modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q₂.1, q₂.2.1⟩ :=
             Prod.ext (Subtype.ext (congrArg (fun p => p.1.1) hq)) (Subtype.ext (congrArg (fun p => p.2.1) hq))
           exact Subtype.ext (congrArg (fun p : ModelH3 => p.1) ((modelH3ToDiskCap (H.hi_r₀_pos j)).injective hd)),
         fun ⟨_, r, hr1, rfl⟩ => by
           let d3 : unitDisk 3 := ⟨r.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp r.1.2))⟩
           let d2 : unitDisk 2 := ⟨r.2.1, mem_closedBall_zero_iff.mpr hr1⟩
           let pH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
           have hA : pH3.1 ∈ ModelAttach3 := by
             rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
             exact r.1.2
           refine ⟨⟨pH3.1, hA⟩, Subtype.ext ?_⟩
           apply congrArg (T_new j); apply Prod.ext <;> apply Subtype.ext <;>
             simp only [toQ, (show (⟨pH3.1, hA.1⟩ : ModelH3) = pH3 from Subtype.ext rfl), pH3,
               Homeomorph.apply_symm_apply, d3, d2]⟩)
      (((hT_cont j).comp htoQ_cont).subtype_mk _)
  have hattach3_inact : ∀ (b : κ) (hb : b ∉ S_active) (q : ModelAttach3),
      (attach3_new b q).1 = (H.hi.attach3 b q).1 := fun b hb q => by
    change T_new b _ = (H.hi.attach3 b q).1
    rw [hT_inact b hb, H.hiAtt_eq_hiTube]
  let hi' : Upper3HandleCobordism5D W_hi M_mid M₁ κ :=
    { collarHi := slideCollarSet H S_active hs₀0 hs₀1 T_new hT_slice Φ
      isClosed_collarHi := isClosed_slideCollarSet H S_active hs₀0 hs₀1 T_new hT_cont hT_slice Φ hΦ_eq
      collarHiHomeo := eCol.symm
      H3 := H3_new
      isClosed_H3 := hH3_cl
      disjoint_H3 := hH3_disj
      locallyFinite_H3 := hH3_lf
      h3Chart := h3Chart_new
      cover_hi := Set.eq_univ_of_forall fun w => by
        rcases hcover_new w with h | ⟨j, hj⟩
        · exact Or.inl h
        · exact Or.inr (mem_iUnion.mpr ⟨j, hj⟩)
      C := C_new
      isClosed_C := fun j => (hC_comp j).isClosed
      disjoint_C := fun j₁ j₂ hne => (hT_disj hne).mono (Set.image_subset_range _ _) (Set.image_subset_range _ _)
      locallyFinite_C := hT_lf.subset fun j => Set.image_subset_range _ _
      attach3 := attach3_new
      botEmb := H.hi.botEmb
      continuous_botEmb := H.hi.continuous_botEmb
      botEmb_attach3 := fun j q => by
        by_cases hj : j ∈ S_active
        · rw [hh3Chart_act j hj ⟨q.1, q.2.1⟩]
          set d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
          have hd1 : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2)
          have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
          let qT : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
            (⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1⟩, ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith)⟩)
          have hbot : (tubeToL5Bot qT).1 = (d.1.1, d.2.1) := by
            change tubeToL5BotFun qT = _; unfold tubeToL5BotFun; rw [if_pos hd2]
          change H.hi.botEmb (T_new j qT) = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj _
          rw [← embL5Slide_tubeToL5Bot H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj qT]
          congr 1; apply Subtype.ext; rw [hbot]
        · rw [hh3Chart_inact j hj ⟨q.1, q.2.1⟩, hattach3_inact j hj q, H.hi.botEmb_attach3] }
  -- Helper: for `b ∉ S_active` and `q : ModelBelt3`, `Φ.homeo 1 ⟨((H.hi.h3Chart b).symm q).1, _⟩`
  -- lies in `collarZero '' (⋃ j ∈ S_active, U_top H j)ᶜ`!
  have hBelt_inact_slice : ∀ (b : κ) (hb : b ∉ S_active) (q : ModelBelt3),
      ((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1 ∈ UpperHalfPeeledSlice H S_active := fun b hb q => by
    rw [← H.hiBelt3_collar b q]
    exact collarZero_mem_peeledSlice H S_active fun hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨j, hj, ⟨r, _, hrEq⟩⟩
      have hne : j ≠ b := fun h => hb (h ▸ hj)
      exact Set.disjoint_left.mp (disjoint_topSliceUpperHalf H hne) ⟨r, rfl⟩
        (hrEq.symm ▸ range_hiBelt3_subset_U_top H b ⟨q, rfl⟩ |> fun ⟨p, _, hp⟩ => ⟨p, hp⟩)
  have hBelt_inact_not_act : ∀ (b : κ) (hb : b ∉ S_active) (q : ModelBelt3),
      (Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩).1 ∈
        (fun m₁ : M₁ => (H.hi.collarHiHomeo.symm (m₁, 0)).1) '' (⋃ j ∈ S_active, U_top H j)ᶜ := fun b hb q => by
    rcases (Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩).2 with hbot | hcol
    · exfalso
      rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨r, rfl⟩, hrEq⟩
      have h1 : Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩ =
          Φ.homeo 1 ⟨H.hi.botEmb (T_new j r), hT_slice j hj r⟩ :=
        Subtype.ext (hrEq.symm.trans (hΦ_eq j hj r).symm)
      have h2 : ((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1 = H.hi.botEmb (T_new j r) :=
        congrArg Subtype.val ((Φ.homeo 1).injective h1)
      obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 b (T_new j r) ⟨q.1, q.2.1⟩ h2.symm
      rw [H.hiAtt_eq_hiTube b ⟨q.1, hA⟩, ← hT_inact b hb] at hm
      have hne : j ≠ b := fun h => hb (h ▸ hj)
      exact Set.disjoint_left.mp (hT_disj hne) ⟨r, rfl⟩ ⟨_, hm.symm⟩
    · exact hcol
  have hBelt_inact_dom : ∀ (b : κ) (hb : b ∉ S_active) (q : ModelBelt3),
      Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩ ∈
        (Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {r | ‖r.2.1‖ < 1})))ᶜ := fun b hb q hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, _, ⟨r, hr_lt, rfl⟩, hrEq⟩
    rcases hBelt_inact_not_act b hb q with ⟨m₁, _, hmEq⟩
    obtain ⟨hge1, _⟩ := (botEmb_hiTube_eq_collarZero_iff H j r m₁).mp (hrEq.trans hmEq.symm)
    have hr_lt' : ‖r.2.1‖ < 1 := hr_lt
    linarith
  let hiBelt3_new : κ → ModelBelt3 → M₁ := fun j q =>
    if hj : j ∈ S_active then H.hiBelt3 j q
    else (peeledSliceToM1Part H S_active
      ⟨Φ.homeo 1 ⟨((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice j hj q⟩,
        hBelt_inact_dom j hj q⟩).1
  have hBelt_inact_out : ∀ (b : κ) (hb : b ∉ S_active) (q : ModelBelt3),
      hiBelt3_new b q ∈ (⋃ j ∈ S_active, U_top H j)ᶜ ∧
      (H.hi.collarHiHomeo.symm (hiBelt3_new b q, 0)).1 =
        (Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩).1 := fun b hb q => by
    rcases hBelt_inact_not_act b hb q with ⟨m₁, hm₁_out, hmEq⟩
    have hz : Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩ =
        ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ := Subtype.ext hmEq.symm
    have hval : hiBelt3_new b q = m₁ := by
      dsimp only [hiBelt3_new]; rw [dif_neg hb]
      have hsub : (⟨Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩,
          hBelt_inact_dom b hb q⟩ :
            ((Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {r | ‖r.2.1‖ < 1})))ᶜ :
              Set (UpperHalfPeeledSlice H S_active))) =
          ⟨⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩,
            hz ▸ hBelt_inact_dom b hb q⟩ := Subtype.ext hz
      rw [hsub]; exact peeledSliceToM1Part_apply_collar H S_active hm₁_out _
    rw [hval]; exact ⟨hm₁_out, hmEq⟩
  -- Build `hiFlow_new` as a direct composition of homeomorphisms (`botEmbPeeledDomHomeo` + `Φ.homeo 1` + `peeledSliceToM1Part`)!
  let M_dom_new : Set M_mid :=
    (⋃ k, (fun q : ModelAttach3 => (attach3_new k q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ
  let M_cod_new : Set M₁ :=
    (⋃ k, hiBelt3_new k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  have hM_dom_inact : ∀ m : M_dom_new, m.1 ∈ (⋃ b : {b : κ // b ∉ S_active},
      (fun q : ModelAttach3 => (H.hi.attach3 b.1 q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ := fun m hmem => by
    rcases mem_iUnion.mp hmem with ⟨⟨b, hb⟩, q, hnotB, hqEq⟩
    exact m.2 (mem_iUnion.mpr ⟨b, q, hnotB, (hattach3_inact b hb q).trans hqEq⟩)
  have hM_dom_Φ_in : ∀ m : M_dom_new,
      Φ.homeo 1 ⟨H.hi.botEmb m.1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact m)⟩ ∈
        (Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {r | ‖r.2.1‖ < 1})))ᶜ := fun m hmem => by
    rcases mem_iUnion₂.mp hmem with ⟨j, hj, _, ⟨r, hr_lt, rfl⟩, hrEq⟩
    have h1 : Φ.homeo 1 ⟨H.hi.botEmb m.1, _⟩ = Φ.homeo 1 ⟨H.hi.botEmb (T_new j r), hT_slice j hj r⟩ :=
      Subtype.ext (hrEq.symm.trans (hΦ_eq j hj r).symm)
    have hm_eq : m.1 = T_new j r := injective_botEmb_upperHalf H (congrArg Subtype.val ((Φ.homeo 1).injective h1))
    let d3 : unitDisk 3 := ⟨r.1.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp r.1.2))⟩
    let d2 : unitDisk 2 := ⟨r.2.1, mem_closedBall_zero_iff.mpr hr_lt.le⟩
    let pH3 := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm (d3, d2)
    have hA : pH3.1 ∈ ModelAttach3 := by
      rw [← modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact r.1.2
    have hnotB : pH3.1 ∉ ModelBelt3 := by
      rw [← modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j), (modelH3ToDiskCap (H.hi_r₀_pos j)).apply_symm_apply]
      exact fun h => ne_of_lt hr_lt (mem_sphere_zero_iff_norm.mp h)
    have hatt : (attach3_new j ⟨pH3.1, hA⟩).1 = T_new j r := by
      change T_new j _ = T_new j r
      congr 1; apply Prod.ext <;> apply Subtype.ext <;>
        simp only [(show (⟨pH3.1, hA.1⟩ : ModelH3) = pH3 from Subtype.ext rfl), pH3,
          Homeomorph.apply_symm_apply, d3, d2]
    exact m.2 (mem_iUnion.mpr ⟨j, ⟨pH3.1, hA⟩, hnotB, hatt.trans hm_eq.symm⟩)
  let hiFlow_fwd : M_dom_new → M_cod_new := fun m =>
    let z := Φ.homeo 1 ⟨H.hi.botEmb m.1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact m)⟩
    let m₁ := peeledSliceToM1Part H S_active ⟨z, hM_dom_Φ_in m⟩
    ⟨m₁.1, fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨k, q, hnotA, hqEq⟩
      by_cases hk : k ∈ S_active
      · dsimp only [hiBelt3_new] at hqEq; rw [dif_pos hk] at hqEq
        exact m₁.2 (mem_iUnion₂.mpr ⟨k, hk, q, hnotA, hqEq⟩)
      · dsimp only [hiBelt3_new] at hqEq; rw [dif_neg hk] at hqEq
        have hpeel := (peeledSliceToM1Part H S_active).injective (Subtype.ext hqEq)
        have hz_eq := (Φ.homeo 1).injective (congrArg Subtype.val hpeel)
        obtain ⟨hA, _⟩ := H.hi_inter_bot_H3 k m.1 ⟨q.1, q.2.1⟩ (congrArg Subtype.val hz_eq).symm
        exact hnotA hA⟩
  have hCod_sub : ∀ m₁ : M_cod_new, m₁.1 ∈ (⋃ j ∈ S_active, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ :=
    fun m₁ hmem => by
      rcases mem_iUnion₂.mp hmem with ⟨j, hj, q, hnotA, hqEq⟩
      refine m₁.2 (mem_iUnion.mpr ⟨j, q, hnotA, ?_⟩)
      dsimp only [hiBelt3_new]; rw [dif_pos hj]; exact hqEq
  have hCod_pre : ∀ m₁ : M_cod_new,
      (Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1 ∈
        (Subtype.val ⁻¹' ((fun x₁ : M₁ => (H.hi.collarHiHomeo.symm (x₁, 0)).1) ''
          (⋃ b : {b : κ // b ∉ S_active}, H.hiBelt3 b.1 '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})))ᶜ := fun m₁ hmem => by
    rcases hmem with ⟨x₁, hx₁, hxEq⟩
    rcases mem_iUnion.mp hx₁ with ⟨⟨b, hb⟩, q, hnotA, rfl⟩
    dsimp only at hxEq
    rw [H.hiBelt3_collar b q] at hxEq
    have h1 : (peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩ =
        ⟨Φ.homeo 1 ⟨((H.hi.h3Chart b).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice b hb q⟩, hBelt_inact_dom b hb q⟩ := by
      apply Subtype.ext
      apply (Φ.homeo 1).symm.injective
      rw [(Φ.homeo 1).symm_apply_apply]
      exact Subtype.ext hxEq.symm
    have h2 : m₁.1 = hiBelt3_new b q := by
      dsimp only [hiBelt3_new]; rw [dif_neg hb, ← h1]
      exact (congrArg Subtype.val ((peeledSliceToM1Part H S_active).apply_symm_apply ⟨m₁.1, hCod_sub m₁⟩)).symm
    exact m₁.2 (mem_iUnion.mpr ⟨b, q, hnotA, h2.symm⟩)
  let hiFlow_bwd : M_cod_new → M_dom_new := fun m₁ =>
    let x := (Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1
    let m := (botEmbPeeledDomHomeo H S_active).symm ⟨x, hCod_pre m₁⟩
    ⟨m.1, fun hmem => by
      rcases mem_iUnion.mp hmem with ⟨k, q, hnotB, hqEq⟩
      by_cases hk : k ∈ S_active
      · have hbot_m : H.hi.botEmb m.1 = x.1 :=
          congrArg (fun p => p.1.1) ((botEmbPeeledDomHomeo H S_active).apply_symm_apply ⟨x, hCod_pre m₁⟩)
        set d := modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩
        have hd1 : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2)
        have hd2_lt : ‖d.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2)
          (fun h => hnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h)))
        let qT : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
          (⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1⟩, ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith)⟩)
        have hm_eq : m.1 = T_new k qT := hqEq.symm
        have hx_eq : x = ⟨H.hi.botEmb (T_new k qT), hT_slice k hk qT⟩ := Subtype.ext (hbot_m.symm.trans (congrArg H.hi.botEmb hm_eq))
        have hΦx : (Φ.homeo 1 x).1 = H.hi.botEmb (H.hiTube k qT) := by rw [hx_eq]; exact hΦ_eq k hk qT
        have hmem_bad : ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1.1 ∈
            ⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {r | ‖r.2.1‖ < 1}) := by
          have : ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1 = Φ.homeo 1 x :=
            ((Φ.homeo 1).apply_symm_apply _).symm
          rw [this, hΦx]
          exact mem_iUnion₂.mpr ⟨k, hk, H.hiTube k qT, ⟨qT, hd2_lt, rfl⟩, rfl⟩
        exact ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).2 hmem_bad
      · exact m.2 (mem_iUnion.mpr ⟨⟨k, hk⟩, q, hnotB, (hattach3_inact k hk q).symm.trans hqEq⟩)⟩
  let hiFlow_new : M_dom_new ≃ₜ M_cod_new :=
    { toFun := hiFlow_fwd
      invFun := hiFlow_bwd
      left_inv := fun m => by
        apply Subtype.ext
        change ((botEmbPeeledDomHomeo H S_active).symm _).1 = m.1
        have h1 : (peeledSliceToM1Part H S_active).symm ⟨(hiFlow_fwd m).1, hCod_sub (hiFlow_fwd m)⟩ =
            ⟨Φ.homeo 1 ⟨H.hi.botEmb m.1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact m)⟩, hM_dom_Φ_in m⟩ :=
          (peeledSliceToM1Part H S_active).symm_apply_apply _
        have h2 : (⟨(Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨(hiFlow_fwd m).1, hCod_sub (hiFlow_fwd m)⟩).1,
            hCod_pre (hiFlow_fwd m)⟩ : _) = botEmbPeeledDomHomeo H S_active ⟨m.1, hM_dom_inact m⟩ := by
          apply Subtype.ext
          change (Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨(hiFlow_fwd m).1, hCod_sub (hiFlow_fwd m)⟩).1 = _
          rw [h1]; exact (Φ.homeo 1).symm_apply_apply _
        rw [h2]; exact congrArg Subtype.val ((botEmbPeeledDomHomeo H S_active).symm_apply_apply ⟨m.1, hM_dom_inact m⟩)
      right_inv := fun m₁ => by
        apply Subtype.ext
        change (peeledSliceToM1Part H S_active _).1 = m₁.1
        have h1 : H.hi.botEmb (hiFlow_bwd m₁).1 =
            ((Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1).1 :=
          congrArg (fun p => p.1.1) ((botEmbPeeledDomHomeo H S_active).apply_symm_apply _)
        have h2 : Φ.homeo 1 ⟨H.hi.botEmb (hiFlow_bwd m₁).1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact (hiFlow_bwd m₁))⟩ =
            ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1 := by
          have : (⟨H.hi.botEmb (hiFlow_bwd m₁).1, botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact (hiFlow_bwd m₁))⟩ :
              UpperHalfPeeledSlice H S_active) =
              (Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩).1 := Subtype.ext h1
          rw [this, (Φ.homeo 1).apply_symm_apply]
        have h3 : (⟨Φ.homeo 1 ⟨H.hi.botEmb (hiFlow_bwd m₁).1, _⟩, hM_dom_Φ_in (hiFlow_bwd m₁)⟩ : _) =
            (peeledSliceToM1Part H S_active).symm ⟨m₁.1, hCod_sub m₁⟩ := Subtype.ext h2
        rw [h3]; exact congrArg Subtype.val ((peeledSliceToM1Part H S_active).apply_symm_apply ⟨m₁.1, hCod_sub m₁⟩)
      continuous_toFun :=
        (continuous_subtype_val.comp ((peeledSliceToM1Part H S_active).continuous.comp
          (((Φ.homeo 1).continuous.comp ((H.hi.continuous_botEmb.comp continuous_subtype_val).subtype_mk _)).subtype_mk _))).subtype_mk _
      continuous_invFun :=
        (continuous_subtype_val.comp ((botEmbPeeledDomHomeo H S_active).symm.continuous.comp
          (((Φ.homeo 1).symm.continuous.comp (continuous_subtype_val.comp
            ((peeledSliceToM1Part H S_active).symm.continuous.comp (continuous_subtype_val.subtype_mk hCod_sub)))).subtype_mk _))).subtype_mk _ }
  -- Verify `hi_collar_0`: for ANY `x ∈ UpperHalfPeeledSlice \ ⋃ j ∈ S_active, botEmb '' (hiTube j '' {‖w‖ < 1})`,
  -- `eCol (peeledSliceToM1Part x, 0) = ((Φ.homeo 1).symm x).1`!
  have heCol_zero : ∀ x : ((Subtype.val ⁻¹' (⋃ j ∈ S_active, H.hi.botEmb '' (H.hiTube j '' {r | ‖r.2.1‖ < 1})))ᶜ :
      Set (UpperHalfPeeledSlice H S_active)),
      (eCol ((peeledSliceToM1Part H S_active x).1, 0)).1 = ((Φ.homeo 1).symm x.1).1 := fun x => by
    rcases x.1.2 with hbot | ⟨m₁, hm₁_out, hmEq⟩
    · rcases mem_iUnion₂.mp hbot with ⟨j, hj, _, ⟨q, rfl⟩, hqEq⟩
      have hge1 : 1 ≤ ‖q.2.1‖ := le_of_not_gt fun hlt =>
        x.2 (mem_iUnion₂.mpr ⟨j, hj, H.hiTube j q, ⟨q, hlt, rfl⟩, hqEq⟩)
      have hx_sub : x.1 = ⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩ := Subtype.ext hqEq.symm
      have hm₁_val : (peeledSliceToM1Part H S_active x).1 =
          (H.hiFlow ⟨H.hiTube j q, (hiTube_mem_hiFlowDom_iff H j q).mpr hge1⟩).1 := by
        have hx' : x = ⟨⟨H.hi.botEmb (H.hiTube j q), botEmb_hiTube_mem_peeledSlice H S_active hj q⟩, hx_sub ▸ x.2⟩ := Subtype.ext hx_sub
        rw [hx']; exact peeledSliceToM1Part_apply_tube H S_active hj q hge1 _
      have hw_pos : 0 < ‖q.2.1‖ := by linarith
      have hx_norm : ‖‖q.2.1‖ • q.1.1‖ = ‖q.2.1‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp q.1.2, mul_one]
      let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
        (⟨‖q.2.1‖ • q.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; exact mem_closedBall_zero_iff.mp q.2.2)⟩,
         ⟨‖q.2.1‖⁻¹ • q.2.1, by
           change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
             abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩)
      have htop_eq : topSliceUpperHalf H j pj = (peeledSliceToM1Part H S_active x).1 := by
        rw [hm₁_val, topSliceUpperHalf_ge_one H j pj (by change 1 ≤ ‖‖q.2.1‖ • q.1.1‖; rw [hx_norm]; exact hge1)]
        apply congrArg (fun z => (H.hiFlow z).1); apply Subtype.ext; apply congrArg (H.hiTube j); apply Prod.ext <;> apply Subtype.ext
        · change ‖‖q.2.1‖ • q.1.1‖⁻¹ • (‖q.2.1‖ • q.1.1) = q.1.1
          rw [hx_norm, smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
        · change ‖‖q.2.1‖ • q.1.1‖ • (‖q.2.1‖⁻¹ • q.2.1) = q.2.1
          rw [hx_norm, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
      rw [← htop_eq, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hj pj 0 hs₀0.le]
      have hbot_eq : (⟨(pj.1.1, (1 + (0 : unitInterval).1 / s₀) • pj.2.1),
          ⟨mem_closedBall_zero_iff.mp pj.1.2, by
            change ‖(1 + (0 : ℝ) / s₀) • pj.2.1‖ ≤ 2
            rw [zero_div, add_zero, one_smul, mem_sphere_zero_iff_norm.mp pj.2.2]; norm_num,
           Or.inr (by
            change 1 ≤ ‖(1 + (0 : ℝ) / s₀) • pj.2.1‖
            rw [zero_div, add_zero, one_smul, mem_sphere_zero_iff_norm.mp pj.2.2])⟩⟩ : L5) =
          ⟨(tubeToL5Bot q).1, (tubeToL5Bot q).2.1⟩ := by
        apply Subtype.ext
        change (‖q.2.1‖ • q.1.1, (1 + (0 : ℝ) / s₀) • (‖q.2.1‖⁻¹ • q.2.1)) = tubeToL5BotFun q
        unfold tubeToL5BotFun; rw [zero_div, add_zero, one_smul]
        split_ifs with hw1
        · have h1 : ‖q.2.1‖ = 1 := le_antisymm hw1 hge1
          rw [h1, one_smul, inv_one, one_smul]
        · rfl
      rw [hbot_eq, embL5Slide_tubeToL5Bot]
      have hΦ_inv : (Φ.homeo 1).symm x.1 = ⟨H.hi.botEmb (T_new j q), hT_slice j hj q⟩ := by
        apply (Φ.homeo 1).injective; rw [(Φ.homeo 1).apply_symm_apply]
        exact Subtype.ext (hqEq.symm.trans (hΦ_eq j hj q).symm)
      rw [hΦ_inv]
    · have hx_sub : x.1 = ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ := Subtype.ext hmEq.symm
      have hm₁_val : (peeledSliceToM1Part H S_active x).1 = m₁ := by
        have hx' : x = ⟨⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩, hx_sub ▸ x.2⟩ := Subtype.ext hx_sub
        rw [hx']; exact peeledSliceToM1Part_apply_collar H S_active hm₁_out _
      have hs0_le : (0 : unitInterval).1 ≤ s₀ / 4 := by change (0 : ℝ) ≤ s₀ / 4; linarith
      rw [hm₁_val, slideCollarHomeo_apply_out_lo H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hm₁_out 0 hs0_le]
      have h0 : (⟨(0 : unitInterval).1 / s₀, div_nonneg (0 : unitInterval).2.1 hs₀0.le,
          (div_le_iff₀ hs₀0).mpr (by change (0 : ℝ) ≤ 1 / 4 * s₀; linarith)⟩ : Set.Icc (0 : ℝ) (1 / 4)) =
          ⟨0, le_rfl, by norm_num⟩ := Subtype.ext (zero_div s₀)
      rw [h0, twistCollarHomeo_upperHalf_zero, ← hx_sub]
  refine
    { hi := hi'
      hiBelt3 := hiBelt3_new
      continuous_hiBelt3 := fun j => by
        dsimp only [hiBelt3_new]; split_ifs with hj
        · exact H.continuous_hiBelt3 j
        · exact continuous_subtype_val.comp ((peeledSliceToM1Part H S_active).continuous.comp
            (((Φ.homeo 1).continuous.comp ((continuous_subtype_val.comp
              ((H.hi.h3Chart j).symm.continuous.comp (continuous_subtype_val.subtype_mk _))).subtype_mk _)).subtype_mk _))
      injective_hiBelt3 := fun j q₁ q₂ hEq => by
        dsimp only [hiBelt3_new] at hEq; split_ifs at hEq with hj
        · exact H.injective_hiBelt3 j hEq
        · have h1 := (peeledSliceToM1Part H S_active).injective (Subtype.ext hEq)
          have h2 := (Φ.homeo 1).injective (congrArg Subtype.val h1)
          have h3 := (H.hi.h3Chart j).symm.injective (Subtype.ext (congrArg (fun z : UpperHalfPeeledSlice H S_active => z.1) h2))
          exact Subtype.ext (congrArg (fun p : ModelH3 => p.1) h3)
      disjoint_hiBelt3 := fun j₁ j₂ hne => by
        change Disjoint _ _; rw [Set.disjoint_left]; rintro m₁ ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
        by_cases h1 : j₁ ∈ S_active
        · by_cases h2 : j₂ ∈ S_active
          · dsimp only [hiBelt3_new] at hEq; rw [dif_pos h1, dif_pos h2] at hEq
            exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne) ⟨q₁, rfl⟩ ⟨q₂, hEq⟩
          · have hout := (hBelt_inact_out j₂ h2 q₂).1
            have hm₁_val : hiBelt3_new j₁ q₁ = H.hiBelt3 j₁ q₁ := by dsimp only [hiBelt3_new]; rw [dif_pos h1]
            exact hout (mem_iUnion₂.mpr ⟨j₁, h1, range_hiBelt3_subset_U_top H j₁ ⟨q₁, hm₁_val.symm.trans hEq.symm⟩⟩)
        · by_cases h2 : j₂ ∈ S_active
          · have hout := (hBelt_inact_out j₁ h1 q₁).1
            have hm₁_val : hiBelt3_new j₂ q₂ = H.hiBelt3 j₂ q₂ := by dsimp only [hiBelt3_new]; rw [dif_pos h2]
            exact hout (mem_iUnion₂.mpr ⟨j₂, h2, range_hiBelt3_subset_U_top H j₂ ⟨q₂, hm₁_val.symm.trans hEq⟩⟩)
          · dsimp only [hiBelt3_new] at hEq; rw [dif_neg h1, dif_neg h2] at hEq
            have hp := (peeledSliceToM1Part H S_active).injective (Subtype.ext hEq)
            have hΦ := (Φ.homeo 1).injective (congrArg Subtype.val hp)
            exact Set.disjoint_left.mp (H.hi.disjoint_H3 hne)
              ((H.hi.h3Chart j₁).symm _).2 ((congrArg Subtype.val hΦ) ▸ ((H.hi.h3Chart j₂).symm _).2)
      locallyFinite_hiBelt3 := by
        have hact : LocallyFinite (fun j : κ => if j ∈ S_active then Set.range (H.hiBelt3 j) else ∅) :=
          H.locallyFinite_hiBelt3.subset fun j => by split_ifs <;> [exact Subset.rfl; exact empty_subset _]
        have hinact : LocallyFinite (fun j : κ => if j ∉ S_active then Set.range (hiBelt3_new j) else ∅) := by
          -- Pull back local finiteness of `H.hi.H3` through `(peeledSliceToM1Part ∘ Φ.homeo 1).symm`!
          have hH3_slice : LocallyFinite (fun j : κ => (Subtype.val ⁻¹' H.hi.H3 j : Set (UpperHalfPeeledSlice H S_active))) :=
            H.hi.locallyFinite_H3.preimage_continuous continuous_subtype_val
          have hH3_Φ : LocallyFinite (fun j : κ => ((Φ.homeo 1).symm ⁻¹' (Subtype.val ⁻¹' H.hi.H3 j) : Set (UpperHalfPeeledSlice H S_active))) :=
            hH3_slice.preimage_continuous (Φ.homeo 1).symm.continuous
          have hH3_dom : LocallyFinite (fun j : κ =>
              (Subtype.val ⁻¹' ((Φ.homeo 1).symm ⁻¹' (Subtype.val ⁻¹' H.hi.H3 j)) :
                Set ((Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ :
                  Set (UpperHalfPeeledSlice H S_active)))) :=
            hH3_Φ.preimage_continuous continuous_subtype_val
          have hH3_cod : LocallyFinite (fun j : κ =>
              ((peeledSliceToM1Part H S_active).symm ⁻¹'
                (Subtype.val ⁻¹' ((Φ.homeo 1).symm ⁻¹' (Subtype.val ⁻¹' H.hi.H3 j))) :
                Set ((⋃ k ∈ S_active, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁))) :=
            hH3_dom.preimage_continuous (peeledSliceToM1Part H S_active).symm.continuous
          intro m₁
          by_cases hm₁ : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ
          · have hm₁_cod : m₁ ∈ (⋃ k ∈ S_active, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨k, hk, q, _, hqEq⟩
              exact hm₁ (mem_iUnion₂.mpr ⟨k, hk, range_hiBelt3_subset_U_top H k ⟨q, hqEq⟩⟩)
            obtain ⟨O, hOnhds, hOfin⟩ := hH3_cod ⟨m₁, hm₁_cod⟩
            rw [nhds_induced] at hOnhds
            rcases hOnhds with ⟨G, hGnhds, hGsub⟩
            refine ⟨G, hGnhds, hOfin.subset ?_⟩
            rintro j ⟨y, hyj, hyG⟩
            by_cases hj : j ∈ S_active
            · simp only [hj, not_true_eq_false, ↓reduceIte] at hyj; exact hyj.elim
            · simp only [hj, not_false_eq_true, ↓reduceIte] at hyj
              rcases hyj with ⟨q, rfl⟩
              have hy_cod : hiBelt3_new j q ∈ (⋃ k ∈ S_active, H.hiBelt3 k '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ := fun hmem => by
                rcases mem_iUnion₂.mp hmem with ⟨k, hk, r, _, hrEq⟩
                exact (hBelt_inact_out j hj q).1 (mem_iUnion₂.mpr ⟨k, hk, range_hiBelt3_subset_U_top H k ⟨r, hrEq⟩⟩)
              refine ⟨⟨hiBelt3_new j q, hy_cod⟩, ?_, hGsub hyG⟩
              change ((Φ.homeo 1).symm ((peeledSliceToM1Part H S_active).symm ⟨hiBelt3_new j q, hy_cod⟩).1).1 ∈ H.hi.H3 j
              have hpeel : (peeledSliceToM1Part H S_active).symm ⟨hiBelt3_new j q, hy_cod⟩ =
                  ⟨Φ.homeo 1 ⟨((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice j hj q⟩, hBelt_inact_dom j hj q⟩ := by
                apply (peeledSliceToM1Part H S_active).injective
                rw [(peeledSliceToM1Part H S_active).apply_symm_apply]; apply Subtype.ext
                dsimp only [hiBelt3_new]; rw [dif_neg hj]
              rw [hpeel]; dsimp only; rw [(Φ.homeo 1).symm_apply_apply]
              exact ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).2
          · rw [Set.mem_compl_iff, not_not] at hm₁
            refine ⟨⋃ k ∈ S_active, U_top H k, (isOpen_biUnion fun k _ => isOpen_U_top H k).mem_nhds hm₁,
              Set.finite_empty.subset ?_⟩
            rintro j ⟨y, hyj, hyU⟩
            by_cases hj : j ∈ S_active
            · simp only [hj, not_true_eq_false, ↓reduceIte] at hyj; exact hyj.elim
            · simp only [hj, not_false_eq_true, ↓reduceIte] at hyj
              rcases hyj with ⟨q, rfl⟩
              exact (hBelt_inact_out j hj q).1 hyU
        intro m₁
        obtain ⟨O₁, hO₁, hf₁⟩ := hact m₁
        obtain ⟨O₂, hO₂, hf₂⟩ := hinact m₁
        refine ⟨O₁ ∩ O₂, Filter.inter_mem hO₁ hO₂, (hf₁.union hf₂).subset ?_⟩
        rintro j ⟨y, ⟨q, rfl⟩, hy₁, hy₂⟩
        by_cases hj : j ∈ S_active
        · left; refine ⟨hiBelt3_new j q, ?_, hy₁⟩
          simp only [hj, ↓reduceIte]; exact ⟨q, (by dsimp only [hiBelt3_new]; rw [dif_pos hj] : hiBelt3_new j q = H.hiBelt3 j q).symm⟩
        · right; refine ⟨hiBelt3_new j q, ?_, hy₂⟩
          simp only [hj, not_false_eq_true, ↓reduceIte]; exact ⟨q, rfl⟩
      hiBelt3_collar := fun j q => by
        change (eCol (hiBelt3_new j q, 0)).1 = ((h3Chart_new j).symm ⟨q.1, q.2.1⟩).1
        by_cases hj : j ∈ S_active
        · rw [hh3Chart_act j hj ⟨q.1, q.2.1⟩]
          have hbelt_act : hiBelt3_new j q = H.hiBelt3 j q := by dsimp only [hiBelt3_new]; rw [dif_pos hj]
          rw [hbelt_act]
          set d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
          have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
          have hd2 : ‖d.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2)
          let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
            (⟨d.1.1, mem_closedBall_zero_iff.mpr (by linarith)⟩, ⟨d.2.1, mem_sphere_zero_iff_norm.mpr hd2⟩)
          have htop : topSliceUpperHalf H j pj = H.hiBelt3 j q := by
            rw [topSliceUpperHalf_le_one H j pj hd1]; unfold hiBelt3DiskCap; dsimp only
            congr 1; apply Subtype.ext
            have hd_eq : ((⟨d.1.1, mem_closedBall_zero_iff.mpr hd1⟩ : unitDisk 3),
                (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq hd2)⟩ : unitDisk 2)) = d := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
            have hinv := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩
            exact congrArg (fun p : ModelH3 => p.1) ((congrArg (modelH3ToDiskCap (H.hi_r₀_pos j)).symm hd_eq).trans hinv)
          rw [← htop, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hj pj 0 hs₀0.le]
          congr 1; apply Subtype.ext; apply Prod.ext
          · rfl
          · change (1 + (0 : ℝ) / s₀) • d.2.1 = d.2.1; rw [zero_div, add_zero, one_smul]
        · rw [hh3Chart_inact j hj ⟨q.1, q.2.1⟩]
          have hbelt_inact : hiBelt3_new j q = (peeledSliceToM1Part H S_active
              ⟨Φ.homeo 1 ⟨((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1, hBelt_inact_slice j hj q⟩,
                hBelt_inact_dom j hj q⟩).1 := by dsimp only [hiBelt3_new]; rw [dif_neg hj]
          rw [hbelt_inact, heCol_zero, (Φ.homeo 1).symm_apply_apply]
      hiFlow := hiFlow_new
      hiFlow_collar := fun m => by
        change (eCol ((hiFlow_fwd m).1, 0)).1 = H.hi.botEmb m.1
        dsimp only [hiFlow_fwd]
        rw [heCol_zero, (Φ.homeo 1).symm_apply_apply]
      hiFlow_corner := fun j q hB hm => by
        change (hiFlow_fwd ⟨(attach3_new j q).1, hm⟩).1 = hiBelt3_new j ⟨q.1, hB⟩
        dsimp only [hiFlow_fwd, hiBelt3_new]
        split_ifs with hj
        · set d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
          have hd1 : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2)
          have hd2 : ‖d.2.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr hB)
          let qT : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
            (⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1⟩, ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith)⟩)
          have hΦ1 : Φ.homeo 1 ⟨H.hi.botEmb (attach3_new j q).1,
                botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact ⟨(attach3_new j q).1, hm⟩)⟩ =
              ⟨H.hi.botEmb (H.hiTube j qT), botEmb_hiTube_mem_peeledSlice H S_active hj qT⟩ :=
            Subtype.ext (hΦ_eq j hj qT)
          have hsub : (⟨Φ.homeo 1 ⟨H.hi.botEmb (attach3_new j q).1,
                botEmb_mem_peeledSlice_of_not_inactive_C H S_active (hM_dom_inact ⟨(attach3_new j q).1, hm⟩)⟩,
                hM_dom_Φ_in ⟨(attach3_new j q).1, hm⟩⟩ :
                ((Subtype.val ⁻¹' (⋃ k ∈ S_active, H.hi.botEmb '' (H.hiTube k '' {r | ‖r.2.1‖ < 1})))ᶜ :
                  Set (UpperHalfPeeledSlice H S_active))) =
              ⟨⟨H.hi.botEmb (H.hiTube j qT), botEmb_hiTube_mem_peeledSlice H S_active hj qT⟩,
                hΦ1 ▸ hM_dom_Φ_in ⟨(attach3_new j q).1, hm⟩⟩ :=
            Subtype.ext hΦ1
          rw [hsub, peeledSliceToM1Part_apply_tube H S_active hj qT (by change 1 ≤ ‖d.2.1‖; linarith)]
          have hfl := hiBelt3DiskCap_eq_hiFlow_of_norm_eq_one H j ⟨d.1.1, mem_closedBall_zero_iff.mpr hd1.le⟩ hd1
            ⟨d.2.1, mem_sphere_zero_iff_norm.mpr hd2⟩ (by exact (hiTube_mem_hiFlowDom_iff H j qT).mpr (by change 1 ≤ ‖d.2.1‖; linarith))
          rw [hfl]; unfold hiBelt3DiskCap; dsimp only; congr 1; apply Subtype.ext
          have hd_eq : ((⟨d.1.1, mem_closedBall_zero_iff.mpr hd1.le⟩ : unitDisk 3),
              (⟨d.2.1, mem_closedBall_zero_iff.mpr hd2.le⟩ : unitDisk 2)) = d := Prod.ext (Subtype.ext rfl) (Subtype.ext rfl)
          have hinv := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩
          exact congrArg (fun p : ModelH3 => p.1) ((congrArg (modelH3ToDiskCap (H.hi_r₀_pos j)).symm hd_eq).trans hinv)
        · apply congrArg (fun z => (peeledSliceToM1Part H S_active z).1)
          apply Subtype.ext; apply congrArg (Φ.homeo 1); apply Subtype.ext
          change H.hi.botEmb (attach3_new j q).1 = ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1
          rw [hattach3_inact j hj q, H.hi.botEmb_attach3]
      hi_inter_collar_H3 := fun j m₁ s q hEq => by
        change (eCol (m₁, s)).1 = ((h3Chart_new j).symm q).1 at hEq
        by_cases hj : j ∈ S_active
        · set d := modelH3ToDiskCap (H.hi_r₀_pos j) q
          have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
          have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
          let pH : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
          have hRhs : ((h3Chart_new j).symm q).1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH :=
            hh3Chart_act j hj q
          rw [hRhs] at hEq
          -- `(eCol (m₁, s)).1 = embL5Slide j pH` forces `(m₁, s) ∈ K j`!
          have hmem_K : (m₁, s) ∈ Set.range (topSliceUpperHalf H j) ×ˢ Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩ := by
            by_contra hnotK
            by_cases hU : (m₁, s) ∈ ⋃ k : S_active, U_top H k.1 ×ˢ Set.Ico (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩
            · rcases mem_iUnion.mp hU with ⟨⟨k, hk⟩, ⟨p, _, hpEq⟩, hs0, hs_lt⟩
              have hkj : k = j := by
                by_contra hne
                dsimp only at hpEq
                rw [← hpEq, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hk p s hs_lt.le] at hEq
                exact Set.disjoint_left.mp (disjoint_embL5Slide H S_active hs₀0 hs₀1 T_new hT_disj hT_slice Φ hΦ_eq hk hj hne)
                  ⟨_, rfl⟩ ⟨pH, hEq.symm⟩
              subst hkj; exact hnotK ⟨⟨p, hpEq⟩, hs0, hs_lt.le⟩
            · -- `(m₁, s) ∈ slideCollarOutDom`:
              have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
                rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU_k⟩
                exact hU (mem_iUnion.mpr ⟨⟨k, hk⟩, hU_k⟩)
              have heCol_out : (eCol (m₁, s)).1 = (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩).1 :=
                slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hout
              have hmem_out : embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH ∈
                  (slideCollarLoOut H S_active hs₀0 hs₀1 Φ ∪ slideCollarHiOut H S_active hs₀0 hs₀1) := by
                rw [← hEq, heCol_out]
                exact (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩).2
              -- Since `‖pH.1.1‖ ≤ 1 < 2` and `‖pH.1.2‖ ≤ 1 < 2`, `pH` cannot lie in `slideCollarLoOut ∪ slideCollarHiOut`!
              rcases hmem_out with hlo | hhi
              · have hpC : pH.1 ∈ L5Collar :=
                  (embL5Slide_mem_peeledCollar_iff H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pH).mp
                    (by rcases hlo with ⟨z, _, hzEq⟩; exact hzEq ▸ z.2)
                rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH hpC] at hlo
                rcases hlo with ⟨_, ⟨⟨x₀, t₀⟩, ⟨⟨z₀, ⟨m₁', hm₁'_out, hmEq⟩, rfl⟩, _⟩, rfl⟩, htwEq⟩
                have htw := (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ).injective (Subtype.ext htwEq)
                set qt := peelCollarL5Homeo.symm ⟨pH.1, hpC⟩
                have hΦ1 := congrArg (fun u => (Φ.homeo 1 u).1) (congrArg Prod.fst htw).symm
                rw [hΦ_eq j hj qt.1, (Φ.homeo 1).apply_symm_apply, ← hmEq] at hΦ1
                obtain ⟨hge1, hm₁_fl⟩ := (botEmb_hiTube_eq_collarZero_iff H j qt.1 m₁').mp hΦ1
                have hqt_lt2 : ‖qt.1.2.1‖ < 2 := by
                  have hpeel : peelCollarL5Homeo qt = ⟨pH.1, hpC⟩ := peelCollarL5Homeo.apply_symm_apply _
                  have hpx : ‖(peelCollarL5Fun qt).1‖ ≤ 1 := by
                    change ‖(peelCollarL5Homeo qt).1.1‖ ≤ 1; rw [hpeel]; exact hd1
                  unfold peelCollarL5Fun at hpx; dsimp only at hpx; split_ifs at hpx with hw1
                  · linarith
                  · push Not at hw1
                    have hc : 0 < ‖qt.1.2.1‖ - qt.2.1 * (2 - ‖qt.1.2.1‖) := by
                      nlinarith [mem_closedBall_zero_iff.mp qt.1.2.2, qt.2.2.1, qt.2.2.2]
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc, mem_sphere_zero_iff_norm.mp qt.1.1.2, mul_one] at hpx
                    nlinarith [mem_closedBall_zero_iff.mp qt.1.2.2, qt.2.2.1, qt.2.2.2]
                have hm₁_U : m₁' ∈ U_top H j := by
                  have hw_pos : 0 < ‖qt.1.2.1‖ := by linarith
                  have hx_norm : ‖‖qt.1.2.1‖ • qt.1.1.1‖ = ‖qt.1.2.1‖ := by
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hw_pos, mem_sphere_zero_iff_norm.mp qt.1.1.2, mul_one]
                  let pj : Metric.closedBall (0 : Euc 3) 2 × unitSphere 2 :=
                    (⟨‖qt.1.2.1‖ • qt.1.1.1, mem_closedBall_zero_iff.mpr (by rw [hx_norm]; exact hqt_lt2.le)⟩,
                     ⟨‖qt.1.2.1‖⁻¹ • qt.1.2.1, by
                       change _ ∈ Metric.sphere _ _; rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_eq_abs, abs_inv,
                         abs_of_pos hw_pos, inv_mul_cancel₀ hw_pos.ne']⟩)
                  refine ⟨pj, by change ‖‖qt.1.2.1‖ • qt.1.1.1‖ < 2; rw [hx_norm]; exact hqt_lt2, ?_⟩
                  rw [hm₁_fl, topSliceUpperHalf_ge_one H j pj (by change 1 ≤ ‖‖qt.1.2.1‖ • qt.1.1.1‖; rw [hx_norm]; exact hge1)]
                  apply congrArg (fun z => (H.hiFlow z).1); apply Subtype.ext; apply congrArg (H.hiTube j); apply Prod.ext <;> apply Subtype.ext
                  · change ‖‖qt.1.2.1‖ • qt.1.1.1‖⁻¹ • (‖qt.1.2.1‖ • qt.1.1.1) = qt.1.1.1
                    rw [hx_norm, smul_smul, inv_mul_cancel₀ hw_pos.ne', one_smul]
                  · change ‖‖qt.1.2.1‖ • qt.1.1.1‖ • (‖qt.1.2.1‖⁻¹ • qt.1.2.1) = qt.1.2.1
                    rw [hx_norm, smul_smul, mul_inv_cancel₀ hw_pos.ne', one_smul]
                exact hm₁'_out (mem_iUnion₂.mpr ⟨j, hj, hm₁_U⟩)
              · rcases hhi with ⟨⟨m₁', s'⟩, ⟨_, hs'_ge⟩, hcolEq⟩
                have hpI : pH.1 ∈ L5Inner := by
                  by_cases hpC : pH.1 ∈ L5Collar
                  · rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH hpC] at hcolEq
                    obtain ⟨ht14, _⟩ := inter_slideCollarLoOut_HiOut H S_active hs₀0 hs₀1 Φ hs'_ge hcolEq.symm
                    have hpeel : peelCollarL5Homeo ((peelCollarL5Homeo.symm ⟨pH.1, hpC⟩).1, (peelCollarL5Homeo.symm ⟨pH.1, hpC⟩).2) = ⟨pH.1, hpC⟩ := by
                      rw [Prod.mk.eta]; exact peelCollarL5Homeo.apply_symm_apply _
                    have := (peelCollarL5Homeo_mem_L5Inner_iff (peelCollarL5Homeo.symm ⟨pH.1, hpC⟩).1 (peelCollarL5Homeo.symm ⟨pH.1, hpC⟩).2).mpr ht14
                    rwa [hpeel] at this
                  · exact ⟨pH.2, by by_cases h : ‖pH.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hpC ⟨pH.2, h.le, h'.le⟩⟩
                rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pH hpI,
                  embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le pH ⟨hd1, hd2⟩] at hcolEq
                obtain ⟨_, hs0', _⟩ := H.hi_inter_collar_H3 j m₁' s' _ hcolEq
                have hs'_ge' : s₀ / 4 ≤ s'.1 := hs'_ge
                have : s'.1 = 0 := congrArg Subtype.val hs0'; linarith
          rcases hmem_K with ⟨⟨p, hpEq⟩, _, hs_le⟩
          dsimp only at hpEq
          rw [← hpEq, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hj p s hs_le] at hEq
          have hpL5 := injective_embL5Slide H S_active hs₀0 hs₀1 T_new hT_inj hT_slice Φ hΦ_eq j hj hEq
          have h1 : p.1.1 = d.1.1 := congrArg (fun z : L5 => z.1.1) hpL5
          have h2 : (1 + s.1 / s₀) • p.2.1 = d.2.1 := congrArg (fun z : L5 => z.1.2) hpL5
          have hr_pos : 0 < 1 + s.1 / s₀ := by linarith [div_nonneg s.2.1 hs₀0.le]
          have hnorm_d2 : ‖d.2.1‖ = 1 + s.1 / s₀ := by
            rw [← h2, norm_smul, Real.norm_eq_abs, abs_of_pos hr_pos, mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
          have hs0 : s = 0 := Subtype.ext (by
            have : s.1 / s₀ ≤ 0 := by linarith
            exact le_antisymm ((div_nonpos_iff.mp this).resolve_left (fun h => by linarith [h.2])).1 s.2.1)
          have hnd2_eq1 : ‖d.2.1‖ = 1 := by rw [hnorm_d2, show s.1 = 0 from congrArg Subtype.val hs0, zero_div, add_zero]
          have hB : q.1 ∈ ModelBelt3 := (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) q).mp (mem_sphere_zero_iff_norm.mpr hnd2_eq1)
          refine ⟨hB, hs0, ?_⟩
          dsimp only [hiBelt3_new]; rw [dif_pos hj, ← hpEq, topSliceUpperHalf_le_one H j p (by rw [h1]; exact hd1)]
          unfold hiBelt3DiskCap; dsimp only; congr 1; apply Subtype.ext
          have hp2_eq : p.2.1 = d.2.1 := by
            rw [show s.1 = 0 from congrArg Subtype.val hs0, zero_div, add_zero, one_smul] at h2; exact h2
          have hd_eq : ((⟨p.1.1, mem_closedBall_zero_iff.mpr (by rw [h1]; exact hd1)⟩ : unitDisk 3),
              (⟨p.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp p.2.2))⟩ : unitDisk 2)) = d :=
            Prod.ext (Subtype.ext h1) (Subtype.ext hp2_eq)
          have hinv := (modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply q
          exact congrArg (fun p : ModelH3 => p.1) ((congrArg (modelH3ToDiskCap (H.hi_r₀_pos j)).symm hd_eq).trans hinv)
        · -- `j ∉ S_active`: `((h3Chart_new j).symm q).1 = ((H.hi.h3Chart j).symm q).1 ∈ H.hi.H3 j`!
          have hRhs : ((h3Chart_new j).symm q).1 = ((H.hi.h3Chart j).symm q).1 :=
            hh3Chart_inact j hj q
          rw [hRhs] at hEq
          -- Since `embL5Slide k` is disjoint from `H.hi.H3 j` for `k ∈ S_active`, `(m₁, s) ∈ slideCollarOutDom`!
          have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := fun hmem => by
            rcases mem_iUnion₂.mp hmem with ⟨k, hk, ⟨p, _, hpEq⟩, _, hs_lt⟩
            dsimp only at hpEq
            rw [← hpEq, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hk p s hs_lt.le] at hEq
            exact Set.disjoint_left.mp (embL5Slide_disjoint_H3_inactive H S_active hs₀0 hs₀1 T_new hT_disj hT_inact hT_slice Φ hΦ_eq hk hj)
              ⟨_, rfl⟩ (hEq ▸ ((H.hi.h3Chart j).symm q).2)
          have hnotU : (m₁, s) ∈ (⋃ k : S_active, U_top H k.1 ×ˢ Set.Ico 0 ⟨s₀, hs₀0.le, hs₀1.le⟩)ᶜ := by
            simpa [slideCollarOutDom] using hout
          have heCol_out : (eCol (m₁, s)).1 = (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩).1 :=
            slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hout
          rw [heCol_out] at hEq
          by_cases hle : s.1 ≤ s₀ / 4
          · have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
              exact hout (mem_iUnion₂.mpr ⟨k, hk, hU, s.2.1, show s.1 < s₀ by linarith⟩)
            have htw_eq : (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
                ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩,
                 ⟨s.1 / s₀, div_nonneg s.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩)).1 =
                ((H.hi.h3Chart j).symm q).1 := by
              rw [← hEq, slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle hm₁_out]
            -- Since `H.hi.H3 j ∩ UpperHalfPeeledCollar` lies only at `t = 0`:
            set t : Set.Icc (0 : ℝ) (1 / 4) := ⟨s.1 / s₀, div_nonneg s.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩
            set z := Φ.homeo ⟨4 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
              ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩)
            have ht0 : t = ⟨0, le_rfl, by norm_num⟩ := by
              rcases z.2 with hbot | ⟨m₁', hm₁'_out, hmEq⟩
              · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r, rfl⟩, hrEq⟩
                have hz' : z = ⟨H.hi.botEmb (H.hiTube k r), botEmb_hiTube_mem_peeledSlice H S_active hk r⟩ := Subtype.ext hrEq.symm
                have hmemH3 : (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, t)).1 ∈ H.hi.H3 j :=
                  htw_eq.symm ▸ ((H.hi.h3Chart j).symm q).2
                rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hk r] at hmemH3
                exact absurd hmemH3 (Set.disjoint_left.mp (embL5UpperHalf_disjoint_H3_ne H hs₀0 hs₀1.le (by intro h; subst h; exact hj hk)) ⟨_, rfl⟩)
              · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := Subtype.ext hmEq.symm
                have hcol_H3 : (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, t)).1 = ((H.hi.h3Chart j).symm q).1 := htw_eq
                rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at hcol_H3
                obtain ⟨_, hs0', _⟩ := H.hi_inter_collar_H3 j m₁' _ q hcol_H3
                apply Subtype.ext; have : s₀ * t.1 = 0 := congrArg Subtype.val hs0'; nlinarith
            have hs0 : s = 0 := Subtype.ext (by
              have : s.1 / s₀ = 0 := congrArg Subtype.val ht0
              exact (div_eq_zero_iff.mp this).resolve_right hs₀0.ne')
            rw [ht0, twistCollarHomeo_upperHalf_zero] at htw_eq
            have hB : q.1 ∈ ModelBelt3 := by
              -- `((H.hi.h3Chart j).symm q).1 ∈ UpperHalfPeeledSlice`, and `H.hi.H3 j ∩ UpperHalfPeeledSlice = H.hiBelt3 j`!
              have hmemS : ((H.hi.h3Chart j).symm q).1 ∈ UpperHalfPeeledSlice H S_active :=
                htw_eq ▸ ((Φ.homeo 1).symm _).2
              rcases hmemS with hbot | ⟨m₁', _, hmEq⟩
              · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r, rfl⟩, hrEq⟩
                obtain ⟨_, hm⟩ := H.hi_inter_bot_H3 j (H.hiTube k r) q hrEq
                rw [H.hiAtt_eq_hiTube] at hm
                exact absurd (Set.disjoint_left.mp (H.disjoint_hiTube (by intro h; subst h; exact hj hk)) ⟨r, rfl⟩ ⟨_, hm.symm⟩) id
              · obtain ⟨hB', _, _⟩ := H.hi_inter_collar_H3 j m₁' 0 q hmEq
                exact hB'
            refine ⟨hB, hs0, ?_⟩
            have h1 : Φ.homeo 1 ⟨((H.hi.h3Chart j).symm q).1, hBelt_inact_slice j hj ⟨q.1, hB⟩⟩ =
                ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ := by
              have : (⟨((H.hi.h3Chart j).symm q).1, hBelt_inact_slice j hj ⟨q.1, hB⟩⟩ : UpperHalfPeeledSlice H S_active) =
                  (Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ :=
                Subtype.ext htw_eq.symm
              rw [this, (Φ.homeo 1).apply_symm_apply]
            have h2 := (hBelt_inact_out j hj ⟨q.1, hB⟩).2
            have hq_sub : (⟨((H.hi.h3Chart j).symm ⟨q.1, hB.1⟩).1, hBelt_inact_slice j hj ⟨q.1, hB⟩⟩ :
                UpperHalfPeeledSlice H S_active) =
                ⟨((H.hi.h3Chart j).symm q).1, hBelt_inact_slice j hj ⟨q.1, hB⟩⟩ := Subtype.ext rfl
            rw [hq_sub, h1] at h2
            exact ((isClosedEmbedding_collarZero H).injective h2).symm
          · -- `s₀ / 4 < s.1`: impossible because `H.hi_inter_collar_H3` gives `s = 0`!
            exfalso
            have hcolEq : (H.hi.collarHiHomeo.symm (m₁, s)).1 = ((H.hi.h3Chart j).symm q).1 := by
              rw [← hEq, slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle]
            obtain ⟨_, hs0, _⟩ := H.hi_inter_collar_H3 j m₁ s q hcolEq
            have : s.1 = 0 := congrArg Subtype.val hs0; linarith
      hi_inter_bot_collar := fun m m₁ s hEq => by
        change H.hi.botEmb m = (eCol (m₁, s)).1 at hEq
        have hEq_orig : H.hi.botEmb m = (eCol (m₁, s)).1 := hEq
        -- First show `s = 0` and `m ∈ M_dom_new`, `m₁ = hiFlow_new m`!
        by_cases hK : ∃ j ∈ S_active, (m₁, s) ∈ Set.range (topSliceUpperHalf H j) ×ˢ Set.Icc (0 : unitInterval) ⟨s₀, hs₀0.le, hs₀1.le⟩
        · rcases hK with ⟨j, hj, ⟨p, hpEq⟩, _, hs_le⟩
          dsimp only at hpEq
          rw [← hpEq, slideCollarHomeo_apply_active H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hj p s hs_le] at hEq
          set r : ℝ := 1 + s.1 / s₀
          have hr1 : 1 ≤ r := by linarith [div_nonneg s.2.1 hs₀0.le]
          have hr2 : r ≤ 2 := by have : s.1 / s₀ ≤ 1 := (div_le_one hs₀0).mpr hs_le; linarith
          have hnorm : ‖r • p.2.1‖ = r := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith), mem_sphere_zero_iff_norm.mp p.2.2, mul_one]
          let pL5 : L5 := ⟨(p.1.1, r • p.2.1), ⟨mem_closedBall_zero_iff.mp p.1.2, by rw [hnorm]; exact hr2, Or.inr (by rw [hnorm]; exact hr1)⟩⟩
          -- Check if `pL5 ∈ L5Collar` (it MUST be, because if `pL5 ∉ L5Collar` then `s > s₀/4`, impossible on `botEmb`!):
          have hpC : pL5.1 ∈ L5Collar := by
            by_contra hnotC
            have hpI : pL5.1 ∈ L5Inner := ⟨pL5.2, by by_cases h : ‖pL5.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hnotC ⟨pL5.2, h.le, h'.le⟩⟩
            rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pL5 hpI,
              embL5UpperHalf_on_collar H j hs₀0 hs₀1.le pL5 (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1)] at hEq
            obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m _ _ hEq
            have hr_eq1 : r = 1 := by
              have : s₀ * (‖r • p.2.1‖ - 1) = 0 := congrArg Subtype.val hs0'
              rw [hnorm] at this; nlinarith
            have hpx_lt : ‖p.1.1‖ < 3 / 4 := by
              by_contra hge; push Not at hge
              exact hnotC ⟨pL5.2, hge, by change ‖r • p.2.1‖ ≤ 5 / 4; rw [hnorm, hr_eq1]; norm_num⟩
            -- Then `embL5UpperHalf H j pL5 = ((H.hi.h3Chart j).symm q).1` with `‖d.1‖ = ‖p.1‖ < 3/4 < 1`, impossible on `botEmb`!
            have hH3 : ‖pL5.1.1‖ ≤ 1 ∧ ‖pL5.1.2‖ ≤ 1 := ⟨by linarith, by change ‖r • p.2.1‖ ≤ 1; rw [hnorm, hr_eq1]⟩
            rw [← embL5UpperHalf_on_collar H j hs₀0 hs₀1.le pL5 (by change 1 ≤ ‖r • p.2.1‖; rw [hnorm]; exact hr1),
              embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le pL5 hH3] at hEq
            obtain ⟨hA, _⟩ := H.hi_inter_bot_H3 j m _ hEq
            have := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) _).mpr hA)
            simp only [Homeomorph.apply_symm_apply] at this; linarith
          rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pL5 hpC] at hEq
          -- `H.hi.botEmb m = twistCollarHomeo_upperHalf (botEmb (T_new j qt.1), qt.2)` forces `qt.2 = 0`!
          set qt := peelCollarL5Homeo.symm ⟨pL5.1, hpC⟩
          set z := Φ.homeo ⟨4 * qt.2.1, by linarith [qt.2.2.1], by linarith [qt.2.2.2]⟩
            ⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩
          have hqt0 : qt.2 = ⟨0, le_rfl, by norm_num⟩ := by
            rcases z.2 with hbot | ⟨m₁', hm₁'_out, hmEq⟩
            · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r', rfl⟩, hr'Eq⟩
              have hz' : z = ⟨H.hi.botEmb (H.hiTube k r'), botEmb_hiTube_mem_peeledSlice H S_active hk r'⟩ := Subtype.ext hr'Eq.symm
              have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, qt.2)).1 := hEq
              rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hk r'] at hEq'
              set p' : L5 := ⟨(peelCollarL5Homeo (r', qt.2)).1, (peelCollarL5Homeo (r', qt.2)).2.1⟩
              by_cases hH3' : ‖p'.1.1‖ ≤ 1 ∧ ‖p'.1.2‖ ≤ 1
              · rw [embL5UpperHalf_on_H3 H k hs₀0 hs₀1.le p' hH3'] at hEq'
                obtain ⟨hA', _⟩ := H.hi_inter_bot_H3 k m _ hEq'
                have hx1 : ‖p'.1.1‖ = 1 := by
                  have := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) _).mpr hA')
                  simpa only [Homeomorph.apply_symm_apply] using this
                change ‖(peelCollarL5Fun (r', qt.2)).1‖ = 1 at hx1
                unfold peelCollarL5Fun at hx1; dsimp only at hx1; split_ifs at hx1 with hw1
                · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [qt.2.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one] at hx1
                  exact Subtype.ext (by linarith)
                · push Not at hw1
                  have hy_le : ‖(peelCollarL5Fun (r', qt.2)).2‖ ≤ 1 := hH3'.2
                  unfold peelCollarL5Fun at hy_le; dsimp only at hy_le; rw [if_neg (not_le.mpr hw1)] at hy_le
                  have hpos : 0 < ‖r'.2.1‖ := by linarith
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [qt.2.2.1]) hpos),
                    div_mul_cancel₀ _ hpos.ne'] at hy_le
                  exact Subtype.ext (by change qt.2.1 = 0; linarith [qt.2.2.1])
              · have hy1' : 1 ≤ ‖p'.1.2‖ := by rcases p'.2.2.2 with h1 | h2 <;> [by_contra hlt; exact h2]; push Not at hlt; exact hH3' ⟨h1, hlt.le⟩
                rw [embL5UpperHalf_on_collar H k hs₀0 hs₀1.le p' hy1'] at hEq'
                obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m _ _ hEq'
                have hy1_eq : ‖p'.1.2‖ = 1 := by have : s₀ * (‖p'.1.2‖ - 1) = 0 := congrArg Subtype.val hs0'; nlinarith
                have hy1_le : ‖p'.1.2‖ ≤ 1 := hy1_eq.le
                change ‖(peelCollarL5Fun (r', qt.2)).2‖ = 1 at hy1_eq
                unfold peelCollarL5Fun at hy1_eq; dsimp only at hy1_eq; split_ifs at hy1_eq with hw1
                · exfalso
                  have hx_le : ‖p'.1.1‖ ≤ 1 := by
                    change ‖(peelCollarL5Fun (r', qt.2)).1‖ ≤ 1
                    unfold peelCollarL5Fun; dsimp only; rw [if_pos hw1, norm_smul, Real.norm_eq_abs,
                      abs_of_pos (by linarith [qt.2.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one]; linarith [qt.2.2.1]
                  exact hH3' ⟨hx_le, hy1_le⟩
                · push Not at hw1
                  have hpos : 0 < ‖r'.2.1‖ := by linarith
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [qt.2.2.1]) hpos),
                    div_mul_cancel₀ _ hpos.ne'] at hy1_eq
                  exact Subtype.ext (by linarith)
            · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := Subtype.ext hmEq.symm
              have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, qt.2)).1 := hEq
              rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at hEq'
              obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m m₁' _ hEq'
              apply Subtype.ext; have : s₀ * qt.2.1 = 0 := congrArg Subtype.val hs0'; nlinarith
          have hp_bot : pL5.1 = (tubeToL5Bot qt.1).1 := by
            have h1 : ⟨pL5.1, hpC⟩ = peelCollarL5Homeo qt := (peelCollarL5Homeo.apply_symm_apply _).symm
            rw [congrArg Subtype.val h1, show qt = (qt.1, ⟨0, le_rfl, by norm_num⟩) from Prod.ext rfl hqt0]
            exact peelCollarL5Homeo_zero qt.1
          have hr_eq1 : r = 1 := by
            have h2 : ‖pL5.1.2‖ ≤ 1 := by
              rw [hp_bot]; rcases (tubeToL5Bot qt.1).2.2 with ⟨_, h⟩ | ⟨_, h⟩ <;> linarith
            change ‖r • p.2.1‖ ≤ 1 at h2; rw [hnorm] at h2; linarith
          have hs0 : s = 0 := Subtype.ext (by
            dsimp only [r] at hr_eq1; have : s.1 / s₀ = 0 := by linarith
            exact (div_eq_zero_iff.mp this).resolve_right hs₀0.ne')
          have hm_eq : m = T_new j qt.1 := by
            rw [hqt0, twistCollarHomeo_upperHalf_zero] at hEq
            exact injective_botEmb_upperHalf H hEq
          have hqt_ge1 : 1 ≤ ‖qt.1.2.1‖ := by
            have h2 : ‖(tubeToL5Bot qt.1).1.2‖ = 1 := by rw [← hp_bot]; change ‖r • p.2.1‖ = 1; rw [hnorm, hr_eq1]
            change ‖(tubeToL5BotFun qt.1).2‖ = 1 at h2
            unfold tubeToL5BotFun at h2; split_ifs at h2 with hw1
            · linarith
            · exact (not_le.mp hw1).le
          have hm_dom : m ∈ M_dom_new := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨k, q, hnotB, hqEq⟩
            have hkj : k = j := by
              by_contra hne
              exact Set.disjoint_left.mp (hT_disj hne) ⟨_, rfl⟩ ⟨qt.1, (hqEq.trans hm_eq).symm⟩
            subst hkj
            have hq_eq := hT_inj k (hqEq.trans hm_eq)
            have hnorm_eq : ‖(modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ = ‖qt.1.2.1‖ :=
              congrArg (fun u => ‖u.2.1‖) hq_eq
            have hle1 : ‖(modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.1‖ ≤ 1 :=
              mem_closedBall_zero_iff.mp (modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).2.2
            exact hnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr (by linarith)))
          refine ⟨hs0, hm_dom, ?_⟩
          have hcol0 : (eCol ((hiFlow_new ⟨m, hm_dom⟩).1, 0)).1 = H.hi.botEmb m := by
            change (eCol ((hiFlow_fwd ⟨m, hm_dom⟩).1, 0)).1 = H.hi.botEmb m
            dsimp only [hiFlow_fwd]; rw [heCol_zero, (Φ.homeo 1).symm_apply_apply]
          have hpair := eCol.injective (Subtype.ext (by
            change (eCol (m₁, s)).1 = (eCol ((hiFlow_new ⟨m, hm_dom⟩).1, 0)).1
            rw [hcol0, ← hEq_orig]))
          exact congrArg Prod.fst hpair
        · -- `(m₁, s) ∈ slideCollarOutDom`:
          have hnotU : (m₁, s) ∈ (⋃ k : S_active, U_top H k.1 ×ˢ Set.Ico 0 ⟨s₀, hs₀0.le, hs₀1.le⟩)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨⟨j, hj⟩, ⟨p, _, hpEq⟩, hs0, hs_lt⟩
            exact hK ⟨j, hj, ⟨p, hpEq⟩, hs0, hs_lt.le⟩
          have hout : (m₁, s) ∈ slideCollarOutDom H S_active hs₀0 hs₀1 := by simpa [slideCollarOutDom] using hnotU
          have heCol_out : (eCol (m₁, s)).1 = (slideCollarOutHomeo H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩).1 :=
            slideCollarHomeo_apply_out H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_slice Φ hΦ_eq hout
          rw [heCol_out] at hEq
          by_cases hle : s.1 ≤ s₀ / 4
          · have hm₁_out : m₁ ∈ (⋃ k ∈ S_active, U_top H k)ᶜ := fun hmem => by
              rcases mem_iUnion₂.mp hmem with ⟨k, hk, hU⟩
              exact hout (mem_iUnion₂.mpr ⟨k, hk, hU, s.2.1, show s.1 < s₀ by linarith⟩)
            have htw_eq : H.hi.botEmb m = (twistCollarHomeo_upperHalf H S_active hs₀0 hs₀1 Φ
                ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩,
                 ⟨s.1 / s₀, div_nonneg s.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩)).1 := by
              rw [hEq, slideCollarOutHomeo_apply_le H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle hm₁_out]
            set t : Set.Icc (0 : ℝ) (1 / 4) := ⟨s.1 / s₀, div_nonneg s.2.1 hs₀0.le, (div_le_iff₀ hs₀0).mpr (by linarith)⟩
            set z := Φ.homeo ⟨4 * t.1, by linarith [t.2.1], by linarith [t.2.2]⟩
              ((Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩)
            have ht0 : t = ⟨0, le_rfl, by norm_num⟩ := by
              rcases z.2 with hbot | ⟨m₁', hm₁'_out, hmEq⟩
              · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r', rfl⟩, hr'Eq⟩
                have hz' : z = ⟨H.hi.botEmb (H.hiTube k r'), botEmb_hiTube_mem_peeledSlice H S_active hk r'⟩ := Subtype.ext hr'Eq.symm
                have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, t)).1 := htw_eq
                rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hk r'] at hEq'
                set p' : L5 := ⟨(peelCollarL5Homeo (r', t)).1, (peelCollarL5Homeo (r', t)).2.1⟩
                by_cases hH3' : ‖p'.1.1‖ ≤ 1 ∧ ‖p'.1.2‖ ≤ 1
                · rw [embL5UpperHalf_on_H3 H k hs₀0 hs₀1.le p' hH3'] at hEq'
                  obtain ⟨hA', _⟩ := H.hi_inter_bot_H3 k m _ hEq'
                  have hx1 : ‖p'.1.1‖ = 1 := by
                    have := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) _).mpr hA')
                    simpa only [Homeomorph.apply_symm_apply] using this
                  change ‖(peelCollarL5Fun (r', t)).1‖ = 1 at hx1
                  unfold peelCollarL5Fun at hx1; dsimp only at hx1; split_ifs at hx1 with hw1
                  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [t.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one] at hx1
                    exact Subtype.ext (by linarith)
                  · push Not at hw1
                    have hy_le : ‖(peelCollarL5Fun (r', t)).2‖ ≤ 1 := hH3'.2
                    unfold peelCollarL5Fun at hy_le; dsimp only at hy_le; rw [if_neg (not_le.mpr hw1)] at hy_le
                    have hpos : 0 < ‖r'.2.1‖ := by linarith
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [t.2.1]) hpos),
                      div_mul_cancel₀ _ hpos.ne'] at hy_le
                    exact Subtype.ext (by change t.1 = 0; linarith [t.2.1])
                · have hy1' : 1 ≤ ‖p'.1.2‖ := by rcases p'.2.2.2 with h1 | h2 <;> [by_contra hlt; exact h2]; push Not at hlt; exact hH3' ⟨h1, hlt.le⟩
                  rw [embL5UpperHalf_on_collar H k hs₀0 hs₀1.le p' hy1'] at hEq'
                  obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m _ _ hEq'
                  have hy1_eq : ‖p'.1.2‖ = 1 := by have : s₀ * (‖p'.1.2‖ - 1) = 0 := congrArg Subtype.val hs0'; nlinarith
                  have hy1_le : ‖p'.1.2‖ ≤ 1 := hy1_eq.le
                  change ‖(peelCollarL5Fun (r', t)).2‖ = 1 at hy1_eq
                  unfold peelCollarL5Fun at hy1_eq; dsimp only at hy1_eq; split_ifs at hy1_eq with hw1
                  · exfalso
                    have hx_le : ‖p'.1.1‖ ≤ 1 := by
                      change ‖(peelCollarL5Fun (r', t)).1‖ ≤ 1
                      unfold peelCollarL5Fun; dsimp only; rw [if_pos hw1, norm_smul, Real.norm_eq_abs,
                        abs_of_pos (by linarith [t.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one]; linarith [t.2.1]
                    exact hH3' ⟨hx_le, hy1_le⟩
                  · push Not at hw1
                    have hpos : 0 < ‖r'.2.1‖ := by linarith
                    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [t.2.1]) hpos),
                      div_mul_cancel₀ _ hpos.ne'] at hy1_eq
                    exact Subtype.ext (by linarith)
              · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := Subtype.ext hmEq.symm
                have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, t)).1 := htw_eq
                rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at hEq'
                obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m m₁' _ hEq'
                apply Subtype.ext; have : s₀ * t.1 = 0 := congrArg Subtype.val hs0'; nlinarith
            have hs0 : s = 0 := Subtype.ext (by
              have : s.1 / s₀ = 0 := congrArg Subtype.val ht0
              exact (div_eq_zero_iff.mp this).resolve_right hs₀0.ne')
            rw [ht0, twistCollarHomeo_upperHalf_zero] at htw_eq
            have hm_dom : m ∈ M_dom_new := fun hmem => by
              rcases mem_iUnion.mp hmem with ⟨k, q, hnotB, hqEq⟩
              by_cases hk : k ∈ S_active
              · set d := modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩
                have hd1 : ‖d.1.1‖ = 1 := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mpr q.2)
                have hd2_lt : ‖d.2.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2)
                  (fun h => hnotB ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h)))
                let qT : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 :=
                  (⟨d.1.1, mem_sphere_zero_iff_norm.mpr hd1⟩, ⟨d.2.1, mem_closedBall_zero_iff.mpr (by linarith)⟩)
                have h1 : (Φ.homeo 1).symm ⟨(H.hi.collarHiHomeo.symm (m₁, 0)).1, collarZero_mem_peeledSlice H S_active hm₁_out⟩ =
                    ⟨H.hi.botEmb (T_new k qT), hT_slice k hk qT⟩ := Subtype.ext (htw_eq.symm.trans (congrArg H.hi.botEmb hqEq.symm))
                have h2 := congrArg (fun u => (Φ.homeo 1 u).1) h1
                rw [(Φ.homeo 1).apply_symm_apply, hΦ_eq k hk qT] at h2
                obtain ⟨hge1, _⟩ := (botEmb_hiTube_eq_collarZero_iff H k qT m₁).mp h2.symm
                change 1 ≤ ‖d.2.1‖ at hge1; linarith
              · have hbot_mem : H.hi.botEmb m ∈ UpperHalfPeeledSlice H S_active := htw_eq ▸ ((Φ.homeo 1).symm _).2
                change (attach3_new k q).1 = m at hqEq
                rw [hattach3_inact k hk q] at hqEq
                rw [← hqEq, H.hi.botEmb_attach3] at hbot_mem
                rcases hbot_mem with hbot' | ⟨m₁', _, hmEq'⟩
                · rcases mem_iUnion₂.mp hbot' with ⟨j, hj, _, ⟨r, rfl⟩, hrEq⟩
                  obtain ⟨_, hm'⟩ := H.hi_inter_bot_H3 k (H.hiTube j r) ⟨q.1, q.2.1⟩ hrEq
                  rw [H.hiAtt_eq_hiTube] at hm'
                  exact Set.disjoint_left.mp (H.disjoint_hiTube (by intro h; subst h; exact hk hj)) ⟨r, rfl⟩ ⟨_, hm'.symm⟩
                · obtain ⟨hB', _, _⟩ := H.hi_inter_collar_H3 k m₁' 0 ⟨q.1, q.2.1⟩ hmEq'
                  exact hnotB hB'
            refine ⟨hs0, hm_dom, ?_⟩
            have hcol0 : (eCol ((hiFlow_new ⟨m, hm_dom⟩).1, 0)).1 = H.hi.botEmb m := by
              change (eCol ((hiFlow_fwd ⟨m, hm_dom⟩).1, 0)).1 = H.hi.botEmb m
              dsimp only [hiFlow_fwd]; rw [heCol_zero, (Φ.homeo 1).symm_apply_apply]
            have hpair := eCol.injective (Subtype.ext (by
              change (eCol (m₁, s)).1 = (eCol ((hiFlow_new ⟨m, hm_dom⟩).1, 0)).1
              rw [hcol0, ← hEq_orig]))
            exact congrArg Prod.fst hpair
          · exfalso
            have hcolEq : H.hi.botEmb m = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
              rw [hEq, slideCollarOutHomeo_apply_gt H S_active hs₀0 hs₀1 Φ ⟨(m₁, s), hout⟩ hle]
            obtain ⟨hs0, _, _⟩ := H.hi_inter_bot_collar m m₁ s hcolEq
            have : s.1 = 0 := congrArg Subtype.val hs0; linarith
      hi_inter_bot_H3 := fun j m q hEq => by
        change H.hi.botEmb m = ((h3Chart_new j).symm q).1 at hEq
        by_cases hj : j ∈ S_active
        · set d := modelH3ToDiskCap (H.hi_r₀_pos j) q
          have hd1 : ‖d.1.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.1.2
          have hd2 : ‖d.2.1‖ ≤ 1 := mem_closedBall_zero_iff.mp d.2.2
          let pH : L5 := ⟨(d.1.1, d.2.1), ⟨by linarith, by linarith, Or.inl hd1⟩⟩
          have hRhs : ((h3Chart_new j).symm q).1 = embL5Slide H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH :=
            hh3Chart_act j hj q
          rw [hRhs] at hEq
          have hpC : pH.1 ∈ L5Collar := by
            by_contra hnotC
            have hpI : pH.1 ∈ L5Inner := ⟨pH.2, by by_cases h : ‖pH.1.1‖ ≤ 3/4; exact Or.inl h; right; by_contra h'; push Not at h h'; exact hnotC ⟨pH.2, h.le, h'.le⟩⟩
            rw [embL5Slide_on_L5Inner H S_active hs₀0 hs₀1 T_new hT_slice Φ hΦ_eq j hj pH hpI,
              embL5UpperHalf_on_H3 H j hs₀0 hs₀1.le pH ⟨hd1, hd2⟩] at hEq
            obtain ⟨hA, _⟩ := H.hi_inter_bot_H3 j m _ hEq
            have hx1 : ‖d.1.1‖ = 1 := by
              have := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) _).mpr hA)
              simpa only [Homeomorph.apply_symm_apply] using this
            exact hnotC ⟨pH.2, by change 3 / 4 ≤ ‖d.1.1‖; linarith, by change ‖d.2.1‖ ≤ 5 / 4; linarith⟩
          rw [embL5Slide_on_L5Collar H S_active hs₀0 hs₀1 T_new hT_slice Φ j hj pH hpC] at hEq
          set qt := peelCollarL5Homeo.symm ⟨pH.1, hpC⟩
          set z := Φ.homeo ⟨4 * qt.2.1, by linarith [qt.2.2.1], by linarith [qt.2.2.2]⟩
            ⟨H.hi.botEmb (T_new j qt.1), hT_slice j hj qt.1⟩
          have hqt0 : qt.2 = ⟨0, le_rfl, by norm_num⟩ := by
            rcases z.2 with hbot | ⟨m₁', hm₁'_out, hmEq⟩
            · rcases mem_iUnion₂.mp hbot with ⟨k, hk, _, ⟨r', rfl⟩, hr'Eq⟩
              have hz' : z = ⟨H.hi.botEmb (H.hiTube k r'), botEmb_hiTube_mem_peeledSlice H S_active hk r'⟩ := Subtype.ext hr'Eq.symm
              have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, qt.2)).1 := hEq
              rw [hz', peelCollarHomeo_upperHalf_apply_tube H S_active hs₀0 hs₀1 hk r'] at hEq'
              set p' : L5 := ⟨(peelCollarL5Homeo (r', qt.2)).1, (peelCollarL5Homeo (r', qt.2)).2.1⟩
              by_cases hH3' : ‖p'.1.1‖ ≤ 1 ∧ ‖p'.1.2‖ ≤ 1
              · rw [embL5UpperHalf_on_H3 H k hs₀0 hs₀1.le p' hH3'] at hEq'
                obtain ⟨hA', _⟩ := H.hi_inter_bot_H3 k m _ hEq'
                have hx1 : ‖p'.1.1‖ = 1 := by
                  have := mem_sphere_zero_iff_norm.mp ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos k) _).mpr hA')
                  simpa only [Homeomorph.apply_symm_apply] using this
                change ‖(peelCollarL5Fun (r', qt.2)).1‖ = 1 at hx1
                unfold peelCollarL5Fun at hx1; dsimp only at hx1; split_ifs at hx1 with hw1
                · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by linarith [qt.2.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one] at hx1
                  exact Subtype.ext (by linarith)
                · push Not at hw1
                  have hy_le : ‖(peelCollarL5Fun (r', qt.2)).2‖ ≤ 1 := hH3'.2
                  unfold peelCollarL5Fun at hy_le; dsimp only at hy_le; rw [if_neg (not_le.mpr hw1)] at hy_le
                  have hpos : 0 < ‖r'.2.1‖ := by linarith
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [qt.2.2.1]) hpos),
                    div_mul_cancel₀ _ hpos.ne'] at hy_le
                  exact Subtype.ext (by change qt.2.1 = 0; linarith [qt.2.2.1])
              · have hy1' : 1 ≤ ‖p'.1.2‖ := by rcases p'.2.2.2 with h1 | h2 <;> [by_contra hlt; exact h2]; push Not at hlt; exact hH3' ⟨h1, hlt.le⟩
                rw [embL5UpperHalf_on_collar H k hs₀0 hs₀1.le p' hy1'] at hEq'
                obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m _ _ hEq'
                have hy1_eq : ‖p'.1.2‖ = 1 := by have : s₀ * (‖p'.1.2‖ - 1) = 0 := congrArg Subtype.val hs0'; nlinarith
                have hy1_le : ‖p'.1.2‖ ≤ 1 := hy1_eq.le
                change ‖(peelCollarL5Fun (r', qt.2)).2‖ = 1 at hy1_eq
                unfold peelCollarL5Fun at hy1_eq; dsimp only at hy1_eq; split_ifs at hy1_eq with hw1
                · exfalso
                  have hx_le : ‖p'.1.1‖ ≤ 1 := by
                    change ‖(peelCollarL5Fun (r', qt.2)).1‖ ≤ 1
                    unfold peelCollarL5Fun; dsimp only; rw [if_pos hw1, norm_smul, Real.norm_eq_abs,
                      abs_of_pos (by linarith [qt.2.2.2]), mem_sphere_zero_iff_norm.mp r'.1.2, mul_one]; linarith [qt.2.2.1]
                  exact hH3' ⟨hx_le, hy1_le⟩
                · push Not at hw1
                  have hpos : 0 < ‖r'.2.1‖ := by linarith
                  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (div_pos (by linarith [qt.2.2.1]) hpos),
                    div_mul_cancel₀ _ hpos.ne'] at hy1_eq
                  exact Subtype.ext (by linarith)
            · have hz' : z = ⟨(H.hi.collarHiHomeo.symm (m₁', 0)).1, collarZero_mem_peeledSlice H S_active hm₁'_out⟩ := Subtype.ext hmEq.symm
              have hEq' : H.hi.botEmb m = (peelCollarHomeo_upperHalf H S_active hs₀0 hs₀1 (z, qt.2)).1 := hEq
              rw [hz', peelCollarHomeo_upperHalf_apply_collar H S_active hs₀0 hs₀1 hm₁'_out] at hEq'
              obtain ⟨hs0', _, _⟩ := H.hi_inter_bot_collar m m₁' _ hEq'
              apply Subtype.ext; have : s₀ * qt.2.1 = 0 := congrArg Subtype.val hs0'; nlinarith
          have hp_bot : pH.1 = (tubeToL5Bot qt.1).1 := by
            have h1 : ⟨pH.1, hpC⟩ = peelCollarL5Homeo qt := (peelCollarL5Homeo.apply_symm_apply _).symm
            rw [congrArg Subtype.val h1, show qt = (qt.1, ⟨0, le_rfl, by norm_num⟩) from Prod.ext rfl hqt0]
            exact peelCollarL5Homeo_zero qt.1
          have hx1 : ‖d.1.1‖ = 1 := by
            change ‖pH.1.1‖ = 1; rw [hp_bot]
            rcases (tubeToL5Bot qt.1).2.2 with ⟨h, _⟩ | ⟨h, _⟩
            · exact h
            · exact le_antisymm (by rw [← hp_bot]; exact hd1) h
          have hA : q.1 ∈ ModelAttach3 := (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) q).mp (mem_sphere_zero_iff_norm.mpr hx1)
          refine ⟨hA, ?_⟩
          rw [hqt0, twistCollarHomeo_upperHalf_zero] at hEq
          have hm_eq : m = T_new j qt.1 := injective_botEmb_upperHalf H hEq
          rw [hm_eq]; change T_new j qt.1 = T_new j _
          congr 1; apply tubeToL5Bot.injective; apply Subtype.ext
          rw [← hp_bot]
          change (d.1.1, d.2.1) = tubeToL5BotFun _
          unfold tubeToL5BotFun; rw [if_pos hd2]
        · have hRhs : ((h3Chart_new j).symm q).1 = ((H.hi.h3Chart j).symm q).1 :=
            hh3Chart_inact j hj q
          rw [hRhs] at hEq
          obtain ⟨hA, hm⟩ := H.hi_inter_bot_H3 j m q hEq
          exact ⟨hA, hm.trans (hattach3_inact j hj ⟨q.1, hA⟩).symm⟩
      hiTube := T_new
      continuous_hiTube := hT_cont
      injective_hiTube := hT_inj
      disjoint_hiTube := hT_disj
      locallyFinite_hiTube := hT_lf
      hi_r₀ := H.hi_r₀
      hi_r₀_pos := H.hi_r₀_pos
      hiAtt_eq_hiTube := fun _ _ => rfl }

lemma slideUpperHalf_5d_botEmb (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.botEmb =
      H.hi.botEmb := rfl

lemma slideUpperHalf_5d_hiTube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q)) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hiTube =
      T_new := rfl

lemma slideUpperHalf_5d_collarHi_high (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    (m₁ : M₁) (s : unitInterval) (hs : s₀ ≤ s.1) :
    ((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 :=
  slideCollarHomeo_apply_high H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj
    (fun j hj q => (hΦ_tubes j hj q).1) Φ (fun j hj q => (hΦ_tubes j hj q).2) m₁ s hs

lemma slideUpperHalf_5d_H3_inactive (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∉ S_active) :
    (slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.H3 k =
      H.hi.H3 k := by
  change slideH3New H S_active hs₀0 hs₀1 T_new (fun j hj q => (hΦ_tubes j hj q).1) Φ k = H.hi.H3 k
  unfold slideH3New; rw [dite_eq_right hk]

lemma slideUpperHalf_5d_h3Chart_inactive (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∉ S_active) (q : ModelH3) :
    (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
      ((H.hi.h3Chart k).symm q).1 :=
  (slideH3ChartPair H S_active hs₀0 hs₀1 T_new hT_cont hT_inj (fun j hj q => (hΦ_tubes j hj q).1)
    Φ (fun j hj q => (hΦ_tubes j hj q).2) k).2.2 hk q

lemma slideUpperHalf_5d_h3Chart_active (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = H.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice H S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : H.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice H S_active,
        (Φ.homeo 1 ⟨H.hi.botEmb (T_new j q), hmem⟩).1 = H.hi.botEmb (H.hiTube j q))
    {k : κ} (hk : k ∈ S_active) (q : ModelH3) :
    let d := modelH3ToDiskCap (H.hi_r₀_pos k) q
    (((slideUpperHalf_5d H S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes).hi.h3Chart k).symm q).1 =
      embL5Slide H S_active hs₀0 hs₀1 T_new (fun j hj q => (hΦ_tubes j hj q).1) Φ k hk
        ⟨(d.1.1, d.2.1), ⟨by linarith [mem_closedBall_zero_iff.mp d.1.2],
          by linarith [mem_closedBall_zero_iff.mp d.2.2], Or.inl (mem_closedBall_zero_iff.mp d.1.2)⟩⟩ :=
  (slideH3ChartPair H S_active hs₀0 hs₀1 T_new hT_cont hT_inj (fun j hj q => (hΦ_tubes j hj q).1)
    Φ (fun j hj q => (hΦ_tubes j hj q).2) k).2.1 hk q

/-- **Simultaneous Upper 3-Handle Parallel Slide (`slideUpper3Handles_5d`)** on `Regular23HandleCobordism5D`. -/
def slideUpper3Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_active : Set κ) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid)
    (hT_cont : ∀ j, Continuous (T_new j)) (hT_inj : ∀ j, Function.Injective (T_new j))
    (hT_disj : Pairwise (Disjoint on fun j => Set.range (T_new j)))
    (hT_lf : LocallyFinite (fun j => Set.range (T_new j)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = R.hiTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice R.toUpperHalf S_active))
    (hΦ_tubes : ∀ (j : κ) (hj : j ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : R.toUpperHalf.hi.botEmb (T_new j q) ∈ UpperHalfPeeledSlice R.toUpperHalf S_active,
        (Φ.homeo 1 ⟨R.toUpperHalf.hi.botEmb (T_new j q), hmem⟩).1 = R.toUpperHalf.hi.botEmb (R.hiTube j q)) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  R.replaceUpperHalf
    (slideUpperHalf_5d R.toUpperHalf S_active hs₀0 hs₀1 T_new hT_cont hT_inj hT_disj hT_lf hT_inact Φ hΦ_tubes) rfl

/-- **Simultaneous Lower 2-Handle Parallel Slide (`slideLower2Handles_5d`)** on `Regular23HandleCobordism5D`,
obtained automatically via exact upside-down 2/3-handle duality (`toDualLowerHalf` / `replaceLowerHalf`)! -/
def slideLower2Handles_5d
    {W M₀ M_mid M₁ ι κ : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (S_active : Set ι) {s₀ : ℝ} (hs₀0 : 0 < s₀) (hs₀1 : s₀ < 1)
    (T_new : ι → (Metric.closedBall (0 : Euc 2) 2 × unitSphere 3) → M_mid)
    (hT_cont : ∀ i, Continuous (T_new i)) (hT_inj : ∀ i, Function.Injective (T_new i))
    (hT_disj : Pairwise (Disjoint on fun i => Set.range (T_new i)))
    (hT_lf : LocallyFinite (fun i => Set.range (T_new i)))
    (hT_inact : ∀ b, b ∉ S_active → T_new b = R.loTube b)
    (Φ : GlobalIsotopy (UpperHalfPeeledSlice R.toDualLowerHalf S_active))
    (hΦ_tubes : ∀ (i : ι) (hi : i ∈ S_active) (q : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2),
      ∃ hmem : R.toDualLowerHalf.hi.botEmb (T_new i (q.2, q.1)) ∈ UpperHalfPeeledSlice R.toDualLowerHalf S_active,
        (Φ.homeo 1 ⟨R.toDualLowerHalf.hi.botEmb (T_new i (q.2, q.1)), hmem⟩).1 =
          R.toDualLowerHalf.hi.botEmb (R.loTube i (q.2, q.1))) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ :=
  R.replaceLowerHalf
    (slideUpperHalf_5d R.toDualLowerHalf S_active hs₀0 hs₀1
      (fun i p => T_new i (p.2, p.1))
      (fun i => (hT_cont i).comp (continuous_snd.prodMk continuous_fst))
      (fun i p₁ p₂ h => by
        have h' := hT_inj i h; exact Prod.ext (congrArg Prod.snd h') (congrArg Prod.fst h'))
      (fun i₁ i₂ hne => (hT_disj hne).mono
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩)
        (by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩))
      (hT_lf.subset fun i => by rintro _ ⟨⟨θ, w⟩, rfl⟩; exact ⟨(w, θ), rfl⟩)
      (fun b hb => by funext p; exact congrFun (hT_inact b hb) (p.2, p.1))
      Φ hΦ_tubes) rfl

end Part4DSlideMain

#print axioms slideUpperHalf_5d
#print axioms slideUpper3Handles_5d
#print axioms slideLower2Handles_5d

end Poincare4DModern.Outer

