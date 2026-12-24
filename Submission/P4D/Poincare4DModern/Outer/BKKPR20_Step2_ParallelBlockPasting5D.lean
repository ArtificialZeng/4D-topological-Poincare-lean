import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CobordismSlide5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SlabConnectivityAndPasting5D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# BKKPR Ch. 20 Step 2 — Parallel Disjoint-Block Cobordism Pasting & Handle Reindexing

This module proves the locally finite parallel pasting theorem for `RegularUpper3Half5D`
and `Regular23HandleCobordism5D`:
1. **`locallyFinite_of_radius_window`**: Radius-window local finiteness helper for strided
   residue-class blocks.
2. **`pasteDisjointBlocksUpperHalf_5d`**: Given ANY locally finite family of pairwise disjoint
   spatial blocks `(S b, U_mid b ⊆ K_mid b, V_top b ⊆ K_top b)` and per-block modified upper
   3-handle halves `H_blk b`, pastes all block modifications simultaneously into ONE global
   `RegularUpper3Half5D W_hi M_mid M₁ κ` (preserving `botEmb`, `hi_r₀`, and every handle/collar
   outside all blocks).
3. **`pasteDisjointBlocksUpper3Handles_5d` & `pasteDisjointBlocksLower2Handles_5d`**:
   Lifts `pasteDisjointBlocksUpperHalf_5d` onto both the upper 3-handle half and (via exact
   upside-down 2/3-handle duality) the lower 2-handle half of `Regular23HandleCobordism5D`.
4. **`reindexRegular23HandleCobordism5D`**: Reindexes `ι` and `κ` by equivalences `eι : ι' ≃ ι`
   and `eκ : κ' ≃ κ` (used for rebinned slab indices).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section RadiusWindowLocallyFinite

/-- If `r : X → ℝ` is continuous and `A b ⊆ r ⁻¹' Icc (lo b) (hi b)` with `lo b → +∞`
along `cofinite`, then `A` is locally finite on `X`. -/
theorem locallyFinite_of_radius_window {X β : Type*} [TopologicalSpace X]
    (r : X → ℝ) (hr : Continuous r)
    (A : β → Set X) (lo hi : β → ℝ)
    (hsub : ∀ b, A b ⊆ r ⁻¹' Set.Icc (lo b) (hi b))
    (hlo : Filter.Tendsto lo Filter.cofinite Filter.atTop) :
    LocallyFinite A := by
  intro x
  refine ⟨r ⁻¹' Set.Iio (r x + 1),
    (isOpen_Iio.preimage hr).mem_nhds (by show r x < r x + 1; linarith), ?_⟩
  have hfin : {b : β | ¬ (r x + 1 ≤ lo b)}.Finite := by
    have hev := hlo.eventually (Filter.eventually_ge_atTop (r x + 1))
    simpa only [Filter.eventually_cofinite] using hev
  refine hfin.subset ?_
  rintro b ⟨y, hyA, hyO⟩ hge
  have hlo_le : lo b ≤ r y := (hsub b hyA).1
  have hy_lt : r y < r x + 1 := hyO
  linarith

end RadiusWindowLocallyFinite

section ParallelBlockPasting

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

/-- Closed spatial zone in `W_hi` owned by block `b`. -/
def blockZoneCl (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (K_top : β → Set M₁) (b : β) : Set W_hi :=
  (Subtype.val '' (H.hi.collarHiHomeo.symm '' (K_top b ×ˢ Set.univ))) ∪ ⋃ k ∈ S b, H.hi.H3 k

/-- Open-collar spatial zone in `W_hi` owned by block `b`. -/
def blockZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (V_top : β → Set M₁) (b : β) : Set W_hi :=
  (Subtype.val '' (H.hi.collarHiHomeo.symm '' (V_top b ×ˢ Set.univ))) ∪ ⋃ k ∈ S b, H.hi.H3 k

private lemma blockZone_subset_cl (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {K_top V_top : β → Set M₁}
    (hVsub : ∀ b, V_top b ⊆ K_top b) (b : β) :
    blockZone H S V_top b ⊆ blockZoneCl H S K_top b :=
  union_subset_union_left _ (image_mono (image_mono (prod_mono (hVsub b) Subset.rfl)))

private lemma blockZoneCl_pairwise_disjoint (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {K_top V_top : β → Set M₁}
    (hS_disj : Pairwise (Disjoint on S))
    (hVsub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_disj : Pairwise (Disjoint on K_top))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b) :
    Pairwise (Disjoint on blockZoneCl H S K_top) := by
  intro b₁ b₂ hne
  refine Disjoint.union_left (Disjoint.union_right ?_ ?_) (Disjoint.union_right ?_ ?_)
  · rw [Set.disjoint_left]
    rintro w ⟨_, ⟨⟨m₁, s₁⟩, ⟨hm₁, _⟩, rfl⟩, rfl⟩ ⟨_, ⟨⟨m₂, s₂⟩, ⟨hm₂, _⟩, rfl⟩, hEq⟩
    have hpair := H.hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
    have hmEq : m₁ = m₂ := (congrArg Prod.fst hpair).symm
    exact Set.disjoint_left.mp (hKtop_disj hne) hm₁ (hmEq ▸ hm₂)
  · rw [Set.disjoint_left]
    rintro w ⟨_, ⟨⟨m₁, s₁⟩, ⟨hm₁, _⟩, rfl⟩, rfl⟩ hw2
    rcases mem_iUnion₂.mp hw2 with ⟨k₂, hk₂, hwH⟩
    obtain ⟨_, rfl, _⟩ := H.hi_inter_collar_H3 k₂ m₁ s₁ (H.hi.h3Chart k₂ ⟨_, hwH⟩)
      (congrArg Subtype.val ((H.hi.h3Chart k₂).symm_apply_apply ⟨_, hwH⟩)).symm
    exact Set.disjoint_left.mp (hKtop_disj hne) hm₁ (hVsub b₂ (hH3_top b₂ k₂ hk₂ m₁ hwH))
  · rw [Set.disjoint_left]
    rintro w hw1 ⟨_, ⟨⟨m₂, s₂⟩, ⟨hm₂, _⟩, rfl⟩, hEq⟩
    rcases mem_iUnion₂.mp hw1 with ⟨k₁, hk₁, hwH⟩
    have hwH' : (H.hi.collarHiHomeo.symm (m₂, s₂)).1 ∈ H.hi.H3 k₁ := hEq ▸ hwH
    obtain ⟨_, rfl, _⟩ := H.hi_inter_collar_H3 k₁ m₂ s₂ (H.hi.h3Chart k₁ ⟨_, hwH'⟩)
      (congrArg Subtype.val ((H.hi.h3Chart k₁).symm_apply_apply ⟨_, hwH'⟩)).symm
    exact Set.disjoint_left.mp (hKtop_disj hne) (hVsub b₁ (hH3_top b₁ k₁ hk₁ m₂ hwH')) hm₂
  · rw [Set.disjoint_left]
    rintro w hw1 hw2
    rcases mem_iUnion₂.mp hw1 with ⟨k₁, hk₁, hwH1⟩
    rcases mem_iUnion₂.mp hw2 with ⟨k₂, hk₂, hwH2⟩
    have hk_ne : k₁ ≠ k₂ := fun h => Set.disjoint_left.mp (hS_disj hne) hk₁ (h ▸ hk₂)
    exact Set.disjoint_left.mp (H.hi.disjoint_H3 hk_ne) hwH1 hwH2

private lemma H3_blk_subset_blockZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {V_top : β → Set M₁} {H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ}
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (b : β) {k : κ} (hk : k ∈ S b) :
    (H_blk b).hi.H3 k ⊆ blockZone H S V_top b := by
  intro w hw
  have hcov : w ∈ H.hi.collarHi ∪ ⋃ k', H.hi.H3 k' := by rw [H.hi.cover_hi]; trivial
  rcases hcov with hwCol | hwH3
  · obtain ⟨⟨m₁, s⟩, hEq⟩ := H.hi.collarHiHomeo.symm.surjective ⟨w, hwCol⟩
    have hwEq : (H.hi.collarHiHomeo.symm (m₁, s)).1 = w := congrArg Subtype.val hEq
    by_cases hm : m₁ ∈ V_top b
    · exact Or.inl ⟨_, ⟨(m₁, s), ⟨hm, trivial⟩, rfl⟩, hwEq⟩
    · have hwEq' : ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = w :=
        ((hcol_out b m₁ hm).1 s).trans hwEq
      have hwH : ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 ∈ (H_blk b).hi.H3 k := hwEq'.symm ▸ hw
      obtain ⟨_, rfl, _⟩ := (H_blk b).hi_inter_collar_H3 k m₁ s ((H_blk b).hi.h3Chart k ⟨_, hwH⟩)
        (congrArg Subtype.val (((H_blk b).hi.h3Chart k).symm_apply_apply ⟨_, hwH⟩)).symm
      exact False.elim ((hcol_out b m₁ hm).2 k hk hwH)
  · rcases mem_iUnion.mp hwH3 with ⟨k', hwk'⟩
    by_cases hk' : k' ∈ S b
    · exact Or.inr (mem_iUnion₂.mpr ⟨k', hk', hwk'⟩)
    · have hEqH3 : (H_blk b).hi.H3 k' = H.hi.H3 k' := (hinact b k' hk').2.1
      have hne : k ≠ k' := fun h => hk' (h ▸ hk)
      exact False.elim (Set.disjoint_left.mp ((H_blk b).hi.disjoint_H3 hne) hw (hEqH3.symm ▸ hwk'))

private lemma collar_blk_mem_blockZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {V_top : β → Set M₁} {H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ}
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (b : β) {m₁ : M₁} (hm : m₁ ∈ V_top b) (s : unitInterval) :
    ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 ∈ blockZone H S V_top b := by
  set w : W_hi := ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1
  have hcov : w ∈ H.hi.collarHi ∪ ⋃ k', H.hi.H3 k' := by rw [H.hi.cover_hi]; trivial
  rcases hcov with hwCol | hwH3
  · obtain ⟨⟨m₁', s'⟩, hEq⟩ := H.hi.collarHiHomeo.symm.surjective ⟨w, hwCol⟩
    have hwEq : (H.hi.collarHiHomeo.symm (m₁', s')).1 = w := congrArg Subtype.val hEq
    by_cases hm' : m₁' ∈ V_top b
    · exact Or.inl ⟨_, ⟨(m₁', s'), ⟨hm', trivial⟩, rfl⟩, hwEq⟩
    · have hwEq' : ((H_blk b).hi.collarHiHomeo.symm (m₁', s')).1 =
          ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 :=
        ((hcol_out b m₁' hm').1 s').trans hwEq
      have hmEq : m₁' = m₁ := congrArg Prod.fst ((H_blk b).hi.collarHiHomeo.symm.injective (Subtype.ext hwEq'))
      exact False.elim (hm' (hmEq ▸ hm))
  · rcases mem_iUnion.mp hwH3 with ⟨k', hwk'⟩
    by_cases hk' : k' ∈ S b
    · exact Or.inr (mem_iUnion₂.mpr ⟨k', hk', hwk'⟩)
    · have hwk'_blk : w ∈ (H_blk b).hi.H3 k' := (hinact b k' hk').2.1.symm ▸ hwk'
      set q := (H_blk b).hi.h3Chart k' ⟨w, hwk'_blk⟩
      have hq_eq : ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (((H_blk b).hi.h3Chart k').symm q).1 :=
        (congrArg Subtype.val (((H_blk b).hi.h3Chart k').symm_apply_apply ⟨w, hwk'_blk⟩)).symm
      obtain ⟨hB, _, _⟩ := (H_blk b).hi_inter_collar_H3 k' m₁ s q hq_eq
      have hq_base : (H.hi.collarHiHomeo.symm (H.hiBelt3 k' ⟨q.1, hB⟩, 0)).1 = w := by
        rw [H.hiBelt3_collar k' ⟨q.1, hB⟩, ← (hinact b k' hk').2.2 q, ← hq_eq]
      by_cases hm' : H.hiBelt3 k' ⟨q.1, hB⟩ ∈ V_top b
      · exact Or.inl ⟨_, ⟨(H.hiBelt3 k' ⟨q.1, hB⟩, 0), ⟨hm', trivial⟩, rfl⟩, hq_base⟩
      · have hEq' : ((H_blk b).hi.collarHiHomeo.symm (H.hiBelt3 k' ⟨q.1, hB⟩, 0)).1 =
            ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 :=
          ((hcol_out b _ hm').1 0).trans hq_base
        have hmEq : H.hiBelt3 k' ⟨q.1, hB⟩ = m₁ :=
          congrArg Prod.fst ((H_blk b).hi.collarHiHomeo.symm.injective (Subtype.ext hEq'))
        exact False.elim (hm' (hmEq ▸ hm))

private lemma collar_blk_mem_blockZoneCl (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {K_top V_top : β → Set M₁} {H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ}
    (hVsub : ∀ b, V_top b ⊆ K_top b)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (b : β) {m₁ : M₁} (hm : m₁ ∈ K_top b) (s : unitInterval) :
    ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 ∈ blockZoneCl H S K_top b := by
  by_cases hV : m₁ ∈ V_top b
  · exact blockZone_subset_cl H hVsub b (collar_blk_mem_blockZone H hinact hcol_out b hV s)
  · rw [(hcol_out b m₁ hV).1 s]
    exact Or.inl ⟨_, ⟨(m₁, s), ⟨hm, trivial⟩, rfl⟩, rfl⟩

private lemma hiBelt3_blk_mem_V_top (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {V_top : β → Set M₁} {H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ}
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (b : β) {k : κ} (hk : k ∈ S b) (q : ModelBelt3) :
    (H_blk b).hiBelt3 k q ∈ V_top b := by
  by_contra hnot
  have hmem : ((H_blk b).hi.collarHiHomeo.symm ((H_blk b).hiBelt3 k q, 0)).1 ∈ (H_blk b).hi.H3 k := by
    rw [(H_blk b).hiBelt3_collar k q]
    exact (((H_blk b).hi.h3Chart k).symm ⟨q.1, q.2.1⟩).2
  exact (hcol_out b _ hnot).2 k hk hmem

private lemma hiBelt3_base_mem_V_top (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {V_top : β → Set M₁}
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (b : β) {k : κ} (hk : k ∈ S b) (q : ModelBelt3) :
    H.hiBelt3 k q ∈ V_top b := by
  apply hH3_top b k hk
  rw [H.hiBelt3_collar k q]
  exact ((H.hi.h3Chart k).symm ⟨q.1, q.2.1⟩).2

private lemma attach3_eq_of_hiTube_eq
    (H₁ H₂ : RegularUpper3Half5D W_hi M_mid M₁ κ) {k : κ}
    (htube : H₁.hiTube k = H₂.hiTube k) (hr0 : H₁.hi_r₀ k = H₂.hi_r₀ k) (q : ModelAttach3) :
    (H₁.hi.attach3 k q).1 = (H₂.hi.attach3 k q).1 := by
  rw [H₁.hiAtt_eq_hiTube k q, H₂.hiAtt_eq_hiTube k q, htube]
  congr 1
  have hcap : modelH3ToDiskCap (H₁.hi_r₀_pos k) ⟨q.1, q.2.1⟩ =
      modelH3ToDiskCap (H₂.hi_r₀_pos k) ⟨q.1, q.2.1⟩ := by
    cases H₁ with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr1 hp1 _ =>
    cases H₂ with | mk _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hr2 hp2 _ =>
    dsimp only at hr0 ⊢
    have hfun : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ = r₂ →
        modelH3ToDiskCap h₁ ⟨q.1, q.2.1⟩ = modelH3ToDiskCap h₂ ⟨q.1, q.2.1⟩ := by
      rintro r _ h₁ h₂ rfl; rfl
    exact hfun (hr1 k) (hr2 k) (hp1 k) (hp2 k) hr0
  exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) hcap))
    (Subtype.ext (congrArg (fun z => z.2.1) hcap))

private lemma attach3_mem_range_hiTube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (k : κ) (q : ModelAttach3) :
    (H.hi.attach3 k q).1 ∈ Set.range (H.hiTube k) := by
  rw [H.hiAtt_eq_hiTube k q]; exact mem_range_self _

set_option maxHeartbeats 1200000 in
/-- **Parallel Disjoint-Block Pasting on `RegularUpper3Half5D` (`pasteDisjointBlocksUpperHalf_5d`)**:
Simultaneously pastes an arbitrary locally finite family of pairwise disjoint block modifications
`H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ` into ONE global `RegularUpper3Half5D`! -/
def pasteDisjointBlocksUpperHalf_5d
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b) :
    RegularUpper3Half5D W_hi M_mid M₁ κ := by
  classical
  have hZone_disj : Pairwise (Disjoint on blockZoneCl H S K_top) :=
    blockZoneCl_pairwise_disjoint H hS_disj hVtop_sub hKtop_disj hH3_top
  -- 1. Pasted collar embedding `collarInv : M₁ × unitInterval → W_hi`!
  let K_prod : β → Set (M₁ × unitInterval) := fun b => K_top b ×ˢ Set.univ
  let U_prod : β → Set (M₁ × unitInterval) := fun b => V_top b ×ˢ Set.univ
  have hKprod_cl : ∀ b, IsClosed (K_prod b) := fun b => (hKtop_cl b).prod isClosed_univ
  have hUprod_op : ∀ b, IsOpen (U_prod b) := fun b => (hVtop_op b).prod isOpen_univ
  have hUprod_sub : ∀ b, U_prod b ⊆ K_prod b := fun b => prod_mono (hVtop_sub b) Subset.rfl
  have hKprod_disj : Pairwise (Disjoint on K_prod) := fun b₁ b₂ hne => by
    change Disjoint (K_prod b₁) (K_prod b₂)
    rw [Set.disjoint_left]; rintro ⟨m, s⟩ ⟨hm₁, _⟩ ⟨hm₂, _⟩
    exact Set.disjoint_left.mp (hKtop_disj hne) hm₁ hm₂
  have hKprod_lf : LocallyFinite K_prod := fun ⟨m, s⟩ => by
    obtain ⟨O, hOnhds, hOfin⟩ := hKtop_lf m
    refine ⟨O ×ˢ Set.univ, prod_mem_nhds hOnhds Filter.univ_mem, hOfin.subset fun b hb => ?_⟩
    rcases hb with ⟨⟨m', _⟩, ⟨hmK, _⟩, ⟨hmO, _⟩⟩
    exact ⟨m', hmK, hmO⟩
  have hcol_agree : ∀ b (p : M₁ × unitInterval) (hpK : p ∈ K_prod b) (hpOut : p ∈ (⋃ j, U_prod j)ᶜ),
      ((H_blk b).hi.collarHiHomeo.symm p).1 = (H.hi.collarHiHomeo.symm p).1 := fun b p _ hpOut => by
    have hnot : p.1 ∉ V_top b := fun hmem => hpOut (mem_iUnion.mpr ⟨b, hmem, trivial⟩)
    exact (hcol_out b p.1 hnot).1 p.2
  let collarInv : M₁ × unitInterval → W_hi :=
    blockPasteFun K_prod U_prod hUprod_sub
      (fun p => (H.hi.collarHiHomeo.symm p.1).1)
      (fun b p => ((H_blk b).hi.collarHiHomeo.symm p.1).1)
  have hcolInv_cont : Continuous collarInv :=
    continuous_blockPasteFun hKprod_cl hUprod_op hUprod_sub hKprod_lf hKprod_disj
      (continuous_subtype_val.comp (H.hi.collarHiHomeo.symm.continuous.comp continuous_subtype_val))
      (fun b => continuous_subtype_val.comp ((H_blk b).hi.collarHiHomeo.symm.continuous.comp continuous_subtype_val))
      hcol_agree
  have hcolInv_K : ∀ b (p : M₁ × unitInterval), p.1 ∈ K_top b →
      collarInv p = ((H_blk b).hi.collarHiHomeo.symm p).1 := fun b p hp =>
    blockPasteFun_apply_K hUprod_sub hKprod_disj (x := p) ⟨hp, trivial⟩
  have hcolInv_out : ∀ (p : M₁ × unitInterval), (∀ b, p.1 ∉ V_top b) →
      collarInv p = (H.hi.collarHiHomeo.symm p).1 := fun p hp =>
    blockPasteFun_apply_out hUprod_sub hKprod_disj hcol_agree
      (fun hmem => by rcases mem_iUnion.mp hmem with ⟨b, hb, _⟩; exact hp b hb)
  have hcolInv_inj : Function.Injective collarInv := by
    intro p₁ p₂ hEq
    by_cases h1 : ∃ b, p₁.1 ∈ V_top b
    · rcases h1 with ⟨b₁, hm₁⟩
      rw [hcolInv_K b₁ p₁ (hVtop_sub b₁ hm₁)] at hEq
      by_cases h2 : ∃ b, p₂.1 ∈ V_top b
      · rcases h2 with ⟨b₂, hm₂⟩
        rw [hcolInv_K b₂ p₂ (hVtop_sub b₂ hm₂)] at hEq
        by_cases hbb : b₁ = b₂
        · subst hbb; exact (H_blk b₁).hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
        · have hz1 := collar_blk_mem_blockZoneCl H hVtop_sub hinact hcol_out b₁ (hVtop_sub b₁ hm₁) p₁.2
          have hz2 := collar_blk_mem_blockZoneCl H hVtop_sub hinact hcol_out b₂ (hVtop_sub b₂ hm₂) p₂.2
          exact False.elim (Set.disjoint_left.mp (hZone_disj hbb) hz1 (hEq ▸ hz2))
      · push Not at h2
        rw [hcolInv_out p₂ h2, ← (hcol_out b₁ p₂.1 (h2 b₁)).1 p₂.2] at hEq
        exact (H_blk b₁).hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
    · push Not at h1
      rw [hcolInv_out p₁ h1] at hEq
      by_cases h2 : ∃ b, p₂.1 ∈ V_top b
      · rcases h2 with ⟨b₂, hm₂⟩
        rw [hcolInv_K b₂ p₂ (hVtop_sub b₂ hm₂), ← (hcol_out b₂ p₁.1 (h1 b₂)).1 p₁.2] at hEq
        exact (H_blk b₂).hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
      · push Not at h2
        rw [hcolInv_out p₂ h2] at hEq
        exact H.hi.collarHiHomeo.symm.injective (Subtype.ext hEq)
  have hcolInv_closedMap : IsClosedMap collarInv := by
    intro C hC
    have hcovC : C = (C ∩ (⋃ b, U_prod b)ᶜ) ∪ ⋃ b, (C ∩ K_prod b) := by
      ext p; constructor
      · intro hpC
        by_cases hex : ∃ b, p ∈ U_prod b
        · rcases hex with ⟨b, hb⟩; exact Or.inr (mem_iUnion.mpr ⟨b, hpC, hUprod_sub b hb⟩)
        · exact Or.inl ⟨hpC, fun hmem => by rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex ⟨b, hb⟩⟩
      · rintro (⟨hpC, _⟩ | hp)
        · exact hpC
        · rcases mem_iUnion.mp hp with ⟨b, hpC, _⟩; exact hpC
    rw [hcovC, image_union, image_iUnion]
    have hOut_eq : collarInv '' (C ∩ (⋃ b, U_prod b)ᶜ) =
        (fun p => (H.hi.collarHiHomeo.symm p).1) '' (C ∩ (⋃ b, U_prod b)ᶜ) := by
      ext w; constructor
      · rintro ⟨p, ⟨hpC, hpOut⟩, rfl⟩
        have hnot : ∀ b, p.1 ∉ V_top b := fun b hb => hpOut (mem_iUnion.mpr ⟨b, hb, trivial⟩)
        exact ⟨p, ⟨hpC, hpOut⟩, (hcolInv_out p hnot).symm⟩
      · rintro ⟨p, ⟨hpC, hpOut⟩, rfl⟩
        have hnot : ∀ b, p.1 ∉ V_top b := fun b hb => hpOut (mem_iUnion.mpr ⟨b, hb, trivial⟩)
        exact ⟨p, ⟨hpC, hpOut⟩, hcolInv_out p hnot⟩
    have hBlk_eq : ∀ b, collarInv '' (C ∩ K_prod b) =
        (fun p => ((H_blk b).hi.collarHiHomeo.symm p).1) '' (C ∩ K_prod b) := fun b => by
      ext w; constructor
      · rintro ⟨p, ⟨hpC, hpK⟩, rfl⟩
        exact ⟨p, ⟨hpC, hpK⟩, (hcolInv_K b p hpK.1).symm⟩
      · rintro ⟨p, ⟨hpC, hpK⟩, rfl⟩
        exact ⟨p, ⟨hpC, hpK⟩, hcolInv_K b p hpK.1⟩
    have hcl_out : IsClosed (collarInv '' (C ∩ (⋃ b, U_prod b)ᶜ)) := by
      rw [hOut_eq]
      exact (H.hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp
        H.hi.collarHiHomeo.symm.isClosedEmbedding).isClosedMap _
        (hC.inter (isOpen_iUnion hUprod_op).isClosed_compl)
    have hcl_blk : ∀ b, IsClosed (collarInv '' (C ∩ K_prod b)) := fun b => by
      rw [hBlk_eq b]
      exact ((H_blk b).hi.isClosed_collarHi.isClosedEmbedding_subtypeVal.comp
        (H_blk b).hi.collarHiHomeo.symm.isClosedEmbedding).isClosedMap _ (hC.inter (hKprod_cl b))
    have hlf_blk : LocallyFinite (fun b => collarInv '' (C ∩ K_prod b)) :=
      hW_lf.subset fun b => by
        rw [hBlk_eq b]; rintro _ ⟨⟨m, s⟩, ⟨_, hmK, _⟩, rfl⟩
        exact collar_blk_mem_blockZoneCl H hVtop_sub hinact hcol_out b hmK s
    exact hcl_out.union (hlf_blk.isClosed_iUnion hcl_blk)
  have hcolInv_clEmb : Topology.IsClosedEmbedding collarInv :=
    Topology.IsClosedEmbedding.of_continuous_injective_isClosedMap hcolInv_cont hcolInv_inj hcolInv_closedMap
  let collarHi_p : Set W_hi := Set.range collarInv
  have hcolHi_cl : IsClosed collarHi_p := hcolInv_clEmb.isClosed_range
  let collarHiHomeo_p : collarHi_p ≃ₜ (M₁ × unitInterval) :=
    hcolInv_clEmb.isEmbedding.toHomeomorph.symm
  have hcolHi_symm_val : ∀ p : M₁ × unitInterval, (collarHiHomeo_p.symm p).1 = collarInv p := fun _ => rfl
  -- 2. Pasted 3-handles `H3_p`, `h3Chart_p`, `C_p`, `attach3_p`, `hiBelt3_p`, `hiTube_p`!
  let H3_p : κ → Set W_hi := fun k =>
    if h : ∃ b, k ∈ S b then (H_blk h.choose).hi.H3 k else H.hi.H3 k
  have hH3_p_mem : ∀ b {k : κ}, k ∈ S b → H3_p k = (H_blk b).hi.H3 k := fun b {k} hk => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    dsimp only [H3_p]; rw [dite_eq_left hex]
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    subst heq; rfl
  have hH3_p_not : ∀ {k : κ}, (∀ b, k ∉ S b) → H3_p k = H.hi.H3 k := fun {k} hk => by
    dsimp only [H3_p]; rw [dite_eq_right (by push Not; exact hk)]
  let h3Chart_p : ∀ k, H3_p k ≃ₜ ModelH3 := fun k =>
    if h : ∃ b, k ∈ S b then
      (Homeomorph.setCongr (by dsimp only [H3_p]; rw [dite_eq_left h])).trans ((H_blk h.choose).hi.h3Chart k)
    else
      (Homeomorph.setCongr (by dsimp only [H3_p]; rw [dite_eq_right h])).trans (H.hi.h3Chart k)
  have hh3Chart_p_symm_mem : ∀ b {k : κ}, k ∈ S b → ∀ q : ModelH3,
      ((h3Chart_p k).symm q).1 = (((H_blk b).hi.h3Chart k).symm q).1 := fun b {k} hk q => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    dsimp only [h3Chart_p]; rw [dite_eq_left hex]; subst heq; rfl
  have hh3Chart_p_symm_not : ∀ {k : κ}, (∀ b, k ∉ S b) → ∀ q : ModelH3,
      ((h3Chart_p k).symm q).1 = ((H.hi.h3Chart k).symm q).1 := fun {k} hk q => by
    have hnot : ¬ ∃ b, k ∈ S b := by push Not; exact hk
    dsimp only [h3Chart_p]; rw [dite_eq_right hnot]; rfl
  let C_p : κ → Set M_mid := fun k =>
    if h : ∃ b, k ∈ S b then (H_blk h.choose).hi.C k else H.hi.C k
  have hC_p_mem : ∀ b {k : κ}, k ∈ S b → C_p k = (H_blk b).hi.C k := fun b {k} hk => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    dsimp only [C_p]; rw [dite_eq_left hex]
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    subst heq; rfl
  have hC_p_not : ∀ {k : κ}, (∀ b, k ∉ S b) → C_p k = H.hi.C k := fun {k} hk => by
    dsimp only [C_p]; rw [dite_eq_right (by push Not; exact hk)]
  let attach3_p : ∀ k, ModelAttach3 ≃ₜ C_p k := fun k =>
    if h : ∃ b, k ∈ S b then
      ((H_blk h.choose).hi.attach3 k).trans
        (Homeomorph.setCongr (show (H_blk h.choose).hi.C k = C_p k by dsimp only [C_p]; rw [dite_eq_left h]))
    else
      (H.hi.attach3 k).trans
        (Homeomorph.setCongr (show H.hi.C k = C_p k by dsimp only [C_p]; rw [dite_eq_right h]))
  have hattach3_p_mem : ∀ b {k : κ}, k ∈ S b → ∀ q : ModelAttach3,
      (attach3_p k q).1 = ((H_blk b).hi.attach3 k q).1 := fun b {k} hk q => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    dsimp only [attach3_p]; rw [dite_eq_left hex]; subst heq; rfl
  have hattach3_p_not : ∀ {k : κ}, (∀ b, k ∉ S b) → ∀ q : ModelAttach3,
      (attach3_p k q).1 = (H.hi.attach3 k q).1 := fun {k} hk q => by
    have hnot : ¬ ∃ b, k ∈ S b := by push Not; exact hk
    dsimp only [attach3_p]; rw [dite_eq_right hnot]; rfl
  let hiBelt3_p : κ → ModelBelt3 → M₁ := fun k =>
    if h : ∃ b, k ∈ S b then (H_blk h.choose).hiBelt3 k else H.hiBelt3 k
  have hhiBelt3_p_mem : ∀ b {k : κ}, k ∈ S b → hiBelt3_p k = (H_blk b).hiBelt3 k := fun b {k} hk => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    dsimp only [hiBelt3_p]; rw [dite_eq_left hex]
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    subst heq; rfl
  have hhiBelt3_p_not : ∀ {k : κ}, (∀ b, k ∉ S b) → hiBelt3_p k = H.hiBelt3 k := fun {k} hk => by
    dsimp only [hiBelt3_p]; rw [dite_eq_right (by push Not; exact hk)]
  let hiTube_p : κ → (unitSphere 3 × Metric.closedBall (0 : Euc 2) 2) → M_mid := fun k =>
    if h : ∃ b, k ∈ S b then (H_blk h.choose).hiTube k else H.hiTube k
  have hhiTube_p_mem : ∀ b {k : κ}, k ∈ S b → hiTube_p k = (H_blk b).hiTube k := fun b {k} hk => by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    dsimp only [hiTube_p]; rw [dite_eq_left hex]
    have heq : hex.choose = b := by
      by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    subst heq; rfl
  have hhiTube_p_not : ∀ {k : κ}, (∀ b, k ∉ S b) → hiTube_p k = H.hiTube k := fun {k} hk => by
    dsimp only [hiTube_p]; rw [dite_eq_right (by push Not; exact hk)]
  -- Helper: `C_p k ⊆ Set.range (hiTube_p k)`!
  have hC_sub_tube : ∀ k, C_p k ⊆ Set.range (hiTube_p k) := fun k x hx => by
    by_cases hex : ∃ b, k ∈ S b
    · rcases hex with ⟨b, hk⟩
      rw [hC_p_mem b hk] at hx; rw [hhiTube_p_mem b hk]
      obtain ⟨q, hq⟩ := ((H_blk b).hi.attach3 k).surjective ⟨x, hx⟩
      have hval : ((H_blk b).hi.attach3 k q).1 = x := congrArg Subtype.val hq
      rw [← hval]; exact attach3_mem_range_hiTube (H_blk b) k q
    · push Not at hex
      rw [hC_p_not hex] at hx; rw [hhiTube_p_not hex]
      obtain ⟨q, hq⟩ := (H.hi.attach3 k).surjective ⟨x, hx⟩
      have hval : (H.hi.attach3 k q).1 = x := congrArg Subtype.val hq
      rw [← hval]; exact attach3_mem_range_hiTube H k q
  -- Disjointness & local finiteness of `H3_p`, `hiTube_p`, `C_p`, `hiBelt3_p`!
  have hH3_p_disj : Pairwise (Disjoint on H3_p) := by
    intro k₁ k₂ hne
    change Disjoint (H3_p k₁) (H3_p k₂)
    by_cases h1 : ∃ b, k₁ ∈ S b
    · rcases h1 with ⟨b₁, hk₁⟩; rw [hH3_p_mem b₁ hk₁]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩; rw [hH3_p_mem b₂ hk₂]
        by_cases hbb : b₁ = b₂
        · subst hbb; exact (H_blk b₁).hi.disjoint_H3 hne
        · exact (hZone_disj hbb).mono
            ((H3_blk_subset_blockZone H hinact hcol_out b₁ hk₁).trans (blockZone_subset_cl H hVtop_sub b₁))
            ((H3_blk_subset_blockZone H hinact hcol_out b₂ hk₂).trans (blockZone_subset_cl H hVtop_sub b₂))
      · push Not at h2
        rw [hH3_p_not h2, ← (hinact b₁ k₂ (h2 b₁)).2.1]
        exact (H_blk b₁).hi.disjoint_H3 hne
    · push Not at h1; rw [hH3_p_not h1]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩
        rw [hH3_p_mem b₂ hk₂, ← (hinact b₂ k₁ (h1 b₂)).2.1]
        exact (H_blk b₂).hi.disjoint_H3 hne
      · push Not at h2; rw [hH3_p_not h2]; exact H.hi.disjoint_H3 hne
  have hH3_p_lf : LocallyFinite H3_p := by
    intro w
    obtain ⟨O₁, hO₁, hF₁⟩ := hW_lf w
    obtain ⟨O₂, hO₂, hF₂⟩ := H.hi.locallyFinite_H3 w
    let Fb : Finset β := hF₁.toFinset
    choose Ob hOb_nhds hOb_fin using fun b : β => (H_blk b).hi.locallyFinite_H3 w
    let O : Set W_hi := O₁ ∩ O₂ ∩ ⋂ b ∈ Fb, Ob b
    have hO_nhds : O ∈ nhds w :=
      Filter.inter_mem (Filter.inter_mem hO₁ hO₂)
        ((Filter.biInter_finset_mem Fb).mpr fun b _ => hOb_nhds b)
    refine ⟨O, hO_nhds, (hF₂.union (Fb.finite_toSet.biUnion fun b _ => hOb_fin b)).subset ?_⟩
    rintro k ⟨z, hzH, ⟨hzO₁, hzO₂⟩, hzOb⟩
    by_cases hex : ∃ b, k ∈ S b
    · rcases hex with ⟨b, hk⟩
      rw [hH3_p_mem b hk] at hzH
      have hzZ : z ∈ blockZoneCl H S K_top b :=
        blockZone_subset_cl H hVtop_sub b (H3_blk_subset_blockZone H hinact hcol_out b hk hzH)
      have hbF : b ∈ Fb := hF₁.mem_toFinset.mpr ⟨z, hzZ, hzO₁⟩
      exact Or.inr (mem_biUnion hbF ⟨z, hzH, (mem_iInter₂.mp hzOb) b hbF⟩)
    · push Not at hex
      rw [hH3_p_not hex] at hzH
      exact Or.inl ⟨z, hzH, hzO₂⟩
  have hhiTube_p_disj : Pairwise (Disjoint on fun k => Set.range (hiTube_p k)) := by
    intro k₁ k₂ hne
    change Disjoint (Set.range (hiTube_p k₁)) (Set.range (hiTube_p k₂))
    by_cases h1 : ∃ b, k₁ ∈ S b
    · rcases h1 with ⟨b₁, hk₁⟩; rw [hhiTube_p_mem b₁ hk₁]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩; rw [hhiTube_p_mem b₂ hk₂]
        by_cases hbb : b₁ = b₂
        · subst hbb; exact (H_blk b₁).disjoint_hiTube hne
        · exact (hKmid_disj hbb).mono
            ((hT_in b₁ k₁ hk₁).2.trans (hUmid_sub b₁))
            ((hT_in b₂ k₂ hk₂).2.trans (hUmid_sub b₂))
      · push Not at h2
        rw [hhiTube_p_not h2, ← (hinact b₁ k₂ (h2 b₁)).1]
        exact (H_blk b₁).disjoint_hiTube hne
    · push Not at h1; rw [hhiTube_p_not h1]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩
        rw [hhiTube_p_mem b₂ hk₂, ← (hinact b₂ k₁ (h1 b₂)).1]
        exact (H_blk b₂).disjoint_hiTube hne
      · push Not at h2; rw [hhiTube_p_not h2]; exact H.disjoint_hiTube hne
  have hhiTube_p_lf : LocallyFinite (fun k => Set.range (hiTube_p k)) := by
    intro m
    obtain ⟨O₁, hO₁, hF₁⟩ := hKmid_lf m
    obtain ⟨O₂, hO₂, hF₂⟩ := H.locallyFinite_hiTube m
    let Fb : Finset β := hF₁.toFinset
    choose Ob hOb_nhds hOb_fin using fun b : β => (H_blk b).locallyFinite_hiTube m
    let O : Set M_mid := O₁ ∩ O₂ ∩ ⋂ b ∈ Fb, Ob b
    have hO_nhds : O ∈ nhds m :=
      Filter.inter_mem (Filter.inter_mem hO₁ hO₂)
        ((Filter.biInter_finset_mem Fb).mpr fun b _ => hOb_nhds b)
    refine ⟨O, hO_nhds, (hF₂.union (Fb.finite_toSet.biUnion fun b _ => hOb_fin b)).subset ?_⟩
    rintro k ⟨z, hzT, ⟨hzO₁, hzO₂⟩, hzOb⟩
    by_cases hex : ∃ b, k ∈ S b
    · rcases hex with ⟨b, hk⟩
      dsimp only at hzT; rw [hhiTube_p_mem b hk] at hzT
      have hbF : b ∈ Fb := hF₁.mem_toFinset.mpr ⟨z, hUmid_sub b ((hT_in b k hk).2 hzT), hzO₁⟩
      exact Or.inr (mem_biUnion hbF ⟨z, hzT, (mem_iInter₂.mp hzOb) b hbF⟩)
    · push Not at hex
      dsimp only at hzT; rw [hhiTube_p_not hex] at hzT
      exact Or.inl ⟨z, hzT, hzO₂⟩
  have hhiBelt3_p_disj : Pairwise (Disjoint on fun k => Set.range (hiBelt3_p k)) := by
    intro k₁ k₂ hne
    change Disjoint (Set.range (hiBelt3_p k₁)) (Set.range (hiBelt3_p k₂))
    by_cases h1 : ∃ b, k₁ ∈ S b
    · rcases h1 with ⟨b₁, hk₁⟩; rw [hhiBelt3_p_mem b₁ hk₁]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩; rw [hhiBelt3_p_mem b₂ hk₂]
        by_cases hbb : b₁ = b₂
        · subst hbb; exact (H_blk b₁).disjoint_hiBelt3 hne
        · exact (hKtop_disj hbb).mono
            (by rintro _ ⟨q, rfl⟩; exact hVtop_sub b₁ (hiBelt3_blk_mem_V_top H hcol_out b₁ hk₁ q))
            (by rintro _ ⟨q, rfl⟩; exact hVtop_sub b₂ (hiBelt3_blk_mem_V_top H hcol_out b₂ hk₂ q))
      · push Not at h2
        rw [hhiBelt3_p_not h2, ← hBelt_inact b₁ k₂ (h2 b₁)]
        exact (H_blk b₁).disjoint_hiBelt3 hne
    · push Not at h1; rw [hhiBelt3_p_not h1]
      by_cases h2 : ∃ b, k₂ ∈ S b
      · rcases h2 with ⟨b₂, hk₂⟩
        rw [hhiBelt3_p_mem b₂ hk₂, ← hBelt_inact b₂ k₁ (h1 b₂)]
        exact (H_blk b₂).disjoint_hiBelt3 hne
      · push Not at h2; rw [hhiBelt3_p_not h2]; exact H.disjoint_hiBelt3 hne
  have hhiBelt3_p_lf : LocallyFinite (fun k => Set.range (hiBelt3_p k)) := by
    intro m₁
    obtain ⟨O₁, hO₁, hF₁⟩ := hKtop_lf m₁
    obtain ⟨O₂, hO₂, hF₂⟩ := H.locallyFinite_hiBelt3 m₁
    let Fb : Finset β := hF₁.toFinset
    choose Ob hOb_nhds hOb_fin using fun b : β => (H_blk b).locallyFinite_hiBelt3 m₁
    let O : Set M₁ := O₁ ∩ O₂ ∩ ⋂ b ∈ Fb, Ob b
    have hO_nhds : O ∈ nhds m₁ :=
      Filter.inter_mem (Filter.inter_mem hO₁ hO₂)
        ((Filter.biInter_finset_mem Fb).mpr fun b _ => hOb_nhds b)
    refine ⟨O, hO_nhds, (hF₂.union (Fb.finite_toSet.biUnion fun b _ => hOb_fin b)).subset ?_⟩
    rintro k ⟨z, hzB, ⟨hzO₁, hzO₂⟩, hzOb⟩
    by_cases hex : ∃ b, k ∈ S b
    · rcases hex with ⟨b, hk⟩
      dsimp only at hzB; rw [hhiBelt3_p_mem b hk] at hzB
      rcases hzB with ⟨q, rfl⟩
      have hbF : b ∈ Fb := hF₁.mem_toFinset.mpr
        ⟨_, hVtop_sub b (hiBelt3_blk_mem_V_top H hcol_out b hk q), hzO₁⟩
      exact Or.inr (mem_biUnion hbF ⟨_, ⟨q, rfl⟩, (mem_iInter₂.mp hzOb) b hbF⟩)
    · push Not at hex
      dsimp only at hzB; rw [hhiBelt3_p_not hex] at hzB
      exact Or.inl ⟨z, hzB, hzO₂⟩
  -- 3. Cover of `W_hi`!
  have hcover_p : collarHi_p ∪ ⋃ k, H3_p k = Set.univ := by
    ext w; simp only [mem_union, mem_iUnion, mem_univ, iff_true]
    by_cases hex : ∃ b, w ∈ blockZone H S V_top b
    · rcases hex with ⟨b, hwb⟩
      have hcov_b : w ∈ (H_blk b).hi.collarHi ∪ ⋃ k, (H_blk b).hi.H3 k := by
        rw [(H_blk b).hi.cover_hi]; trivial
      rcases hcov_b with hwCol | hwH3
      · obtain ⟨⟨m₁, s⟩, hEq⟩ := (H_blk b).hi.collarHiHomeo.symm.surjective ⟨w, hwCol⟩
        have hwEq : ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = w := congrArg Subtype.val hEq
        by_cases hm : m₁ ∈ V_top b
        · exact Or.inl ⟨(m₁, s), (hcolInv_K b (m₁, s) (hVtop_sub b hm)).trans hwEq⟩
        · have hwBase : (H.hi.collarHiHomeo.symm (m₁, s)).1 = w := ((hcol_out b m₁ hm).1 s).symm.trans hwEq
          by_cases hm' : ∃ b', m₁ ∈ V_top b'
          · rcases hm' with ⟨b', hmb'⟩
            have hbb : b ≠ b' := fun h => hm (h ▸ hmb')
            have hz1 : w ∈ blockZoneCl H S K_top b := blockZone_subset_cl H hVtop_sub b hwb
            have hz2 : w ∈ blockZoneCl H S K_top b' :=
              Or.inl ⟨_, ⟨(m₁, s), ⟨hVtop_sub b' hmb', trivial⟩, rfl⟩, hwBase⟩
            exact False.elim (Set.disjoint_left.mp (hZone_disj hbb) hz1 hz2)
          · push Not at hm'
            exact Or.inl ⟨(m₁, s), (hcolInv_out (m₁, s) hm').trans hwBase⟩
      · rcases mem_iUnion.mp hwH3 with ⟨k, hwk⟩
        by_cases hk : k ∈ S b
        · exact Or.inr ⟨k, (hH3_p_mem b hk).symm ▸ hwk⟩
        · have hwkBase : w ∈ H.hi.H3 k := (hinact b k hk).2.1 ▸ hwk
          by_cases hk' : ∃ b', k ∈ S b'
          · rcases hk' with ⟨b', hkb'⟩
            have hbb : b ≠ b' := fun h => hk (h ▸ hkb')
            have hz1 : w ∈ blockZoneCl H S K_top b := blockZone_subset_cl H hVtop_sub b hwb
            have hz2 : w ∈ blockZoneCl H S K_top b' := Or.inr (mem_iUnion₂.mpr ⟨k, hkb', hwkBase⟩)
            exact False.elim (Set.disjoint_left.mp (hZone_disj hbb) hz1 hz2)
          · push Not at hk'
            exact Or.inr ⟨k, (hH3_p_not hk').symm ▸ hwkBase⟩
    · push Not at hex
      have hcov0 : w ∈ H.hi.collarHi ∪ ⋃ k, H.hi.H3 k := by rw [H.hi.cover_hi]; trivial
      rcases hcov0 with hwCol | hwH3
      · obtain ⟨⟨m₁, s⟩, hEq⟩ := H.hi.collarHiHomeo.symm.surjective ⟨w, hwCol⟩
        have hwEq : (H.hi.collarHiHomeo.symm (m₁, s)).1 = w := congrArg Subtype.val hEq
        have hm_all : ∀ b, m₁ ∉ V_top b := fun b hmb =>
          hex b (Or.inl ⟨_, ⟨(m₁, s), ⟨hmb, trivial⟩, rfl⟩, hwEq⟩)
        exact Or.inl ⟨(m₁, s), (hcolInv_out (m₁, s) hm_all).trans hwEq⟩
      · rcases mem_iUnion.mp hwH3 with ⟨k, hwk⟩
        have hk_all : ∀ b, k ∉ S b := fun b hkb =>
          hex b (Or.inr (mem_iUnion₂.mpr ⟨k, hkb, hwk⟩))
        exact Or.inr ⟨k, (hH3_p_not hk_all).symm ▸ hwk⟩
  -- 4. Pasted gradient flow `hiFlow_p` via `blockPasteHomeo`!
  let domP : Set M_mid :=
    (⋃ j, (fun q : ModelAttach3 => (attach3_p j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ
  let codP : Set M₁ :=
    (⋃ j, hiBelt3_p j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  let domH : Set M_mid :=
    (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ
  let codH : Set M₁ :=
    (⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  let domB : β → Set M_mid := fun b =>
    (⋃ j, (fun q : ModelAttach3 => ((H_blk b).hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ
  let codB : β → Set M₁ := fun b =>
    (⋃ j, (H_blk b).hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ
  have hdom_in_K : ∀ b {x : M_mid}, x ∈ K_mid b → (x ∈ domP ↔ x ∈ domB b) := fun b {x} hxK => by
    simp only [domP, domB, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · rw [hattach3_p_mem b hj] at hEq; exact ⟨j, q, hq, hEq⟩
      · by_cases hex : ∃ b', j ∈ S b'
        · rcases hex with ⟨b', hjb'⟩
          have hbb : b ≠ b' := fun h => hj (h ▸ hjb')
          rw [hattach3_p_mem b' hjb'] at hEq
          have hxK' : x ∈ K_mid b' := hUmid_sub b' ((hT_in b' j hjb').2 (hEq ▸ attach3_mem_range_hiTube (H_blk b') j q))
          exact False.elim (Set.disjoint_left.mp (hKmid_disj hbb) hxK hxK')
        · push Not at hex
          rw [hattach3_p_not hex] at hEq
          exact ⟨j, q, hq, (attach3_eq_of_hiTube_eq (H_blk b) H (hinact b j hj).1 (congrFun (hr0 b) j) q).trans hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact ⟨j, q, hq, (hattach3_p_mem b hj q).trans hEq⟩
      · have hEqH : (H.hi.attach3 j q).1 = x :=
          (attach3_eq_of_hiTube_eq (H_blk b) H (hinact b j hj).1 (congrFun (hr0 b) j) q).symm.trans hEq
        by_cases hex : ∃ b', j ∈ S b'
        · rcases hex with ⟨b', hjb'⟩
          have hbb : b ≠ b' := fun h => hj (h ▸ hjb')
          have hxK' : x ∈ K_mid b' := hUmid_sub b' ((hT_in b' j hjb').1 (hEqH ▸ attach3_mem_range_hiTube H j q))
          exact False.elim (Set.disjoint_left.mp (hKmid_disj hbb) hxK hxK')
        · push Not at hex
          exact ⟨j, q, hq, (hattach3_p_not hex q).trans hEqH⟩
  have hdom_out : ∀ {x : M_mid}, (∀ b, x ∉ U_mid b) → (x ∈ domP ↔ x ∈ domH) := fun {x} hxOut => by
    simp only [domP, domH, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hex : ∃ b, j ∈ S b
      · rcases hex with ⟨b, hjb⟩
        rw [hattach3_p_mem b hjb] at hEq
        exact False.elim (hxOut b ((hT_in b j hjb).2 (hEq ▸ attach3_mem_range_hiTube (H_blk b) j q)))
      · push Not at hex; rw [hattach3_p_not hex] at hEq; exact ⟨j, q, hq, hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hex : ∃ b, j ∈ S b
      · rcases hex with ⟨b, hjb⟩
        exact False.elim (hxOut b ((hT_in b j hjb).1 (hEq ▸ attach3_mem_range_hiTube H j q)))
      · push Not at hex; exact ⟨j, q, hq, (hattach3_p_not hex q).trans hEq⟩
  have hdom_blk_out : ∀ b {x : M_mid}, x ∉ U_mid b → (x ∈ domB b ↔ x ∈ domH) := fun b {x} hxOut => by
    simp only [domB, domH, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact False.elim (hxOut ((hT_in b j hj).2 (hEq ▸ attach3_mem_range_hiTube (H_blk b) j q)))
      · exact ⟨j, q, hq, (attach3_eq_of_hiTube_eq (H_blk b) H (hinact b j hj).1 (congrFun (hr0 b) j) q).symm.trans hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact False.elim (hxOut ((hT_in b j hj).1 (hEq ▸ attach3_mem_range_hiTube H j q)))
      · exact ⟨j, q, hq, (attach3_eq_of_hiTube_eq (H_blk b) H (hinact b j hj).1 (congrFun (hr0 b) j) q).trans hEq⟩
  have hcod_in_K : ∀ b {m₁ : M₁}, m₁ ∈ K_top b → (m₁ ∈ codP ↔ m₁ ∈ codB b) := fun b {m₁} hmK => by
    simp only [codP, codB, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · rw [hhiBelt3_p_mem b hj] at hEq; exact ⟨j, q, hq, hEq⟩
      · by_cases hex : ∃ b', j ∈ S b'
        · rcases hex with ⟨b', hjb'⟩
          have hbb : b ≠ b' := fun h => hj (h ▸ hjb')
          rw [hhiBelt3_p_mem b' hjb'] at hEq
          exact False.elim (Set.disjoint_left.mp (hKtop_disj hbb) hmK
            (hVtop_sub b' (hEq ▸ hiBelt3_blk_mem_V_top H hcol_out b' hjb' q)))
        · push Not at hex
          rw [hhiBelt3_p_not hex] at hEq
          exact ⟨j, q, hq, (congrFun (hBelt_inact b j hj) q).trans hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact ⟨j, q, hq, (congrFun (hhiBelt3_p_mem b hj) q).trans hEq⟩
      · have hEqH : H.hiBelt3 j q = m₁ := (congrFun (hBelt_inact b j hj) q).symm.trans hEq
        by_cases hex : ∃ b', j ∈ S b'
        · rcases hex with ⟨b', hjb'⟩
          have hbb : b ≠ b' := fun h => hj (h ▸ hjb')
          exact False.elim (Set.disjoint_left.mp (hKtop_disj hbb) hmK
            (hVtop_sub b' (hEqH ▸ hiBelt3_base_mem_V_top H hH3_top b' hjb' q)))
        · push Not at hex
          exact ⟨j, q, hq, (congrFun (hhiBelt3_p_not hex) q).trans hEqH⟩
  have hcod_out : ∀ {m₁ : M₁}, (∀ b, m₁ ∉ V_top b) → (m₁ ∈ codP ↔ m₁ ∈ codH) := fun {m₁} hmOut => by
    simp only [codP, codH, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hex : ∃ b, j ∈ S b
      · rcases hex with ⟨b, hjb⟩
        rw [hhiBelt3_p_mem b hjb] at hEq
        exact False.elim (hmOut b (hEq ▸ hiBelt3_blk_mem_V_top H hcol_out b hjb q))
      · push Not at hex; rw [hhiBelt3_p_not hex] at hEq; exact ⟨j, q, hq, hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hex : ∃ b, j ∈ S b
      · rcases hex with ⟨b, hjb⟩
        exact False.elim (hmOut b (hEq ▸ hiBelt3_base_mem_V_top H hH3_top b hjb q))
      · push Not at hex; exact ⟨j, q, hq, (congrFun (hhiBelt3_p_not hex) q).trans hEq⟩
  have hcod_blk_out : ∀ b {m₁ : M₁}, m₁ ∉ V_top b → (m₁ ∈ codB b ↔ m₁ ∈ codH) := fun b {m₁} hmOut => by
    simp only [codB, codH, mem_compl_iff, mem_iUnion, mem_image, mem_ofPred_eq, not_iff_not]
    constructor
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact False.elim (hmOut (hEq ▸ hiBelt3_blk_mem_V_top H hcol_out b hj q))
      · exact ⟨j, q, hq, (congrFun (hBelt_inact b j hj) q).symm.trans hEq⟩
    · rintro ⟨j, q, hq, hEq⟩
      by_cases hj : j ∈ S b
      · exact False.elim (hmOut (hEq ▸ hiBelt3_base_mem_V_top H hH3_top b hj q))
      · exact ⟨j, q, hq, (congrFun (hBelt_inact b j hj) q).trans hEq⟩
  -- Key agreement of `(H_blk b).hiFlow` with `H.hiFlow` outside `U_mid b` and preservation of `U_mid b ↔ V_top b`!
  have hflow_blk_outside : ∀ b {x : M_mid} (hx_notU : x ∉ U_mid b) (hxB : x ∈ domB b) (hxH : x ∈ domH),
      ((H_blk b).hiFlow ⟨x, hxB⟩).1 = (H.hiFlow ⟨x, hxH⟩).1 := fun b {x} hx_notU hxB hxH => by
    have hm_notV : (H.hiFlow ⟨x, hxH⟩).1 ∉ V_top b := mt (hflow_mid_top b x hxH).mpr hx_notU
    have hEq : ((H_blk b).hi.collarHiHomeo.symm (((H_blk b).hiFlow ⟨x, hxB⟩).1, 0)).1 =
        ((H_blk b).hi.collarHiHomeo.symm ((H.hiFlow ⟨x, hxH⟩).1, 0)).1 := by
      rw [(H_blk b).hiFlow_collar, hbot b, (hcol_out b _ hm_notV).1 0, H.hiFlow_collar]
    exact congrArg Prod.fst ((H_blk b).hi.collarHiHomeo.symm.injective (Subtype.ext hEq))
  have hflow_blk_UV : ∀ b {x : M_mid} (hxB : x ∈ domB b),
      x ∈ U_mid b ↔ ((H_blk b).hiFlow ⟨x, hxB⟩).1 ∈ V_top b := fun b {x} hxB => by
    constructor
    · intro hxU
      by_contra hm_notV
      have hEq : H.hi.botEmb x = (H.hi.collarHiHomeo.symm (((H_blk b).hiFlow ⟨x, hxB⟩).1, 0)).1 := by
        rw [← (hcol_out b _ hm_notV).1 0, (H_blk b).hiFlow_collar, hbot b]
      obtain ⟨_, hxH, hmEq⟩ := H.hi_inter_bot_collar x _ 0 hEq
      exact hm_notV (hmEq ▸ (hflow_mid_top b x hxH).mp hxU)
    · intro hmV
      by_contra hx_notU
      have hxH : x ∈ domH := (hdom_blk_out b hx_notU).mp hxB
      rw [hflow_blk_outside b hx_notU hxB hxH] at hmV
      exact hx_notU ((hflow_mid_top b x hxH).mpr hmV)
  -- Check `x ∈ K_mid b ↔ ((H_blk b).hiFlow x).1 ∈ K_top b`? Wait: on `K_mid b \ U_mid b`, `H_blk b` equals `H`!
  -- Wait: we only know `hflow_mid_top` on `U_mid b ↔ V_top b`; on `K_mid b \ U_mid b`, does `x ∈ K_mid b` imply `(H.hiFlow x).1 ∈ K_top b`?
  -- By continuity of `H.hiFlow` and `K_mid b = closure (U_mid b)`? NO, we don't assume `K_mid b = closure (U_mid b)`!
  -- EVEN BETTER: paste `hiFlow_p` directly by defining `toFun` and `invFun` via `blockPasteFun` on `K_mid` and `K_top`,
  -- OR prove `toFun` / `invFun` using `hiFlow_p_fun` directly on `U_mid b` vs `(⋃ b, U_mid b)ᶜ`!
  -- Check continuity of `toFun` on `domP` using `K_mid` & `U_mid` (no `eBlock : K_dom b ≃ₜ L_cod b` needed!!):
  let K_dom : β → Set domP := fun b => {y : domP | y.1 ∈ K_mid b}
  let U_dom : β → Set domP := fun b => {y : domP | y.1 ∈ U_mid b}
  have hUdom_sub : ∀ b, U_dom b ⊆ K_dom b := fun b _ hy => hUmid_sub b hy
  have hKdom_disj : Pairwise (Disjoint on K_dom) := fun b₁ b₂ hne =>
    Set.disjoint_left.mpr fun y hy1 hy2 => Set.disjoint_left.mp (hKmid_disj hne) hy1 hy2
  let K_cod : β → Set codP := fun b => {y : codP | y.1 ∈ K_top b}
  let V_cod : β → Set codP := fun b => {y : codP | y.1 ∈ V_top b}
  have hVcod_sub : ∀ b, V_cod b ⊆ K_cod b := fun b _ hy => hVtop_sub b hy
  have hKcod_disj : Pairwise (Disjoint on K_cod) := fun b₁ b₂ hne =>
    Set.disjoint_left.mpr fun y hy1 hy2 => Set.disjoint_left.mp (hKtop_disj hne) hy1 hy2
  have hflow_to_agree : ∀ b (x : domP) (hxK : x ∈ K_dom b) (hxOut : x ∈ (⋃ j, U_dom j)ᶜ),
      ((H_blk b).hiFlow ⟨x.1, (hdom_in_K b hxK).mp x.2⟩).1 =
        (H.hiFlow ⟨x.1, (hdom_out (fun j hj => hxOut (mem_iUnion.mpr ⟨j, hj⟩))).mp x.2⟩).1 := fun b x hxK hxOut => by
    have hx_notU : x.1 ∉ U_mid b := fun h => hxOut (mem_iUnion.mpr ⟨b, h⟩)
    exact hflow_blk_outside b hx_notU ((hdom_in_K b hxK).mp x.2)
      ((hdom_out (fun j hj => hxOut (mem_iUnion.mpr ⟨j, hj⟩))).mp x.2)
  have hflow_to_mem : ∀ x : domP,
      blockPasteFun K_dom U_dom hUdom_sub
        (fun y => (H.hiFlow ⟨y.1.1, (hdom_out (fun j hj => y.2 (mem_iUnion.mpr ⟨j, hj⟩))).mp y.1.2⟩).1)
        (fun b y => ((H_blk b).hiFlow ⟨y.1.1, (hdom_in_K b y.2).mp y.1.2⟩).1) x ∈ codP := by
    intro x
    by_cases hex : ∃ b, x.1 ∈ U_mid b
    · rcases hex with ⟨b, hxU⟩
      rw [blockPasteFun_apply_K hUdom_sub hKdom_disj (x := x) (hUmid_sub b hxU)]
      have hmV : ((H_blk b).hiFlow ⟨x.1, (hdom_in_K b (hUmid_sub b hxU)).mp x.2⟩).1 ∈ V_top b :=
        (hflow_blk_UV b _).mp hxU
      exact (hcod_in_K b (hVtop_sub b hmV)).mpr ((H_blk b).hiFlow _).2
    · push Not at hex
      have hxOut : x ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex b hb
      rw [blockPasteFun_apply_out hUdom_sub hKdom_disj hflow_to_agree hxOut]
      have hmOut : ∀ b, (H.hiFlow ⟨x.1, (hdom_out hex).mp x.2⟩).1 ∉ V_top b := fun b hmV =>
        hex b ((hflow_mid_top b x.1 ((hdom_out hex).mp x.2)).mpr hmV)
      exact (hcod_out hmOut).mpr (H.hiFlow _).2
  let hiFlow_toFun : domP → codP := fun x =>
    ⟨blockPasteFun K_dom U_dom hUdom_sub
      (fun y => (H.hiFlow ⟨y.1.1, (hdom_out (fun j hj => y.2 (mem_iUnion.mpr ⟨j, hj⟩))).mp y.1.2⟩).1)
      (fun b y => ((H_blk b).hiFlow ⟨y.1.1, (hdom_in_K b y.2).mp y.1.2⟩).1) x, hflow_to_mem x⟩
  have hhiFlow_to_cont : Continuous hiFlow_toFun := by
    apply Continuous.subtype_mk
    exact continuous_blockPasteFun
      (fun b => (hKmid_cl b).preimage continuous_subtype_val)
      (fun b => (hUmid_op b).preimage continuous_subtype_val)
      hUdom_sub
      (fun x => by
        obtain ⟨O, hO, hF⟩ := hKmid_lf x.1
        exact ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO,
          hF.subset fun b ⟨y, hyK, hyO⟩ => ⟨y.1, hyK, hyO⟩⟩)
      hKdom_disj
      (continuous_subtype_val.comp (H.hiFlow.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
      (fun b => continuous_subtype_val.comp ((H_blk b).hiFlow.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
      hflow_to_agree
  have hhiFlow_to_K : ∀ b (x : domP) (hxK : x.1 ∈ K_mid b),
      (hiFlow_toFun x).1 = ((H_blk b).hiFlow ⟨x.1, (hdom_in_K b hxK).mp x.2⟩).1 := fun b x hxK => by
    dsimp only [hiFlow_toFun]
    exact blockPasteFun_apply_K hUdom_sub hKdom_disj (x := x) hxK
  have hhiFlow_to_out : ∀ (x : domP) (hxOut : x ∈ (⋃ j, U_dom j)ᶜ),
      (hiFlow_toFun x).1 = (H.hiFlow ⟨x.1, (hdom_out (fun j hj => hxOut (mem_iUnion.mpr ⟨j, hj⟩))).mp x.2⟩).1 :=
    fun x hxOut => by
      dsimp only [hiFlow_toFun]
      exact blockPasteFun_apply_out hUdom_sub hKdom_disj hflow_to_agree hxOut
  -- Symmetrically build `hiFlow_invFun : codP → domP`!
  have hflow_inv_outside : ∀ b {m₁ : M₁} (hm_notV : m₁ ∉ V_top b) (hmB : m₁ ∈ codB b) (hmH : m₁ ∈ codH),
      ((H_blk b).hiFlow.symm ⟨m₁, hmB⟩).1 = (H.hiFlow.symm ⟨m₁, hmH⟩).1 := fun b {m₁} hm_notV hmB hmH => by
    set xH := H.hiFlow.symm ⟨m₁, hmH⟩
    have hxH_notU : xH.1 ∉ U_mid b := fun hxU => by
      have hmV := (hflow_mid_top b xH.1 xH.2).mp hxU
      rw [H.hiFlow.apply_symm_apply] at hmV; exact hm_notV hmV
    have hxH_B : xH.1 ∈ domB b := (hdom_blk_out b hxH_notU).mpr xH.2
    have hEq : ((H_blk b).hiFlow ⟨xH.1, hxH_B⟩).1 = m₁ := by
      rw [hflow_blk_outside b hxH_notU hxH_B xH.2]
      exact congrArg Subtype.val (H.hiFlow.apply_symm_apply ⟨m₁, hmH⟩)
    have hsym : (H_blk b).hiFlow.symm ⟨m₁, hmB⟩ = ⟨xH.1, hxH_B⟩ :=
      (H_blk b).hiFlow.symm_apply_eq.mpr (Subtype.ext hEq.symm)
    exact congrArg Subtype.val hsym
  have hflow_inv_agree : ∀ b (m : codP) (hmK : m ∈ K_cod b) (hmOut : m ∈ (⋃ j, V_cod j)ᶜ),
      ((H_blk b).hiFlow.symm ⟨m.1, (hcod_in_K b hmK).mp m.2⟩).1 =
        (H.hiFlow.symm ⟨m.1, (hcod_out (fun j hj => hmOut (mem_iUnion.mpr ⟨j, hj⟩))).mp m.2⟩).1 :=
    fun b m hmK hmOut =>
      hflow_inv_outside b (fun h => hmOut (mem_iUnion.mpr ⟨b, h⟩))
        ((hcod_in_K b hmK).mp m.2)
        ((hcod_out (fun j hj => hmOut (mem_iUnion.mpr ⟨j, hj⟩))).mp m.2)
  have hflow_inv_mem : ∀ m : codP,
      blockPasteFun K_cod V_cod hVcod_sub
        (fun y => (H.hiFlow.symm ⟨y.1.1, (hcod_out (fun j hj => y.2 (mem_iUnion.mpr ⟨j, hj⟩))).mp y.1.2⟩).1)
        (fun b y => ((H_blk b).hiFlow.symm ⟨y.1.1, (hcod_in_K b y.2).mp y.1.2⟩).1) m ∈ domP := by
    intro m
    by_cases hex : ∃ b, m.1 ∈ V_top b
    · rcases hex with ⟨b, hmV⟩
      rw [blockPasteFun_apply_K hVcod_sub hKcod_disj (x := m) (hVtop_sub b hmV)]
      set xB := (H_blk b).hiFlow.symm ⟨m.1, (hcod_in_K b (hVtop_sub b hmV)).mp m.2⟩
      have hxU : xB.1 ∈ U_mid b := by
        rw [hflow_blk_UV b xB.2]
        simpa [xB] using hmV
      exact (hdom_in_K b (hUmid_sub b hxU)).mpr xB.2
    · push Not at hex
      have hmOut : m ∈ (⋃ j, V_cod j)ᶜ := fun hmem => by
        rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex b hb
      rw [blockPasteFun_apply_out hVcod_sub hKcod_disj hflow_inv_agree hmOut]
      set xH := H.hiFlow.symm ⟨m.1, (hcod_out hex).mp m.2⟩
      have hxOut : ∀ b, xH.1 ∉ U_mid b := fun b hxU => by
        have hmV := (hflow_mid_top b xH.1 xH.2).mp hxU
        rw [H.hiFlow.apply_symm_apply] at hmV; exact hex b hmV
      exact (hdom_out hxOut).mpr xH.2
  let hiFlow_invFun : codP → domP := fun m =>
    ⟨blockPasteFun K_cod V_cod hVcod_sub
      (fun y => (H.hiFlow.symm ⟨y.1.1, (hcod_out (fun j hj => y.2 (mem_iUnion.mpr ⟨j, hj⟩))).mp y.1.2⟩).1)
      (fun b y => ((H_blk b).hiFlow.symm ⟨y.1.1, (hcod_in_K b y.2).mp y.1.2⟩).1) m, hflow_inv_mem m⟩
  have hhiFlow_inv_cont : Continuous hiFlow_invFun := by
    apply Continuous.subtype_mk
    exact continuous_blockPasteFun
      (fun b => (hKtop_cl b).preimage continuous_subtype_val)
      (fun b => (hVtop_op b).preimage continuous_subtype_val)
      hVcod_sub
      (fun m => by
        obtain ⟨O, hO, hF⟩ := hKtop_lf m.1
        exact ⟨Subtype.val ⁻¹' O, continuous_subtype_val.continuousAt.preimage_mem_nhds hO,
          hF.subset fun b ⟨y, hyK, hyO⟩ => ⟨y.1, hyK, hyO⟩⟩)
      hKcod_disj
      (continuous_subtype_val.comp (H.hiFlow.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
      (fun b => continuous_subtype_val.comp ((H_blk b).hiFlow.symm.continuous.comp
        ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _)))
      hflow_inv_agree
  have hhiFlow_inv_K : ∀ b (m : codP) (hmK : m.1 ∈ K_top b),
      (hiFlow_invFun m).1 = ((H_blk b).hiFlow.symm ⟨m.1, (hcod_in_K b hmK).mp m.2⟩).1 := fun b m hmK => by
    dsimp only [hiFlow_invFun]
    exact blockPasteFun_apply_K hVcod_sub hKcod_disj (x := m) hmK
  have hhiFlow_inv_out : ∀ (m : codP) (hmOut : m ∈ (⋃ j, V_cod j)ᶜ),
      (hiFlow_invFun m).1 = (H.hiFlow.symm ⟨m.1, (hcod_out (fun j hj => hmOut (mem_iUnion.mpr ⟨j, hj⟩))).mp m.2⟩).1 :=
    fun m hmOut => by
      dsimp only [hiFlow_invFun]
      exact blockPasteFun_apply_out hVcod_sub hKcod_disj hflow_inv_agree hmOut
  let hiFlow_p : domP ≃ₜ codP :=
    { toFun := hiFlow_toFun
      invFun := hiFlow_invFun
      left_inv := fun x => Subtype.ext (by
        by_cases hex : ∃ b, x.1 ∈ U_mid b
        · rcases hex with ⟨b, hxU⟩
          have h1 : (hiFlow_toFun x).1 = ((H_blk b).hiFlow ⟨x.1, (hdom_in_K b (hUmid_sub b hxU)).mp x.2⟩).1 :=
            hhiFlow_to_K b x (hUmid_sub b hxU)
          have hmV : (hiFlow_toFun x).1 ∈ V_top b := h1 ▸ (hflow_blk_UV b _).mp hxU
          have h2 : (hiFlow_invFun (hiFlow_toFun x)).1 =
              ((H_blk b).hiFlow.symm ⟨(hiFlow_toFun x).1, (hcod_in_K b (hVtop_sub b hmV)).mp (hiFlow_toFun x).2⟩).1 :=
            hhiFlow_inv_K b (hiFlow_toFun x) (hVtop_sub b hmV)
          rw [h2]
          have hsub : (⟨(hiFlow_toFun x).1, (hcod_in_K b (hVtop_sub b hmV)).mp (hiFlow_toFun x).2⟩ : codB b) =
              (H_blk b).hiFlow ⟨x.1, (hdom_in_K b (hUmid_sub b hxU)).mp x.2⟩ := Subtype.ext h1
          rw [hsub, (H_blk b).hiFlow.symm_apply_apply]
        · push Not at hex
          have hxOut : x ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex b hb
          have h1 : (hiFlow_toFun x).1 = (H.hiFlow ⟨x.1, (hdom_out hex).mp x.2⟩).1 :=
            hhiFlow_to_out x hxOut
          have hmOut : hiFlow_toFun x ∈ (⋃ j, V_cod j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩
            exact hex b ((hflow_mid_top b x.1 ((hdom_out hex).mp x.2)).mpr (h1 ▸ hb))
          have h2 : (hiFlow_invFun (hiFlow_toFun x)).1 =
              (H.hiFlow.symm ⟨(hiFlow_toFun x).1, (hcod_out (fun j hj => hmOut (mem_iUnion.mpr ⟨j, hj⟩))).mp (hiFlow_toFun x).2⟩).1 :=
            hhiFlow_inv_out (hiFlow_toFun x) hmOut
          rw [h2]
          have hsub : (⟨(hiFlow_toFun x).1, (hcod_out (fun j hj => hmOut (mem_iUnion.mpr ⟨j, hj⟩))).mp (hiFlow_toFun x).2⟩ : codH) =
              H.hiFlow ⟨x.1, (hdom_out hex).mp x.2⟩ := Subtype.ext h1
          rw [hsub, H.hiFlow.symm_apply_apply])
      right_inv := fun m => Subtype.ext (by
        by_cases hex : ∃ b, m.1 ∈ V_top b
        · rcases hex with ⟨b, hmV⟩
          have h1 : (hiFlow_invFun m).1 = ((H_blk b).hiFlow.symm ⟨m.1, (hcod_in_K b (hVtop_sub b hmV)).mp m.2⟩).1 :=
            hhiFlow_inv_K b m (hVtop_sub b hmV)
          have hxU : (hiFlow_invFun m).1 ∈ U_mid b := by
            rw [h1, hflow_blk_UV b ((H_blk b).hiFlow.symm _).2]
            simpa using hmV
          have h2 : (hiFlow_toFun (hiFlow_invFun m)).1 =
              ((H_blk b).hiFlow ⟨(hiFlow_invFun m).1, (hdom_in_K b (hUmid_sub b hxU)).mp (hiFlow_invFun m).2⟩).1 :=
            hhiFlow_to_K b (hiFlow_invFun m) (hUmid_sub b hxU)
          rw [h2]
          have hsub : (⟨(hiFlow_invFun m).1, (hdom_in_K b (hUmid_sub b hxU)).mp (hiFlow_invFun m).2⟩ : domB b) =
              (H_blk b).hiFlow.symm ⟨m.1, (hcod_in_K b (hVtop_sub b hmV)).mp m.2⟩ := Subtype.ext h1
          rw [hsub, (H_blk b).hiFlow.apply_symm_apply]
        · push Not at hex
          have hmOut : m ∈ (⋃ j, V_cod j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex b hb
          have h1 : (hiFlow_invFun m).1 = (H.hiFlow.symm ⟨m.1, (hcod_out hex).mp m.2⟩).1 :=
            hhiFlow_inv_out m hmOut
          have hxOut : hiFlow_invFun m ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩
            have hxU : (H.hiFlow.symm ⟨m.1, (hcod_out hex).mp m.2⟩).1 ∈ U_mid b := h1 ▸ hb
            have hmV := (hflow_mid_top b _ (H.hiFlow.symm _).2).mp hxU
            rw [H.hiFlow.apply_symm_apply] at hmV; exact hex b hmV
          have h2 : (hiFlow_toFun (hiFlow_invFun m)).1 =
              (H.hiFlow ⟨(hiFlow_invFun m).1, (hdom_out (fun j hj => hxOut (mem_iUnion.mpr ⟨j, hj⟩))).mp (hiFlow_invFun m).2⟩).1 :=
            hhiFlow_to_out (hiFlow_invFun m) hxOut
          rw [h2]
          have hsub : (⟨(hiFlow_invFun m).1, (hdom_out (fun j hj => hxOut (mem_iUnion.mpr ⟨j, hj⟩))).mp (hiFlow_invFun m).2⟩ : domH) =
              H.hiFlow.symm ⟨m.1, (hcod_out hex).mp m.2⟩ := Subtype.ext h1
          rw [hsub, H.hiFlow.apply_symm_apply])
      continuous_toFun := hhiFlow_to_cont
      continuous_invFun := hhiFlow_inv_cont }
  -- 5. Assemble the pasted `RegularUpper3Half5D`!
  refine
    { hi :=
        { collarHi := collarHi_p
          isClosed_collarHi := hcolHi_cl
          collarHiHomeo := collarHiHomeo_p
          H3 := H3_p
          isClosed_H3 := fun k => by
            by_cases hex : ∃ b, k ∈ S b
            · rcases hex with ⟨b, hk⟩; rw [hH3_p_mem b hk]; exact (H_blk b).hi.isClosed_H3 k
            · push Not at hex; rw [hH3_p_not hex]; exact H.hi.isClosed_H3 k
          disjoint_H3 := hH3_p_disj
          locallyFinite_H3 := hH3_p_lf
          h3Chart := h3Chart_p
          cover_hi := hcover_p
          C := C_p
          isClosed_C := fun k => by
            by_cases hex : ∃ b, k ∈ S b
            · rcases hex with ⟨b, hk⟩; rw [hC_p_mem b hk]; exact (H_blk b).hi.isClosed_C k
            · push Not at hex; rw [hC_p_not hex]; exact H.hi.isClosed_C k
          disjoint_C := fun k₁ k₂ hne => (hhiTube_p_disj hne).mono (hC_sub_tube k₁) (hC_sub_tube k₂)
          locallyFinite_C := hhiTube_p_lf.subset hC_sub_tube
          attach3 := attach3_p
          botEmb := H.hi.botEmb
          continuous_botEmb := H.hi.continuous_botEmb
          botEmb_attach3 := fun k q => by
            by_cases hex : ∃ b, k ∈ S b
            · rcases hex with ⟨b, hk⟩
              rw [hattach3_p_mem b hk, hh3Chart_p_symm_mem b hk, ← hbot b]
              exact (H_blk b).hi.botEmb_attach3 k q
            · push Not at hex
              rw [hattach3_p_not hex, hh3Chart_p_symm_not hex]
              exact H.hi.botEmb_attach3 k q }
      hiBelt3 := hiBelt3_p
      continuous_hiBelt3 := fun k => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩; rw [hhiBelt3_p_mem b hk]; exact (H_blk b).continuous_hiBelt3 k
        · push Not at hex; rw [hhiBelt3_p_not hex]; exact H.continuous_hiBelt3 k
      injective_hiBelt3 := fun k => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩; rw [hhiBelt3_p_mem b hk]; exact (H_blk b).injective_hiBelt3 k
        · push Not at hex; rw [hhiBelt3_p_not hex]; exact H.injective_hiBelt3 k
      disjoint_hiBelt3 := hhiBelt3_p_disj
      locallyFinite_hiBelt3 := hhiBelt3_p_lf
      hiBelt3_collar := fun k q => by
        rw [hcolHi_symm_val]
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩
          rw [hhiBelt3_p_mem b hk, hh3Chart_p_symm_mem b hk,
            hcolInv_K b _ (hVtop_sub b (hiBelt3_blk_mem_V_top H hcol_out b hk q))]
          exact (H_blk b).hiBelt3_collar k q
        · push Not at hex
          rw [hhiBelt3_p_not hex, hh3Chart_p_symm_not hex]
          by_cases hm : ∃ b, H.hiBelt3 k q ∈ V_top b
          · rcases hm with ⟨b, hmb⟩
            rw [hcolInv_K b _ (hVtop_sub b hmb), ← hBelt_inact b k (hex b),
              (H_blk b).hiBelt3_collar k q, (hinact b k (hex b)).2.2 ⟨q.1, q.2.1⟩]
          · push Not at hm
            rw [hcolInv_out _ hm]; exact H.hiBelt3_collar k q
      hiFlow := hiFlow_p
      hiFlow_collar := fun x => by
        rw [hcolHi_symm_val]
        by_cases hex : ∃ b, x.1 ∈ U_mid b
        · rcases hex with ⟨b, hxU⟩
          have h1 : (hiFlow_p x).1 = ((H_blk b).hiFlow ⟨x.1, (hdom_in_K b (hUmid_sub b hxU)).mp x.2⟩).1 :=
            hhiFlow_to_K b x (hUmid_sub b hxU)
          have hmV : (hiFlow_p x).1 ∈ V_top b := h1 ▸ (hflow_blk_UV b _).mp hxU
          rw [hcolInv_K b _ (hVtop_sub b hmV), h1, (H_blk b).hiFlow_collar, hbot b]
        · push Not at hex
          have hxOut : x ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hex b hb
          have h1 : (hiFlow_p x).1 = (H.hiFlow ⟨x.1, (hdom_out hex).mp x.2⟩).1 :=
            hhiFlow_to_out x hxOut
          have hmOut : ∀ b, (hiFlow_p x).1 ∉ V_top b := fun b hmV =>
            hex b ((hflow_mid_top b x.1 ((hdom_out hex).mp x.2)).mpr (h1 ▸ hmV))
          rw [hcolInv_out _ hmOut, h1, H.hiFlow_collar]
      hiFlow_corner := fun k q hB hx => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩
          have hxU : (attach3_p k q).1 ∈ U_mid b := by
            rw [hattach3_p_mem b hk]; exact (hT_in b k hk).2 (attach3_mem_range_hiTube (H_blk b) k q)
          have h1 : (hiFlow_p ⟨(attach3_p k q).1, hx⟩).1 =
              ((H_blk b).hiFlow ⟨(attach3_p k q).1, (hdom_in_K b (hUmid_sub b hxU)).mp hx⟩).1 :=
            hhiFlow_to_K b ⟨(attach3_p k q).1, hx⟩ (hUmid_sub b hxU)
          rw [h1, hhiBelt3_p_mem b hk]
          have hsub : (⟨(attach3_p k q).1, (hdom_in_K b (hUmid_sub b hxU)).mp hx⟩ : domB b) =
              ⟨((H_blk b).hi.attach3 k q).1, by rw [← hattach3_p_mem b hk q]; exact (hdom_in_K b (hUmid_sub b hxU)).mp hx⟩ :=
            Subtype.ext (hattach3_p_mem b hk q)
          rw [hsub]; exact (H_blk b).hiFlow_corner k q hB _
        · push Not at hex
          rw [hhiBelt3_p_not hex]
          have hEq : collarInv ((hiFlow_p ⟨(attach3_p k q).1, hx⟩).1, 0) =
              collarInv (H.hiBelt3 k ⟨q.1, hB⟩, 0) := by
            have hL : collarInv ((hiFlow_p ⟨(attach3_p k q).1, hx⟩).1, 0) = H.hi.botEmb (attach3_p k q).1 := by
              by_cases hu : ∃ b, (attach3_p k q).1 ∈ U_mid b
              · rcases hu with ⟨b, hxU⟩
                have h1 : (hiFlow_p ⟨(attach3_p k q).1, hx⟩).1 =
                    ((H_blk b).hiFlow ⟨(attach3_p k q).1, (hdom_in_K b (hUmid_sub b hxU)).mp hx⟩).1 :=
                  hhiFlow_to_K b ⟨(attach3_p k q).1, hx⟩ (hUmid_sub b hxU)
                have hmV : (hiFlow_p ⟨(attach3_p k q).1, hx⟩).1 ∈ V_top b := h1 ▸ (hflow_blk_UV b _).mp hxU
                rw [hcolInv_K b _ (hVtop_sub b hmV), h1, (H_blk b).hiFlow_collar, hbot b]
              · push Not at hu
                have hxOut : (⟨(attach3_p k q).1, hx⟩ : domP) ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
                  rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hu b hb
                have h1 : (hiFlow_p ⟨(attach3_p k q).1, hx⟩).1 = (H.hiFlow ⟨(attach3_p k q).1, (hdom_out hu).mp hx⟩).1 :=
                  hhiFlow_to_out ⟨(attach3_p k q).1, hx⟩ hxOut
                have hmOut : ∀ b, (hiFlow_p ⟨(attach3_p k q).1, hx⟩).1 ∉ V_top b := fun b hmV =>
                  hu b ((hflow_mid_top b _ ((hdom_out hu).mp hx)).mpr (h1 ▸ hmV))
                rw [hcolInv_out _ hmOut, h1, H.hiFlow_collar]
            rw [hL, hattach3_p_not hex, H.hi.botEmb_attach3 k q]
            by_cases hm : ∃ b, H.hiBelt3 k ⟨q.1, hB⟩ ∈ V_top b
            · rcases hm with ⟨b, hmb⟩
              rw [hcolInv_K b _ (hVtop_sub b hmb), ← hBelt_inact b k (hex b),
                (H_blk b).hiBelt3_collar k ⟨q.1, hB⟩, (hinact b k (hex b)).2.2 ⟨q.1, q.2.1⟩]
            · push Not at hm
              rw [hcolInv_out _ hm, H.hiBelt3_collar k ⟨q.1, hB⟩]
          exact congrArg Prod.fst (hcolInv_inj hEq)
      hi_inter_collar_H3 := fun k m₁ s q hEq => by
        rw [hcolHi_symm_val] at hEq
        by_cases hk : ∃ b, k ∈ S b
        · rcases hk with ⟨b, hkb⟩
          rw [hh3Chart_p_symm_mem b hkb] at hEq
          rw [hhiBelt3_p_mem b hkb]
          by_cases hm : ∃ b', m₁ ∈ V_top b'
          · rcases hm with ⟨b', hmb'⟩
            rw [hcolInv_K b' (m₁, s) (hVtop_sub b' hmb')] at hEq
            by_cases hbb : b = b'
            · subst hbb; exact (H_blk b).hi_inter_collar_H3 k m₁ s q hEq
            · have hz1 := collar_blk_mem_blockZoneCl H hVtop_sub hinact hcol_out b' (hVtop_sub b' hmb') s
              have hz2 : (((H_blk b).hi.h3Chart k).symm q).1 ∈ blockZoneCl H S K_top b :=
                blockZone_subset_cl H hVtop_sub b (H3_blk_subset_blockZone H hinact hcol_out b hkb
                  (((H_blk b).hi.h3Chart k).symm q).2)
              exact False.elim (Set.disjoint_left.mp (hZone_disj hbb) hz2 (hEq ▸ hz1))
          · push Not at hm
            rw [hcolInv_out (m₁, s) hm, ← (hcol_out b m₁ (hm b)).1 s] at hEq
            exact (H_blk b).hi_inter_collar_H3 k m₁ s q hEq
        · push Not at hk
          rw [hh3Chart_p_symm_not hk] at hEq
          rw [hhiBelt3_p_not hk]
          by_cases hm : ∃ b, m₁ ∈ V_top b
          · rcases hm with ⟨b, hmb⟩
            rw [hcolInv_K b (m₁, s) (hVtop_sub b hmb), ← (hinact b k (hk b)).2.2 q] at hEq
            obtain ⟨hB, hs0, hmEq⟩ := (H_blk b).hi_inter_collar_H3 k m₁ s q hEq
            exact ⟨hB, hs0, hmEq.trans (congrFun (hBelt_inact b k (hk b)) ⟨q.1, hB⟩)⟩
          · push Not at hm
            rw [hcolInv_out (m₁, s) hm] at hEq
            exact H.hi_inter_collar_H3 k m₁ s q hEq
      hi_inter_bot_collar := fun m m₁ s hEq => by
        rw [hcolHi_symm_val] at hEq
        by_cases hm : ∃ b, m₁ ∈ V_top b
        · rcases hm with ⟨b, hmb⟩
          rw [hcolInv_K b (m₁, s) (hVtop_sub b hmb), ← hbot b] at hEq
          obtain ⟨hs0, hmB, hm1Eq⟩ := (H_blk b).hi_inter_bot_collar m m₁ s hEq
          have hmU : m ∈ U_mid b := by rw [hflow_blk_UV b hmB, ← hm1Eq]; exact hmb
          have hmP : m ∈ domP := (hdom_in_K b (hUmid_sub b hmU)).mpr hmB
          refine ⟨hs0, hmP, ?_⟩
          have h1 : (hiFlow_p ⟨m, hmP⟩).1 = ((H_blk b).hiFlow ⟨m, hmB⟩).1 :=
            hhiFlow_to_K b ⟨m, hmP⟩ (hUmid_sub b hmU)
          rw [h1, hm1Eq]
        · push Not at hm
          rw [hcolInv_out (m₁, s) hm] at hEq
          obtain ⟨hs0, hmH, hm1Eq⟩ := H.hi_inter_bot_collar m m₁ s hEq
          have hm_notU : ∀ b, m ∉ U_mid b := fun b hmU => hm b (hm1Eq ▸ (hflow_mid_top b m hmH).mp hmU)
          have hmP : m ∈ domP := (hdom_out hm_notU).mpr hmH
          refine ⟨hs0, hmP, ?_⟩
          have hxOut : (⟨m, hmP⟩ : domP) ∈ (⋃ j, U_dom j)ᶜ := fun hmem => by
            rcases mem_iUnion.mp hmem with ⟨b, hb⟩; exact hm_notU b hb
          have h1 : (hiFlow_p ⟨m, hmP⟩).1 = (H.hiFlow ⟨m, hmH⟩).1 :=
            hhiFlow_to_out ⟨m, hmP⟩ hxOut
          rw [h1, hm1Eq]
      hi_inter_bot_H3 := fun k m q hEq => by
        by_cases hk : ∃ b, k ∈ S b
        · rcases hk with ⟨b, hkb⟩
          rw [hh3Chart_p_symm_mem b hkb, ← hbot b] at hEq
          obtain ⟨hA, hmEq⟩ := (H_blk b).hi_inter_bot_H3 k m q hEq
          exact ⟨hA, hmEq.trans (hattach3_p_mem b hkb ⟨q.1, hA⟩).symm⟩
        · push Not at hk
          rw [hh3Chart_p_symm_not hk] at hEq
          obtain ⟨hA, hmEq⟩ := H.hi_inter_bot_H3 k m q hEq
          exact ⟨hA, hmEq.trans (hattach3_p_not hk ⟨q.1, hA⟩).symm⟩
      hiTube := hiTube_p
      continuous_hiTube := fun k => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩; rw [hhiTube_p_mem b hk]; exact (H_blk b).continuous_hiTube k
        · push Not at hex; rw [hhiTube_p_not hex]; exact H.continuous_hiTube k
      injective_hiTube := fun k => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩; rw [hhiTube_p_mem b hk]; exact (H_blk b).injective_hiTube k
        · push Not at hex; rw [hhiTube_p_not hex]; exact H.injective_hiTube k
      disjoint_hiTube := hhiTube_p_disj
      locallyFinite_hiTube := hhiTube_p_lf
      hi_r₀ := H.hi_r₀
      hi_r₀_pos := H.hi_r₀_pos
      hiAtt_eq_hiTube := fun k q => by
        by_cases hex : ∃ b, k ∈ S b
        · rcases hex with ⟨b, hk⟩
          rw [hattach3_p_mem b hk, hhiTube_p_mem b hk, (H_blk b).hiAtt_eq_hiTube k q]
          congr 1
          have hcap : modelH3ToDiskCap ((H_blk b).hi_r₀_pos k) ⟨q.1, q.2.1⟩ =
              modelH3ToDiskCap (H.hi_r₀_pos k) ⟨q.1, q.2.1⟩ := by
            have hrk : (H_blk b).hi_r₀ k = H.hi_r₀ k := congrFun (hr0 b) k
            have hfun : ∀ (r₁ r₂ : ℝ) (h₁ : 0 < r₁) (h₂ : 0 < r₂), r₁ = r₂ →
                modelH3ToDiskCap h₁ ⟨q.1, q.2.1⟩ = modelH3ToDiskCap h₂ ⟨q.1, q.2.1⟩ := by
              rintro r _ h₁ h₂ rfl; rfl
            exact hfun _ _ _ _ hrk
          exact Prod.ext (Subtype.ext (congrArg (fun z => z.1.1) hcap))
            (Subtype.ext (congrArg (fun z => z.2.1) hcap))
        · push Not at hex
          rw [hattach3_p_not hex, hhiTube_p_not hex]
          exact H.hiAtt_eq_hiTube k q }

/-- Evaluation lemmas for `pasteDisjointBlocksUpperHalf_5d`. -/
lemma pasteDisjointBlocksUpperHalf_5d_botEmb
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b) :
    (pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top).hi.botEmb =
      H.hi.botEmb := rfl

lemma pasteDisjointBlocksUpperHalf_5d_hiTube_mem
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b)
    (b : β) {k : κ} (hk : k ∈ S b) :
    (pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top).hiTube k =
      (H_blk b).hiTube k := by
  classical
  have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
  have heq : hex.choose = b := by
    by_contra hne; exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
  change (if h : ∃ b', k ∈ S b' then (H_blk h.choose).hiTube k else H.hiTube k) = _
  rw [dite_eq_left hex, heq]

lemma pasteDisjointBlocksUpperHalf_5d_hiTube_not_mem
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b)
    {k : κ} (hk : ∀ b, k ∉ S b) :
    (pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top).hiTube k =
      H.hiTube k := by
  classical
  have hnot : ¬ ∃ b, k ∈ S b := by push Not; exact hk
  change (if h : ∃ b', k ∈ S b' then (H_blk h.choose).hiTube k else H.hiTube k) = _
  rw [dite_eq_right hnot]

lemma pasteDisjointBlocksUpperHalf_5d_collarHi_high
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS_disj : Pairwise (Disjoint on S))
    (H_blk : β → RegularUpper3Half5D W_hi M_mid M₁ κ)
    (K_mid U_mid : β → Set M_mid)
    (hKmid_cl : ∀ b, IsClosed (K_mid b)) (hUmid_op : ∀ b, IsOpen (U_mid b))
    (hUmid_sub : ∀ b, U_mid b ⊆ K_mid b)
    (hKmid_lf : LocallyFinite K_mid) (hKmid_disj : Pairwise (Disjoint on K_mid))
    (K_top V_top : β → Set M₁)
    (hKtop_cl : ∀ b, IsClosed (K_top b)) (hVtop_op : ∀ b, IsOpen (V_top b))
    (hVtop_sub : ∀ b, V_top b ⊆ K_top b)
    (hKtop_lf : LocallyFinite K_top) (hKtop_disj : Pairwise (Disjoint on K_top))
    (hW_lf : LocallyFinite (blockZoneCl H S K_top))
    (hbot : ∀ b, (H_blk b).hi.botEmb = H.hi.botEmb)
    (hr0 : ∀ b, (H_blk b).hi_r₀ = H.hi_r₀)
    (hinact : ∀ b k, k ∉ S b →
      (H_blk b).hiTube k = H.hiTube k ∧ (H_blk b).hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, (((H_blk b).hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1)
    (hBelt_inact : ∀ b k, k ∉ S b → (H_blk b).hiBelt3 k = H.hiBelt3 k)
    (hT_in : ∀ b, ∀ k ∈ S b,
      Set.range (H.hiTube k) ⊆ U_mid b ∧ Set.range ((H_blk b).hiTube k) ⊆ U_mid b)
    (hcol_out : ∀ b (m₁ : M₁), m₁ ∉ V_top b →
      (∀ s : unitInterval, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1) ∧
      (∀ k ∈ S b, ((H_blk b).hi.collarHiHomeo.symm (m₁, 0)).1 ∉ (H_blk b).hi.H3 k))
    (hH3_top : ∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
      (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b)
    (hflow_mid_top : ∀ b (x : M_mid)
      (hx : x ∈ (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ),
      x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b)
    {s : unitInterval}
    (hhigh : ∀ b m₁, ((H_blk b).hi.collarHiHomeo.symm (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1)
    (m₁ : M₁) :
    ((pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top).hi.collarHiHomeo.symm
      (m₁, s)).1 = (H.hi.collarHiHomeo.symm (m₁, s)).1 := by
  classical
  change blockPasteFun (fun b => K_top b ×ˢ (Set.univ : Set unitInterval))
    (fun b => V_top b ×ˢ (Set.univ : Set unitInterval))
    (fun b => prod_mono (hVtop_sub b) Subset.rfl)
    (fun p => (H.hi.collarHiHomeo.symm p.1).1)
    (fun b p => ((H_blk b).hi.collarHiHomeo.symm p.1).1) (m₁, s) = _
  unfold blockPasteFun
  split_ifs with h
  · exact hhigh h.choose m₁
  · rfl

end ParallelBlockPasting

section ReindexCobordism

/-- Reindex the 2-handles (`eι : ι' ≃ ι`) and 3-handles (`eκ : κ' ≃ κ`) of ANY
`Regular23HandleCobordism5D` without touching the ambient cobordism, collars, or flows. -/
def reindexRegular23HandleCobordism5D
    {W M₀ M_mid M₁ ι κ ι' κ' : Type*}
    [TopologicalSpace W] [T2Space W]
    [TopologicalSpace M₀] [T2Space M₀] [ChartedSpace Euc4 M₀]
    [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
    [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
    (R : Regular23HandleCobordism5D W M₀ M_mid M₁ ι κ)
    (eι : ι' ≃ ι) (eκ : κ' ≃ κ) :
    Regular23HandleCobordism5D W M₀ M_mid M₁ ι' κ' :=
  have hU_H2 : (⋃ i' : ι', R.lo.H2 (eι i')) = ⋃ i : ι, R.lo.H2 i := eι.surjective.iUnion_comp _
  have hU_H3 : (⋃ j' : κ', R.hi.H3 (eκ j')) = ⋃ j : κ, R.hi.H3 j := eκ.surjective.iUnion_comp _
  have hdomA :
      ((⋃ i' : ι', (fun q : ModelA2 => (R.lo.attach2 (eι i') q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) =
      ((⋃ i : ι, (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})ᶜ : Set M₀) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => (fun q : ModelA2 => (R.lo.attach2 i q).1) '' {q : ModelA2 | q.1 ∉ ModelBelt2})
  have hcodB2 :
      ((⋃ i' : ι', R.lo.belt2 (eι i') '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) =
      ((⋃ i : ι, R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})ᶜ : Set M_mid) := by
    congr 1; exact eι.surjective.iUnion_comp (fun i => R.lo.belt2 i '' {q : ModelBelt2 | q.1 ∉ ModelA2})
  have hdomA3 :
      ((⋃ j' : κ', (fun q : ModelAttach3 => (R.hi.attach3 (eκ j') q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) =
      ((⋃ j : κ, (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ : Set M_mid) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => (fun q : ModelAttach3 => (R.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})
  have hcodB3 :
      ((⋃ j' : κ', R.hiBelt3 (eκ j') '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) =
      ((⋃ j : κ, R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ : Set M₁) := by
    congr 1; exact eκ.surjective.iUnion_comp (fun j => R.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})
  { C := R.C
    U_bot := R.U_bot
    lo :=
      { collarLo := R.lo.collarLo
        isClosed_collarLo := R.lo.isClosed_collarLo
        collarLoHomeo := R.lo.collarLoHomeo
        H2 := fun i' => R.lo.H2 (eι i')
        isClosed_H2 := fun i' => R.lo.isClosed_H2 (eι i')
        disjoint_H2 := fun _ _ hne => R.lo.disjoint_H2 (eι.injective.ne hne)
        locallyFinite_H2 := R.lo.locallyFinite_H2.comp_injective eι.injective
        h2Chart := fun i' => R.lo.h2Chart (eι i')
        cover_lo := hU_H2.symm ▸ R.lo.cover_lo
        A := fun i' => R.lo.A (eι i')
        isClosed_A := fun i' => R.lo.isClosed_A (eι i')
        disjoint_A := fun _ _ hne => R.lo.disjoint_A (eι.injective.ne hne)
        locallyFinite_A := R.lo.locallyFinite_A.comp_injective eι.injective
        attach2 := fun i' => R.lo.attach2 (eι i')
        h2_attach_eq := fun i' => R.lo.h2_attach_eq (eι i')
        topEmb := R.lo.topEmb
        continuous_topEmb := R.lo.continuous_topEmb
        belt2 := fun i' => R.lo.belt2 (eι i')
        continuous_belt2 := fun i' => R.lo.continuous_belt2 (eι i')
        topEmb_belt2 := fun i' => R.lo.topEmb_belt2 (eι i') }
    hi :=
      { collarHi := R.hi.collarHi
        isClosed_collarHi := R.hi.isClosed_collarHi
        collarHiHomeo := R.hi.collarHiHomeo
        H3 := fun j' => R.hi.H3 (eκ j')
        isClosed_H3 := fun j' => R.hi.isClosed_H3 (eκ j')
        disjoint_H3 := fun _ _ hne => R.hi.disjoint_H3 (eκ.injective.ne hne)
        locallyFinite_H3 := R.hi.locallyFinite_H3.comp_injective eκ.injective
        h3Chart := fun j' => R.hi.h3Chart (eκ j')
        cover_hi := hU_H3.symm ▸ R.hi.cover_hi
        C := fun j' => R.hi.C (eκ j')
        isClosed_C := fun j' => R.hi.isClosed_C (eκ j')
        disjoint_C := fun _ _ hne => R.hi.disjoint_C (eκ.injective.ne hne)
        locallyFinite_C := R.hi.locallyFinite_C.comp_injective eκ.injective
        attach3 := fun j' => R.hi.attach3 (eκ j')
        botEmb := R.hi.botEmb
        continuous_botEmb := R.hi.continuous_botEmb
        botEmb_attach3 := fun j' => R.hi.botEmb_attach3 (eκ j') }
    lo_top_eq := R.lo_top_eq
    hi_bot_eq := R.hi_bot_eq
    loFlow := (Homeomorph.setCongr hdomA).trans (R.loFlow.trans (Homeomorph.setCongr hcodB2).symm)
    loFlow_collar := fun m => R.loFlow_collar ⟨m.1, hdomA ▸ m.2⟩
    loFlow_corner := fun i' q hB hm => R.loFlow_corner (eι i') q hB (hdomA ▸ hm)
    lo_inter_collar_H2 := fun i' => R.lo_inter_collar_H2 (eι i')
    lo_inter_top_collar := fun m₀ t m h => by
      obtain ⟨ht, hm₀, hmEq⟩ := R.lo_inter_top_collar m₀ t m h
      exact ⟨ht, hdomA.symm ▸ hm₀, hmEq⟩
    lo_inter_top_H2 := fun i' => R.lo_inter_top_H2 (eι i')
    hiBelt3 := fun j' => R.hiBelt3 (eκ j')
    continuous_hiBelt3 := fun j' => R.continuous_hiBelt3 (eκ j')
    injective_hiBelt3 := fun j' => R.injective_hiBelt3 (eκ j')
    disjoint_hiBelt3 := fun _ _ hne => R.disjoint_hiBelt3 (eκ.injective.ne hne)
    locallyFinite_hiBelt3 := R.locallyFinite_hiBelt3.comp_injective eκ.injective
    hiBelt3_collar := fun j' => R.hiBelt3_collar (eκ j')
    hiFlow := (Homeomorph.setCongr hdomA3).trans (R.hiFlow.trans (Homeomorph.setCongr hcodB3).symm)
    hiFlow_collar := fun m => R.hiFlow_collar ⟨m.1, hdomA3 ▸ m.2⟩
    hiFlow_corner := fun j' q hB hm => R.hiFlow_corner (eκ j') q hB (hdomA3 ▸ hm)
    hi_inter_collar_H3 := fun j' => R.hi_inter_collar_H3 (eκ j')
    hi_inter_bot_collar := fun m m₁ s h => by
      obtain ⟨hs, hm, hm₁Eq⟩ := R.hi_inter_bot_collar m m₁ s h
      exact ⟨hs, hdomA3.symm ▸ hm, hm₁Eq⟩
    hi_inter_bot_H3 := fun j' => R.hi_inter_bot_H3 (eκ j')
    loTube := fun i' => R.loTube (eι i')
    continuous_loTube := fun i' => R.continuous_loTube (eι i')
    injective_loTube := fun i' => R.injective_loTube (eι i')
    disjoint_loTube := fun _ _ hne => R.disjoint_loTube (eι.injective.ne hne)
    locallyFinite_loTube := R.locallyFinite_loTube.comp_injective eι.injective
    lo_r₀ := fun i' => R.lo_r₀ (eι i')
    lo_r₀_pos := fun i' => R.lo_r₀_pos (eι i')
    loBelt_eq_loTube := fun i' => R.loBelt_eq_loTube (eι i')
    hiTube := fun j' => R.hiTube (eκ j')
    continuous_hiTube := fun j' => R.continuous_hiTube (eκ j')
    injective_hiTube := fun j' => R.injective_hiTube (eκ j')
    disjoint_hiTube := fun _ _ hne => R.disjoint_hiTube (eκ.injective.ne hne)
    locallyFinite_hiTube := R.locallyFinite_hiTube.comp_injective eκ.injective
    hi_r₀ := fun j' => R.hi_r₀ (eκ j')
    hi_r₀_pos := fun j' => R.hi_r₀_pos (eκ j')
    hiAtt_eq_hiTube := fun j' => R.hiAtt_eq_hiTube (eκ j') }

end ReindexCobordism

#print axioms locallyFinite_of_radius_window
#print axioms pasteDisjointBlocksUpperHalf_5d
#print axioms pasteDisjointBlocksUpperHalf_5d_botEmb
#print axioms pasteDisjointBlocksUpperHalf_5d_hiTube_mem
#print axioms pasteDisjointBlocksUpperHalf_5d_hiTube_not_mem
#print axioms pasteDisjointBlocksUpperHalf_5d_collarHi_high
#print axioms reindexRegular23HandleCobordism5D

end Poincare4DModern.Outer
