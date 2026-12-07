import Poincare4DModern.Outer.BKKPR20_Step2_BlockZoneGeometry5D

/-! Explicit active/inactive evaluations of the pasted upper-half handle chart
and collar inverse, together with uniform displacement estimates confined to
the original closed block zones. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section Control

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

lemma blockZone_subset_cl_step2 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {K_top V_top : β → Set M₁}
    (hVsub : ∀ b, V_top b ⊆ K_top b) (b : β) :
    blockZone H S V_top b ⊆ blockZoneCl H S K_top b :=
  union_subset_union_left _ (image_mono (image_mono (prod_mono (hVsub b) Subset.rfl)))

lemma H3_blk_subset_blockZone_step2 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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

lemma collar_blk_mem_blockZone_step2 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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

lemma collar_blk_mem_blockZoneCl_step2 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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
  · exact blockZone_subset_cl_step2 H hVsub b (collar_blk_mem_blockZone_step2 H hinact hcol_out b hV s)
  · rw [(hcol_out b m₁ hV).1 s]
    exact Or.inl ⟨_, ⟨(m₁, s), ⟨hm, trivial⟩, rfl⟩, rfl⟩


set_option maxHeartbeats 1800000 in
/-- Exact charts and collar inverses are read from the selected block or from
the original upper half. This exports the evaluation equalities used inside
the existing locally finite pasting construction. -/
theorem pasteDisjointBlocksUpperHalf_5d_local_evaluation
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
    :
    let H' := pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
    (∀ b k, k ∈ S b → H'.hi.H3 k = (H_blk b).hi.H3 k ∧
      ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = (((H_blk b).hi.h3Chart k).symm q).1) ∧
    (∀ k, (∀ b, k ∉ S b) → H'.hi.H3 k = H.hi.H3 k ∧
      ∀ q : ModelH3, ((H'.hi.h3Chart k).symm q).1 = ((H.hi.h3Chart k).symm q).1) ∧
    (∀ b m (s : unitInterval), m ∈ K_top b →
      (H'.hi.collarHiHomeo.symm (m, s)).1 = ((H_blk b).hi.collarHiHomeo.symm (m, s)).1) ∧
    (∀ m (s : unitInterval), (∀ b, m ∉ V_top b) →
      (H'.hi.collarHiHomeo.symm (m, s)).1 = (H.hi.collarHiHomeo.symm (m, s)).1) := by
  classical
  dsimp only
  let H3_p : κ → Set W_hi := fun k =>
    if h : ∃ b, k ∈ S b then (H_blk h.choose).hi.H3 k else H.hi.H3 k
  let h3Chart_p : ∀ k, H3_p k ≃ₜ ModelH3 := fun k =>
    if h : ∃ b, k ∈ S b then
      (Homeomorph.setCongr (by dsimp only [H3_p]; rw [dite_eq_left h])).trans ((H_blk h.choose).hi.h3Chart k)
    else
      (Homeomorph.setCongr (by dsimp only [H3_p]; rw [dite_eq_right h])).trans (H.hi.h3Chart k)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro b k hk
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    have heq : hex.choose = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hS_disj hne) hex.choose_spec hk
    constructor
    · change (if h : ∃ b', k ∈ S b' then (H_blk h.choose).hi.H3 k else H.hi.H3 k) = _
      rw [dite_eq_left hex, heq]
    · intro q
      change ((h3Chart_p k).symm q).1 = _
      dsimp only [h3Chart_p]
      rw [dite_eq_left hex]
      change ((((H_blk hex.choose).hi.h3Chart k).symm q).1 : W_hi) = _
      exact congrArg (fun b' => ((((H_blk b').hi.h3Chart k).symm q).1 : W_hi)) heq
  · intro k hk
    have hnot : ¬ ∃ b, k ∈ S b := fun ⟨b, hb⟩ => hk b hb
    constructor
    · change (if h : ∃ b', k ∈ S b' then (H_blk h.choose).hi.H3 k else H.hi.H3 k) = _
      rw [dite_eq_right hnot]
    · intro q
      change ((h3Chart_p k).symm q).1 = _
      dsimp only [h3Chart_p]
      rw [dite_eq_right hnot]
      rfl
  · intro b m s hm
    change blockPasteFun (fun b => K_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => V_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => prod_mono (hVtop_sub b) Subset.rfl)
      (fun p => (H.hi.collarHiHomeo.symm p.1).1)
      (fun b p => ((H_blk b).hi.collarHiHomeo.symm p.1).1) (m, s) = _
    have hKprod_disj : Pairwise (Disjoint on fun b => K_top b ×ˢ (Set.univ : Set unitInterval)) := by
      intro b₁ b₂ hne
      change Disjoint (K_top b₁ ×ˢ (Set.univ : Set unitInterval))
        (K_top b₂ ×ˢ (Set.univ : Set unitInterval))
      rw [Set.disjoint_left]
      rintro ⟨m', s'⟩ hm₁ hm₂
      exact Set.disjoint_left.mp (hKtop_disj hne) hm₁.1 hm₂.1
    exact blockPasteFun_apply_K (fun b => prod_mono (hVtop_sub b) Subset.rfl) hKprod_disj
      (i := b) (x := (m,s)) ⟨hm, trivial⟩
  · intro m s hm
    change blockPasteFun (fun b => K_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => V_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => prod_mono (hVtop_sub b) Subset.rfl)
      (fun p => (H.hi.collarHiHomeo.symm p.1).1)
      (fun b p => ((H_blk b).hi.collarHiHomeo.symm p.1).1) (m, s) = _
    unfold blockPasteFun
    split_ifs with h
    · exact (hcol_out h.choose m (hm h.choose)).1 s
    · rfl

/-- If the old middle region and every active handle are controlled about a
common block center, every point in the original closed 5D block zone is
controlled about it, with the additional original collar variation. -/
theorem step2_blockZoneCl_radius_bound_of_mid_and_H3
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (K_mid : β → Set M_mid)
    (rad : W_hi → ℝ) (center : β → ℝ) {L C : ℝ} (hC : 0 ≤ C)
    (hMid : ∀ b x, x ∈ K_mid b → |rad (H.hi.botEmb x) - center b| ≤ L)
    (hH3 : ∀ b j, j ∈ S b → ∀ q : ModelH3, |rad ((H.hi.h3Chart j).symm q).1 - center b| ≤ L)
    (hcol : ∀ (m : M₁) (s : unitInterval),
      |rad (H.hi.collarHiHomeo.symm (m,s)).1 - rad (H.hi.collarHiHomeo.symm (m,0)).1| ≤ C) :
    ∀ b w, w ∈ blockZoneCl H S (fun b => step2TopZone H (S b) (K_mid b)) b →
      |rad w - center b| ≤ L + C := by
  have hHandle : ∀ b j, j ∈ S b → ∀ w, w ∈ H.hi.H3 j → |rad w - center b| ≤ L := by
    intro b j hj w hw
    let q := H.hi.h3Chart j ⟨w, hw⟩
    have heq : ((H.hi.h3Chart j).symm q).1 = w :=
      congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨w, hw⟩)
    simpa only [heq] using hH3 b j hj q
  intro b w hw
  rcases hw with hw | hw
  · rcases hw with ⟨_, ⟨⟨m,s⟩, ⟨hm,_⟩, rfl⟩, rfl⟩
    have hseam : |rad (H.hi.collarHiHomeo.symm (m,0)).1 - center b| ≤ L := by
      rcases step2_topZone_seam_cases H (S b) (K_mid b) hm with ⟨x,hx,hEq⟩ | ⟨j,hj,hmem⟩
      · rw [hEq]; exact hMid b x hx
      · exact hHandle b j hj _ hmem
    have hs := hcol m s
    rw [abs_le] at hseam hs ⊢
    constructor <;> linarith
  · rcases mem_iUnion₂.mp hw with ⟨j,hj,hw⟩
    exact (hHandle b j hj w hw).trans (le_add_of_nonneg_right hC)

set_option maxHeartbeats 1800000 in
/-- Uniform displacement control for the pasted upper half. Both old and
modified coordinates stay in the corresponding original closed 5D block,
so the displacement is bounded by twice its radial half-width. -/
theorem pasteDisjointBlocksUpperHalf_5d_radius_displacement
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
    (rad : W_hi → ℝ) (center : β → ℝ) {L : ℝ} (hL : 0 ≤ L)
    (hWindow : ∀ b w, w ∈ blockZoneCl H S K_top b → |rad w - center b| ≤ L) :
    let H' := pasteDisjointBlocksUpperHalf_5d H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
    (∀ j (q : ModelH3), |rad ((H'.hi.h3Chart j).symm q).1 -
      rad ((H.hi.h3Chart j).symm q).1| ≤ 2 * L) ∧
    (∀ (m : M₁) (s : unitInterval), |rad (H'.hi.collarHiHomeo.symm (m,s)).1 -
      rad (H.hi.collarHiHomeo.symm (m,s)).1| ≤ 2 * L) := by
  dsimp only
  obtain ⟨h3_mem, h3_out, hcol_mem, hcolOut⟩ :=
    pasteDisjointBlocksUpperHalf_5d_local_evaluation H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
  constructor
  · intro j q
    by_cases hex : ∃ b, j ∈ S b
    · obtain ⟨b,hb⟩ := hex
      rw [(h3_mem b j hb).2 q]
      have hNew := hWindow b (((H_blk b).hi.h3Chart j).symm q).1
        (blockZone_subset_cl_step2 H hVtop_sub b
          (H3_blk_subset_blockZone_step2 H hinact hcol_out b hb (((H_blk b).hi.h3Chart j).symm q).2))
      have hOld := hWindow b ((H.hi.h3Chart j).symm q).1
        (Or.inr (mem_iUnion₂.mpr ⟨j,hb,((H.hi.h3Chart j).symm q).2⟩))
      rw [abs_le] at hNew hOld ⊢
      constructor <;> linarith
    · have hn : ∀ b, j ∉ S b := fun b hb => hex ⟨b,hb⟩
      rw [(h3_out j hn).2 q, sub_self, abs_zero]
      linarith
  · intro m s
    by_cases hex : ∃ b, m ∈ K_top b
    · obtain ⟨b,hb⟩ := hex
      rw [hcol_mem b m s hb]
      have hNew := hWindow b ((H_blk b).hi.collarHiHomeo.symm (m,s)).1
        (collar_blk_mem_blockZoneCl_step2 H hVtop_sub hinact hcol_out b hb s)
      have hOld := hWindow b (H.hi.collarHiHomeo.symm (m,s)).1
        (Or.inl ⟨_, ⟨(m,s), ⟨hb,trivial⟩, rfl⟩, rfl⟩)
      rw [abs_le] at hNew hOld ⊢
      constructor <;> linarith
    · have hn : ∀ b, m ∉ V_top b := fun b hb => hex ⟨b,hVtop_sub b hb⟩
      rw [hcolOut m s hn, sub_self, abs_zero]
      linarith

end Control
#print axioms pasteDisjointBlocksUpperHalf_5d_local_evaluation
#print axioms step2_blockZoneCl_radius_bound_of_mid_and_H3
#print axioms pasteDisjointBlocksUpperHalf_5d_radius_displacement

end Poincare4DModern.Outer
