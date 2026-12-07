import Poincare4DModern.Outer.BKKPR20_Step2_ParallelBlockPasting5D

/-! Compatible middle/top zones for local finite upper-handle blocks, obtained
by the given regular handle flow and filling precisely the active belt regions. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function Poincare4DModern.Core Poincare4DModern.DiffTop

section Zone

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

abbrev Step2UpperFlowDomain (H : RegularUpper3Half5D W_hi M_mid M₁ κ) : Set M_mid :=
  (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ

abbrev Step2UpperFlowCodomain (H : RegularUpper3Half5D W_hi M_mid M₁ κ) : Set M₁ :=
  (⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ

/-- Ambient top image of the part of a middle set belonging to the regular flow domain. -/
def step2UpperFlowImage (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (A : Set M_mid) : Set M₁ :=
  (fun x : Step2UpperFlowDomain H => (H.hiFlow x).1) '' (Subtype.val ⁻¹' A)

/-- Fill the images of the active belt regions. On the flow domain this
zone agrees exactly with the chosen middle region. -/
def step2TopZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S : Set κ) (A : Set M_mid) : Set M₁ :=
  step2UpperFlowImage H A ∪ ⋃ j ∈ S, Set.range (H.hiBelt3 j)

set_option maxHeartbeats 800000 in
theorem isClosed_step2UpperFlowDomain (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    IsClosed (Step2UpperFlowDomain H) := by
  let f : κ → unitSphere 3 × unitDisk 2 → M_mid := fun j p =>
    H.hiTube j (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hf_cont : ∀ j, Continuous (f j) := fun j =>
    (H.continuous_hiTube j).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hf_inj : ∀ j, Function.Injective (f j) := fun j p q heq => by
    have h := H.injective_hiTube j heq
    exact Prod.ext (congrArg (fun z : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => z.1) h) (Subtype.ext (congrArg (fun z : unitSphere 3 × Metric.closedBall (0 : Euc 2) 2 => z.2.1) h))
  have heq : (Step2UpperFlowDomain H)ᶜ =
      ⋃ j, f j '' (Set.univ ×ˢ {v : unitDisk 2 | ‖v.1‖ < 1}) := by
    ext m; constructor
    · intro hm
      rw [Step2UpperFlowDomain, compl_compl] at hm
      rcases mem_iUnion.mp hm with ⟨j, q, hq, hqm⟩
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
      have hθ : d.1.1 ∈ unitSphere 3 :=
        (modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
      have hv : ‖d.2.1‖ < 1 :=
        lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.2.2) (fun h =>
          hq ((modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp
            (mem_sphere_zero_iff_norm.mpr h)))
      refine mem_iUnion.mpr ⟨j, (⟨d.1.1, hθ⟩, d.2), ⟨mem_univ _, hv⟩, ?_⟩
      exact (H.hiAtt_eq_hiTube j q).symm.trans hqm
    · intro hm
      rcases mem_iUnion.mp hm with ⟨j, p, ⟨_, hp⟩, rfl⟩
      intro hdom
      have hnorm : 1 ≤ ‖p.2.1‖ := (hiTube_mem_hiFlowDom_iff H j
        (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (by
          linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)).mp hdom
      exact (not_le_of_gt hp) hnorm
  have hOpen : IsOpen ((Step2UpperFlowDomain H)ᶜ) := by
    rw [heq]
    exact isOpen_iUnion fun j => isOpen_openSphereTube_of_continuous_injective_4d (f j) (hf_cont j) (hf_inj j)
  exact isOpen_compl_iff.mp hOpen

set_option maxHeartbeats 800000 in
theorem isClosed_step2UpperFlowCodomain (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    IsClosed (Step2UpperFlowCodomain H) := by
  have heq : (Step2UpperFlowCodomain H)ᶜ =
      ⋃ j, hiBelt3DiskCap H j '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
    ext m; constructor
    · intro hm
      rw [Step2UpperFlowCodomain, compl_compl] at hm
      rcases mem_iUnion.mp hm with ⟨j, q, hq, hqm⟩
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
      have hu : d.2.1 ∈ unitSphere 2 :=
        (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
      have hlt : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
        hq ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp (mem_sphere_zero_iff_norm.mpr h))
      refine mem_iUnion.mpr ⟨j, (d.1, ⟨d.2.1, hu⟩), hlt, ?_⟩
      rw [← hqm]; unfold hiBelt3DiskCap; dsimp only
      congr 1; apply Subtype.ext; dsimp only
      have hd : (d.1, (⟨d.2.1, mem_closedBall_zero_iff.mpr (le_of_eq (mem_sphere_zero_iff_norm.mp hu))⟩ : unitDisk 2)) = d :=
        Prod.ext rfl (Subtype.ext rfl)
      rw [hd]
      exact congrArg Subtype.val ((modelH3ToDiskCap (H.hi_r₀_pos j)).symm_apply_apply ⟨q.1, q.2.1⟩)
    · intro hm
      rcases mem_iUnion.mp hm with ⟨j, p, hp, rfl⟩
      exact hiBelt3DiskCap_not_mem_hiFlowCodom_of_norm_lt_one H j p.1 hp p.2
  have hOpen : IsOpen ((Step2UpperFlowCodomain H)ᶜ) := by
    rw [heq]
    exact isOpen_iUnion fun j => isOpen_ball3ProdSphere2_interior_4d zero_lt_one
      (hiBelt3DiskCap H j) (continuous_hiBelt3DiskCap H j) (injective_hiBelt3DiskCap H j)
  exact isOpen_compl_iff.mp hOpen

theorem step2TopZone_mono (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S : Set κ)
    {A B : Set M_mid} (hAB : A ⊆ B) :
    step2TopZone H S A ⊆ step2TopZone H S B :=
  union_subset_union_left _ (image_mono (preimage_mono hAB))

theorem step2UpperFlowImage_mem_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (A : Set M_mid)
    (x : Step2UpperFlowDomain H) :
    (H.hiFlow x).1 ∈ step2UpperFlowImage H A ↔ x.1 ∈ A := by
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzx : z = x := H.hiFlow.injective (Subtype.ext heq)
    exact hzx ▸ hz
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- If a flow-domain point lands on the j-th belt, its original middle point
lies on the j-th attaching tube, by the collar-marking compatibility. -/
theorem step2_hiFlow_mem_belt_imp_mem_tube (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (x : Step2UpperFlowDomain H) {j : κ}
    (hy : (H.hiFlow x).1 ∈ Set.range (H.hiBelt3 j)) :
    x.1 ∈ Set.range (H.hiTube j) := by
  obtain ⟨q, hq⟩ := hy
  have heq : H.hi.botEmb x.1 = ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1 := by
    rw [← H.hiFlow_collar x, ← hq, H.hiBelt3_collar j q]
  obtain ⟨hA, hattach⟩ := H.hi_inter_bot_H3 j x.1 _ heq
  rw [hattach, H.hiAtt_eq_hiTube]
  exact mem_range_self _

/-- Inclusion of all active original tubes suffices for exact flow equivalence;
no modification of the normal scaling or of the original flow is needed. -/
theorem step2TopZone_flow_iff (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (x : Step2UpperFlowDomain H) :
    x.1 ∈ A ↔ (H.hiFlow x).1 ∈ step2TopZone H S A := by
  constructor
  · intro hx
    exact Or.inl ((step2UpperFlowImage_mem_iff H A x).mpr hx)
  · intro hx
    rcases hx with hx | hx
    · exact (step2UpperFlowImage_mem_iff H A x).mp hx
    · rcases mem_iUnion₂.mp hx with ⟨j, hj, hy⟩
      exact hT j hj (step2_hiFlow_mem_belt_imp_mem_tube H x hy)

/-- The complete extended top tube of each active handle is contained in the
top zone when its complete middle tube is contained in the middle region. -/
theorem step2_U_top_subset_topZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    {j : κ} (hj : j ∈ S) :
    U_top H j ⊆ step2TopZone H S A := by
  rintro _ ⟨p, hp, rfl⟩
  by_cases hle : ‖p.1.1‖ ≤ 1
  · rw [topSliceUpperHalf_le_one H j p hle]
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hiBelt3DiskCap_mem_range H j _⟩)
  · have hge : 1 ≤ ‖p.1.1‖ := (lt_of_not_ge hle).le
    rw [topSliceUpperHalf_ge_one H j p hge]
    exact Or.inl ⟨_, hT j hj (mem_range_self _), rfl⟩

theorem isCompact_step2TopZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : Set κ} (hS : S.Finite) {A : Set M_mid} (hA : IsCompact A) :
    IsCompact (step2TopZone H S A) := by
  letI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
  have hPre : IsCompact ((Subtype.val : Step2UpperFlowDomain H → M_mid) ⁻¹' A) :=
    (isClosed_step2UpperFlowDomain H).isClosedEmbedding_subtypeVal.isCompact_preimage hA
  exact (hPre.image (continuous_subtype_val.comp H.hiFlow.continuous)).union
    (hS.isCompact_biUnion fun j _ => isCompact_range (H.continuous_hiBelt3 j))

set_option maxHeartbeats 900000 in
/-- Active belts are arbitrary filled-in interior regions of the top
complement, with full collars furnished by `U_top`. Inactive belts cannot
touch the flow image of a middle set disjoint from inactive extended tubes. -/
theorem isOpen_step2TopZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) {A : Set M_mid} (hA : IsOpen A)
    (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (hInactive : ∀ j, j ∉ S → Disjoint A (Set.range (H.hiTube j))) :
    IsOpen (step2TopZone H S A) := by
  letI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
  let B : Set M₁ := ⋃ j, Set.range (H.hiBelt3 j)
  have hB_cl : IsClosed B :=
    H.locallyFinite_hiBelt3.isClosed_iUnion fun j => (isCompact_range (H.continuous_hiBelt3 j)).isClosed
  let G : Set (Step2UpperFlowCodomain H) :=
    H.hiFlow '' ((Subtype.val : Step2UpperFlowDomain H → M_mid) ⁻¹' A)
  have hG_open : IsOpen G := H.hiFlow.isOpenMap _ (hA.preimage continuous_subtype_val)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hG_open
  have heq : step2TopZone H S A = (O ∩ Bᶜ) ∪ ⋃ j ∈ S, U_top H j := by
    ext y; constructor
    · intro hy
      rcases hy with hy | hy
      · rcases hy with ⟨x, hx, rfl⟩
        have hxA : x.1 ∈ A := hx
        by_cases hb : (H.hiFlow x).1 ∈ B
        · rcases mem_iUnion.mp hb with ⟨j, hj⟩
          have hjS : j ∈ S := by
            by_contra hn
            exact Set.disjoint_left.mp (hInactive j hn) hxA (step2_hiFlow_mem_belt_imp_mem_tube H x hj)
          exact Or.inr (mem_iUnion₂.mpr ⟨j, hjS, range_hiBelt3_subset_U_top H j hj⟩)
        · have hxG : H.hiFlow x ∈ G := ⟨x, hx, rfl⟩
          have hxO : (H.hiFlow x).1 ∈ O := by
            rw [← hO_eq] at hxG
            exact hxG
          exact Or.inl ⟨hxO, hb⟩
      · rcases mem_iUnion₂.mp hy with ⟨j, hj, hB⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, range_hiBelt3_subset_U_top H j hB⟩)
    · intro hy
      rcases hy with h | h
      · have hyCod : y ∈ Step2UpperFlowCodomain H := fun hh => by
          rcases mem_iUnion.mp hh with ⟨j, q, _, hq⟩
          exact h.2 (mem_iUnion.mpr ⟨j, q, hq⟩)
        let z : Step2UpperFlowCodomain H := ⟨y, hyCod⟩
        have hzG : z ∈ G := by
          rw [← hO_eq]
          exact h.1
        obtain ⟨x, hx, hEq⟩ := hzG
        exact Or.inl ⟨x, hx, congrArg Subtype.val hEq⟩
      · rcases mem_iUnion₂.mp h with ⟨j, hj, hjU⟩
        exact step2_U_top_subset_topZone H S A hT hj hjU
  rw [heq]
  exact (hO_open.inter hB_cl.isOpen_compl).union (isOpen_biUnion fun j _ => isOpen_U_top H j)

/-- All collar/handle seams of active original handles lie in their top zone. -/
theorem step2_H3_seam_mem_topZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {j : κ} (hj : j ∈ S) (m₁ : M₁)
    (hm : (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 j) :
    m₁ ∈ step2TopZone H S A := by
  let w := (H.hi.collarHiHomeo.symm (m₁, 0)).1
  let q := H.hi.h3Chart j ⟨w, hm⟩
  have heq : (H.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H.hi.h3Chart j).symm q).1 :=
    (congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨w, hm⟩)).symm
  obtain ⟨hB, _, hEq⟩ := H.hi_inter_collar_H3 j m₁ 0 q heq
  have hmem : m₁ ∈ Set.range (H.hiBelt3 j) := ⟨⟨q.1, hB⟩, hEq.symm⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hmem⟩)

/-- A top point outside the compatible zone satisfies the two original-side
locality premises used by the collar-preserving single-slide theorem. -/
theorem step2_topZone_outside_premises (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {m₁ : M₁} (hm : m₁ ∉ step2TopZone H S A) :
    (∀ j ∈ S, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 j) ∧
    (∀ m ∈ A, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) := by
  refine ⟨fun j hj h => hm (step2_H3_seam_mem_topZone H S A hj m₁ h), ?_⟩
  intro m hmA heq
  obtain ⟨_, hdom, hEq⟩ := H.hi_inter_bot_collar m m₁ 0 heq
  exact hm (Or.inl ⟨⟨m, hdom⟩, hmA, hEq.symm⟩)

/-- Disjoint middle sets with distinct active handle blocks give disjoint top
zones (including the previously removed belt interiors). -/
theorem step2TopZone_disjoint (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S T : Set κ} {A B : Set M_mid} (hST : Disjoint S T) (hAB : Disjoint A B)
    (hTA : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (hTB : ∀ j ∈ T, Set.range (H.hiTube j) ⊆ B) :
    Disjoint (step2TopZone H S A) (step2TopZone H T B) := by
  rw [Set.disjoint_left]
  intro y hyA hyB
  rcases hyA with ha | ha
  · rcases ha with ⟨x, hx, rfl⟩
    exact Set.disjoint_left.mp hAB hx ((step2TopZone_flow_iff H T B hTB x).mpr hyB)
  · rcases hyB with hb | hb
    · rcases hb with ⟨x, hx, rfl⟩
      exact Set.disjoint_left.mp hAB ((step2TopZone_flow_iff H S A hTA x).mpr (Or.inr ha)) hx
    · rcases mem_iUnion₂.mp ha with ⟨j, hj, hjB⟩
      rcases mem_iUnion₂.mp hb with ⟨k, hk, hkB⟩
      have hne : j ≠ k := fun h => Set.disjoint_left.mp hST hj (h ▸ hk)
      exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne) hjB hkB


/-- The old top collar's seam over a top zone is either a middle-flow point
from that zone's original middle set, or lies on an active model handle.
Useful for transferring a middle-slab bound to the closed upper zone. -/
theorem step2_topZone_seam_cases (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {m₁ : M₁} (hm : m₁ ∈ step2TopZone H S A) :
    (∃ x ∈ A, (H.hi.collarHiHomeo.symm (m₁, 0)).1 = H.hi.botEmb x) ∨
    (∃ j ∈ S, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 j) := by
  rcases hm with hf | hb
  · rcases hf with ⟨x, hx, rfl⟩
    exact Or.inl ⟨x.1, hx, H.hiFlow_collar x⟩
  · rcases mem_iUnion₂.mp hb with ⟨j, hj, q, rfl⟩
    right
    refine ⟨j, hj, ?_⟩
    rw [H.hiBelt3_collar]
    exact ((H.hi.h3Chart j).symm _).2

end Zone

section LocallyFiniteAux

variable {X κ β : Type*} [TopologicalSpace X]

private theorem locallyFinite_closedSubtype_image_step2
    {s : Set X} (hs : IsClosed s) {A : β → Set s} (hA : LocallyFinite A) :
    LocallyFinite (fun b => Subtype.val '' A b) := by
  intro x
  by_cases hx : x ∈ s
  · obtain ⟨N, hN, hfin⟩ := hA ⟨x, hx⟩
    rw [nhds_induced] at hN
    rcases hN with ⟨O, hO, hsub⟩
    refine ⟨O, hO, hfin.subset ?_⟩
    rintro b ⟨_, ⟨z, hz, rfl⟩, hzO⟩
    exact ⟨z, hz, hsub hzO⟩
  · refine ⟨sᶜ, hs.isOpen_compl.mem_nhds hx, Set.finite_empty.subset ?_⟩
    rintro b ⟨_, ⟨z, _, rfl⟩, hz⟩
    exact False.elim (hz z.2)

private theorem locallyFinite_grouped_iUnion_step2
    (S : β → Set κ) (hS : Pairwise (Disjoint on S))
    (A : κ → Set X) (hA : LocallyFinite A) :
    LocallyFinite (fun b => ⋃ k ∈ S b, A k) := by
  classical
  intro x
  obtain ⟨N, hN, hfin⟩ := hA x
  let owner : κ → Option β := fun k => if h : ∃ b, k ∈ S b then some h.choose else none
  have hfinOwner : (owner '' {k | (A k ∩ N).Nonempty}).Finite := hfin.image owner
  have hfin' : (Option.some ⁻¹' (owner '' {k | (A k ∩ N).Nonempty})).Finite :=
    hfinOwner.preimage (Option.some_injective _).injOn
  refine ⟨N, hN, hfin'.subset ?_⟩
  rintro b ⟨y, hy, hyN⟩
  rcases mem_iUnion₂.mp hy with ⟨k, hk, hyk⟩
  have hown : owner k = some b := by
    have hex : ∃ b', k ∈ S b' := ⟨b, hk⟩
    have heq : hex.choose = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) hex.choose_spec hk
    change (if h : ∃ b', k ∈ S b' then some h.choose else none) = some b
    rw [dif_pos hex, heq]
  exact ⟨k, ⟨y, hyk, hyN⟩, hown⟩

private theorem locallyFinite_union_pair_step2
    {A B : β → Set X} (hA : LocallyFinite A) (hB : LocallyFinite B) :
    LocallyFinite (fun b => A b ∪ B b) := by
  intro x
  obtain ⟨N, hN, hfn⟩ := hA x
  obtain ⟨Q, hQ, hfq⟩ := hB x
  refine ⟨N ∩ Q, Filter.inter_mem hN hQ, (hfn.union hfq).subset ?_⟩
  rintro b ⟨y, hy, hyN, hyQ⟩
  rcases hy with hya | hyb
  · exact Or.inl ⟨y, hya, hyN⟩
  · exact Or.inr ⟨y, hyb, hyQ⟩

end LocallyFiniteAux

section ZoneFamilies

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

theorem locallyFinite_step2UpperFlowImage (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (A : β → Set M_mid) (hA : LocallyFinite A) :
    LocallyFinite (fun b => step2UpperFlowImage H (A b)) := by
  let v : Step2UpperFlowDomain H → M_mid := Subtype.val
  have h : LocallyFinite (fun b => H.hiFlow.symm ⁻¹' (v ⁻¹' A b)) :=
    (hA.preimage_continuous continuous_subtype_val).preimage_continuous H.hiFlow.symm.continuous
  have h' := locallyFinite_closedSubtype_image_step2 (isClosed_step2UpperFlowCodomain H) h
  have heq : (fun b => step2UpperFlowImage H (A b)) =
      fun b => Subtype.val '' (H.hiFlow.symm ⁻¹' (v ⁻¹' A b)) := by
    funext b
    rw [Homeomorph.preimage_symm, Set.image_image]
    rfl
  rw [heq]
  exact h'

theorem locallyFinite_step2TopZone (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS : Pairwise (Disjoint on S))
    (A : β → Set M_mid) (hA : LocallyFinite A) :
    LocallyFinite (fun b => step2TopZone H (S b) (A b)) :=
  locallyFinite_union_pair_step2 (locallyFinite_step2UpperFlowImage H A hA)
    (locallyFinite_grouped_iUnion_step2 S hS _ H.locallyFinite_hiBelt3)

/-- The closed five-dimensional pasting zones are locally finite whenever
the chosen top zones are locally finite and the active index blocks are
pairwise disjoint. -/
theorem locallyFinite_step2_blockZoneCl (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS : Pairwise (Disjoint on S))
    (K_top : β → Set M₁) (hK_top : LocallyFinite K_top) :
    LocallyFinite (blockZoneCl H S K_top) := by
  have hprod : LocallyFinite (fun b => K_top b ×ˢ (Set.univ : Set unitInterval)) :=
    hK_top.prod_right _
  have hpre : LocallyFinite (fun b => H.hi.collarHiHomeo.symm.symm ⁻¹'
      (K_top b ×ˢ (Set.univ : Set unitInterval))) :=
    hprod.preimage_continuous H.hi.collarHiHomeo.continuous
  have himg : LocallyFinite (fun b => H.hi.collarHiHomeo.symm ''
      (K_top b ×ˢ (Set.univ : Set unitInterval))) := by
    simpa only [Homeomorph.preimage_symm] using hpre
  exact locallyFinite_union_pair_step2
    (locallyFinite_closedSubtype_image_step2 H.hi.isClosed_collarHi himg)
    (locallyFinite_grouped_iUnion_step2 S hS _ H.hi.locallyFinite_H3)

/-- For a locally finite family of finite active blocks, the explicit
compatible top zones supply the spatial prerequisites of the disjoint-block
pasting theorem. The support-locality hypotheses on the modified handles
themselves are handled separately. -/
theorem exists_step2_compatible_topZones (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (K_mid U_mid : β → Set M_mid)
    (hS_fin : ∀ b, (S b).Finite) (hS_disj : Pairwise (Disjoint on S))
    (hK_cpt : ∀ b, IsCompact (K_mid b)) (hU_op : ∀ b, IsOpen (U_mid b))
    (hU_sub : ∀ b, U_mid b ⊆ K_mid b) (hK_lf : LocallyFinite K_mid)
    (hK_disj : Pairwise (Disjoint on K_mid))
    (hT : ∀ b j, j ∈ S b → Set.range (H.hiTube j) ⊆ U_mid b)
    (hInactive : ∀ b j, j ∉ S b → Disjoint (K_mid b) (Set.range (H.hiTube j))) :
    ∃ (K_top V_top : β → Set M₁),
      K_top = (fun b => step2TopZone H (S b) (K_mid b)) ∧
      V_top = (fun b => step2TopZone H (S b) (U_mid b)) ∧
      (∀ b, IsCompact (K_top b)) ∧ (∀ b, IsOpen (V_top b)) ∧
      (∀ b, V_top b ⊆ K_top b) ∧ LocallyFinite K_top ∧ Pairwise (Disjoint on K_top) ∧
      LocallyFinite (blockZoneCl H S K_top) ∧
      (∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
        (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b) ∧
      (∀ b (x : M_mid) (hx : x ∈ Step2UpperFlowDomain H),
        x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b) ∧
      (∀ b (m₁ : M₁), m₁ ∉ V_top b →
        (∀ k ∈ S b, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) ∧
        (∀ m ∈ U_mid b, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1)) := by
  let K_top := fun b => step2TopZone H (S b) (K_mid b)
  let V_top := fun b => step2TopZone H (S b) (U_mid b)
  have hKtop_lf : LocallyFinite K_top := locallyFinite_step2TopZone H S hS_disj K_mid hK_lf
  refine ⟨K_top, V_top, rfl, rfl, fun b => isCompact_step2TopZone H (hS_fin b) (hK_cpt b),
    fun b => isOpen_step2TopZone H (S b) (hU_op b) (hT b)
      (fun j hj => (hInactive b j hj).mono_left (hU_sub b)),
    fun b => step2TopZone_mono H (S b) (hU_sub b), hKtop_lf, ?_,
    locallyFinite_step2_blockZoneCl H S hS_disj K_top hKtop_lf, ?_, ?_, ?_⟩
  · intro b b' hne
    exact step2TopZone_disjoint H (hS_disj hne) (hK_disj hne)
      (fun j hj => (hT b j hj).trans (hU_sub b))
      (fun j hj => (hT b' j hj).trans (hU_sub b'))
  · intro b k hk m₁ hm
    exact step2_H3_seam_mem_topZone H (S b) (U_mid b) hk m₁ hm
  · intro b x hx
    exact step2TopZone_flow_iff H (S b) (U_mid b) (hT b) ⟨x, hx⟩
  · intro b m₁ hm
    exact step2_topZone_outside_premises H (S b) (U_mid b) hm

end ZoneFamilies


#print axioms isClosed_step2UpperFlowDomain
#print axioms isClosed_step2UpperFlowCodomain
#print axioms step2TopZone_flow_iff
#print axioms isCompact_step2TopZone
#print axioms isOpen_step2TopZone
#print axioms step2TopZone_disjoint
#print axioms step2_topZone_outside_premises
#print axioms locallyFinite_step2_blockZoneCl
#print axioms exists_step2_compatible_topZones

end Poincare4DModern.Outer
