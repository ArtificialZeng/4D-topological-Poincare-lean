import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_BlockStateTransfer5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ParallelBlockPasting5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_CoreSlabNeighborhood5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_SimultaneousTubeClearance5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step2_ObligationV2_5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! # W2-A5 Part 2B-1: Compatible zones, controlled pasting, middle radii & separated block zones

Self-contained A5 infrastructure built solely on already-compiled modules so that A5's
strided-round and Step 2 V2 reduction compile without racing any in-progress S2 modules.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Outer

open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

/-! ## Section 1: Compatible middle/top zones for disjoint block pasting -/

section ZoneA5

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

abbrev Step2UpperFlowDomain_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) : Set M_mid :=
  (⋃ j, (fun q : ModelAttach3 => (H.hi.attach3 j q).1) '' {q : ModelAttach3 | q.1 ∉ ModelBelt3})ᶜ

abbrev Step2UpperFlowCodomain_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) : Set M₁ :=
  (⋃ j, H.hiBelt3 j '' {q : ModelBelt3 | q.1 ∉ ModelAttach3})ᶜ

def step2UpperFlowImage_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (A : Set M_mid) : Set M₁ :=
  (fun x : Step2UpperFlowDomain_A5 H => (H.hiFlow x).1) '' (Subtype.val ⁻¹' A)

def step2TopZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S : Set κ) (A : Set M_mid) : Set M₁ :=
  step2UpperFlowImage_A5 H A ∪ ⋃ j ∈ S, Set.range (H.hiBelt3 j)

set_option maxHeartbeats 800000 in
theorem isClosed_step2UpperFlowDomain_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    IsClosed (Step2UpperFlowDomain_A5 H) := by
  let f : κ → unitSphere 3 × unitDisk 2 → M_mid := fun j p =>
    H.hiTube j (p.1, ⟨p.2.1, mem_closedBall_zero_iff.mpr (by
      linarith [mem_closedBall_zero_iff.mp p.2.2])⟩)
  have hf_cont : ∀ j, Continuous (f j) := fun j =>
    (H.continuous_hiTube j).comp (continuous_fst.prodMk
      ((continuous_subtype_val.comp continuous_snd).subtype_mk _))
  have hf_inj : ∀ j, Function.Injective (f j) := fun j p q heq => by
    have h := H.injective_hiTube j heq
    exact Prod.ext (Prod.mk.inj h).1 (Subtype.ext (Subtype.mk.inj (Prod.mk.inj h).2))
  have heq : (Step2UpperFlowDomain_A5 H)ᶜ =
      ⋃ j, f j '' (Set.univ ×ˢ {v : unitDisk 2 | ‖v.1‖ < 1}) := by
    ext m; constructor
    · intro hm
      rw [Step2UpperFlowDomain_A5, compl_compl] at hm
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
  have hOpen : IsOpen ((Step2UpperFlowDomain_A5 H)ᶜ) := by
    rw [heq]
    exact isOpen_iUnion fun j =>
      isOpen_openSphereTube_of_continuous_injective_4d (f j) (hf_cont j) (hf_inj j)
  exact isOpen_compl_iff.mp hOpen

set_option maxHeartbeats 800000 in
theorem isClosed_step2UpperFlowCodomain_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) :
    IsClosed (Step2UpperFlowCodomain_A5 H) := by
  have heq : (Step2UpperFlowCodomain_A5 H)ᶜ =
      ⋃ j, hiBelt3DiskCap H j '' {p : unitDisk 3 × unitSphere 2 | ‖p.1.1‖ < 1} := by
    ext m; constructor
    · intro hm
      rw [Step2UpperFlowCodomain_A5, compl_compl] at hm
      rcases mem_iUnion.mp hm with ⟨j, q, hq, hqm⟩
      let d := modelH3ToDiskCap (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩
      have hu : d.2.1 ∈ unitSphere 2 :=
        (modelH3ToDiskCap_mem_ModelBelt3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mpr q.2
      have hlt : ‖d.1.1‖ < 1 := lt_of_le_of_ne (mem_closedBall_zero_iff.mp d.1.2) fun h =>
        hq ((modelH3ToDiskCap_mem_ModelAttach3 (H.hi_r₀_pos j) ⟨q.1, q.2.1⟩).mp
          (mem_sphere_zero_iff_norm.mpr h))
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
  have hOpen : IsOpen ((Step2UpperFlowCodomain_A5 H)ᶜ) := by
    rw [heq]
    exact isOpen_iUnion fun j => isOpen_ball3ProdSphere2_interior_4d zero_lt_one
      (hiBelt3DiskCap H j) (continuous_hiBelt3DiskCap H j) (injective_hiBelt3DiskCap H j)
  exact isOpen_compl_iff.mp hOpen

theorem step2TopZone_mono_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (S : Set κ)
    {A B : Set M_mid} (hAB : A ⊆ B) :
    step2TopZone_A5 H S A ⊆ step2TopZone_A5 H S B :=
  union_subset_union_left _ (image_mono (preimage_mono hAB))

theorem step2UpperFlowImage_mem_iff_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ) (A : Set M_mid)
    (x : Step2UpperFlowDomain_A5 H) :
    (H.hiFlow x).1 ∈ step2UpperFlowImage_A5 H A ↔ x.1 ∈ A := by
  constructor
  · rintro ⟨z, hz, heq⟩
    have hzx : z = x := H.hiFlow.injective (Subtype.ext heq)
    exact hzx ▸ hz
  · intro hx
    exact ⟨x, hx, rfl⟩

theorem step2_hiFlow_mem_belt_imp_mem_tube_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (x : Step2UpperFlowDomain_A5 H) {j : κ}
    (hy : (H.hiFlow x).1 ∈ Set.range (H.hiBelt3 j)) :
    x.1 ∈ Set.range (H.hiTube j) := by
  obtain ⟨q, hq⟩ := hy
  have heq : H.hi.botEmb x.1 = ((H.hi.h3Chart j).symm ⟨q.1, q.2.1⟩).1 := by
    rw [← H.hiFlow_collar x, ← hq, H.hiBelt3_collar j q]
  obtain ⟨_, hattach⟩ := H.hi_inter_bot_H3 j x.1 _ heq
  rw [hattach, H.hiAtt_eq_hiTube]
  exact mem_range_self _

theorem step2TopZone_flow_iff_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (x : Step2UpperFlowDomain_A5 H) :
    x.1 ∈ A ↔ (H.hiFlow x).1 ∈ step2TopZone_A5 H S A := by
  constructor
  · intro hx
    exact Or.inl ((step2UpperFlowImage_mem_iff_A5 H A x).mpr hx)
  · intro hx
    rcases hx with hx | hx
    · exact (step2UpperFlowImage_mem_iff_A5 H A x).mp hx
    · rcases mem_iUnion₂.mp hx with ⟨j, hj, hy⟩
      exact hT j hj (step2_hiFlow_mem_belt_imp_mem_tube_A5 H x hy)

theorem step2_U_top_subset_topZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    {j : κ} (hj : j ∈ S) :
    U_top H j ⊆ step2TopZone_A5 H S A := by
  rintro _ ⟨p, _, rfl⟩
  by_cases hle : ‖p.1.1‖ ≤ 1
  · rw [topSliceUpperHalf_le_one H j p hle]
    exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hiBelt3DiskCap_mem_range H j _⟩)
  · have hge : 1 ≤ ‖p.1.1‖ := (lt_of_not_ge hle).le
    rw [topSliceUpperHalf_ge_one H j p hge]
    exact Or.inl ⟨_, hT j hj (mem_range_self _), rfl⟩

theorem isCompact_step2TopZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : Set κ} (hS : S.Finite) {A : Set M_mid} (hA : IsCompact A) :
    IsCompact (step2TopZone_A5 H S A) := by
  letI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
  have hPre : IsCompact ((Subtype.val : Step2UpperFlowDomain_A5 H → M_mid) ⁻¹' A) :=
    (isClosed_step2UpperFlowDomain_A5 H).isClosedEmbedding_subtypeVal.isCompact_preimage hA
  exact (hPre.image (continuous_subtype_val.comp H.hiFlow.continuous)).union
    (hS.isCompact_biUnion fun j _ => isCompact_range (H.continuous_hiBelt3 j))

set_option maxHeartbeats 900000 in
theorem isOpen_step2TopZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) {A : Set M_mid} (hA : IsOpen A)
    (hT : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (hInactive : ∀ j, j ∉ S → Disjoint A (Set.range (H.hiTube j))) :
    IsOpen (step2TopZone_A5 H S A) := by
  letI : CompactSpace ModelBelt3 := isCompact_iff_compactSpace.mp isCompact_ModelBelt3
  let B : Set M₁ := ⋃ j, Set.range (H.hiBelt3 j)
  have hB_cl : IsClosed B :=
    H.locallyFinite_hiBelt3.isClosed_iUnion fun j => (isCompact_range (H.continuous_hiBelt3 j)).isClosed
  let G : Set (Step2UpperFlowCodomain_A5 H) :=
    H.hiFlow '' ((Subtype.val : Step2UpperFlowDomain_A5 H → M_mid) ⁻¹' A)
  have hG_open : IsOpen G := H.hiFlow.isOpenMap _ (hA.preimage continuous_subtype_val)
  obtain ⟨O, hO_open, hO_eq⟩ := isOpen_induced_iff.mp hG_open
  have heq : step2TopZone_A5 H S A = (O ∩ Bᶜ) ∪ ⋃ j ∈ S, U_top H j := by
    ext y; constructor
    · intro hy
      rcases hy with hy | hy
      · rcases hy with ⟨x, hx, rfl⟩
        have hxA : x.1 ∈ A := hx
        by_cases hb : (H.hiFlow x).1 ∈ B
        · rcases mem_iUnion.mp hb with ⟨j, hj⟩
          have hjS : j ∈ S := by
            by_contra hn
            exact Set.disjoint_left.mp (hInactive j hn) hxA (step2_hiFlow_mem_belt_imp_mem_tube_A5 H x hj)
          exact Or.inr (mem_iUnion₂.mpr ⟨j, hjS, range_hiBelt3_subset_U_top H j hj⟩)
        · have hxG : H.hiFlow x ∈ G := ⟨x, hx, rfl⟩
          have hxO : (H.hiFlow x).1 ∈ O := by rw [← hO_eq] at hxG; exact hxG
          exact Or.inl ⟨hxO, hb⟩
      · rcases mem_iUnion₂.mp hy with ⟨j, hj, hB⟩
        exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, range_hiBelt3_subset_U_top H j hB⟩)
    · intro hy
      rcases hy with h | h
      · have hyCod : y ∈ Step2UpperFlowCodomain_A5 H := fun hh => by
          rcases mem_iUnion.mp hh with ⟨j, q, _, hq⟩
          exact h.2 (mem_iUnion.mpr ⟨j, q, hq⟩)
        let z : Step2UpperFlowCodomain_A5 H := ⟨y, hyCod⟩
        have hzG : z ∈ G := by rw [← hO_eq]; exact h.1
        obtain ⟨x, hx, hEq⟩ := hzG
        exact Or.inl ⟨x, hx, congrArg Subtype.val hEq⟩
      · rcases mem_iUnion₂.mp h with ⟨j, hj, hjU⟩
        exact step2_U_top_subset_topZone_A5 H S A hT hj hjU
  rw [heq]
  exact (hO_open.inter hB_cl.isOpen_compl).union (isOpen_biUnion fun j _ => isOpen_U_top H j)

theorem step2_H3_seam_mem_topZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {j : κ} (hj : j ∈ S) (m₁ : M₁)
    (hm : (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 j) :
    m₁ ∈ step2TopZone_A5 H S A := by
  let w := (H.hi.collarHiHomeo.symm (m₁, 0)).1
  let q := H.hi.h3Chart j ⟨w, hm⟩
  have heq : (H.hi.collarHiHomeo.symm (m₁, 0)).1 = ((H.hi.h3Chart j).symm q).1 :=
    (congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨w, hm⟩)).symm
  obtain ⟨hB, _, hEq⟩ := H.hi_inter_collar_H3 j m₁ 0 q heq
  have hmem : m₁ ∈ Set.range (H.hiBelt3 j) := ⟨⟨q.1, hB⟩, hEq.symm⟩
  exact Or.inr (mem_iUnion₂.mpr ⟨j, hj, hmem⟩)

theorem step2_topZone_outside_premises_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {m₁ : M₁} (hm : m₁ ∉ step2TopZone_A5 H S A) :
    (∀ j ∈ S, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 j) ∧
    (∀ m ∈ A, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1) := by
  refine ⟨fun j hj h => hm (step2_H3_seam_mem_topZone_A5 H S A hj m₁ h), ?_⟩
  intro m hmA heq
  obtain ⟨_, hdom, hEq⟩ := H.hi_inter_bot_collar m m₁ 0 heq
  exact hm (Or.inl ⟨⟨m, hdom⟩, hmA, hEq.symm⟩)

theorem step2TopZone_disjoint_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S T : Set κ} {A B : Set M_mid} (hST : Disjoint S T) (hAB : Disjoint A B)
    (hTA : ∀ j ∈ S, Set.range (H.hiTube j) ⊆ A)
    (hTB : ∀ j ∈ T, Set.range (H.hiTube j) ⊆ B) :
    Disjoint (step2TopZone_A5 H S A) (step2TopZone_A5 H T B) := by
  rw [Set.disjoint_left]
  intro y hyA hyB
  rcases hyA with ha | ha
  · rcases ha with ⟨x, hx, rfl⟩
    exact Set.disjoint_left.mp hAB hx ((step2TopZone_flow_iff_A5 H T B hTB x).mpr hyB)
  · rcases hyB with hb | hb
    · rcases hb with ⟨x, hx, rfl⟩
      exact Set.disjoint_left.mp hAB ((step2TopZone_flow_iff_A5 H S A hTA x).mpr (Or.inr ha)) hx
    · rcases mem_iUnion₂.mp ha with ⟨j, hj, hjB⟩
      rcases mem_iUnion₂.mp hb with ⟨k, hk, hkB⟩
      have hne : j ≠ k := fun h => Set.disjoint_left.mp hST hj (h ▸ hk)
      exact Set.disjoint_left.mp (H.disjoint_hiBelt3 hne) hjB hkB

theorem step2_topZone_seam_cases_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : Set κ) (A : Set M_mid) {m₁ : M₁} (hm : m₁ ∈ step2TopZone_A5 H S A) :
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

end ZoneA5

section LocallyFiniteAuxA5

variable {X κ β : Type*} [TopologicalSpace X]

private theorem locallyFinite_closedSubtype_image_A5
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

private theorem locallyFinite_grouped_iUnion_A5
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

private theorem locallyFinite_union_pair_A5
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

end LocallyFiniteAuxA5

section ZoneFamiliesA5

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

theorem locallyFinite_step2UpperFlowImage_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (A : β → Set M_mid) (hA : LocallyFinite A) :
    LocallyFinite (fun b => step2UpperFlowImage_A5 H (A b)) := by
  let v : Step2UpperFlowDomain_A5 H → M_mid := Subtype.val
  have h : LocallyFinite (fun b => H.hiFlow.symm ⁻¹' (v ⁻¹' A b)) :=
    (hA.preimage_continuous continuous_subtype_val).preimage_continuous H.hiFlow.symm.continuous
  have h' := locallyFinite_closedSubtype_image_A5 (isClosed_step2UpperFlowCodomain_A5 H) h
  have heq : (fun b => step2UpperFlowImage_A5 H (A b)) =
      fun b => Subtype.val '' (H.hiFlow.symm ⁻¹' (v ⁻¹' A b)) := by
    funext b
    rw [Homeomorph.preimage_symm, Set.image_image]
    rfl
  rw [heq]
  exact h'

theorem locallyFinite_step2TopZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (hS : Pairwise (Disjoint on S))
    (A : β → Set M_mid) (hA : LocallyFinite A) :
    LocallyFinite (fun b => step2TopZone_A5 H (S b) (A b)) :=
  locallyFinite_union_pair_A5 (locallyFinite_step2UpperFlowImage_A5 H A hA)
    (locallyFinite_grouped_iUnion_A5 S hS _ H.locallyFinite_hiBelt3)

theorem locallyFinite_step2_blockZoneCl_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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
  exact locallyFinite_union_pair_A5
    (locallyFinite_closedSubtype_image_A5 H.hi.isClosed_collarHi himg)
    (locallyFinite_grouped_iUnion_A5 S hS _ H.hi.locallyFinite_H3)

theorem exists_step2_compatible_topZones_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (K_mid U_mid : β → Set M_mid)
    (hS_fin : ∀ b, (S b).Finite) (hS_disj : Pairwise (Disjoint on S))
    (hK_cpt : ∀ b, IsCompact (K_mid b)) (hU_op : ∀ b, IsOpen (U_mid b))
    (hU_sub : ∀ b, U_mid b ⊆ K_mid b) (hK_lf : LocallyFinite K_mid)
    (hK_disj : Pairwise (Disjoint on K_mid))
    (hT : ∀ b j, j ∈ S b → Set.range (H.hiTube j) ⊆ U_mid b)
    (hInactive : ∀ b j, j ∉ S b → Disjoint (K_mid b) (Set.range (H.hiTube j))) :
    ∃ (K_top V_top : β → Set M₁),
      K_top = (fun b => step2TopZone_A5 H (S b) (K_mid b)) ∧
      V_top = (fun b => step2TopZone_A5 H (S b) (U_mid b)) ∧
      (∀ b, IsCompact (K_top b)) ∧ (∀ b, IsOpen (V_top b)) ∧
      (∀ b, V_top b ⊆ K_top b) ∧ LocallyFinite K_top ∧ Pairwise (Disjoint on K_top) ∧
      LocallyFinite (blockZoneCl H S K_top) ∧
      (∀ b, ∀ k ∈ S b, ∀ m₁ : M₁,
        (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∈ H.hi.H3 k → m₁ ∈ V_top b) ∧
      (∀ b (x : M_mid) (hx : x ∈ Step2UpperFlowDomain_A5 H),
        x ∈ U_mid b ↔ (H.hiFlow ⟨x, hx⟩).1 ∈ V_top b) ∧
      (∀ b (m₁ : M₁), m₁ ∉ V_top b →
        (∀ k ∈ S b, (H.hi.collarHiHomeo.symm (m₁, 0)).1 ∉ H.hi.H3 k) ∧
        (∀ m ∈ U_mid b, H.hi.botEmb m ≠ (H.hi.collarHiHomeo.symm (m₁, 0)).1)) := by
  let K_top := fun b => step2TopZone_A5 H (S b) (K_mid b)
  let V_top := fun b => step2TopZone_A5 H (S b) (U_mid b)
  have hKtop_lf : LocallyFinite K_top := locallyFinite_step2TopZone_A5 H S hS_disj K_mid hK_lf
  refine ⟨K_top, V_top, rfl, rfl, fun b => isCompact_step2TopZone_A5 H (hS_fin b) (hK_cpt b),
    fun b => isOpen_step2TopZone_A5 H (S b) (hU_op b) (hT b)
      (fun j hj => (hInactive b j hj).mono_left (hU_sub b)),
    fun b => step2TopZone_mono_A5 H (S b) (hU_sub b), hKtop_lf, ?_,
    locallyFinite_step2_blockZoneCl_A5 H S hS_disj K_top hKtop_lf, ?_, ?_, ?_⟩
  · intro b b' hne
    exact step2TopZone_disjoint_A5 H (hS_disj hne) (hK_disj hne)
      (fun j hj => (hT b j hj).trans (hU_sub b))
      (fun j hj => (hT b' j hj).trans (hU_sub b'))
  · intro b k hk m₁ hm
    exact step2_H3_seam_mem_topZone_A5 H (S b) (U_mid b) hk m₁ hm
  · intro b x hx
    exact step2TopZone_flow_iff_A5 H (S b) (U_mid b) (hT b) ⟨x, hx⟩
  · intro b m₁ hm
    exact step2_topZone_outside_premises_A5 H (S b) (U_mid b) hm

end ZoneFamiliesA5

/-! ## Section 2: Pasting local evaluation and uniform displacement bounds -/

section PasteControlA5

variable {W_hi M_mid M₁ κ β : Type*}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [TopologicalSpace M_mid] [T2Space M_mid] [ChartedSpace Euc4 M_mid]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

private lemma blockZone_subset_cl_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    {S : β → Set κ} {K_top V_top : β → Set M₁}
    (hVsub : ∀ b, V_top b ⊆ K_top b) (b : β) :
    blockZone H S V_top b ⊆ blockZoneCl H S K_top b :=
  union_subset_union_left _ (image_mono (image_mono (prod_mono (hVsub b) Subset.rfl)))

private lemma H3_blk_subset_blockZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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

private lemma collar_blk_mem_blockZone_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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
      have hmEq : m₁' = m₁ :=
        congrArg Prod.fst ((H_blk b).hi.collarHiHomeo.symm.injective (Subtype.ext hwEq'))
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

private lemma collar_blk_mem_blockZoneCl_A5 (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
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
  · exact blockZone_subset_cl_A5 H hVsub b (collar_blk_mem_blockZone_A5 H hinact hcol_out b hV s)
  · rw [(hcol_out b m₁ hV).1 s]
    exact Or.inl ⟨_, ⟨(m₁, s), ⟨hm, trivial⟩, rfl⟩, rfl⟩

set_option maxHeartbeats 1800000 in
theorem pasteDisjointBlocksUpperHalf_5d_local_evaluation_A5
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
      unfold pasteDisjointBlocksUpperHalf_5d
      dsimp only
      split_ifs
      subst heq
      rfl
  · intro k hk
    have hnot : ¬ ∃ b, k ∈ S b := fun ⟨b, hb⟩ => hk b hb
    constructor
    · change (if h : ∃ b', k ∈ S b' then (H_blk h.choose).hi.H3 k else H.hi.H3 k) = _
      rw [dite_eq_right hnot]
    · intro q
      unfold pasteDisjointBlocksUpperHalf_5d
      dsimp only
      split_ifs
      rfl
  · intro b m s hm
    change blockPasteFun (fun b => K_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => V_top b ×ˢ (Set.univ : Set unitInterval))
      (fun b => prod_mono (hVtop_sub b) Subset.rfl)
      (fun p => (H.hi.collarHiHomeo.symm p.1).1)
      (fun b p => ((H_blk b).hi.collarHiHomeo.symm p.1).1) (m, s) = _
    have hKprod_disj : Pairwise (Disjoint on fun b => K_top b ×ˢ (Set.univ : Set unitInterval)) := by
      intro b₁ b₂ hne
      change Disjoint (K_top b₁ ×ˢ Set.univ) (K_top b₂ ×ˢ Set.univ)
      rw [Set.disjoint_left]
      rintro ⟨m', s'⟩ hm₁ hm₂
      exact Set.disjoint_left.mp (hKtop_disj hne) hm₁.1 hm₂.1
    exact blockPasteFun_apply_K (fun b => prod_mono (hVtop_sub b) Subset.rfl) hKprod_disj
      (i := b) (x := (m, s)) ⟨hm, trivial⟩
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

theorem step2_blockZoneCl_radius_bound_A5
    (H : RegularUpper3Half5D W_hi M_mid M₁ κ)
    (S : β → Set κ) (K_mid : β → Set M_mid)
    (rad : W_hi → ℝ) (center : β → ℝ) {L C : ℝ} (hC : 0 ≤ C)
    (hMid : ∀ b x, x ∈ K_mid b → |rad (H.hi.botEmb x) - center b| ≤ L)
    (hH3 : ∀ b j, j ∈ S b → ∀ q : ModelH3, |rad ((H.hi.h3Chart j).symm q).1 - center b| ≤ L)
    (hcol : ∀ (m : M₁) (s : unitInterval),
      |rad (H.hi.collarHiHomeo.symm (m, s)).1 - rad (H.hi.collarHiHomeo.symm (m, 0)).1| ≤ C) :
    ∀ b w, w ∈ blockZoneCl H S (fun b => step2TopZone_A5 H (S b) (K_mid b)) b →
      |rad w - center b| ≤ L + C := by
  have hHandle : ∀ b j, j ∈ S b → ∀ w, w ∈ H.hi.H3 j → |rad w - center b| ≤ L := by
    intro b j hj w hw
    let q := H.hi.h3Chart j ⟨w, hw⟩
    have heq : ((H.hi.h3Chart j).symm q).1 = w :=
      congrArg Subtype.val ((H.hi.h3Chart j).symm_apply_apply ⟨w, hw⟩)
    simpa only [heq] using hH3 b j hj q
  intro b w hw
  rcases hw with hw | hw
  · rcases hw with ⟨_, ⟨⟨m, s⟩, ⟨hm, _⟩, rfl⟩, rfl⟩
    have hseam : |rad (H.hi.collarHiHomeo.symm (m, 0)).1 - center b| ≤ L := by
      rcases step2_topZone_seam_cases_A5 H (S b) (K_mid b) hm with ⟨x, hx, hEq⟩ | ⟨j, hj, hmem⟩
      · rw [hEq]; exact hMid b x hx
      · exact hHandle b j hj _ hmem
    have hs := hcol m s
    rw [abs_le] at hseam hs ⊢
    constructor <;> linarith
  · rcases mem_iUnion₂.mp hw with ⟨j, hj, hw⟩
    exact (hHandle b j hj w hw).trans (le_add_of_nonneg_right hC)

set_option maxHeartbeats 1800000 in
theorem pasteDisjointBlocksUpperHalf_5d_radius_displacement_A5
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
    (∀ (m : M₁) (s : unitInterval), |rad (H'.hi.collarHiHomeo.symm (m, s)).1 -
      rad (H.hi.collarHiHomeo.symm (m, s)).1| ≤ 2 * L) := by
  dsimp only
  obtain ⟨h3_mem, h3_out, hcol_mem, hcolOut⟩ :=
    pasteDisjointBlocksUpperHalf_5d_local_evaluation_A5 H S hS_disj H_blk K_mid U_mid hKmid_cl hUmid_op hUmid_sub
      hKmid_lf hKmid_disj K_top V_top hKtop_cl hVtop_op hVtop_sub hKtop_lf hKtop_disj
      hW_lf hbot hr0 hinact hBelt_inact hT_in hcol_out hH3_top hflow_mid_top
  constructor
  · intro j q
    by_cases hex : ∃ b, j ∈ S b
    · obtain ⟨b, hb⟩ := hex
      rw [(h3_mem b j hb).2 q]
      have hNew := hWindow b (((H_blk b).hi.h3Chart j).symm q).1
        (blockZone_subset_cl_A5 H hVtop_sub b
          (H3_blk_subset_blockZone_A5 H hinact hcol_out b hb (((H_blk b).hi.h3Chart j).symm q).2))
      have hOld := hWindow b ((H.hi.h3Chart j).symm q).1
        (Or.inr (mem_iUnion₂.mpr ⟨j, hb, ((H.hi.h3Chart j).symm q).2⟩))
      rw [abs_le] at hNew hOld ⊢
      constructor <;> linarith
    · have hn : ∀ b, j ∉ S b := fun b hb => hex ⟨b, hb⟩
      rw [(h3_out j hn).2 q, sub_self, abs_zero]
      linarith
  · intro m s
    by_cases hex : ∃ b, m ∈ K_top b
    · obtain ⟨b, hb⟩ := hex
      rw [hcol_mem b m s hb]
      have hNew := hWindow b ((H_blk b).hi.collarHiHomeo.symm (m, s)).1
        (collar_blk_mem_blockZoneCl_A5 H hVtop_sub hinact hcol_out b hb s)
      have hOld := hWindow b (H.hi.collarHiHomeo.symm (m, s)).1
        (Or.inl ⟨_, ⟨(m, s), ⟨hb, trivial⟩, rfl⟩, rfl⟩)
      rw [abs_le] at hNew hOld ⊢
      constructor <;> linarith
    · have hn : ∀ b, m ∉ V_top b := fun b hb => hex ⟨b, hVtop_sub b hb⟩
      rw [hcolOut m s hn, sub_self, abs_zero]
      linarith

end PasteControlA5

/-! ## Section 3: Controlled state pasting -/

section ControlledStatePasteA5

variable {W_hi M M₁ ι κ β : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {orient : SmoothOrientation4D M} {belt : ι → AnnularCInfFramedSphere M ∅}

local notation "State" => Step2UpperBlockState W_hi M₁ κ orient belt

set_option maxHeartbeats 2200000 in
theorem exists_step2Controlled_statePaste_A5
    (A : State) (S : β → Finset κ)
    (hS : Pairwise (Disjoint on fun b => (S b : Set κ)))
    (U K : β → Set M) (hU : ∀ b, IsOpen (U b))
    (hKc : ∀ b, IsCompact (K b)) (hUK : ∀ b, U b ⊆ K b)
    (hKlf : LocallyFinite K) (hKdisj : Pairwise (Disjoint on K))
    (hT : ∀ b j, j ∈ S b → Set.range (A.H.hiTube j) ⊆ U b)
    (hInactive : ∀ b j, j ∉ S b → Disjoint (K b) (Set.range (A.H.hiTube j)))
    (B : β → State) (hLocal : ∀ b, Step2UpperBlockLocal (S b) (U b) (1 / 2) A (B b))
    (rad : W_hi → ℝ) (center : κ → ℝ) (bc : β → ℝ)
    (K₀ W D : ℝ) (hK₀ : 0 ≤ K₀) (hW : 0 ≤ W) (hD : 0 ≤ D)
    (hH3 : ∀ j (q : ModelH3), |rad ((A.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀)
    (hCol : ∀ (m : M₁) (s : unitInterval),
      |rad (A.H.hi.collarHiHomeo.symm (m, s)).1 - rad (A.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ K₀)
    (hMid : ∀ b x, x ∈ K b → |rad (A.H.hi.botEmb x) - bc b| ≤ W)
    (hGrade : ∀ b j, j ∈ S b → |center j - bc b| ≤ D) :
    ∃ C : State,
      C.H.hi.botEmb = A.H.hi.botEmb ∧ C.H.hi_r₀ = A.H.hi_r₀ ∧
      (∀ (m : M₁) (s : unitInterval), 1 / 2 ≤ s.1 →
        (C.H.hi.collarHiHomeo.symm (m, s)).1 = (A.H.hi.collarHiHomeo.symm (m, s)).1) ∧
      (∀ b j, j ∈ S b → C.att j = (B b).att j) ∧
      (∀ j, (∀ b, j ∉ S b) → C.att j = A.att j) ∧
      (∀ b i j, j ∈ S b → C.alg i j = (B b).alg i j) ∧
      (∀ i j, (∀ b, j ∉ S b) → C.alg i j = A.alg i j) ∧
      (∀ j (q : ModelH3),
        |rad ((C.H.hi.h3Chart j).symm q).1 - center j| ≤ K₀ + 4 * (W + D + 2 * K₀)) ∧
      (∀ (m : M₁) (s : unitInterval),
        |rad (C.H.hi.collarHiHomeo.symm (m, s)).1 - rad (C.H.hi.collarHiHomeo.symm (m, 0)).1|
          ≤ K₀ + 4 * (W + D + 2 * K₀)) := by
  classical
  let S' := fun b => (S b : Set κ)
  obtain ⟨Ktop, Vtop, hKt_eq, _hVt_eq, hKtc, hVto, hVt_sub, hKt_lf, hKt_disj, hWlf, hH3_top, hFlow, hOut⟩ :=
    exists_step2_compatible_topZones_A5 A.H S' K U (fun b => (S b).finite_toSet) hS hKc hU hUK
      hKlf hKdisj hT hInactive
  let Hs := fun b => (B b).H
  have hbot : ∀ b, (Hs b).hi.botEmb = A.H.hi.botEmb := fun b => (hLocal b).bot
  have hr0 : ∀ b, (Hs b).hi_r₀ = A.H.hi_r₀ := fun b => (hLocal b).r0
  have hinact := fun b j hj => (hLocal b).inactive j hj
  have hBelt := fun b j hj => (hLocal b).belt_inactive j hj
  have hTin : ∀ b j, j ∈ S' b → Set.range (A.H.hiTube j) ⊆ U b ∧ Set.range ((Hs b).hiTube j) ⊆ U b :=
    fun b j hj => ⟨hT b j hj, (hLocal b).active j hj⟩
  have hout := fun b m hm => (hLocal b).outside m (hOut b m hm).1 (hOut b m hm).2
  have hKcl := fun b => (hKc b).isClosed
  have hKtcl := fun b => (hKtc b).isClosed
  let H := pasteDisjointBlocksUpperHalf_5d A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
    Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
  have hTubeIn : ∀ b j, j ∈ S b → H.hiTube j = (B b).H.hiTube j :=
    fun b j hj => pasteDisjointBlocksUpperHalf_5d_hiTube_mem A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow b hj
  have hTubeOut : ∀ j, (∀ b, j ∉ S b) → H.hiTube j = A.H.hiTube j :=
    fun j hj => pasteDisjointBlocksUpperHalf_5d_hiTube_not_mem A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow hj
  let owner (j : κ) : State := if hex : ∃ b, j ∈ S b then B hex.choose else A
  have hownerIn (b : β) (j : κ) (hj : j ∈ S b) : owner j = B b := by
    let hex : ∃ b, j ∈ S b := ⟨b, hj⟩
    have heq : hex.choose = b := by
      by_contra hne
      exact Set.disjoint_left.mp (hS hne) hex.choose_spec hj
    simp only [owner, dif_pos hex, heq]
  have hownerOut (j : κ) (hj : ∀ b, j ∉ S b) : owner j = A := by
    simp only [owner, dif_neg (show ¬ ∃ b, j ∈ S b from fun ⟨b, hb⟩ => hj b hb)]
  have hTubeOwner (j : κ) : H.hiTube j = (owner j).H.hiTube j := by
    by_cases hex : ∃ b, j ∈ S b
    · obtain ⟨b, hb⟩ := hex
      rw [hownerIn b j hb]
      exact hTubeIn b j hb
    · have h := fun b (hb : j ∈ S b) => hex ⟨b, hb⟩
      rw [hownerOut j h]
      exact hTubeOut j h
  let C : State :=
    { H := H
      att := fun j => (owner j).att j
      scale := fun j => (owner j).scale j
      scale_pos := fun j => (owner j).scale_pos j
      scale_le := fun j => (owner j).scale_le j
      tube_eq := fun j θ v => by rw [hTubeOwner j]; exact (owner j).tube_eq j θ v
      inj := fun j => (owner j).inj j
      regular := fun j => (owner j).regular j
      finite := fun i j => (owner j).finite i j
      transverse := fun i j => (owner j).transverse i j }
  have hHigh : ∀ m (s : unitInterval), 1 / 2 ≤ s.1 →
      (H.hi.collarHiHomeo.symm (m, s)).1 = (A.H.hi.collarHiHomeo.symm (m, s)).1 := by
    intro m s hs
    exact pasteDisjointBlocksUpperHalf_5d_collarHi_high A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
      (fun b m => (hLocal b).high m s hs) m
  have hH3win : ∀ b j, j ∈ S' b → ∀ q : ModelH3,
      |rad ((A.H.hi.h3Chart j).symm q).1 - bc b| ≤ W + D + K₀ := by
    intro b j hj q
    have h₁ := hH3 j q
    have h₂ := hGrade b j hj
    rw [abs_le] at h₁ h₂ ⊢
    constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2]
  have hmidWin : ∀ b x, x ∈ K b → |rad (A.H.hi.botEmb x) - bc b| ≤ W + D + K₀ :=
    fun b x hx => (hMid b x hx).trans (by linarith)
  have hWin : ∀ b w, w ∈ blockZoneCl A.H S' Ktop b → |rad w - bc b| ≤ W + D + 2 * K₀ := by
    rw [hKt_eq]
    intro b w hw
    have h := step2_blockZoneCl_radius_bound_A5 A.H S' K rad bc hK₀ hmidWin hH3win hCol b w hw
    linarith
  obtain ⟨hShift3, hShiftC⟩ :=
    pasteDisjointBlocksUpperHalf_5d_radius_displacement_A5 A.H S' hS Hs K U hKcl hU hUK hKlf hKdisj
      Ktop Vtop hKtcl hVto hVt_sub hKt_lf hKt_disj hWlf hbot hr0 hinact hBelt hTin hout hH3_top hFlow
      rad bc (show 0 ≤ W + D + 2 * K₀ by linarith) hWin
  refine ⟨C, rfl, rfl, hHigh, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b j hj
    change (owner j).att j = _
    rw [hownerIn b j hj]
  · intro j hj
    change (owner j).att j = _
    rw [hownerOut j hj]
  · intro b i j hj
    change (owner j).alg i j = _
    rw [hownerIn b j hj]
  · intro i j hj
    change (owner j).alg i j = _
    rw [hownerOut j hj]
  · intro j q
    have hs := hShift3 j q
    change |rad ((H.hi.h3Chart j).symm q).1 - rad ((A.H.hi.h3Chart j).symm q).1| ≤ _ at hs
    have h₀ := hH3 j q
    change |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ _
    rw [abs_le] at hs h₀ ⊢
    constructor <;> linarith [hs.1, hs.2, h₀.1, h₀.2]
  · intro m s
    have hs := hShiftC m s
    have hz := hShiftC m 0
    change |rad (H.hi.collarHiHomeo.symm (m, s)).1 - rad (A.H.hi.collarHiHomeo.symm (m, s)).1| ≤ _ at hs
    change |rad (H.hi.collarHiHomeo.symm (m, 0)).1 - rad (A.H.hi.collarHiHomeo.symm (m, 0)).1| ≤ _ at hz
    have h₀ := hCol m s
    change |rad (H.hi.collarHiHomeo.symm (m, s)).1 - rad (H.hi.collarHiHomeo.symm (m, 0)).1| ≤ _
    rw [abs_le] at hs hz h₀ ⊢
    constructor <;> linarith [hs.1, hs.2, hz.1, hz.2, h₀.1, h₀.2]

end ControlledStatePasteA5

/-! ## Section 4: Proper middle-level seam radii, core bounds & separated block zones -/

section ProperRadiusA5

private theorem step2_proper_zero_slice_A5 (X : Type*) [TopologicalSpace X] :
    IsProperMap (fun x : X => (x, (0 : unitInterval))) := by
  refine Topology.IsClosedEmbedding.isProperMap ⟨isEmbedding_prodMkLeft _, ?_⟩
  have h : range (fun x : X => (x, (0 : unitInterval))) = Prod.snd ⁻¹' {0} := by
    ext y; constructor
    · rintro ⟨x, rfl⟩; rfl
    · intro hy; exact ⟨y.1, Prod.ext rfl (mem_singleton_iff.mp hy).symm⟩
  rw [h]
  exact isClosed_singleton.preimage continuous_snd

variable {P : Type} [MetricSpace P] [SecondCountableTopology P] [LocallyCompactSpace P]
  [ChartedSpace Euc4 P] [IsManifold (𝓘(ℝ, Euc4)) ∞ P]
  {U : Set P} {hU : IsOpen U} {D : CappedProperEndData U} {eU : U ≃ₜ Euc4}
  {δ : ControlRadius} {Wctrl : ProperControlMapWitness (singleEndProperHCobordismOfCapped hU D eU) δ}
  {M M₁ : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace Euc4 M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]
  {c₂ c₃ : ℕ → ℕ}
  (R : Regular23HandleCobordism5D (CappedCylinder U) P M M₁ (Σ n, Fin (c₂ n)) (Σ n, Fin (c₃ n)))

theorem step2_upperMiddleRadius_continuous_A5 :
    Continuous (regular23UpperMiddleRadius (Wctrl := Wctrl) R) :=
  continuous_subtype_val.comp (Wctrl.continuous_r.comp (continuous_subtype_val.comp R.hi.continuous_botEmb))

theorem step2_upperMiddleRadius_compact_A5 (a b : ℝ) :
    IsCompact (regular23UpperMiddleRadius (Wctrl := Wctrl) R ⁻¹' Icc a b) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have h := R.C.isClosed_upper.isClosedEmbedding_subtypeVal.isProperMap.comp
    (R.U_bot.isClosed_uCol.isClosedEmbedding_subtypeVal.isProperMap.comp
      (R.U_bot.uColHomeo.symm.isProperMap.comp (step2_proper_zero_slice_A5 M)))
  have he : (fun x : M => (R.hi.botEmb x).1) =
      (Subtype.val ∘ Subtype.val ∘ R.U_bot.uColHomeo.symm ∘ fun x : M => (x, (0 : unitInterval))) :=
    funext fun x => congrArg Subtype.val (R.hi_bot_eq x)
  have h' : IsProperMap (fun x : M => (R.hi.botEmb x).1) := he.symm ▸ h
  have hh := hW.comp h'
  have hK : IsCompact ((Subtype.val : HalfLine → ℝ) ⁻¹' Icc a b) :=
    (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  exact hh.isCompact_preimage hK

theorem step2_lowerMiddleRadius_continuous_A5 :
    Continuous (fun m : M => (Wctrl.r (R.lo.topEmb m).1).1) :=
  continuous_subtype_val.comp (Wctrl.continuous_r.comp (continuous_subtype_val.comp R.lo.continuous_topEmb))

theorem step2_lowerMiddleRadius_compact_A5 (a b : ℝ) :
    IsCompact ((fun m : M => (Wctrl.r (R.lo.topEmb m).1).1) ⁻¹' Icc a b) := by
  have hW := isProperMap_iff_tendsto_cocompact.2 ⟨Wctrl.continuous_r, Wctrl.proper_r⟩
  have h := R.C.isClosed_collar.isClosedEmbedding_subtypeVal.isProperMap.comp
    (R.C.collarHomeo.symm.isProperMap.comp (step2_proper_zero_slice_A5 M))
  have he : (fun m : M => (R.lo.topEmb m).1) =
      (Subtype.val ∘ R.C.collarHomeo.symm ∘ fun m : M => (m, (0 : unitInterval))) :=
    funext R.lo_top_eq
  have h' : IsProperMap (fun m : M => (R.lo.topEmb m).1) := he.symm ▸ h
  have hh := hW.comp h'
  have hK : IsCompact ((Subtype.val : HalfLine → ℝ) ⁻¹' Icc a b) :=
    (Topology.IsClosedEmbedding.subtypeVal isClosed_Ici).isCompact_preimage isCompact_Icc
  exact hh.isCompact_preimage hK

end ProperRadiusA5

section CoreAndSeparatedZonesA5

variable {W_hi M M₁ ι κ : Type}
  [TopologicalSpace W_hi] [T2Space W_hi]
  [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  [TopologicalSpace M₁] [T2Space M₁] [ChartedSpace Euc4 M₁]

theorem step2_annularColumn_core_eq_A5
    (orient : SmoothOrientation4D M) (belt : ι → AnnularCInfFramedSphere M ∅)
    (H : RegularUpper3Half5D W_hi M M₁ κ) (A : ι → κ → ℤ)
    (col : ∀ j, Step2AnnularColumnData orient belt (H.hiTube j) (fun i => A i j))
    (j : κ) (θ : SphereS2) :
    (col j).att.core θ = H.hiTube j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) := by
  rw [(col j).tube_eq]
  change (col j).att.framing (θ, _) = (col j).att.framing (θ, _)
  congr 1
  exact Prod.ext rfl (Subtype.ext (by simp))

theorem step2_annularColumn_core_radius_A5
    (orient : SmoothOrientation4D M) (belt : ι → AnnularCInfFramedSphere M ∅)
    (H : RegularUpper3Half5D W_hi M M₁ κ) (A : ι → κ → ℤ)
    (col : ∀ j, Step2AnnularColumnData orient belt (H.hiTube j) (fun i => A i j))
    (rad : W_hi → ℝ) (center : κ → ℝ) (K : ℝ)
    (hH3 : ∀ j (q : ModelH3), |rad ((H.hi.h3Chart j).symm q).1 - center j| ≤ K)
    (j : κ) (x : M) (hx : x ∈ range (col j).att.core) :
    |rad (H.hi.botEmb x) - center j| ≤ K := by
  obtain ⟨θ, rfl⟩ := hx
  rw [step2_annularColumn_core_eq_A5 orient belt H A col]
  rw [hiTube_eq_attach3_of_le_one H j (θ, ⟨0, mem_closedBall_self (by norm_num)⟩) (by simp),
    H.hi.botEmb_attach3]
  exact hH3 j _

theorem exists_step2_separated_block_zones_A5
    {M κ β : Type} [MetricSpace M] [ChartedSpace Euc4 M]
    [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    (r : M → ℝ) (hr : Continuous r)
    (hrcompact : ∀ a b : ℝ, IsCompact (r ⁻¹' Icc a b))
    (C L : ℝ) (hC : 0 ≤ C) (hL : 0 ≤ L) (hp : HasControlledPaths r C)
    (core : κ → Set M)
    (hcoreCompact : ∀ j, IsCompact (core j))
    (hcoreTrace : ∀ j, IsSmooth2DTrace (core j))
    (hcorePath : ∀ j, IsPathConnected (core j))
    (hcoreDisj : Pairwise (Disjoint on core))
    (hcoreLF : LocallyFinite core)
    (S : β → Finset κ) (hS : ∀ b, (S b).Nonempty)
    (center : β → ℝ)
    (hactive : ∀ b j, j ∈ S b → ∀ x ∈ core j, |r x - center b| ≤ L)
    (hsep : ∀ b b', b ≠ b' → 2 * (L + C + 2) < |center b - center b'|)
    (htend : Tendsto center cofinite atTop) :
    ∃ U K : β → Set M,
      (∀ b, IsOpen (U b)) ∧ (∀ b, IsPathConnected (U b)) ∧
      (∀ b, IsCompact (K b)) ∧ (∀ b, U b ⊆ K b) ∧
      LocallyFinite K ∧ Pairwise (Disjoint on K) ∧
      (∀ b j, j ∈ S b → core j ⊆ U b) ∧
      (∀ b j, j ∉ S b → Disjoint (K b) (core j)) ∧
      (∀ b x, x ∈ K b → |r x - center b| ≤ L + C + 2) := by
  classical
  letI : LocallyPathConnectedSpace M := ChartedSpace.locallyPathConnectedSpace Euc4 M
  have hex (b : β) : ∃ U : Set M, IsOpen U ∧ IsPathConnected U ∧
      IsCompact (closure U) ∧ (∀ j ∈ S b, core j ⊆ U) ∧
      (∀ j ∉ S b, Disjoint (closure U) (core j)) ∧
      (∀ x ∈ closure U, |r x - center b| ≤ L + C + 2) := by
    let a := center b - L - 1
    let c := center b + L + 1
    have hactive' : ∀ j ∈ S b, core j ⊆ r ⁻¹' Ioo a c := by
      intro j hj x hx
      obtain ⟨h₁, h₂⟩ := abs_le.mp (hactive b j hj x hx)
      change a < r x ∧ r x < c
      dsimp only [a, c]
      constructor <;> linarith
    obtain ⟨V, hVo, hVp, hSV, hVdisj, hVwin⟩ :=
      exists_pathConnected_openSlab_avoiding_cores_4d r hr hrcompact C a c hC hp
        core hcoreCompact hcoreTrace (fun j => (hcorePath j).nonempty)
        hcoreDisj hcoreLF (S b) (hS b) hactive'
    obtain ⟨U, hUo, hUp, hclV, hSU⟩ :=
      exists_connected_neighborhood_closure_of_finite_cores hVo hVp core (S b)
        (fun j _ => hcoreCompact j) (fun j _ => hcorePath j) hSV
    have hclwin : closure U ⊆ r ⁻¹' Icc (a - C - 1) (c + C + 1) :=
      hclV.trans (hVwin.trans (preimage_mono Ioo_subset_Icc_self))
    refine ⟨U, hUo, hUp,
      (hrcompact _ _).of_isClosed_subset isClosed_closure hclwin, hSU,
      fun j hj => (hVdisj j hj).mono_left hclV, ?_⟩
    intro x hx
    have hw := hclwin hx
    change a - C - 1 ≤ r x ∧ r x ≤ c + C + 1 at hw
    dsimp only [a, c] at hw
    exact abs_le.mpr ⟨by linarith [hw.1], by linarith [hw.2]⟩
  choose U hUo hUp hKc hSU hKdisj hwin using hex
  let K := fun b => closure (U b)
  refine ⟨U, K, hUo, hUp, hKc, fun _ => subset_closure, ?_, ?_, hSU, hKdisj, hwin⟩
  · apply locallyFinite_of_radius_window r hr K
        (fun b => center b - (L + C + 2)) (fun b => center b + (L + C + 2))
    · intro b x hx
      obtain ⟨hl, hh⟩ := abs_le.mp (hwin b x hx)
      change center b - (L + C + 2) ≤ r x ∧ r x ≤ center b + (L + C + 2)
      constructor <;> linarith
    · rw [Filter.tendsto_atTop]
      intro B
      filter_upwards [htend.eventually (eventually_ge_atTop (B + (L + C + 2)))] with b hb
      linarith
  · intro b b' hne
    apply Set.disjoint_left.mpr
    intro x hx hx'
    have hw := hwin b x hx
    have hw' := hwin b' x hx'
    have ht : |center b - center b'| ≤ 2 * (L + C + 2) := by
      rw [abs_le] at hw hw' ⊢
      constructor <;> linarith [hw.1, hw.2, hw'.1, hw'.2]
    exact (not_lt_of_ge ht) (hsep b b' hne)

theorem step2_stride_separates_A5
    (D N : ℕ) (hD : 0 < D) (hN : 0 < N)
    (W : ℝ) (hW : 2 * W < (N : ℝ))
    {b b' : ℕ} (hne : b ≠ b') (hmod : b % N = b' % N) :
    2 * W < |(D : ℝ) * (b : ℝ) - (D : ℝ) * (b' : ℝ)| := by
  have hD' : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have hq : b / N ≠ b' / N := by
    intro he
    have h₁ := Nat.mod_add_div b N
    have h₂ := Nat.mod_add_div b' N
    rw [hmod, he] at h₁
    exact hne (h₁.symm.trans h₂)
  rcases lt_or_gt_of_ne hq with hlt | hgt
  · have hle : b + N ≤ b' := by
      have h₁ := Nat.mod_add_div b N
      have h₂ := Nat.mod_add_div b' N
      have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hlt)
      rw [Nat.mul_succ] at hh
      omega
    have hle' : (b : ℝ) + (N : ℝ) ≤ (b' : ℝ) := by exact_mod_cast hle
    have hprod : (N : ℝ) ≤ (D : ℝ) * ((b' : ℝ) - b) := by
      calc (N : ℝ) ≤ (b' : ℝ) - b := by linarith
           _ ≤ (D : ℝ) * ((b' : ℝ) - b) := by nlinarith
    rw [abs_of_nonpos (by nlinarith : (D : ℝ) * b - (D : ℝ) * b' ≤ 0)]
    linarith
  · have hle : b' + N ≤ b := by
      have h₁ := Nat.mod_add_div b N
      have h₂ := Nat.mod_add_div b' N
      have hh := Nat.mul_le_mul_left N (Nat.succ_le_of_lt hgt)
      rw [Nat.mul_succ] at hh
      omega
    have hle' : (b' : ℝ) + (N : ℝ) ≤ (b : ℝ) := by exact_mod_cast hle
    have hprod : (N : ℝ) ≤ (D : ℝ) * ((b : ℝ) - b') := by
      calc (N : ℝ) ≤ (b : ℝ) - b' := by linarith
           _ ≤ (D : ℝ) * ((b : ℝ) - b') := by nlinarith
    rw [abs_of_nonneg (by nlinarith : 0 ≤ (D : ℝ) * b - (D : ℝ) * b')]
    linarith

end CoreAndSeparatedZonesA5

#print axioms exists_step2_compatible_topZones_A5
#print axioms exists_step2Controlled_statePaste_A5
#print axioms step2_upperMiddleRadius_compact_A5
#print axioms step2_lowerMiddleRadius_compact_A5
#print axioms exists_step2_separated_block_zones_A5
#print axioms step2_stride_separates_A5

end Poincare4DModern.Outer
