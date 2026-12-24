import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushOff4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 — Countable Cap Unembedding (for BKKPR Lemma 17.5)

Exports `step1_countable_unembed_caps_to_embedded_disjoint`: pushes ALL cross-cap and self-crossings
of a countable triple-free cap family simultaneously in 1 hop, shrinks each boundary to
`(b β).subDisc 0 (η β)` (`η β ∈ (0, 1/32]`), and returns **globally embedded**
(`Function.Injective (C' β).disc.framing`), **pairwise framing-disjoint** caps strictly inside
exact 1-hop rooms avoiding `Z_avoid`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Function Metric Topology
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section CapUnembed

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- **Countable Cap Unembedding (`step1_countable_unembed_caps_to_embedded_disjoint`)**:
Given a countable triple-free cap family `C : ∀ β, SmoothCap4D (b β)` inside open locally finite
rooms `V β` avoiding `K` and `Z_avoid`, simultaneously pushes ALL cross-cap and self-crossings in
1 hop, shrinks each boundary to `(b β).subDisc 0 (η β)` (`η β ∈ (0, 1/32]`), and outputs
**globally embedded** (`Function.Injective (C' β).disc.framing`), **pairwise framing-disjoint**
caps strictly inside exact 1-hop rooms avoiding `Z_avoid`! -/
theorem step1_countable_unembed_caps_to_embedded_disjoint
    {K : Set M} {B : Type}
    (b : B → FramedDiskBoundary M K) (C : ∀ β, SmoothCap4D (b β))
    (V : B → Set M) (Z_avoid : Set M)
    (hV_open : ∀ β, IsOpen (V β))
    (hV_sub : ∀ β, Set.range (C β).disc.framing ⊆ V β)
    (hV_lf : LocallyFinite V)
    (hV_K : ∀ β, Disjoint (V β) K)
    (hV_Z : ∀ β, Disjoint (V β) Z_avoid)
    (hDisj_bdy : ∀ β₁ β₂ : B, β₁ ≠ β₂ →
      Disjoint (Set.range (C β₁).disc.framing) (Set.range (b β₂).map))
    (hSelfFin : ∀ β : B, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C β).disc.core p.1 = (C β).disc.core p.2}.Finite)
    (hPairFin : ∀ β₁ β₂ : B, β₁ ≠ β₂ → {p : ClosedD2 × ClosedD2 | (C β₁).disc.core p.1 = (C β₂).disc.core p.2}.Finite)
    (hNoTriple : ∀ (β₁ β₂ β₃ : B) (x y z : ClosedD2),
      (β₁, x) ≠ (β₂, y) → (β₁, x) ≠ (β₃, z) → (β₂, y) ≠ (β₃, z) →
      (C β₁).disc.core x = (C β₂).disc.core y → (C β₁).disc.core x ≠ (C β₃).disc.core z) :
    ∃ (η : B → ℝ) (hη0 : ∀ β, 0 < η β) (hη32 : ∀ β, η β ≤ 1 / 32)
      (C' : ∀ β, SmoothCap4D ((b β).subDisc (α := 0) (by norm_num) (hη0 β) (hη32 β))),
      (∀ β, Function.Injective (C' β).disc.framing) ∧
      Pairwise (fun β₁ β₂ => Disjoint (Set.range (C' β₁).disc.framing) (Set.range (C' β₂).disc.framing)) ∧
      (∀ β, Set.range (C' β).disc.framing ⊆
        Set.range (C β).disc.framing ∪ ⋃ (γ : B) (_ : (Set.range (C β).disc.framing ∩ V γ).Nonempty), V γ) ∧
      (∀ β, ∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧
        (C' β).disc.framing '' {p : StandardHandle | r_in ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} ⊆
          (C β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2}) ∧
      (∀ β, Disjoint (Set.range (C' β).disc.framing) Z_avoid) ∧
      LocallyFinite (fun β => Set.range (C' β).disc.framing) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let Move : (B × ClosedD2) → (B × ClosedD2) → Prop := fun p q =>
    WellOrderingRel p q ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2
  have hMove_hit : ∀ p q, Move p q → p ≠ q ∧ (C p.1).disc.core p.2 = (C q.1).disc.core q.2 := fun p q hm =>
    ⟨fun h => @asymm (B × ClosedD2) WellOrderingRel _ _ _ (h ▸ hm.1) (h ▸ hm.1), hm.2⟩
  have hMove_asym : ∀ p q, Move p q → ¬Move q p := fun p q hm hq =>
    @asymm (B × ClosedD2) WellOrderingRel _ _ _ hm.1 hq.1
  obtain ⟨r_mov, Φ, L, L_cl, hMove_fin, hrmov_b, hrmov_sep, hrmov_inj, hL_prop, hLcl_pw,
    hΦ_prop, hLcl_KZ, hLcl_bdy, hLcl_other, hLcl_rest, hLcl_col, hLcl_Aloc, hΦ_disjS, hΦ_disjN⟩ :=
    step1_countable_pushOff_tubes b C V Z_avoid hV_open hV_sub hV_lf hV_K hV_Z
      hDisj_bdy hSelfFin hPairFin hNoTriple Move hMove_hit hMove_asym
  let X := {c : (B × ClosedD2) × (B × ClosedD2) // Move c.1 c.2}
  -- Step 1: Every `GuideSet β := {c : X | c.1.2.1 = β}` is finite!
  have hGuide_fin : ∀ β : B, {c : X | c.1.2.1 = β}.Finite := fun β => by
    have hHit_fin : {α : B | (V α ∩ Set.range (C β).disc.framing).Nonempty}.Finite :=
      step1_locallyFinite_finite_hits hV_lf (isCompact_range (C β).disc.framing.continuous)
    refine (hHit_fin.biUnion fun α _ => hMove_fin α).subset ?_
    intro c hc
    have hEq := (hMove_hit _ _ c.2).2
    refine mem_iUnion₂.mpr ⟨c.1.1.1, ?_, rfl⟩
    exact ⟨(C c.1.1.1).disc.core c.1.1.2,
      hV_sub c.1.1.1 ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
      ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hc]; exact hEq.symm⟩⟩
  -- Step 2: For each `β`, pick `η₀ β ∈ (0, 1/32]` so `b_sub₀ β` avoids `⋃ c ∈ GuideSet β, Φ c '' A_in c`!
  let A_in (c : X) : Set M :=
    (C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}
  have hAin_cpt : ∀ c : X, IsCompact (A_in c) := fun c =>
    ((isClosed_closedBall.preimage continuous_subtype_val).isCompact).image (C c.1.1.1).disc.core.continuous
  have hη₀_ex : ∀ β : B, ∃ (η₀ : ℝ) (hη0 : 0 < η₀) (hη32 : η₀ ≤ 1 / 32),
      ∀ c : X, c.1.2.1 = β → Disjoint (Φ c '' A_in c) (Set.range ((b β).subDisc (α := 0) (by norm_num) hη0 hη32).map) := fun β => by
    let Bad : Set M := ⋃ c ∈ {c : X | c.1.2.1 = β}, Φ c '' A_in c
    have hBad_cl : IsClosed Bad :=
      ((hGuide_fin β).isCompact_biUnion fun c _ => (hAin_cpt c).image (Φ c).toHomeomorph.continuous).isClosed
    have hBad_circ : Disjoint Bad ((b β).map '' {p : attachingRegion | (p.1.2 : Euc2) = 0}) := by
      rw [Set.disjoint_left]; rintro y hyB ⟨p, hp0, rfl⟩
      rcases mem_iUnion₂.mp hyB with ⟨c, hcβ, hyΦ⟩
      have hcore : (b β).map p = (C β).disc.core p.1.1 := by
        have h1 := (C β).disc.agrees_boundary p
        have hp_eq : p.1 = (p.1.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hp0)
        rw [← h1, hp_eq]; rfl
      rw [hcore] at hyΦ
      by_cases hSame : c.1.1.1 = c.1.2.1
      · have hdisj := hΦ_disjS c hSame
        have hnotB : (p.1.1 : Euc2) ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4) := fun hb => by
          have h1 : ‖(p.1.1 : Euc2)‖ = 1 := mem_sphere_zero_iff_norm.mp p.2
          have h2 : ‖(p.1.1 : Euc2) - (c.1.1.2 : Euc2)‖ < 3 * r_mov c / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hb
          have htri := norm_sub_norm_le (p.1.1 : Euc2) (c.1.1.2 : Euc2)
          linarith [(hrmov_b c).1, (hrmov_b c).2]
        have hmem : (C β).disc.core p.1.1 ∈ (C c.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)} := by
          rw [hcβ]; exact ⟨p.1.1, hnotB, rfl⟩
        exact Set.disjoint_left.mp hdisj hyΦ hmem
      · have hdisj := hΦ_disjN c hSame
        have hmem : (C β).disc.core p.1.1 ∈ Set.range (C c.1.2.1).disc.core := by
          rw [hcβ]; exact ⟨p.1.1, rfl⟩
        exact Set.disjoint_left.mp hdisj hyΦ hmem
    obtain ⟨η₀, hη0, hη32, hDisj⟩ := step1_exists_subDisc_zero_disjoint_compact (b β) hBad_cl hBad_circ
    exact ⟨η₀, hη0, hη32, fun c hcβ => by
      rw [Set.disjoint_left]; intro y hy1 hy2
      exact Set.disjoint_left.mp hDisj hy2 (mem_iUnion₂.mpr ⟨c, hcβ, hy1⟩)⟩
  choose η₀ hη₀0 hη₀32 hη₀_disj using hη₀_ex
  let b₀ : ∀ β, FramedDiskBoundary M K := fun β => (b β).subDisc (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  let C₀ : ∀ β, SmoothCap4D (b₀ β) := fun β => (C β).subCap (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  have hC₀_core : ∀ β u, (C₀ β).disc.core u = (C β).disc.core u := fun β u => step1_subCap_zero_core (C β) (hη₀0 β) (hη₀32 β) u
  have hC₀_rng : ∀ β, Set.range (C₀ β).disc.framing ⊆ Set.range (C β).disc.framing := fun β =>
    (C β).subCap_range_subset (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β)
  -- Step 3: Apply `step1_cap_apply_finite_tubes` to each `C₀ β`!
  have hC1_ex : ∀ β : B, ∃ C₁ : SmoothCap4D (b₀ β),
      (∀ c : X, c.1.1.1 = β → ∀ u : ClosedD2, u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2) →
        C₁.disc.core u = Φ c ((C β).disc.core u)) ∧
      (∀ u : ClosedD2, (∀ c : X, c.1.1.1 = β → u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)) →
        C₁.disc.core u = (C β).disc.core u) ∧
      Set.range C₁.disc.framing ⊆ Set.range (C β).disc.framing ∪ ⋃ c : {c : X // c.1.1.1 = β}, L_cl c.1 ∧
      (∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧ ∀ p : StandardHandle, r_in ≤ ‖(p.1 : Euc2)‖ →
        C₁.disc.framing p = (C₀ β).disc.framing p) := fun β => by
    let Sβ : Set X := {c : X | c.1.1.1 = β}
    have hSβ_fin : Sβ.Finite := hMove_fin β
    let eβ : Fin hSβ_fin.toFinset.card ≃ {c : X // c ∈ Sβ} :=
      (hSβ_fin.toFinset.equivFin.symm).trans (Equiv.subtypeEquivRight fun c => hSβ_fin.mem_toFinset)
    let m := hSβ_fin.toFinset.card
    let cs : Fin m → X := fun k => (eβ k).1
    have hcs_in : ∀ k, (cs k).1.1.1 = β := fun k => (eβ k).2
    have hcs_inj : Function.Injective cs := fun k₁ k₂ h => eβ.injective (Subtype.ext h)
    have hcore_eq : ∀ k, (C (cs k).1.1.1).disc.core = (C₀ β).disc.core := fun k => by
      have h := hcs_in k; rw [h]; ext u; exact (hC₀_core β u).symm
    obtain ⟨C₁, hC₁_in, hC₁_out, hC₁_rng, _, hC₁_collar⟩ := step1_cap_apply_finite_tubes (C₀ β) (Z_avoid := Z_avoid)
      (fun k => ((cs k).1.1.2 : Euc2)) (fun k => r_mov (cs k))
      (fun k => Φ (cs k)) (fun k => L (cs k)) (fun k => L_cl (cs k))
      (fun k => (hrmov_b (cs k)).1) (fun k => (hrmov_b (cs k)).2)
      (fun k₁ k₂ hne => hrmov_sep (cs k₁) (cs k₂) (fun h => hne (hcs_inj h)) ((hcs_in k₁).trans (hcs_in k₂).symm))
      (fun k => (hL_prop (cs k)).2.1) (fun k => (hL_prop (cs k)).2.2.1)
      (fun k => (hΦ_prop (cs k)).1) (fun k => (hΦ_prop (cs k)).2.1)
      (fun k => hLcl_KZ (cs k))
      (fun k => by have h := hLcl_col (cs k); rwa [hcore_eq k] at h)
      (fun k => by
        by_cases hSame : (cs k).1.2.1 = β
        · have hdisj := hη₀_disj β (cs k) hSame
          have hAeq : (C₀ β).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall ((cs k).1.1.2 : Euc2) (r_mov (cs k) / 2)} = A_in (cs k) := by
            dsimp [A_in]; rw [hcore_eq k]
          rwa [hAeq]
        · rw [Set.disjoint_left]; rintro _ ⟨_, ⟨u, huB, rfl⟩, rfl⟩ hB
          by_cases hL : (C₀ β).disc.core u ∈ L (cs k)
          · exact Set.disjoint_left.mp (hLcl_bdy (cs k) β (Ne.symm hSame))
              ((hL_prop (cs k)).2.2.1 ((hΦ_prop (cs k)).2.1 hL)) (Set.range_comp_subset_range _ _ hB)
          · rw [(hΦ_prop (cs k)).1 _ hL] at hB
            have huOpen : (u : Euc2) ∈ OpenD2 := mem_ball_zero_iff.mpr (by
              have htri := norm_sub_norm_le u.1 ((cs k).1.1.2 : Euc2)
              have h2 : ‖u.1 - ((cs k).1.1.2 : Euc2)‖ ≤ r_mov (cs k) / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using huB
              linarith [(hrmov_b (cs k)).1, (hrmov_b (cs k)).2])
            exact Set.disjoint_left.mp (C₀ β).open_disj_bdy ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), huOpen, rfl⟩ hB)
    refine ⟨C₁, ?_, ?_, ?_, hC₁_collar⟩
    · intro c hc u hu
      let k := eβ.symm ⟨c, hc⟩
      have hk : cs k = c := congrArg Subtype.val (eβ.apply_symm_apply ⟨c, hc⟩)
      have h := hC₁_in k u (hk.symm ▸ hu)
      simpa only [hk, hC₀_core] using h
    · intro u hu
      exact (hC₁_out u fun k => hu (cs k) (hcs_in k)).trans (hC₀_core β u)
    · refine hC₁_rng.trans (union_subset_union (hC₀_rng β) ?_)
      rintro y hy; rcases mem_iUnion.mp hy with ⟨k, hk⟩
      exact mem_iUnion.mpr ⟨⟨cs k, hcs_in k⟩, hk⟩
  choose C₁ hC₁_in hC₁_out hC₁_rng hC₁_collar using hC1_ex
  -- Step 4: Unified injectivity + pairwise disjointness of `fun (β, u) => (C₁ β).disc.core u`!
  have hC₁_glob_inj : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2),
      (C₁ β₁).disc.core u₁ = (C₁ β₂).disc.core u₂ → (β₁, u₁) = (β₂, u₂) := by
    have hcontra_fixed : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2), (β₁, u₁) ≠ (β₂, u₂) →
        (C β₁).disc.core u₁ = (C β₂).disc.core u₂ →
        (∀ c : X, c.1.1 = (β₁, u₁) → (C β₁).disc.core u₁ ∉ L c) →
        (∀ c : X, c.1.1 = (β₂, u₂) → (C β₂).disc.core u₂ ∉ L c) →
        False := fun β₁ β₂ u₁ u₂ hne hEq hnot1 hnot2 => by
      rcases @trichotomous (B × ClosedD2) WellOrderingRel _ (β₁, u₁) (β₂, u₂) with hlt | heq | hgt
      · let d : X := ⟨((β₁, u₁), (β₂, u₂)), ⟨hlt, hEq⟩⟩
        exact hnot1 d rfl (hΦ_prop d).2.2
      · exact hne heq
      · let d : X := ⟨((β₂, u₂), (β₁, u₁)), ⟨hgt, hEq.symm⟩⟩
        exact hnot2 d rfl (hΦ_prop d).2.2
    have hmixed : ∀ (β₁ β₂ : B) (u₁ u₂ : ClosedD2) (c₁ : X), c₁.1.1.1 = β₁ →
        u₁.1 ∈ Metric.closedBall (c₁.1.1.2 : Euc2) (r_mov c₁ / 2) →
        (∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)) →
        Φ c₁ ((C β₁).disc.core u₁) = (C β₂).disc.core u₂ → (β₁, u₁) = (β₂, u₂) := fun β₁ β₂ u₁ u₂ c₁ hc₁ hu₁B hu₂Out hEq => by
      by_contra hne
      have hu₁NotL : (C β₁).disc.core u₁ ∉ L c₁ := by
        intro hL
        have hyL : (C β₂).disc.core u₂ ∈ L_cl c₁ := hEq ▸ (hL_prop c₁).2.2.1 ((hΦ_prop c₁).2.1 hL)
        by_cases h12 : β₂ = β₁
        · subst h12
          by_cases hSelf : c₁.1.1.1 = c₁.1.2.1
          · by_cases hu₂_in34 : u₂.1 ∈ Metric.ball (c₁.1.1.2 : Euc2) (3 * r_mov c₁ / 4)
            · have hge : r_mov c₁ / 2 ≤ ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ := by
                have h := hu₂Out c₁ hc₁; rw [Metric.mem_ball, dist_eq_norm, not_lt] at h; exact h
              have hle : ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ := by
                have h : ‖u₂.1 - (c₁.1.1.2 : Euc2)‖ < 3 * r_mov c₁ / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using hu₂_in34
                linarith [(hrmov_b c₁).1]
              exact Set.disjoint_left.mp (hLcl_col c₁) hyL (by rw [hc₁]; exact ⟨u₂, ⟨hge, hle⟩, rfl⟩)
            · have hdisj := hΦ_disjS c₁ hSelf
              have h1 : Φ c₁ ((C β₂).disc.core u₁) ∈ Φ c₁ '' A_in c₁ := by
                refine ⟨(C β₂).disc.core u₁, ?_, rfl⟩; dsimp [A_in]; rw [hc₁]; exact ⟨u₁, hu₁B, rfl⟩
              have h2 : Φ c₁ ((C β₂).disc.core u₁) ∈ (C c₁.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c₁.1.1.2 : Euc2) (3 * r_mov c₁ / 4)} := by
                rw [← hSelf, hc₁, hEq]; exact ⟨u₂, hu₂_in34, rfl⟩
              exact Set.disjoint_left.mp hdisj h1 h2
          · exact Set.disjoint_left.mp (hLcl_rest c₁ hSelf) hyL (by rw [hc₁]; exact ⟨u₂, hu₂Out c₁ hc₁, rfl⟩)
        · by_cases hg : c₁.1.2.1 = β₂
          · have hdisj := hΦ_disjN c₁ (by rw [hc₁, hg]; exact Ne.symm h12)
            have h1 : Φ c₁ ((C β₁).disc.core u₁) ∈ Φ c₁ '' A_in c₁ := by
              refine ⟨(C β₁).disc.core u₁, ?_, rfl⟩; dsimp [A_in]; rw [hc₁]; exact ⟨u₁, hu₁B, rfl⟩
            have h2 : Φ c₁ ((C β₁).disc.core u₁) ∈ Set.range (C c₁.1.2.1).disc.core := by
              rw [hg, hEq]; exact ⟨u₂, rfl⟩
            exact Set.disjoint_left.mp hdisj h1 h2
          · exact Set.disjoint_left.mp (hLcl_other c₁ β₂ (by rw [hc₁]; exact h12) (Ne.symm hg)) hyL ⟨u₂, rfl⟩
      rw [(hΦ_prop c₁).1 _ hu₁NotL] at hEq
      refine hcontra_fixed β₁ β₂ u₁ u₂ hne hEq (fun c hc => ?_) (fun c hc => ?_)
      · by_cases hcc : c = c₁
        · subst hcc; exact hu₁NotL
        · exfalso
          have hsep := hrmov_sep c c₁ hcc ((congrArg Prod.fst hc).trans hc₁.symm)
          have h2 : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
          have huEq : (c.1.1.2 : Euc2) = u₁.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
          rw [huEq] at hsep
          linarith [(hrmov_b c).1, (hrmov_b c₁).1]
      · exfalso
        have hnotB := hu₂Out c (congrArg Prod.fst hc)
        have huEq : (c.1.1.2 : Euc2) = u₂.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
        exact hnotB (by rw [huEq]; exact Metric.mem_ball_self (half_pos (hrmov_b c).1))
    intro β₁ β₂ u₁ u₂ hEq
    by_cases h1 : ∃ c₁ : X, c₁.1.1.1 = β₁ ∧ u₁.1 ∈ Metric.closedBall (c₁.1.1.2 : Euc2) (r_mov c₁ / 2)
    · obtain ⟨c₁, hc₁, hu₁B⟩ := h1
      rw [hC₁_in β₁ c₁ hc₁ u₁ hu₁B] at hEq
      by_cases h2 : ∃ c₂ : X, c₂.1.1.1 = β₂ ∧ u₂.1 ∈ Metric.closedBall (c₂.1.1.2 : Euc2) (r_mov c₂ / 2)
      · obtain ⟨c₂, hc₂, hu₂B⟩ := h2
        rw [hC₁_in β₂ c₂ hc₂ u₂ hu₂B] at hEq
        by_cases hcEq : c₁ = c₂
        · subst hcEq
          have hβEq : β₁ = β₂ := hc₁.symm.trans hc₂
          subst hβEq
          have hcoreEq : (C β₁).disc.core u₁ = (C β₁).disc.core u₂ := (Φ c₁).injective hEq
          have huEq : u₁ = u₂ := by
            have hinj := hrmov_inj c₁
            rw [hc₁] at hinj
            exact hinj (Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₁B)
              (Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₂B) hcoreEq
          exact Prod.ext rfl huEq
        · exfalso
          have hu₁NotL : (C β₁).disc.core u₁ ∉ L c₁ := fun hL => by
            have h1L : Φ c₁ ((C β₁).disc.core u₁) ∈ L_cl c₁ := (hL_prop c₁).2.2.1 ((hΦ_prop c₁).2.1 hL)
            by_cases h2L : (C β₂).disc.core u₂ ∈ L c₂
            · exact Set.disjoint_left.mp (hLcl_pw hcEq) h1L (hEq ▸ (hL_prop c₂).2.2.1 ((hΦ_prop c₂).2.1 h2L))
            · rw [(hΦ_prop c₂).1 _ h2L] at hEq
              exact Set.disjoint_left.mp (hLcl_Aloc c₁ c₂ (Ne.symm hcEq)) h1L
                (by rw [hEq, hc₂]; exact ⟨u₂, Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₂).1]) hu₂B, rfl⟩)
          have hu₂NotL : (C β₂).disc.core u₂ ∉ L c₂ := fun hL => by
            have h2L : Φ c₂ ((C β₂).disc.core u₂) ∈ L_cl c₂ := (hL_prop c₂).2.2.1 ((hΦ_prop c₂).2.1 hL)
            rw [(hΦ_prop c₁).1 _ hu₁NotL] at hEq
            exact Set.disjoint_left.mp (hLcl_Aloc c₂ c₁ hcEq) h2L
              (by rw [← hEq, hc₁]; exact ⟨u₁, Metric.closedBall_subset_closedBall (by linarith [(hrmov_b c₁).1]) hu₁B, rfl⟩)
          rw [(hΦ_prop c₁).1 _ hu₁NotL, (hΦ_prop c₂).1 _ hu₂NotL] at hEq
          have hne_pt : (β₁, u₁) ≠ (β₂, u₂) := fun h => by
            have hβ : β₁ = β₂ := (Prod.mk.inj h).1; subst hβ
            have hu : u₁ = u₂ := (Prod.mk.inj h).2; subst hu
            have hsep := hrmov_sep c₁ c₂ hcEq (hc₁.trans hc₂.symm)
            have h1' : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
            have h2' : ‖u₁.1 - (c₂.1.1.2 : Euc2)‖ ≤ r_mov c₂ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂B
            have htri := norm_add_le ((c₁.1.1.2 : Euc2) - u₁.1) (u₁.1 - (c₂.1.1.2 : Euc2))
            rw [show (c₁.1.1.2 : Euc2) - u₁.1 + (u₁.1 - (c₂.1.1.2 : Euc2)) = (c₁.1.1.2 : Euc2) - (c₂.1.1.2 : Euc2) by abel,
              norm_sub_rev (c₁.1.1.2 : Euc2) u₁.1] at htri
            linarith [(hrmov_b c₁).1, (hrmov_b c₂).1]
          refine hcontra_fixed β₁ β₂ u₁ u₂ hne_pt hEq (fun c hc => ?_) (fun c hc => ?_)
          · by_cases hcc : c = c₁
            · subst hcc; exact hu₁NotL
            · exfalso
              have hsep := hrmov_sep c c₁ hcc ((congrArg Prod.fst hc).trans hc₁.symm)
              have h2' : ‖u₁.1 - (c₁.1.1.2 : Euc2)‖ ≤ r_mov c₁ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₁B
              have huEq : (c.1.1.2 : Euc2) = u₁.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
              rw [huEq] at hsep
              linarith [(hrmov_b c).1, (hrmov_b c₁).1]
          · by_cases hcc : c = c₂
            · subst hcc; exact hu₂NotL
            · exfalso
              have hsep := hrmov_sep c c₂ hcc ((congrArg Prod.fst hc).trans hc₂.symm)
              have h2' : ‖u₂.1 - (c₂.1.1.2 : Euc2)‖ ≤ r_mov c₂ / 2 := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu₂B
              have huEq : (c.1.1.2 : Euc2) = u₂.1 := congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc
              rw [huEq] at hsep
              linarith [(hrmov_b c).1, (hrmov_b c₂).1]
      · push Not at h2
        have hu₂Out : ∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
          fun c hc hb => h2 c hc (Metric.ball_subset_closedBall hb)
        rw [hC₁_out β₂ u₂ hu₂Out] at hEq
        exact hmixed β₁ β₂ u₁ u₂ c₁ hc₁ hu₁B hu₂Out hEq
    · push Not at h1
      have hu₁Out : ∀ c : X, c.1.1.1 = β₁ → u₁.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
        fun c hc hb => h1 c hc (Metric.ball_subset_closedBall hb)
      rw [hC₁_out β₁ u₁ hu₁Out] at hEq
      by_cases h2 : ∃ c₂ : X, c₂.1.1.1 = β₂ ∧ u₂.1 ∈ Metric.closedBall (c₂.1.1.2 : Euc2) (r_mov c₂ / 2)
      · obtain ⟨c₂, hc₂, hu₂B⟩ := h2
        rw [hC₁_in β₂ c₂ hc₂ u₂ hu₂B] at hEq
        exact (hmixed β₂ β₁ u₂ u₁ c₂ hc₂ hu₂B hu₁Out hEq.symm).symm
      · push Not at h2
        have hu₂Out : ∀ c : X, c.1.1.1 = β₂ → u₂.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2) :=
          fun c hc hb => h2 c hc (Metric.ball_subset_closedBall hb)
        rw [hC₁_out β₂ u₂ hu₂Out] at hEq
        by_contra hne
        exact hcontra_fixed β₁ β₂ u₁ u₂ hne hEq
          (fun c hc => absurd (by rw [congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc]; exact Metric.mem_closedBall_self (half_pos (hrmov_b c).1).le)
            (h1 c (congrArg Prod.fst hc)))
          (fun c hc => absurd (by rw [congrArg (fun p : B × ClosedD2 => (p.2 : Euc2)) hc]; exact Metric.mem_closedBall_self (half_pos (hrmov_b c).1).le)
            (h2 c (congrArg Prod.fst hc)))
  -- Step 5: Pairwise `(core ∪ bdy)` disjointness + local finiteness → `exists_separated_caps_of_coreBoundary_disjoint`!
  have hC₁_coreBdy_pw : Pairwise fun β₁ β₂ : B =>
      Disjoint (Set.range (C₁ β₁).disc.core ∪ Set.range (b₀ β₁).map)
        (Set.range (C₁ β₂).disc.core ∪ Set.range (b₀ β₂).map) := by
    have hcore_bdy : ∀ β₁ β₂ : B, β₁ ≠ β₂ → Disjoint (Set.range (C₁ β₁).disc.core) (Set.range (b₀ β₂).map) := by
      intro β₁ β₂ hne; rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hB
      by_cases h1 : ∃ c : X, c.1.1.1 = β₁ ∧ u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)
      · obtain ⟨c, hc₁, huB⟩ := h1
        rw [hC₁_in β₁ c hc₁ u huB] at hB
        by_cases hg : c.1.2.1 = β₂
        · exact Set.disjoint_left.mp (hη₀_disj β₂ c hg)
            ⟨(C β₁).disc.core u, by dsimp [A_in]; rw [hc₁]; exact ⟨u, huB, rfl⟩, rfl⟩ hB
        · by_cases hL : (C β₁).disc.core u ∈ L c
          · exact Set.disjoint_left.mp (hLcl_bdy c β₂ (Ne.symm hg))
              ((hL_prop c).2.2.1 ((hΦ_prop c).2.1 hL)) (Set.range_comp_subset_range _ _ hB)
          · rw [(hΦ_prop c).1 _ hL] at hB
            exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
              ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ (Set.range_comp_subset_range _ _ hB)
      · push Not at h1
        rw [hC₁_out β₁ u fun c hc hb => h1 c hc (Metric.ball_subset_closedBall hb)] at hB
        exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
          ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ (Set.range_comp_subset_range _ _ hB)
    intro β₁ β₂ hne
    refine (Disjoint.union_left ?_ ?_)
    · refine Disjoint.union_right ?_ (hcore_bdy β₁ β₂ hne)
      rw [Set.disjoint_left]; rintro _ ⟨u₁, rfl⟩ ⟨u₂, hEq⟩
      exact hne (congrArg Prod.fst (hC₁_glob_inj β₁ β₂ u₁ u₂ hEq.symm))
    · refine Disjoint.union_right (hcore_bdy β₂ β₁ hne.symm).symm ?_
      rw [Set.disjoint_left]; rintro y ⟨p, rfl⟩ hy2
      exact Set.disjoint_left.mp (hDisj_bdy β₁ β₂ hne)
        ⟨(subDiscAttachingCoord (α := 0) (by norm_num) (hη₀0 β₁) (hη₀32 β₁) p).1,
          (C β₁).disc.agrees_boundary (subDiscAttachingCoord (α := 0) (by norm_num) (hη₀0 β₁) (hη₀32 β₁) p)⟩
        (Set.range_comp_subset_range _ _ hy2)
  have hC₁_lf : LocallyFinite (fun β => Set.range (C₁ β).disc.framing) := by
    intro x
    obtain ⟨U, hUm, hUf⟩ := hV_lf x
    have hHit_fin : ∀ γ : B, {β : B | (V β ∩ Set.range (C γ).disc.framing).Nonempty}.Finite := fun γ =>
      step1_locallyFinite_finite_hits hV_lf (isCompact_range (C γ).disc.framing.continuous)
    refine ⟨U, hUm, (hUf.union (hUf.biUnion fun γ _ => hHit_fin γ)).subset ?_⟩
    intro β ⟨y, hyC, hyU⟩
    rcases hC₁_rng β hyC with h1 | h2
    · exact Or.inl ⟨y, hV_sub β h1, hyU⟩
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcβ⟩, hcL⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨c.1.2.1, ⟨y, (hL_prop c).2.2.2 hcL, hyU⟩, ?_⟩)
      have hEq := (hMove_hit _ _ c.2).2
      exact ⟨(C β).disc.core c.1.1.2,
        hV_sub β ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hcβ]; exact hEq.symm⟩⟩
  let A_cb (β : B) : Set M := Set.range (C₁ β).disc.core ∪ Set.range (b₀ β).map
  have hAcb_cpt (β : B) : IsCompact (A_cb β) :=
    (isCompact_range (C₁ β).disc.core.continuous).union (isCompact_range (b₀ β).isEmbedding.continuous)
  have hAcb_sub (β : B) : A_cb β ⊆ Set.range (C₁ β).disc.framing := by
    rintro _ (⟨u, rfl⟩ | ⟨p, rfl⟩)
    · exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    · exact ⟨p.1, (C₁ β).disc.agrees_boundary p⟩
  obtain ⟨V_sep, hVsep_o, hVsep_sub, hVsep_pw, _, _, _, _⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings
      (r := fun _ : M => (0 : HalfLine)) continuous_const
      (K := ∅) isClosed_empty A_cb hAcb_cpt (fun _ => disjoint_empty _) hC₁_coreBdy_pw
      (hC₁_lf.subset hAcb_sub) (fun _ => 1) (fun _ => zero_lt_one)
  choose C₂ hC₂_V hC₂_sub _ _ hC₂_core hC₂_col using
    fun β => (C₁ β).exists_thinning_into_open (hVsep_o β) (hVsep_sub β)
  have hC₂_pw : Pairwise (fun β₁ β₂ => Disjoint (Set.range (C₂ β₁).disc.framing) (Set.range (C₂ β₂).disc.framing)) :=
    fun β₁ β₂ hne => (hVsep_pw hne).mono ((hC₂_V β₁).trans subset_closure) ((hC₂_V β₂).trans subset_closure)
  have hC₂_lf : LocallyFinite (fun β => Set.range (C₂ β).disc.framing) := hC₁_lf.subset hC₂_sub
  -- Step 6: Restrict each `C₂ β` to globally embedded `C' β : SmoothCap4D ((b β).subDisc 0 (η β))`!
  have hC'_ex : ∀ β : B, ∃ (η : ℝ) (hη0 : 0 < η) (hη32 : η ≤ 1 / 32)
      (C' : SmoothCap4D ((b β).subDisc (α := 0) (by norm_num) hη0 hη32)),
      Function.Injective C'.disc.framing ∧
      Set.range C'.disc.framing ⊆ Set.range (C₂ β).disc.framing ∧
      (∀ p : StandardHandle, ∃ w : ClosedD2, C'.disc.framing p = (C₂ β).disc.framing (p.1, w)) := fun β => by
    have hInjCore : Function.Injective (C₂ β).disc.core := fun u₁ u₂ hEq => by
      rw [hC₂_core β u₁, hC₂_core β u₂] at hEq
      exact congrArg Prod.snd (hC₁_glob_inj β β u₁ u₂ hEq)
    obtain ⟨η, hη0, hη32, C', hInj, hSub, _, hPt⟩ :=
      step1_smoothCap_embedded_subDisc_of_core_inj (hη₀0 β) (hη₀32 β) (C₂ β) hInjCore
    exact ⟨η, hη0, hη32, C', hInj, hSub, hPt⟩
  choose η hη0 hη32 C' hC'_inj hC'_sub2 hC'_pt using hC'_ex
  have hC'_1hop : ∀ β : B, Set.range (C' β).disc.framing ⊆
      Set.range (C β).disc.framing ∪ ⋃ (γ : B) (_ : (Set.range (C β).disc.framing ∩ V γ).Nonempty), V γ := fun β y hy => by
    rcases hC₁_rng β (hC₂_sub β (hC'_sub2 β hy)) with h1 | h2
    · exact Or.inl h1
    · rcases mem_iUnion.mp h2 with ⟨⟨c, hcβ⟩, hcL⟩
      refine Or.inr (mem_iUnion₂.mpr ⟨c.1.2.1, ?_, (hL_prop c).2.2.2 hcL⟩)
      have hEq := (hMove_hit _ _ c.2).2
      exact ⟨(C β).disc.core c.1.1.2,
        ⟨(c.1.1.2, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        hV_sub c.1.2.1 ⟨(c.1.2.2, ⟨0, mem_closedBall_self zero_le_one⟩), by rw [← hcβ]; exact hEq.symm⟩⟩
  have hC'_collar : ∀ β : B, ∃ r_in : ℝ, 0 < r_in ∧ r_in < 1 ∧
      (C' β).disc.framing '' {p : StandardHandle | r_in ≤ ‖(p.1 : Euc2)‖ ∧ ‖(p.1 : Euc2)‖ < 1} ⊆
        (C β).disc.framing '' {p : StandardHandle | (p.1 : Euc2) ∈ OpenD2} := fun β => by
    obtain ⟨r₁, hr10, hr11, hC₁_eq⟩ := hC₁_collar β
    obtain ⟨r₂, hr21, hC₂_eq⟩ := hC₂_col β
    refine ⟨max r₁ r₂, lt_of_lt_of_le hr10 (le_max_left _ _), max_lt hr11 hr21, ?_⟩
    rintro _ ⟨p, ⟨hge, hlt⟩, rfl⟩
    obtain ⟨w, hEq⟩ := hC'_pt β p
    rw [hEq, hC₂_eq (p.1, w) ((le_max_right r₁ r₂).trans hge), hC₁_eq (p.1, w) ((le_max_left r₁ r₂).trans hge)]
    exact (C β).subCap_open_subset (α := 0) (by norm_num) (hη₀0 β) (hη₀32 β) ⟨(p.1, w), mem_ball_zero_iff.mpr hlt, rfl⟩
  refine ⟨η, hη0, hη32, C', hC'_inj,
    fun β₁ β₂ hne => (hC₂_pw hne).mono (hC'_sub2 β₁) (hC'_sub2 β₂),
    hC'_1hop, hC'_collar,
    fun β => by
      rw [Set.disjoint_left]; intro y hy hyZ
      rcases hC'_1hop β hy with h1 | h2
      · exact Set.disjoint_left.mp (hV_Z β) (hV_sub β h1) hyZ
      · rcases mem_iUnion₂.mp h2 with ⟨γ, _, hyγ⟩
        exact Set.disjoint_left.mp (hV_Z γ) hyγ hyZ,
    hC₂_lf.subset hC'_sub2⟩

end CapUnembed

end Poincare4DModern.Core