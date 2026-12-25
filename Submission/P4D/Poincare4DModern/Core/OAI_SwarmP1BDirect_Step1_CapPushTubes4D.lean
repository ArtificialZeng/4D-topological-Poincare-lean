import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.OAI_SwarmP1BDirect_Step1_CapPushPrep4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Pillar 1B Direct Step 1 (Part 5b): Countable Local-Sheet Push-Off Tube Engine
(`OAI_SwarmP1BDirect_Step1_CapPushTubes4D`)

Exports `step1_countable_pushOff_tubes`: pairwise-disjoint compactly-supported local-sheet
push-down tubes `(Φ c, L c, L_cl c)` for any countable locally-finite triple-free cap family.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open scoped Manifold ContDiff RealInnerProductSpace Topology BigOperators
open Poincare4DModern.DiffTop

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

section CountablePushOff

/-- Shared pairwise-disjoint local-sheet push-down tube engine for ANY countable locally-finite
triple-free cap family and asymmetric designated crossing relation `Move` (supporting BOTH
distinct-cap crossings and self-crossings!). -/
theorem step1_countable_pushOff_tubes
    {K : Set M} {I : Type}
    (b : I → FramedDiskBoundary M K) (C : ∀ i : I, SmoothCap4D (b i))
    (V : I → Set M) (Z_avoid : Set M)
    (hV_open : ∀ i, IsOpen (V i))
    (hV_sub : ∀ i, Set.range (C i).disc.framing ⊆ V i)
    (hV_lf : LocallyFinite V)
    (hV_K : ∀ i, Disjoint (V i) K)
    (hV_Z : ∀ i, Disjoint (V i) Z_avoid)
    (hDisj_bdy : ∀ i j, i ≠ j → Disjoint (Set.range (C i).disc.framing) (Set.range (b j).map))
    (hSelfFin : ∀ i, {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ (C i).disc.core p.1 = (C i).disc.core p.2}.Finite)
    (hPairFin : ∀ i j, i ≠ j → {p : ClosedD2 × ClosedD2 | (C i).disc.core p.1 = (C j).disc.core p.2}.Finite)
    (hNoTriple : ∀ i j k (x y z : ClosedD2), (i, x) ≠ (j, y) → (i, x) ≠ (k, z) → (j, y) ≠ (k, z) →
      (C i).disc.core x = (C j).disc.core y → (C i).disc.core x ≠ (C k).disc.core z)
    (Move : (I × ClosedD2) → (I × ClosedD2) → Prop)
    (hMove_hit : ∀ a d, Move a d → a ≠ d ∧ (C a.1).disc.core a.2 = (C d.1).disc.core d.2)
    (hMove_asym : ∀ a d, Move a d → ¬ Move d a) :
    let X := {c : (I × ClosedD2) × (I × ClosedD2) // Move c.1 c.2}
    ∃ (r_mov : X → ℝ) (Φ : X → SmoothDiffeo4D M) (L L_cl : X → Set M),
      (∀ i : I, {c : X | c.1.1.1 = i}.Finite) ∧
      (∀ c : X, 0 < r_mov c ∧ ‖(c.1.1.2 : Euc2)‖ + 6 * r_mov c < 1) ∧
      (∀ c₁ c₂ : X, c₁ ≠ c₂ → c₁.1.1.1 = c₂.1.1.1 →
        6 * r_mov c₁ + 6 * r_mov c₂ < ‖(c₁.1.1.2 : Euc2) - (c₂.1.1.2 : Euc2)‖) ∧
      (∀ c : X, Set.InjOn (C c.1.1.1).disc.core {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c)}) ∧
      (∀ c : X, IsOpen (L c) ∧ IsCompact (L_cl c) ∧ L c ⊆ L_cl c ∧ L_cl c ⊆ V c.1.2.1) ∧
      (Pairwise fun c₁ c₂ : X => Disjoint (L_cl c₁) (L_cl c₂)) ∧
      (∀ c : X, (∀ x ∉ L c, Φ c x = x) ∧ MapsTo (Φ c) (L c) (L c) ∧ (C c.1.1.1).disc.core c.1.1.2 ∈ L c) ∧
      (∀ c : X, Disjoint (L_cl c) (K ∪ Z_avoid)) ∧
      (∀ c : X, ∀ j : I, j ≠ c.1.2.1 → Disjoint (L_cl c) (Set.range (b j).map)) ∧
      (∀ c : X, ∀ j : I, j ≠ c.1.1.1 → j ≠ c.1.2.1 → Disjoint (L_cl c) (Set.range (C j).disc.core)) ∧
      (∀ c : X, c.1.1.1 ≠ c.1.2.1 →
        Disjoint (L_cl c) ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)})) ∧
      (∀ c : X, Disjoint (L_cl c) ((C c.1.1.1).disc.core ''
        {u : ClosedD2 | r_mov c / 2 ≤ ‖u.1 - (c.1.1.2 : Euc2)‖ ∧ ‖u.1 - (c.1.1.2 : Euc2)‖ ≤ r_mov c})) ∧
      (∀ c d : X, d ≠ c →
        Disjoint (L_cl c) ((C d.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (d.1.1.2 : Euc2) (r_mov d)})) ∧
      (∀ c : X, c.1.1.1 = c.1.2.1 →
        Disjoint (Φ c '' ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}))
          ((C c.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)})) ∧
      (∀ c : X, c.1.1.1 ≠ c.1.2.1 →
        Disjoint (Φ c '' ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}))
          (Set.range (C c.1.2.1).disc.core)) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
    ((isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact)
  let X := {c : (I × ClosedD2) × (I × ClosedD2) // Move c.1 c.2}
  have hHit_int : ∀ c : X, ‖(c.1.1.2 : Euc2)‖ < 1 ∧ ‖(c.1.2.2 : Euc2)‖ < 1 := fun c => by
    obtain ⟨hne, hEq⟩ := hMove_hit c.1.1 c.1.2 c.2
    have hlt : ∀ (i₁ i₂ : I) (u₁ u₂ : ClosedD2), (i₁, u₁) ≠ (i₂, u₂) →
        (C i₁).disc.core u₁ = (C i₂).disc.core u₂ → ‖(u₁ : Euc2)‖ < 1 := fun i₁ i₂ u₁ u₂ hne' hEq' => by
      refine lt_of_le_of_ne (mem_closedBall_zero_iff.mp u₁.2) fun h1 => ?_
      let pa : attachingRegion := ⟨(u₁, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr h1⟩
      have hb1 : (C i₁).disc.core u₁ = (b i₁).map pa := (C i₁).disc.agrees_boundary pa
      by_cases hi : i₁ = i₂
      · subst hi
        have huEq := (C i₁).zeroSheetPush_boundary_unique h1 u₂.2
          (by rw [(C i₁).zeroSheetPush_eq_core u₁, (C i₁).zeroSheetPush_eq_core u₂]; exact hEq')
        exact hne' (Prod.ext rfl (Subtype.ext huEq.symm))
      · exact Set.disjoint_left.mp (hDisj_bdy i₂ i₁ (Ne.symm hi))
          ⟨(u₂, ⟨0, mem_closedBall_self zero_le_one⟩), hEq'.symm.trans hb1⟩ ⟨pa, rfl⟩
    exact ⟨hlt c.1.1.1 c.1.2.1 c.1.1.2 c.1.2.2 hne hEq, hlt c.1.2.1 c.1.1.1 c.1.2.2 c.1.1.2 hne.symm hEq.symm⟩
  have hHitV_fin : ∀ i : I, {j : I | (Set.range (C i).disc.framing ∩ V j).Nonempty}.Finite := fun i =>
    (step1_locallyFinite_finite_hits hV_lf (isCompact_range (C i).disc.framing.continuous)).subset
      fun j ⟨x, hx1, hx2⟩ => ⟨x, hx2, hx1⟩
  have hCap_hits_fin : ∀ i : I, {j : I | ∃ u v : ClosedD2, (i, u) ≠ (j, v) ∧ (C i).disc.core u = (C j).disc.core v}.Finite := fun i =>
    (hHitV_fin i).subset fun j ⟨u, v, _, hEq⟩ =>
      ⟨(C i).disc.core u, ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩,
        hV_sub j ⟨(v, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩⟩
  let AllCross (i : I) : Set ClosedD2 :=
    {u : ClosedD2 | ∃ j : I, ∃ v : ClosedD2, (i, u) ≠ (j, v) ∧ (C i).disc.core u = (C j).disc.core v}
  have hAllCross_fin : ∀ i : I, (AllCross i).Finite := fun i => by
    have hEq : AllCross i = ⋃ j ∈ {j : I | ∃ u v : ClosedD2, (i, u) ≠ (j, v) ∧ (C i).disc.core u = (C j).disc.core v},
        {u : ClosedD2 | ∃ v : ClosedD2, (i, u) ≠ (j, v) ∧ (C i).disc.core u = (C j).disc.core v} := by
      ext u; simp only [AllCross, mem_iUnion, mem_ofPred_eq]
      exact ⟨fun ⟨j, v, hne, hEq'⟩ => ⟨j, ⟨u, v, hne, hEq'⟩, v, hne, hEq'⟩, fun ⟨j, _, v, hne, hEq'⟩ => ⟨j, v, hne, hEq'⟩⟩
    rw [hEq]; refine (hCap_hits_fin i).biUnion fun j _ => ?_
    by_cases hij : i = j
    · subst hij
      refine ((hSelfFin i).image Prod.fst).subset ?_
      rintro u ⟨v, hne, hEq'⟩; exact ⟨(u, v), ⟨fun h => hne (Prod.ext rfl h), hEq'⟩, rfl⟩
    · refine ((hPairFin i j hij).image Prod.fst).subset ?_
      rintro u ⟨v, _, hEq'⟩; exact ⟨(u, v), hEq', rfl⟩
  let GuideSet (i : I) : Set X := {c : X | c.1.2.1 = i}
  let MoveSet (i : I) : Set X := {c : X | c.1.1.1 = i}
  have hGuide_inj : ∀ i : I, Set.InjOn (fun c : X => c.1.2.2) (GuideSet i) := fun i c₁ hc₁ c₂ hc₂ hEq => by
    apply Subtype.ext; refine Prod.ext ?_ (Prod.ext (hc₁.trans hc₂.symm) hEq)
    have h2eq : c₁.1.2 = c₂.1.2 := Prod.ext (hc₁.trans hc₂.symm) hEq
    by_contra hne
    have h1 := hMove_hit _ _ c₁.2; have h2 := hMove_hit _ _ c₂.2; rw [← h2eq] at h2
    exact hNoTriple c₁.1.2.1 c₁.1.1.1 c₂.1.1.1 c₁.1.2.2 c₁.1.1.2 c₂.1.1.2 h1.1.symm h2.1.symm hne h1.2.symm h2.2.symm
  have hMove_inj : ∀ i : I, Set.InjOn (fun c : X => c.1.1.2) (MoveSet i) := fun i c₁ hc₁ c₂ hc₂ hEq => by
    apply Subtype.ext; refine Prod.ext (Prod.ext (hc₁.trans hc₂.symm) hEq) ?_
    have h1eq : c₁.1.1 = c₂.1.1 := Prod.ext (hc₁.trans hc₂.symm) hEq
    by_contra hne
    have h1 := hMove_hit _ _ c₁.2; have h2 := hMove_hit _ _ c₂.2; rw [← h1eq] at h2
    exact hNoTriple c₁.1.1.1 c₁.1.2.1 c₂.1.2.1 c₁.1.1.2 c₁.1.2.2 c₂.1.2.2 h1.1 h2.1 hne h1.2 h2.2
  have hGuide_fin : ∀ i : I, (GuideSet i).Finite := fun i =>
    Set.Finite.of_finite_image ((hAllCross_fin i).subset fun _ ⟨c, hc, hEq⟩ => by
      subst hEq; obtain ⟨hne, hCeq⟩ := hMove_hit _ _ c.2
      exact ⟨c.1.1.1, c.1.1.2, by rw [← hc]; exact hne.symm, by rw [← hc]; exact hCeq.symm⟩) (hGuide_inj i)
  have hMove_fin : ∀ i : I, (MoveSet i).Finite := fun i =>
    Set.Finite.of_finite_image ((hAllCross_fin i).subset fun _ ⟨c, hc, hEq⟩ => by
      subst hEq; obtain ⟨hne, hCeq⟩ := hMove_hit _ _ c.2
      exact ⟨c.1.2.1, c.1.2.2, by rw [← hc]; exact hne, by rw [← hc]; exact hCeq⟩) (hMove_inj i)
  -- Step 1: On each guide cap `i : I`, route pairwise-disjoint exit arcs avoiding all non-guide crossings!
  have hArcs_i : ∀ i : I, ∃ (γ : GuideSet i → ℝ → Euc2) (t_bdy : GuideSet i → ℝ),
      (∀ c, ContDiff ℝ ∞ (γ c)) ∧ (∀ c, Function.Injective (γ c)) ∧ (∀ c t, deriv (γ c) t ≠ 0) ∧
      (∀ c, γ c 0 = (c.1.1.2.2 : Euc2)) ∧ (∀ c, 0 < t_bdy c ∧ t_bdy c < 1) ∧
      (∀ c, ∀ t ∈ Set.Icc (0 : ℝ) (t_bdy c), ‖γ c t‖ ≤ 1) ∧
      (∀ c, ∀ δ > 0, ∃ t_ex ∈ Set.Ioo (t_bdy c) (min 1 (t_bdy c + δ)), 1 < ‖γ c t_ex‖) ∧
      (Pairwise fun c₁ c₂ => Disjoint (γ c₁ '' Set.Icc (0 : ℝ) 1) (γ c₂ '' Set.Icc (0 : ℝ) 1)) ∧
      (∀ c, Disjoint (γ c '' Set.Icc (0 : ℝ) 1)
        (Subtype.val '' (AllCross i \ Set.range (fun d : GuideSet i => d.1.1.2.2)))) := fun i => by
    let _ : Fintype (GuideSet i) := (hGuide_fin i).fintype
    let eqv := Fintype.equivFin (GuideSet i)
    let m := Fintype.card (GuideSet i)
    let a : Fin m → Euc2 := fun k => ((eqv.symm k).1.1.2.2 : Euc2)
    let Bad : Set Euc2 := Subtype.val '' (AllCross i \ Set.range (fun d : GuideSet i => d.1.1.2.2))
    have hBad_fin : Bad.Finite := ((hAllCross_fin i).subset sdiff_subset).image _
    have ha_open : ∀ k, ‖a k‖ < 1 := fun k => (hHit_int (eqv.symm k).1).2
    have ha_inj : Function.Injective a := fun k₁ k₂ hEq =>
      eqv.symm.injective (Subtype.ext (hGuide_inj i (eqv.symm k₁).2 (eqv.symm k₂).2 (Subtype.ext hEq)))
    have ha_bad : ∀ k, a k ∉ Bad := fun k ⟨u, hu, hEq⟩ => hu.2 ⟨eqv.symm k, Subtype.ext hEq.symm⟩
    obtain ⟨γ0, tb0, h1, h2, h3, h4, h5, h6, h7, h8, h9⟩ :=
      step1_exists_disjoint_exit_arcs_D2 m a hBad_fin ha_open ha_inj ha_bad
    refine ⟨fun c => γ0 (eqv c), fun c => tb0 (eqv c), fun c => h1 _, fun c => h2 _, fun c => h3 _,
      fun c => by simpa [a] using h4 (eqv c), fun c => h5 _, fun c => h6 _, fun c => h7 _,
      fun c₁ c₂ hne => h8 fun h => hne (eqv.injective h), fun c => h9 _⟩
  choose γ_i tb_i hγ_cd hγ_inj hγ_imm hγ_0 htb_01 htb_le htb_ex hγ_pw hγ_bad using hArcs_i
  let γ (c : X) : ℝ → Euc2 := γ_i c.1.2.1 ⟨c, rfl⟩
  let tb (c : X) : ℝ := tb_i c.1.2.1 ⟨c, rfl⟩
  let Γ (c : X) : Set M := (C c.1.2.1).zeroSheetPush '' (γ c '' Set.Icc (0 : ℝ) (tb c))
  have hΓ_cpt : ∀ c : X, IsCompact (Γ c) := fun c =>
    (isCompact_Icc.image (hγ_cd _ _).continuous).image
      ((C c.1.2.1).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
  have hΓ_sub_V : ∀ c : X, Γ c ⊆ V c.1.2.1 := fun c => by
    rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
    let u : ClosedD2 := ⟨γ c t, mem_closedBall_zero_iff.mpr (htb_le _ _ t ht)⟩
    rw [(C c.1.2.1).zeroSheetPush_eq_core u]; exact hV_sub c.1.2.1 ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  have hΓ_unique : ∀ (c : X) (t : ℝ), t ∈ Set.Icc (0 : ℝ) (tb c) →
      ∀ (j : I) (v : ClosedD2), (C c.1.2.1).zeroSheetPush (γ c t) = (C j).disc.core v →
        (j = c.1.2.1 ∧ v.1 = γ c t) ∨ (t = 0 ∧ (j, v) = c.1.1) := fun c t ht j v hEq => by
    let u : ClosedD2 := ⟨γ c t, mem_closedBall_zero_iff.mpr (htb_le _ _ t ht)⟩
    have huEq : (C c.1.2.1).disc.core u = (C j).disc.core v := ((C c.1.2.1).zeroSheetPush_eq_core u).symm.trans hEq
    by_cases hSame : (c.1.2.1, u) = (j, v)
    · left; exact ⟨(Prod.mk.inj hSame).1.symm, congrArg Subtype.val (Prod.mk.inj hSame).2.symm⟩
    · right
      have hu_all : u ∈ AllCross c.1.2.1 := ⟨j, v, hSame, huEq⟩
      have hu_in_guide : u ∈ Set.range (fun d : GuideSet c.1.2.1 => d.1.1.2.2) := by
        by_contra hnot
        exact Set.disjoint_left.mp (hγ_bad c.1.2.1 ⟨c, rfl⟩)
          ⟨t, ⟨ht.1, ht.2.trans (htb_01 _ _).2.le⟩, rfl⟩ ⟨u, ⟨hu_all, hnot⟩, rfl⟩
      rcases hu_in_guide with ⟨d, hd⟩
      have hd_eq : d = ⟨c, rfl⟩ := by
        by_contra hne
        have h1 : γ c t ∈ γ_i c.1.2.1 ⟨c, rfl⟩ '' Set.Icc (0 : ℝ) 1 := ⟨t, ⟨ht.1, ht.2.trans (htb_01 _ _).2.le⟩, rfl⟩
        have h2 : γ c t ∈ γ_i c.1.2.1 d '' Set.Icc (0 : ℝ) 1 :=
          ⟨0, ⟨le_rfl, zero_le_one⟩, (hγ_0 c.1.2.1 d).trans (congrArg Subtype.val hd)⟩
        exact Set.disjoint_left.mp (hγ_pw c.1.2.1 hne) h2 h1
      subst hd_eq
      have ht0 : t = 0 := hγ_inj c.1.2.1 ⟨c, rfl⟩ ((congrArg Subtype.val hd).symm.trans (hγ_0 c.1.2.1 ⟨c, rfl⟩).symm)
      refine ⟨ht0, ?_⟩
      by_contra hne_mov
      have h1 := hMove_hit _ _ c.2
      have hu_eq2 : u = c.1.2.2 := Subtype.ext (by change γ c t = c.1.2.2.1; rw [ht0]; exact hγ_0 c.1.2.1 ⟨c, rfl⟩)
      rw [hu_eq2] at huEq hSame
      exact hNoTriple c.1.2.1 c.1.1.1 j c.1.2.2 c.1.1.2 v h1.1.symm hSame (Ne.symm hne_mov) h1.2.symm huEq
  have hγ_cast : ∀ (i : I) (c : X) (h : c.1.2.1 = i), γ_i i ⟨c, h⟩ = γ c := by
    intro i c h; subst h; rfl
  have hΓ_pw : Pairwise fun c₁ c₂ : X => Disjoint (Γ c₁) (Γ c₂) := fun c₁ c₂ hne => by
    dsimp only; rw [Set.disjoint_left]; rintro y ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩ ⟨_, ⟨t₂, ht₂, rfl⟩, hEq⟩
    let u₂ : ClosedD2 := ⟨γ c₂ t₂, mem_closedBall_zero_iff.mpr (htb_le _ _ t₂ ht₂)⟩
    have hEq' : (C c₁.1.2.1).zeroSheetPush (γ c₁ t₁) = (C c₂.1.2.1).disc.core u₂ :=
      hEq.symm.trans ((C c₂.1.2.1).zeroSheetPush_eq_core u₂)
    rcases hΓ_unique c₁ t₁ ht₁ c₂.1.2.1 u₂ hEq' with ⟨hi, hu⟩ | ⟨ht₁0, hmEq⟩
    · have h12 : c₁.1.2.1 = c₂.1.2.1 := hi.symm
      have hne_sub : (⟨c₁, h12⟩ : GuideSet c₂.1.2.1) ≠ ⟨c₂, rfl⟩ := fun h => hne (congrArg Subtype.val h)
      have h1 : γ c₂ t₂ ∈ γ_i c₂.1.2.1 ⟨c₁, h12⟩ '' Set.Icc (0 : ℝ) 1 :=
        ⟨t₁, ⟨ht₁.1, ht₁.2.trans (htb_01 _ _).2.le⟩, (congrFun (hγ_cast _ _ h12) t₁).trans hu.symm⟩
      have h2 : γ c₂ t₂ ∈ γ_i c₂.1.2.1 ⟨c₂, rfl⟩ '' Set.Icc (0 : ℝ) 1 :=
        ⟨t₂, ⟨ht₂.1, ht₂.2.trans (htb_01 _ _).2.le⟩, rfl⟩
      exact Set.disjoint_left.mp (hγ_pw c₂.1.2.1 hne_sub) h1 h2
    · let u₁ : ClosedD2 := ⟨γ c₁ t₁, mem_closedBall_zero_iff.mpr (htb_le _ _ t₁ ht₁)⟩
      have h2 := hΓ_unique c₂ t₂ ht₂ c₁.1.2.1 u₁ (hEq.trans ((C c₁.1.2.1).zeroSheetPush_eq_core u₁))
      rcases h2 with ⟨hi, hu⟩ | ⟨ht₂0, hmEq2⟩
      · have h12 : c₁.1.2.1 = c₂.1.2.1 := hi
        have hne_sub : (⟨c₁, h12⟩ : GuideSet c₂.1.2.1) ≠ ⟨c₂, rfl⟩ := fun h => hne (congrArg Subtype.val h)
        have h1 : γ c₁ t₁ ∈ γ_i c₂.1.2.1 ⟨c₁, h12⟩ '' Set.Icc (0 : ℝ) 1 :=
          ⟨t₁, ⟨ht₁.1, ht₁.2.trans (htb_01 _ _).2.le⟩, congrFun (hγ_cast _ _ h12) t₁⟩
        have h2' : γ c₁ t₁ ∈ γ_i c₂.1.2.1 ⟨c₂, rfl⟩ '' Set.Icc (0 : ℝ) 1 :=
          ⟨t₂, ⟨ht₂.1, ht₂.2.trans (htb_01 _ _).2.le⟩, hu.symm⟩
        exact Set.disjoint_left.mp (hγ_pw c₂.1.2.1 hne_sub) h1 h2'
      · have hc₂_g : (c₂.1.2.1, u₂) = c₂.1.2 := Prod.ext rfl (Subtype.ext (by change γ c₂ t₂ = c₂.1.2.2.1; rw [ht₂0]; exact hγ_0 _ _))
        have hc₁_g : (c₁.1.2.1, ⟨γ c₁ t₁, mem_closedBall_zero_iff.mpr (htb_le _ _ t₁ ht₁)⟩) = c₁.1.2 :=
          Prod.ext rfl (Subtype.ext (by change γ c₁ t₁ = c₁.1.2.2.1; rw [ht₁0]; exact hγ_0 _ _))
        exact hMove_asym c₁.1.1 c₁.1.2 c₁.2 (by rw [hc₁_g.symm.trans hmEq2, ← hc₂_g.symm.trans hmEq]; exact c₂.2)
  have hΓ_lf : LocallyFinite Γ := by
    intro x; obtain ⟨U, hU_mem, hU_fin⟩ := hV_lf x
    refine ⟨U, hU_mem, (hU_fin.biUnion fun i _ => hGuide_fin i).subset ?_⟩
    intro c ⟨y, hyΓ, hyU⟩; exact mem_biUnion ⟨y, hΓ_sub_V c hyΓ, hyU⟩ rfl
  -- Step 2: Choose moving balls `closedBall (c.1.1.2.1) (r_mov c)` avoiding all other crossings, all other `Γ d`, and own `γ c '' [0, tb c]`!
  have hr_mov_ex : ∀ c : X, ∃ r_m > 0,
      ‖(c.1.1.2 : Euc2)‖ + 6 * r_m < 1 ∧
      (∀ d : X, d ≠ c → d.1.1.1 = c.1.1.1 → 6 * r_m < ‖(c.1.1.2 : Euc2) - (d.1.1.2 : Euc2)‖ / 2) ∧
      Set.InjOn (C c.1.1.1).disc.core {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) r_m} ∧
      (∀ u : ClosedD2, u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) r_m → u ≠ c.1.1.2 → u ∉ AllCross c.1.1.1) ∧
      (∀ d : X, d ≠ c → Disjoint ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) r_m}) (Γ d)) ∧
      (c.1.1.1 = c.1.2.1 → Disjoint (Metric.closedBall (c.1.1.2 : Euc2) r_m) (γ c '' Set.Icc (0 : ℝ) (tb c))) := fun c => by
    let i := c.1.1.1
    let u₀ := c.1.1.2
    have hu₀_lt : ‖(u₀ : Euc2)‖ < 1 := (hHit_int c).1
    obtain ⟨U_inj, hUinj_mem, hUinj⟩ := (C i).disc.locally_injective (u₀, ⟨0, mem_closedBall_self zero_le_one⟩)
    have hUinj_2 : {u : ClosedD2 | (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_inj} ∈ 𝓝 u₀ :=
      (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds hUinj_mem
    obtain ⟨r₁, hr₁0, hr₁_sub⟩ := Metric.mem_nhds_iff.mp hUinj_2
    let OtherΓ : Set M := ⋃ d : {d : X // d ≠ c}, Γ d.1
    have hOtherΓ_cl : IsClosed OtherΓ :=
      (hΓ_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun d => (hΓ_cpt d.1).isClosed
    have hp_not_otherΓ : (C i).disc.core u₀ ∉ OtherΓ := by
      intro hmem; rcases mem_iUnion.mp hmem with ⟨⟨d, hdc⟩, hd⟩
      have hp_mem_Γc : (C i).disc.core u₀ ∈ Γ c :=
        ⟨(c.1.2.2 : Euc2), ⟨0, ⟨le_rfl, (htb_01 _ _).1.le⟩, hγ_0 _ _⟩,
          ((C c.1.2.1).zeroSheetPush_eq_core c.1.2.2).trans (hMove_hit _ _ c.2).2.symm⟩
      exact Set.disjoint_left.mp (hΓ_pw hdc) hd hp_mem_Γc
    have hOtherCr_cl : IsClosed (Subtype.val '' (AllCross i \ {u₀})) :=
      ((hAllCross_fin i).subset sdiff_subset).image _ |>.isClosed
    let OwnArc : Set Euc2 := if c.1.1.1 = c.1.2.1 then γ c '' Set.Icc (0 : ℝ) (tb c) else ∅
    have hOwnArc_cl : IsClosed OwnArc := by
      dsimp [OwnArc]; split_ifs
      · exact (isCompact_Icc.image (hγ_cd _ _).continuous).isClosed
      · exact isClosed_empty
    have hu₀_not_own : u₀.1 ∉ OwnArc := by
      dsimp [OwnArc]; split_ifs with hSame
      · rintro ⟨t, ht, hEq⟩
        have hMove_c := hMove_hit _ _ c.2
        have hnot_g : u₀ ∉ Set.range (fun d : GuideSet c.1.2.1 => d.1.1.2.2) := by
          rintro ⟨d, hd⟩
          have hd_eq : d.1.1.2 = c.1.1 := Prod.ext (d.2.trans hSame.symm) hd
          have hd_hit := hMove_hit _ _ d.1.2
          rw [hd_eq] at hd_hit
          by_cases h12 : d.1.1.1 = c.1.2
          · exact hMove_asym c.1.1 c.1.2 c.2 (by rw [← h12, ← hd_eq]; exact d.1.2)
          · exact hNoTriple c.1.1.1 c.1.2.1 d.1.1.1.1 c.1.1.2 c.1.2.2 d.1.1.1.2 hMove_c.1 hd_hit.1.symm
              (Ne.symm h12) hMove_c.2 hd_hit.2.symm
        have hu₀_all : (⟨u₀.1, u₀.2⟩ : ClosedD2) ∈ AllCross c.1.2.1 := by
          refine ⟨c.1.2.1, c.1.2.2, ?_, ?_⟩
          · intro h; exact hMove_c.1 (Prod.ext hSame (Prod.mk.inj h).2)
          · have hEqL : (C c.1.2.1).disc.core u₀ = (C c.1.1.1).disc.core c.1.1.2 := by rw [hSame]
            exact hEqL.trans hMove_c.2
        exact Set.disjoint_left.mp (hγ_bad c.1.2.1 ⟨c, rfl⟩)
          ⟨t, ⟨ht.1, ht.2.trans (htb_01 _ _).2.le⟩, rfl⟩ ⟨u₀, ⟨hu₀_all, hnot_g⟩, hEq.symm⟩
      · exact notMem_empty _
    have hO_open : IsOpen ((C i).zeroSheetPush ⁻¹' OtherΓᶜ ∩ (Subtype.val '' (AllCross i \ {u₀}))ᶜ ∩ OwnArcᶜ) :=
      ((hOtherΓ_cl.isOpen_compl.preimage
        ((C i).disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))).inter
        hOtherCr_cl.isOpen_compl).inter hOwnArc_cl.isOpen_compl
    have hu₀_O : u₀.1 ∈ (C i).zeroSheetPush ⁻¹' OtherΓᶜ ∩ (Subtype.val '' (AllCross i \ {u₀}))ᶜ ∩ OwnArcᶜ :=
      ⟨⟨by change (C i).zeroSheetPush u₀.1 ∉ OtherΓ; rw [(C i).zeroSheetPush_eq_core u₀]; exact hp_not_otherΓ,
        fun ⟨v, hv, hEq⟩ => hv.2 (Subtype.ext hEq)⟩, hu₀_not_own⟩
    obtain ⟨r₂, hr₂0, hr₂_sub⟩ := Metric.isOpen_iff.mp hO_open u₀.1 hu₀_O
    let r_m : ℝ := min (min ((1 - ‖(u₀ : Euc2)‖) / 12) (r₁ / 2)) (r₂ / 2)
    have hrm_pos : 0 < r_m := lt_min (lt_min (by linarith) (half_pos hr₁0)) (half_pos hr₂0)
    have hrm_r1 : r_m < r₁ := (min_le_left _ _).trans_lt ((min_le_right _ _).trans_lt (by linarith))
    have hrm_r2 : r_m < r₂ := (min_le_right _ _).trans_lt (by linarith)
    have hrm_12 : r_m ≤ (1 - ‖(u₀ : Euc2)‖) / 12 := (min_le_left _ _).trans (min_le_left _ _)
    let r_sep_set : Set ℝ := (fun d : X => ‖(u₀ : Euc2) - (d.1.1.2 : Euc2)‖ / 24) '' (MoveSet i \ {c})
    have hrsep_fin : r_sep_set.Finite := ((hMove_fin i).subset sdiff_subset).image _
    have hsep_ex : ∃ r_s > 0, r_s ≤ r_m ∧ ∀ d : X, d ≠ c → d.1.1.1 = i → 6 * r_s < ‖(u₀ : Euc2) - (d.1.1.2 : Euc2)‖ / 2 := by
      by_cases hE : r_sep_set = ∅
      · refine ⟨r_m, hrm_pos, le_rfl, fun d hdc hdi => by
          have hmem : ‖(u₀ : Euc2) - (d.1.1.2 : Euc2)‖ / 24 ∈ r_sep_set := ⟨d, ⟨hdi, hdc⟩, rfl⟩
          rw [hE] at hmem; exact False.elim (notMem_empty _ hmem)⟩
      · let S := hrsep_fin.toFinset
        obtain ⟨r₀, hr₀_S, hr₀_min⟩ := S.exists_min_image id (by simpa [S] using Set.nonempty_iff_ne_empty.mpr hE)
        have hr₀_mem : r₀ ∈ r_sep_set := hrsep_fin.mem_toFinset.mp hr₀_S
        rcases hr₀_mem with ⟨d₀, ⟨hd₀i, hd₀c⟩, rfl⟩
        have hd₀_ne : (u₀ : Euc2) ≠ (d₀.1.1.2 : Euc2) := fun hEq => hd₀c (hMove_inj i hd₀i rfl (Subtype.ext hEq.symm))
        have hr₀_pos : 0 < ‖(u₀ : Euc2) - (d₀.1.1.2 : Euc2)‖ / 24 :=
          div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd₀_ne)) (by norm_num)
        refine ⟨min r_m (‖(u₀ : Euc2) - (d₀.1.1.2 : Euc2)‖ / 24), lt_min hrm_pos hr₀_pos, min_le_left _ _, fun d hdc hdi => ?_⟩
        have hle : ‖(u₀ : Euc2) - (d₀.1.1.2 : Euc2)‖ / 24 ≤ ‖(u₀ : Euc2) - (d.1.1.2 : Euc2)‖ / 24 :=
          hr₀_min _ (hrsep_fin.mem_toFinset.mpr ⟨d, ⟨hdi, hdc⟩, rfl⟩)
        have hmin : min r_m (‖(u₀ : Euc2) - (d₀.1.1.2 : Euc2)‖ / 24) ≤ ‖(u₀ : Euc2) - (d₀.1.1.2 : Euc2)‖ / 24 := min_le_right _ _
        linarith
    obtain ⟨r_s, hrs_pos, hrs_le, hrs_sep⟩ := hsep_ex
    refine ⟨r_s, hrs_pos, by linarith, hrs_sep, ?_, ?_, ?_, ?_⟩
    · intro u₁ hu₁ u₂ hu₂ hEq
      have h1 : (u₁, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_inj :=
        hr₁_sub (show dist u₁ u₀ < r₁ from (Metric.mem_closedBall.mp hu₁).trans_lt (hrs_le.trans_lt hrm_r1))
      have h2 : (u₂, ⟨0, mem_closedBall_self zero_le_one⟩) ∈ U_inj :=
        hr₁_sub (show dist u₂ u₀ < r₁ from (Metric.mem_closedBall.mp hu₂).trans_lt (hrs_le.trans_lt hrm_r1))
      exact congrArg Prod.fst (hUinj h1 h2 hEq)
    · intro u hu hne hAll
      exact (hr₂_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (hrs_le.trans_lt hrm_r2)))).1.2 ⟨u, ⟨hAll, hne⟩, rfl⟩
    · intro d hdc; rw [Set.disjoint_left]; rintro _ ⟨u, hu, rfl⟩ hd
      have hnot : (C i).zeroSheetPush u.1 ∉ OtherΓ :=
        (hr₂_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (hrs_le.trans_lt hrm_r2)))).1.1
      rw [(C i).zeroSheetPush_eq_core u] at hnot
      exact hnot (mem_iUnion.mpr ⟨⟨d, hdc⟩, hd⟩)
    · intro hSame; rw [Set.disjoint_left]; intro u hu hArc
      have hnot : u ∉ OwnArc := (hr₂_sub (Metric.mem_ball.mpr ((Metric.mem_closedBall.mp hu).trans_lt (hrs_le.trans_lt hrm_r2)))).2
      dsimp [OwnArc] at hnot; simp only [hSame, ↓reduceIte] at hnot; exact hnot hArc
  choose r_mov hrmov_pos hrmov_in hrmov_sep hrmov_inj hrmov_noAll hrmov_disjΓ hrmov_disjOwn using hr_mov_ex
  -- Step 3: Separate `{Γ c}` by pairwise-disjoint open rooms `{U_tube c}`!
  obtain ⟨U_tube, hUtube_open, hΓ_Utube, hUtube_pw, _, _, _, _⟩ :=
    exists_locallyFinite_disjoint_controlled_thickenings
      (r := fun _ : M => (0 : HalfLine)) continuous_const (K := ∅) isClosed_empty
      Γ hΓ_cpt (fun _ => disjoint_empty _) hΓ_pw hΓ_lf (fun _ => 1) (fun _ => zero_lt_one)
  -- Step 4: Inside each `U_tube c ∩ V c.1.2.1`, build the single-crossing push-down diffeo `(Φ c, L c, L_cl c)`!
  let A_loc (c : X) : Set M :=
    (C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c)}
  have hAloc_cpt : ∀ c : X, IsCompact (A_loc c) := fun c =>
    ((isClosed_closedBall.preimage continuous_subtype_val).isCompact).image (C c.1.1.1).disc.core.continuous
  have hTube_ex : ∀ c : X, ∃ (Φ : SmoothDiffeo4D M) (L L_cl : Set M),
      IsOpen L ∧ IsCompact L_cl ∧ L ⊆ L_cl ∧ L_cl ⊆ U_tube c ∩ V c.1.2.1 ∧
      (∀ x ∉ L, Φ x = x) ∧ MapsTo Φ L L ∧ (C c.1.1.1).disc.core c.1.1.2 ∈ L ∧
      Disjoint L_cl (K ∪ Z_avoid) ∧
      (∀ j : I, j ≠ c.1.2.1 → Disjoint L_cl (Set.range (b j).map)) ∧
      (∀ j : I, j ≠ c.1.1.1 → j ≠ c.1.2.1 → Disjoint L_cl (Set.range (C j).disc.core)) ∧
      (c.1.1.1 ≠ c.1.2.1 → Disjoint L_cl ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)})) ∧
      Disjoint L_cl ((C c.1.1.1).disc.core ''
        {u : ClosedD2 | r_mov c / 2 ≤ ‖u.1 - (c.1.1.2 : Euc2)‖ ∧ ‖u.1 - (c.1.1.2 : Euc2)‖ ≤ r_mov c}) ∧
      (∀ d : X, d ≠ c → Disjoint L_cl (A_loc d)) ∧
      (c.1.1.1 = c.1.2.1 →
        Disjoint (Φ '' ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}))
          ((C c.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)})) ∧
      (c.1.1.1 ≠ c.1.2.1 →
        Disjoint (Φ '' ((C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}))
          (Set.range (C c.1.2.1).disc.core)) := fun c => by
    let D := C c.1.2.1
    let F_caps : Set M := ⋃ j : {j : I // j ≠ c.1.1.1 ∧ j ≠ c.1.2.1}, Set.range (C j.1).disc.core
    have hCore_lf : LocallyFinite (fun i : I => Set.range (C i).disc.core) :=
      hV_lf.subset fun i => by rintro _ ⟨u, rfl⟩; exact hV_sub i ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
    have hFcaps_cl : IsClosed F_caps :=
      (hCore_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => (isCompact_range (C j.1).disc.core.continuous).isClosed
    let F_bdy : Set M := ⋃ j : {j : I // j ≠ c.1.2.1}, Set.range (b j.1).map
    have hBdy_lf : LocallyFinite (fun i : I => Set.range (b i).map) :=
      hV_lf.subset fun i => by rintro _ ⟨p, rfl⟩; exact hV_sub i ⟨p.1, (C i).disc.agrees_boundary p⟩
    have hFbdy_cl : IsClosed F_bdy :=
      (hBdy_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun j => (isCompact_range (b j.1).isEmbedding.continuous).isClosed
    let F_Aloc : Set M := ⋃ d : {d : X // d ≠ c}, A_loc d.1
    have hAloc_lf : LocallyFinite A_loc := by
      intro x; obtain ⟨U, hUm, hUf⟩ := hV_lf x
      refine ⟨U, hUm, (hUf.biUnion fun i _ => hMove_fin i).subset ?_⟩
      intro d ⟨y, hyA, hyU⟩
      have hyV : y ∈ V d.1.1.1 := hV_sub d.1.1.1 (by rcases hyA with ⟨u, _, rfl⟩; exact ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩)
      exact mem_biUnion ⟨y, hyV, hyU⟩ rfl
    have hFAloc_cl : IsClosed F_Aloc :=
      (hAloc_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun d => (hAloc_cpt d.1).isClosed
    let F_col : Set M := (C c.1.1.1).disc.core ''
      {u : ClosedD2 | r_mov c / 2 ≤ ‖u.1 - (c.1.1.2 : Euc2)‖ ∧ ‖u.1 - (c.1.1.2 : Euc2)‖ ≤ r_mov c}
    have hFcol_cl : IsClosed F_col :=
      (((isClosed_le continuous_const (continuous_subtype_val.sub continuous_const).norm).inter
        (isClosed_le (continuous_subtype_val.sub continuous_const).norm continuous_const)).isCompact.image
          (C c.1.1.1).disc.core.continuous).isClosed
    let F_rest : Set M := if c.1.1.1 = c.1.2.1 then ∅ else
      (C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (r_mov c / 2)}
    have hFrest_cl : IsClosed F_rest := by
      dsimp [F_rest]; split_ifs
      · exact isClosed_empty
      · exact ((Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl.isCompact.image
          (C c.1.1.1).disc.core.continuous).isClosed
    let F_bad : Set M := F_caps ∪ F_bdy ∪ F_Aloc ∪ F_col ∪ F_rest
    have hFbad_cl : IsClosed F_bad := (((hFcaps_cl.union hFbdy_cl).union hFAloc_cl).union hFcol_cl).union hFrest_cl
    let V_c : Set M := (U_tube c ∩ V c.1.2.1) \ F_bad
    have hVc_open : IsOpen V_c := ((hUtube_open c).inter (hV_open c.1.2.1)).sdiff hFbad_cl
    have hΓ_Vc : Γ c ⊆ V_c := by
      rintro y ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨⟨hΓ_Utube c ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hΓ_sub_V c ⟨_, ⟨t, ht, rfl⟩, rfl⟩⟩, ?_⟩
      rintro ((((hC | hB) | hA) | hCol) | hR)
      · rcases mem_iUnion.mp hC with ⟨⟨j, hj1, hj2⟩, ⟨v, hvEq⟩⟩
        rcases hΓ_unique c t ht j v hvEq.symm with ⟨rfl, _⟩ | ⟨_, hm⟩
        · exact hj2 rfl
        · exact hj1 (congrArg Prod.fst hm)
      · rcases mem_iUnion.mp hB with ⟨⟨j, hj2⟩, ⟨pa, hpa⟩⟩
        exact Set.disjoint_left.mp (hDisj_bdy c.1.2.1 j hj2.symm)
          ⟨(⟨γ c t, mem_closedBall_zero_iff.mpr (htb_le _ _ t ht)⟩, ⟨0, mem_closedBall_self zero_le_one⟩),
            ((C c.1.2.1).zeroSheetPush_eq_core ⟨γ c t, mem_closedBall_zero_iff.mpr (htb_le _ _ t ht)⟩).symm.trans hpa.symm⟩ ⟨pa, rfl⟩
      · rcases mem_iUnion.mp hA with ⟨⟨d, hdc⟩, hd⟩
        exact Set.disjoint_left.mp (hrmov_disjΓ d c hdc.symm) hd ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      · rcases hCol with ⟨u, hu, huEq⟩
        rcases hΓ_unique c t ht c.1.1.1 u huEq.symm with ⟨hi, hgu⟩ | ⟨_, hm⟩
        · exact Set.disjoint_left.mp (hrmov_disjOwn c hi)
            (Metric.mem_closedBall.mpr (by rw [dist_eq_norm]; exact hu.2)) ⟨t, ht, hgu.symm⟩
        · have huEq : u = c.1.1.2 := congrArg Prod.snd hm
          have := hu.1; rw [huEq, sub_self, norm_zero] at this; linarith [hrmov_pos c]
      · dsimp [F_rest] at hR; split_ifs at hR with hSame
        · exact notMem_empty _ hR
        · rcases hR with ⟨u, hu, huEq⟩
          rcases hΓ_unique c t ht c.1.1.1 u huEq.symm with ⟨hi, _⟩ | ⟨_, hm⟩
          · exact hSame hi
          · have huEq2 : u = c.1.1.2 := congrArg Prod.snd hm
            exact hu (by rw [huEq2]; exact Metric.mem_ball_self (half_pos (hrmov_pos c)))
    -- Build open chart `(W, inv)` around `Q_arc := zeroLocPush '' (γ c '' Icc 0 (tb c))` (handling self-crossings via `T_sub`!)
    let A_in : Set M := (C c.1.1.1).disc.core '' {u : ClosedD2 | u.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c / 2)}
    have hAin_cpt : IsCompact A_in :=
      ((isClosed_closedBall.preimage continuous_subtype_val).isCompact).image (C c.1.1.1).disc.core.continuous
    let T_dom : Set ClosedD2 :=
      if c.1.1.1 = c.1.2.1 then {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)} else Set.univ
    have hTdom_cl : IsClosed T_dom := by
      dsimp [T_dom]; split_ifs
      · exact (Metric.isOpen_ball.preimage continuous_subtype_val).isClosed_compl
      · exact isClosed_univ
    let T : Set M := D.disc.core '' T_dom
    have hT_eq_same : c.1.1.1 = c.1.2.1 →
        T = (C c.1.2.1).disc.core '' {u : ClosedD2 | u.1 ∉ Metric.ball (c.1.1.2 : Euc2) (3 * r_mov c / 4)} := fun hSame => by
      dsimp [T, T_dom, D]; simp only [hSame, ↓reduceIte]
    have hT_eq_ne : c.1.1.1 ≠ c.1.2.1 → T = Set.range (C c.1.2.1).disc.core := fun hne => by
      dsimp [T, T_dom, D]; simp only [hne, ↓reduceIte, image_univ]
    let Q_arc : Set Euc4 := zeroLocPush '' (γ c '' Set.Icc (0 : ℝ) (tb c))
    have hQarc_cpt : IsCompact Q_arc :=
      (isCompact_Icc.image (hγ_cd _ _).continuous).image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))
    have hQarc_handle : Q_arc ⊆ handleToEuc4 '' Set.univ := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact ⟨(⟨γ c t, mem_closedBall_zero_iff.mpr (htb_le _ _ t ht)⟩, ⟨0, mem_closedBall_self zero_le_one⟩), trivial, rfl⟩
    have hQarc_inj : Set.InjOn D.disc.extMap Q_arc := by
      rintro _ ⟨_, ⟨t₁, ht₁, rfl⟩, rfl⟩ _ ⟨_, ⟨t₂, ht₂, rfl⟩, rfl⟩ hEq
      let u₂ : ClosedD2 := ⟨γ c t₂, mem_closedBall_zero_iff.mpr (htb_le _ _ t₂ ht₂)⟩
      have hEq' : D.zeroSheetPush (γ c t₁) = D.disc.core u₂ := hEq.trans (D.zeroSheetPush_eq_core u₂)
      rcases hΓ_unique c t₁ ht₁ c.1.2.1 u₂ hEq' with ⟨_, hu⟩ | ⟨_, hm⟩
      · exact congrArg zeroLocPush hu.symm
      · exfalso
        have hSame : c.1.1.1 = c.1.2.1 := (congrArg Prod.fst hm).symm
        exact Set.disjoint_left.mp (hrmov_disjOwn c hSame)
          (Metric.mem_closedBall_self (hrmov_pos c).le) ⟨t₂, ht₂, congrArg (fun p : I × ClosedD2 => p.2.1) hm⟩
    obtain ⟨U_bij, hUbij_open, hUbij_handle, hUbij⟩ := D.exists_open_bij_nhds
    obtain ⟨W₀, inv, hW₀o, hQW₀, _, hW₀inj, hFW₀o, hinv, hleft, hright⟩ :=
      exists_open_diffeo_of_compact_injOn hUbij_open hQarc_cpt (hQarc_handle.trans hUbij_handle)
        D.disc.contMDiff_extMap.contMDiffOn hUbij hQarc_inj
    let Bad_T : Set ClosedD2 := {u ∈ T_dom | zeroLocPush u.1 ∉ W₀}
    have hBadT_cpt : IsCompact Bad_T :=
      (hTdom_cl.inter (hW₀o.isClosed_compl.preimage
        ((euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).comp continuous_subtype_val))).isCompact
    let B_T : Set M := D.disc.core '' Bad_T
    have hBT_cl : IsClosed B_T := (hBadT_cpt.image D.disc.core.continuous).isClosed
    let W : Set Euc4 := W₀ ∩ D.disc.extMap ⁻¹' (V_c \ B_T)
    have hWo : IsOpen W := hW₀o.inter ((hVc_open.sdiff hBT_cl).preimage D.disc.contMDiff_extMap.continuous)
    have hFW_eq : D.disc.extMap '' W = (D.disc.extMap '' W₀) ∩ (V_c \ B_T) := by
      ext y; constructor
      · rintro ⟨z, ⟨hz0, hzV⟩, rfl⟩; exact ⟨⟨z, hz0, rfl⟩, hzV⟩
      · rintro ⟨⟨z, hz0, rfl⟩, hzV⟩; exact ⟨z, ⟨hz0, hzV⟩, rfl⟩
    have hFWo : IsOpen (D.disc.extMap '' W) := by rw [hFW_eq]; exact hFW₀o.inter (hVc_open.sdiff hBT_cl)
    have hQarc_W : Q_arc ⊆ W := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      refine ⟨hQW₀ ⟨_, ⟨t, ht, rfl⟩, rfl⟩, hΓ_Vc ⟨_, ⟨t, ht, rfl⟩, rfl⟩, ?_⟩
      rintro ⟨v, ⟨hvT, hvNotW⟩, hEq⟩
      rcases hΓ_unique c t ht c.1.2.1 v hEq.symm with ⟨_, hvu⟩ | ⟨_, hm⟩
      · exact hvNotW (hvu ▸ hQW₀ ⟨_, ⟨t, ht, rfl⟩, rfl⟩)
      · have hSame : c.1.1.1 = c.1.2.1 := (congrArg Prod.fst hm).symm
        have hvEq : v = c.1.1.2 := congrArg Prod.snd hm
        dsimp [T_dom] at hvT; simp only [hSame, ↓reduceIte] at hvT
        exact hvT (by rw [hvEq]; exact Metric.mem_ball_self (by linarith [hrmov_pos c]))
    have hT_pre : ∀ u ∈ T_dom, D.disc.core u ∈ D.disc.extMap '' W → zeroLocPush u.1 ∈ W := fun u huT huW => by
      rcases huW with ⟨z, hz, hEq⟩
      have huW₀ : zeroLocPush u.1 ∈ W₀ := by
        by_contra hnot; exact hz.2.2 ⟨u, ⟨huT, hnot⟩, hEq.symm⟩
      have hzu : z = zeroLocPush u.1 := hW₀inj hz.1 huW₀ (hEq.trans (D.zeroSheetPush_eq_core u).symm)
      rw [← hzu]; exact hz
    have hT_axis : T ∩ (D.disc.extMap '' W) ⊆ D.disc.extMap '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0} := by
      rintro _ ⟨⟨u, huT, rfl⟩, huW⟩
      exact ⟨zeroLocPush u.1, ⟨hT_pre u huT huW, by rw [zeroLocPush, euc4ToEuc2Prod_euc2ProdToEuc4]⟩, D.zeroSheetPush_eq_core u⟩
    -- Open `U_arc_raw` around `γ c '' Icc 0 (tb c)` where `D.zeroSheetPush u ∈ A_in → u = γ c 0`!
    let E_hit : Set Euc2 := D.zeroSheetPush ⁻¹' A_in
    have hEhit_cl : IsClosed E_hit := hAin_cpt.isClosed.preimage
      (D.disc.contMDiff_extMap.continuous.comp (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)))
    let OwnBall : Set Euc2 := if c.1.1.1 = c.1.2.1 then Metric.closedBall (c.1.1.2 : Euc2) (r_mov c) else ∅
    have hOwnBall_cl : IsClosed OwnBall := by dsimp [OwnBall]; split_ifs; exact Metric.isClosed_closedBall; exact isClosed_empty
    let O_isol : Set Euc2 := OpenD2 \ OwnBall
    have hOisol_open : IsOpen O_isol := Metric.isOpen_ball.sdiff hOwnBall_cl
    have hγ0_Oisol : γ c 0 ∈ O_isol := by
      refine ⟨mem_ball_zero_iff.mpr (by dsimp only [γ]; rw [hγ_0 c.1.2.1 ⟨c, rfl⟩]; exact (hHit_int c).2), ?_⟩
      dsimp [OwnBall]; split_ifs with hSame
      · exact fun hmem => Set.disjoint_left.mp (hrmov_disjOwn c hSame) hmem ⟨0, ⟨le_rfl, (htb_01 _ _).1.le⟩, rfl⟩
      · exact notMem_empty _
    have hEhit_isol : E_hit ∩ O_isol ⊆ {γ c 0} := by
      rintro u ⟨⟨v, hvB, hvEq⟩, huO⟩
      have hvB' : v.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c) :=
        Metric.closedBall_subset_closedBall (by linarith [hrmov_pos c]) hvB
      have huD : u ∈ ClosedD2 := Metric.ball_subset_closedBall huO.1
      by_contra hne
      have hu_eq : D.disc.core ⟨u, huD⟩ = (C c.1.1.1).disc.core v := ((D.zeroSheetPush_eq_core ⟨u, huD⟩).symm).trans hvEq.symm
      by_cases hSamePt : (c.1.2.1, (⟨u, huD⟩ : ClosedD2)) = (c.1.1.1, v)
      · have hSame : c.1.1.1 = c.1.2.1 := (Prod.mk.inj hSamePt).1.symm
        have huv : u = v.1 := congrArg (fun p : I × ClosedD2 => p.2.1) hSamePt
        exact huO.2 (by dsimp [OwnBall]; simp only [hSame, ↓reduceIte]; rw [huv]; exact hvB')
      · have hv_eq : v = c.1.1.2 := by
          by_contra hvne
          exact hrmov_noAll c v hvB' hvne ⟨c.1.2.1, ⟨u, huD⟩, Ne.symm hSamePt, hu_eq.symm⟩
        subst hv_eq
        have h1 := hMove_hit _ _ c.2
        have hu_eq2 : (⟨u, huD⟩ : ClosedD2) = c.1.2.2 := by
          by_contra hu2
          exact hNoTriple c.1.1.1 c.1.2.1 c.1.2.1 c.1.1.2 c.1.2.2 ⟨u, huD⟩ h1.1
            (fun h => hSamePt h.symm) (fun h => hu2 (Prod.mk.inj h).2.symm) h1.2 hu_eq.symm
        exact hne ((congrArg Subtype.val hu_eq2).trans (hγ_0 c.1.2.1 ⟨c, rfl⟩).symm)
    have hEdel_eq : E_hit \ {γ c 0} = E_hit ∩ O_isolᶜ := by
      ext u; constructor
      · rintro ⟨he, hne⟩; exact ⟨he, fun ho => hne (hEhit_isol ⟨he, ho⟩)⟩
      · rintro ⟨he, ho⟩; exact ⟨he, fun h => ho ((mem_singleton_iff.mp h).symm ▸ hγ0_Oisol)⟩
    let U_arc_raw : Set Euc2 := (E_hit \ {γ c 0})ᶜ
    have hUraw_open : IsOpen U_arc_raw := by
      have hcl : IsClosed (E_hit \ {γ c 0}) := by rw [hEdel_eq]; exact hEhit_cl.inter hOisol_open.isClosed_compl
      exact hcl.isOpen_compl
    have hγ_Uraw : ∀ t ∈ Set.Icc (0 : ℝ) (tb c), γ c t ∈ U_arc_raw := fun t ht ⟨⟨v, hvB, hvEq⟩, hne⟩ => by
      have hvB' : v.1 ∈ Metric.closedBall (c.1.1.2 : Euc2) (r_mov c) :=
        Metric.closedBall_subset_closedBall (by linarith [hrmov_pos c]) hvB
      rcases hΓ_unique c t ht c.1.1.1 v hvEq.symm with ⟨hi, huv⟩ | ⟨ht0, _⟩
      · exact Set.disjoint_left.mp (hrmov_disjOwn c hi) (huv ▸ hvB') ⟨t, ht, rfl⟩
      · exact hne (by rw [ht0]; rfl)
    -- Extend `γ c` just past `tb c` inside `W` and `U_arc_raw` to `t_ex` with `1 < ‖γ c t_ex‖`!
    let J_ex : Set ℝ := {t : ℝ | zeroLocPush (γ c t) ∈ W ∧ γ c t ∈ U_arc_raw}
    have hJex_open : IsOpen J_ex :=
      (hWo.preimage ((euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const)).comp (hγ_cd _ _).continuous)).inter
        (hUraw_open.preimage (hγ_cd _ _).continuous)
    have htb_Jex : tb c ∈ J_ex := ⟨hQarc_W ⟨_, ⟨tb c, ⟨(htb_01 _ _).1.le, le_rfl⟩, rfl⟩, rfl⟩, hγ_Uraw (tb c) ⟨(htb_01 _ _).1.le, le_rfl⟩⟩
    obtain ⟨δ_ex, hδex0, hδex_sub⟩ := Metric.isOpen_iff.mp hJex_open (tb c) htb_Jex
    obtain ⟨t_ex, htex_Ioo, htex_gt1⟩ := htb_ex _ _ δ_ex hδex0
    have htex_pos : 0 < t_ex := (htb_01 _ _).1.trans htex_Ioo.1
    have hJex_all : ∀ t ∈ Set.Icc (0 : ℝ) t_ex, t ∈ J_ex := fun t ht => by
      by_cases hle : t ≤ tb c
      · exact ⟨hQarc_W ⟨_, ⟨t, ⟨ht.1, hle⟩, rfl⟩, rfl⟩, hγ_Uraw t ⟨ht.1, hle⟩⟩
      · push Not at hle
        refine hδex_sub (Metric.mem_ball.mpr ?_)
        rw [Real.dist_eq, abs_of_pos (by linarith)]
        have hlt : t_ex < tb c + δ_ex := htex_Ioo.2.trans_le (min_le_right _ _)
        linarith [ht.2]
    let γ' : ℝ → Euc2 := fun t => γ c (t_ex * t)
    have hγ'_cd : ContDiff ℝ ∞ γ' := (hγ_cd _ _).comp (contDiff_const.mul contDiff_id)
    have hγ'_inj : Function.Injective γ' := fun t₁ t₂ h => mul_left_cancel₀ htex_pos.ne' (hγ_inj _ _ h)
    have hγ'_imm : ∀ t, deriv γ' t ≠ 0 := fun t => by
      have hlin : HasDerivAt (fun s : ℝ => t_ex * s) t_ex t := by simpa using (hasDerivAt_id t).const_mul t_ex
      have hd : deriv γ' t = t_ex • deriv (γ c) (t_ex * t) := by
        simpa [γ', Function.comp_def] using (((hγ_cd _ _).differentiable (by simp) (t_ex * t)).hasDerivAt.scomp t hlin).deriv
      rw [hd]; exact smul_ne_zero htex_pos.ne' (hγ_imm _ _ _)
    let K_arc : Set Euc2 := γ' '' Set.Icc (0 : ℝ) 1
    have hKarc_cpt : IsCompact K_arc := isCompact_Icc.image hγ'_cd.continuous
    have hKarc_sub : zeroLocPush '' K_arc ⊆ W := by
      rintro _ ⟨_, ⟨t, ht, rfl⟩, rfl⟩
      exact (hJex_all (t_ex * t) ⟨mul_nonneg htex_pos.le ht.1, by nlinarith [ht.2]⟩).1
    have hKarc_Uraw : K_arc ⊆ U_arc_raw := by
      rintro _ ⟨t, ht, rfl⟩
      exact (hJex_all (t_ex * t) ⟨mul_nonneg htex_pos.le ht.1, by nlinarith [ht.2]⟩).2
    obtain ⟨s_W, hsW0, hsW_sub⟩ := (hKarc_cpt.image (euc2ProdToEuc4CLM.continuous.comp (continuous_id.prodMk continuous_const))).exists_thickening_subset_open hWo hKarc_sub
    obtain ⟨s_U, hsU0, hsU_sub⟩ := hKarc_cpt.exists_thickening_subset_open hUraw_open hKarc_Uraw
    let r_u : ℝ := min (s_W / 4) (s_U / 2)
    let r_out : ℝ := s_W / 4
    let r_in : ℝ := s_W / 8
    have hru0 : 0 < r_u := lt_min (by positivity) (by positivity)
    have hrin : 0 < r_in := by positivity
    have hrio : r_in < r_out := by dsimp [r_in, r_out]; linarith
    let U_arc : Set Euc2 := Metric.thickening r_u K_arc
    have hUarc_open : IsOpen U_arc := Metric.isOpen_thickening
    have hUarc_Uraw : U_arc ⊆ U_arc_raw :=
      (Metric.thickening_mono (by show r_u ≤ s_U; linarith [min_le_right (s_W / 4) (s_U / 2), hsU0]) K_arc).trans hsU_sub
    have hγ'_Uarc : K_arc ⊆ U_arc := Metric.self_subset_thickening hru0 K_arc
    have hcth_sub : Metric.cthickening r_u K_arc ⊆ Metric.thickening (s_W / 3) K_arc :=
      Metric.cthickening_subset_thickening (δ₁ := ⟨r_u, hru0.le⟩) (δ₂ := s_W / 3)
        (by change r_u < s_W / 3; linarith [min_le_left (s_W / 4) (s_U / 2), hsW0]) K_arc
    have hcth_cpt : IsCompact (Metric.cthickening r_u K_arc) := by
      obtain ⟨R, hR⟩ := hKarc_cpt.isBounded.subset_closedBall (0 : Euc2)
      refine (isCompact_closedBall (0 : Euc2) (R + s_W / 3)).of_isClosed_subset Metric.isClosed_cthickening ?_
      intro u hu
      obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_thickening_iff.mp (hcth_sub hu)
      have h0 : dist u (0 : Euc2) ≤ dist u u₀ + dist u₀ 0 := dist_triangle u u₀ 0
      have hR0 : dist u₀ (0 : Euc2) ≤ R := Metric.mem_closedBall.mp (hR hu₀)
      exact Metric.mem_closedBall.mpr (by linarith)
    let K_box : Set Euc4 := euc2ProdToEuc4 '' (Metric.cthickening r_u K_arc ×ˢ Metric.closedBall (0 : Euc2) r_out)
    have hKbox_cpt : IsCompact K_box :=
      (hcth_cpt.prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hKbox_W : K_box ⊆ W := by
      rintro _ ⟨⟨u, w⟩, ⟨hu, hw⟩, rfl⟩
      obtain ⟨u₀, hu₀, hdu⟩ := Metric.mem_thickening_iff.mp (hcth_sub hu)
      refine hsW_sub (Metric.mem_thickening_iff.mpr ⟨zeroLocPush u₀, ⟨u₀, hu₀, rfl⟩, ?_⟩)
      rw [dist_eq_norm, zeroLocPush]
      have h := norm_euc2ProdToEuc4_sub_le u w u₀ 0
      rw [sub_zero] at h
      have hdu' : ‖u - u₀‖ < s_W / 3 := by simpa [dist_eq_norm] using hdu
      have hw' : ‖w‖ ≤ s_W / 4 := mem_closedBall_zero_iff.mp hw
      linarith
    have hγ'W : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ w : Euc2, ‖w‖ ≤ r_out → euc2ProdToEuc4 (γ' t, w) ∈ W := fun t ht w hw =>
      hKbox_W ⟨(γ' t, w), ⟨Metric.thickening_subset_cthickening _ _ (hγ'_Uarc ⟨t, ht, rfl⟩), mem_closedBall_zero_iff.mpr hw⟩, rfl⟩
    let L_open : Set M := D.disc.extMap '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
    let L_cl : Set M := D.disc.extMap '' K_box
    have hLcl_cpt : IsCompact L_cl := hKbox_cpt.image D.disc.contMDiff_extMap.continuous
    have hL_sub_Lcl : L_open ⊆ L_cl := by
      rintro _ ⟨z, ⟨_, hzU, hzw⟩, rfl⟩
      exact ⟨z, ⟨euc4ToEuc2Prod z, ⟨Metric.thickening_subset_cthickening _ _ hzU, mem_closedBall_zero_iff.mpr hzw.le⟩,
        euc2ProdToEuc4_euc4ToEuc2Prod z⟩, rfl⟩
    have hLcl_Vc : L_cl ⊆ V_c := by
      rintro _ ⟨z, hzK, rfl⟩; exact (hKbox_W hzK).2.1
    have hL_open : IsOpen L_open := by
      let S_L : Set Euc4 := {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).1 ∈ U_arc ∧ ‖(euc4ToEuc2Prod z).2‖ < r_out}
      have hSL_open : IsOpen S_L :=
        hWo.inter ((hUarc_open.preimage euc4FstCLM.continuous).inter (isOpen_lt euc4SndCLM.continuous.norm continuous_const))
      have hEq : L_open = (D.disc.extMap '' W) ∩ inv ⁻¹' S_L := by
        ext y; constructor
        · rintro ⟨z, hz, rfl⟩; refine ⟨⟨z, hz.1, rfl⟩, ?_⟩
          change inv (D.disc.extMap z) ∈ S_L; rwa [hleft z hz.1.1]
        · rintro ⟨⟨z, hzW, rfl⟩, hzS⟩
          change inv (D.disc.extMap z) ∈ S_L at hzS; rw [hleft z hzW.1] at hzS
          exact ⟨z, hzS, rfl⟩
      rw [hEq]; exact (hinv.mono (image_mono inter_subset_left)).continuousOn.isOpen_inter_preimage hFWo hSL_open
    have hp_eq : D.disc.extMap (euc2ProdToEuc4 (γ' 0, 0)) = (C c.1.1.1).disc.core c.1.1.2 := by
      have h0 : γ' 0 = (c.1.2.2 : Euc2) := by simpa [γ'] using hγ_0 _ _
      change D.zeroSheetPush (γ' 0) = _
      rw [h0, D.zeroSheetPush_eq_core c.1.2.2, (hMove_hit _ _ c.2).2]
    have hp_A : D.disc.extMap (euc2ProdToEuc4 (γ' 0, 0)) ∈ A_in := by
      rw [hp_eq]; exact ⟨c.1.1.2, Metric.mem_closedBall_self (half_pos (hrmov_pos c)).le, rfl⟩
    have hp_T : D.disc.extMap (euc2ProdToEuc4 (γ' 0, 0)) ∈ T := by
      have h0 : γ' 0 = (c.1.2.2 : Euc2) := by simpa [γ'] using hγ_0 _ _
      refine ⟨c.1.2.2, ?_, (D.zeroSheetPush_eq_core c.1.2.2).symm.trans (by rw [← h0]; rfl)⟩
      dsimp [T_dom]; split_ifs with hSame
      · intro hball
        exact Set.disjoint_left.mp (hrmov_disjOwn c hSame)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by linarith [hrmov_pos c]) hball))
          ⟨0, ⟨le_rfl, (htb_01 _ _).1.le⟩, hγ_0 _ _⟩
      · trivial
    have hq_not_T : D.disc.extMap (euc2ProdToEuc4 (γ' 1, 0)) ∉ T := by
      rintro ⟨u, huT, hEq⟩
      have h1W : zeroLocPush (γ' 1) ∈ W := hγ'W 1 ⟨zero_le_one, le_rfl⟩ 0 (by simp; positivity)
      have huW : zeroLocPush u.1 ∈ W := hT_pre u huT ⟨_, h1W, hEq.symm⟩
      have hzu : zeroLocPush u.1 = zeroLocPush (γ' 1) := by
        rw [← hleft _ huW.1, ← hleft _ h1W.1]
        exact congrArg inv ((D.zeroSheetPush_eq_core u).trans hEq)
      have hbase := congrArg (fun z => (euc4ToEuc2Prod z).1) hzu
      simp only [zeroLocPush, euc4ToEuc2Prod_euc2ProdToEuc4] at hbase
      have hle1 : ‖γ' 1‖ ≤ 1 := by rw [← hbase]; exact mem_closedBall_zero_iff.mp u.2
      have hgt1 : 1 < ‖γ' 1‖ := by simpa [γ'] using htex_gt1
      linarith
    have hAone : A_in ∩ L_open ∩ (D.disc.extMap '' {z : Euc4 | z ∈ W ∧ (euc4ToEuc2Prod z).2 = 0}) ⊆
        {D.disc.extMap (euc2ProdToEuc4 (γ' 0, 0))} := by
      rintro y ⟨⟨hyA, ⟨z, hzL, rfl⟩⟩, ⟨w, hw, hEq⟩⟩
      have hwz : w = z := by rw [← hleft w hw.1.1, ← hleft z hzL.1.1, hEq]
      have hz0 : (euc4ToEuc2Prod z).2 = 0 := hwz ▸ hw.2
      have hzu : zeroLocPush (euc4ToEuc2Prod z).1 = z := by
        unfold zeroLocPush; rw [← hz0, euc2ProdToEuc4_euc4ToEuc2Prod]
      have huE : (euc4ToEuc2Prod z).1 ∈ E_hit := by
        change D.disc.extMap (zeroLocPush (euc4ToEuc2Prod z).1) ∈ A_in; rw [hzu]; exact hyA
      have hu_eq : (euc4ToEuc2Prod z).1 = γ c 0 := by
        by_contra hne; exact hUarc_Uraw hzL.2.1 ⟨huE, hne⟩
      rw [mem_singleton_iff, ← hzu, hu_eq]; simp [γ', zeroLocPush]
    obtain ⟨Φ, hΦ_out, _, _, _, _, hΦ_int⟩ := exists_singleCrossing_pushDown_of_flatArc
      hWo hFWo D.disc.contMDiff_extMap.contMDiffOn (hinv.mono (image_mono inter_subset_left))
      (fun z hz => hleft z hz.1) (fun y hy => hright y (image_mono inter_subset_left hy))
      hγ'_cd hγ'_inj hγ'_imm hrin hrio hγ'W hUarc_open hγ'_Uarc
      A_in T (K ∪ Z_avoid) (V c.1.2.1)
      ⟨hp_A, hp_T⟩
      (fun x hx => hT_axis ⟨hx.1, image_mono (by exact fun _ hz => (by exact hz.1)) hx.2⟩)
      hAone hq_not_T
      (Disjoint.mono_left (hL_sub_Lcl.trans (hLcl_Vc.trans (sdiff_subset.trans inter_subset_right)))
        ((hV_K c.1.2.1).union_right (hV_Z c.1.2.1)))
      (hL_sub_Lcl.trans (hLcl_Vc.trans (sdiff_subset.trans inter_subset_right)))
    have hΦ_mapsL : MapsTo Φ L_open L_open := fun x hx => by
      by_contra hnot; exact hnot ((Φ.injective (hΦ_out (Φ x) hnot)).symm ▸ hx)
    have hp_in_L : (C c.1.1.1).disc.core c.1.1.2 ∈ L_open := by
      rw [← hp_eq]
      refine ⟨euc2ProdToEuc4 (γ' 0, 0), ⟨hγ'W 0 ⟨le_rfl, zero_le_one⟩ 0 (by simp; positivity), ?_, ?_⟩, rfl⟩
      · rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hγ'_Uarc ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩
      · simpa only [euc4ToEuc2Prod_euc2ProdToEuc4, norm_zero] using (hrin.trans hrio)
    have hΦ_disj_T : Disjoint (Φ '' A_in) T := by
      rw [Set.disjoint_iff_inter_eq_empty, hΦ_int, eq_empty_iff_forall_notMem]
      rintro y ⟨⟨⟨v, hvB, rfl⟩, ⟨u, huT, huEq⟩⟩, hne⟩
      have hne_pt : (c.1.1.1, v) ≠ (c.1.2.1, u) := fun hEq => by
        have hSame : c.1.1.1 = c.1.2.1 := (Prod.mk.inj hEq).1
        have huv : v = u := (Prod.mk.inj hEq).2
        dsimp [T_dom] at huT; simp only [hSame, ↓reduceIte] at huT; rw [← huv] at huT
        exact huT (Metric.closedBall_subset_ball (by linarith [hrmov_pos c]) hvB)
      have hv_eq : v = c.1.1.2 := by
        by_contra hvne
        exact hrmov_noAll c v (Metric.closedBall_subset_closedBall (by linarith [hrmov_pos c]) hvB) hvne
          ⟨c.1.2.1, u, hne_pt, huEq.symm⟩
      subst hv_eq; exact hne (mem_singleton_iff.mpr hp_eq.symm)
    refine ⟨Φ, L_open, L_cl, hL_open, hLcl_cpt, hL_sub_Lcl, hLcl_Vc.trans sdiff_subset,
      hΦ_out, hΦ_mapsL, hp_in_L,
      Disjoint.mono_left (hLcl_Vc.trans (sdiff_subset.trans inter_subset_right)) ((hV_K c.1.2.1).union_right (hV_Z c.1.2.1)),
      fun j hj => by rw [Set.disjoint_left]; intro y hyL hyB; exact (hLcl_Vc hyL).2 (Or.inl (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨j, hj⟩, hyB⟩))))),
      fun j hj1 hj2 => by rw [Set.disjoint_left]; intro y hyL hyC; exact (hLcl_Vc hyL).2 (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨j, hj1, hj2⟩, hyC⟩))))),
      fun hne => by
        rw [Set.disjoint_left]; intro y hyL hyR
        exact (hLcl_Vc hyL).2 (Or.inr (by dsimp [F_rest]; simp only [hne, ↓reduceIte]; exact hyR)),
      by rw [Set.disjoint_left]; intro y hyL hyCol; exact (hLcl_Vc hyL).2 (Or.inl (Or.inr hyCol)),
      fun d hdc => by rw [Set.disjoint_left]; intro y hyL hyA; exact (hLcl_Vc hyL).2 (Or.inl (Or.inl (Or.inr (mem_iUnion.mpr ⟨⟨d, hdc⟩, hyA⟩)))),
      fun hSame => (hT_eq_same hSame) ▸ hΦ_disj_T,
      fun hne => (hT_eq_ne hne) ▸ hΦ_disj_T⟩
  choose Φ L L_cl hLo hLcl_cpt hLLcl hLcl_UV hΦ_out hΦ_maps hΦ_p hLcl_KZ hLcl_bdy hLcl_other hLcl_rest hLcl_col hLcl_Aloc hΦ_disjS hΦ_disjN using hTube_ex
  refine ⟨r_mov, Φ, L, L_cl, hMove_fin, fun c => ⟨hrmov_pos c, hrmov_in c⟩,
    fun c₁ c₂ hne hSame => by
      have h1 := hrmov_sep c₁ c₂ hne.symm hSame.symm
      have h2 := hrmov_sep c₂ c₁ hne hSame
      rw [norm_sub_rev] at h2; linarith,
    hrmov_inj, fun c => ⟨hLo c, hLcl_cpt c, hLLcl c, (hLcl_UV c).trans inter_subset_right⟩,
    fun c₁ c₂ hne => (hUtube_pw hne).mono ((hLcl_UV c₁).trans (inter_subset_left.trans subset_closure))
      ((hLcl_UV c₂).trans (inter_subset_left.trans subset_closure)),
    fun c => ⟨hΦ_out c, hΦ_maps c, hΦ_p c⟩, hLcl_KZ, hLcl_bdy, hLcl_other, hLcl_rest, hLcl_col, hLcl_Aloc, hΦ_disjS, hΦ_disjN⟩

end CountablePushOff

end Poincare4DModern.Core
