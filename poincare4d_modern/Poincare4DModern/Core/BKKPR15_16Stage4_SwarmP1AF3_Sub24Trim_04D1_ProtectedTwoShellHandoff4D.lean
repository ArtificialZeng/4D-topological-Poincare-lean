import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04C2_TwoShellRawSelection4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_48_ProtectedClosedLoc4D

/-!
# Frontier #3 `Sub2.4` Trimmed/Narrow-Shell Track — Module 04D1: Protected Two-Shell V3 Stage-1 Handoff
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Trim_04D1_ProtectedTwoShellHandoff4D`)

Packages `SwarmV5.sub24Trim_exists_stage1_twoShell_raw` (`04C2`) into the full V3 ClosedLoc
Stage-1 handoff `V0Stage1ClearV3_ClosedLoc ε Z_extra S1`, preserving:
1. Arbitrary `(a_req, ρ_req, δ_local_cap)` bounds,
2. Pre-Stage-1 contraction sphere clearance (`∀ k j m, Disjoint (range (sph m).sphere.core) (torusMap j '' ...)`),
3. Two-shell halfway-split neck bounds (`firstHalf` avoids `K_nar(1/512)`, `secondHalf` and outer
   `¬ (torusChordOpenDom ∧ ‖q‖ < 5/16)` lie inside `K_nar(1/256)`),
4. Exact `.parallelTorus` puncture carrier-avoidance (`S1.isParTorus k j → W_k.core (u j) ∉ carrier k`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
open private cdx24P2_exists_eps_ext_of_extEq
  from Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24P2_27_SelectedThinningHandoff4D

section ProtectedTwoShellHandoff

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

set_option maxHeartbeats 1600000 in
/-- **Protected Two-Shell Exact-Clear Stage-1 Handoff (`sub24Trim_stage1_twoShell_exactClear_withBounds`)**:
Exact mirror of `Cdx24P2_47` + `Cdx24P2_48`, built on `sub24Trim_exists_stage1_twoShell_raw` (`04C2`). -/
theorem sub24Trim_stage1_twoShell_exactClear_withBounds
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      P1AStage4Stage1Clear ε Z_extra S1 ∧
      V0Stage1ExtClear S1 ∧
      V0Stage1NeckSplit516 Z_extra S1 ∧
      V0Stage1ClosedLocalFillClear S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j m, Disjoint (Set.range (sph m).sphere.core)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
          (S1.t k).torusMap j z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
          (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D,
          ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
          (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)) ∧
      (∀ k j, S1.isParTorus k j →
        (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k, j⟩) ∉ Qv.swarmClosedTorusCarrier k) := by
  classical
  have hBT (k : Qv.Q.S.κ) := cdx24P2_exists_band_and_thin_avoids_on_closed Qv k
    (A := Set.univ) isClosed_univ hZ_cl (by simpa only [Set.image_univ] using hZ_whit k) (hZ_col k)
  choose a_min ρ_min_cap ha_lt hρ_pos hAvoid using hBT
  let α_cap (l : Qv.Q.S.κ) : ℝ :=
    min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
        (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) / 16
  have hα_pos : ∀ l, 0 < α_cap l := fun l => div_pos (lt_min (hε _) (hε _)) (by norm_num)
  obtain ⟨hZe_cl, hZe_clear⟩ := SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift
  let Sph : Set M := ⋃ m, Set.range (sph m).sphere.core
  have hSph_cl : IsClosed Sph := sub24Prot_preSphereCoreUnion_isClosed Qv hLift hEx.toFull oc sph
  have hSph_shell : Disjoint Sph (sub24NarrowClosedShellUnion Qv) := by
    rw [Set.disjoint_left]; rintro y hy hg
    obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hy
    obtain ⟨l, u, hu, rfl⟩ := Set.mem_iUnion.mp hg
    exact Set.disjoint_left.mp ((sph m).clear_parTorusShell l) hm ⟨u, hu.1, rfl⟩
  obtain ⟨S1, ha_ge, hρ_le, hkind, hBaseCaps, hClosedLoc, hδcap, hFirst, hSecond, hParNotCar⟩ :=
    SwarmV5.sub24Trim_exists_stage1_twoShell_raw Qv hLift hEx
      α_cap (fun _ => 1 / 32) hα_pos (fun _ => by norm_num)
      (fun k => max (a_min k) (a_req k)) (fun k => max_lt (ha_lt k) (ha_req k))
      (fun k => min (ρ_min_cap k) (ρ_req k)) (fun k => lt_min (hρ_pos k) (hρ_req k))
      (fun k => (sph k).x_hit) (fun k => (sph k).x_hit_radMax)
      (fun k => (sph k).x_hit_not_mem_narrowShell) δ_local_cap hδ_local
      ((hZ_cl.union hZe_cl).union hSph_cl)
      (fun l x _ hnq hne hmem => hmem.elim
        (fun h => h.elim (Set.disjoint_left.mp (hZ_whit l) ⟨x, rfl⟩) (hZe_clear l x hnq))
        (fun hm => hne ((cdx24P2_preSphere_core_contact_iff sph l x).1 hm)))
  let Z_exact : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  let Z_caps : Set M := ⋃ (m : Qv.Q.S.κ) (c : PreparedCapIndex (Qv.Q.transverseSurface m)),
    Set.range (Qv.capSmooth m c).disc.framing
  have hsubGuard : Z_extra ∪ Z_exact ∪ Z_caps ⊆ (Z_extra ∪ Z_exact ∪ Sph) ∪ Z_caps :=
    Set.union_subset_union_left _ Set.subset_union_left
  have hSsub : Sph ⊆ (Z_extra ∪ Z_exact ∪ Sph) ∪ Z_caps :=
    Set.subset_union_right.trans Set.subset_union_left
  have hSphTor : ∀ k j, Disjoint Sph ((S1.t k).torusMap j '' modelPuncturedTorus4D) := fun k j => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill V fill ht _ _ _ _ _ =>
      rw [h] at hk; rw [ht]; exact (hk.mono_right hSsub).symm.mono_right fill.htor_sub
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, _, hT, hD, _⟩, _⟩ := hk
      exact ((hD.mono_right hSsub).symm.union_right
        (hSph_shell.mono_right (sub24_lifted_parTorus_subset_narrowClosedShellUnion
          Qv hLift l sgn hα0 hα200 hρ0 hρ8))).mono_right hT
  have hOuter256 : ∀ k j, S1.isParTorus k j → ∀ z ∈ modelPuncturedTorus4D,
      ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
      (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256) := fun k j hPar z hz hnot => by
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => exfalso; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hPar
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨hα0, _, hα200, _, hρ8, ⟨_, _, _, _, hSplit⟩, _⟩ := hk
      exact sub24_lifted_parTorus_subset_narrowClosedShellUnionC Qv hLift (by norm_num)
        l sgn hα0 hα200 hρ0 hρ8 ((hSplit z hz).2 hnot)
  refine ⟨S1, ⟨?_, ?_, ?_, ?_, ?_, hBaseCaps⟩, ?_, ?_, hClosedLoc,
    fun k => (le_max_right _ _).trans (ha_ge k),
    fun k => (hρ_le k).trans (min_le_right _ _), hδcap,
    fun k j m => (hSphTor k j).mono_left (fun _ hm => Set.mem_iUnion.mpr ⟨m, hm⟩),
    hFirst, hSecond, hOuter256, hParNotCar⟩
  · intro x
    have hk := hkind x.1 x.2.1
    cases h : S1.kind x.1 x.2.1 with
    | localFill => have hx := x.2.2; simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, h] at hx
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨hα0, hαle, hα200, _, hρ8, _, _⟩ := hk
      obtain ⟨hl, _, hαe, hρe⟩ := S1.parTorus_eq_of_kind x.1 x.2.1 h x.2.2
      have h_cap_eq : ∀ {l₁ l₂ : Qv.Q.S.κ} (_ : l₁ = l₂)
          (hg1 : 1 = (Qv.Q.transverseSurface l₁).body.genus)
          (hg2 : 1 = (Qv.Q.transverseSurface l₂).body.genus),
          (⟨l₁, Sum.inl ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inl ((0 : Fin 1).cast hg2)⟩ ∧
          (⟨l₁, Sum.inr ((0 : Fin 1).cast hg1)⟩ : SwarmV5.SwarmV4CapLabel Qv) =
            ⟨l₂, Sum.inr ((0 : Fin 1).cast hg2)⟩ := by
        rintro l₁ _ rfl hg1 hg2; exact ⟨rfl, rfl⟩
      obtain ⟨hcapA, hcapB⟩ := h_cap_eq hl (Qv.Q.genus_one _).symm (Qv.Q.genus_one l).symm
      dsimp only; rw [hαe, hρe, hcapA, hcapB]
      have hmin : 0 < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := lt_min (hε _) (hε _)
      have h8 : 8 * α < min (ε ⟨l, Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩)
          (ε ⟨l, Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)⟩) := by
        dsimp only [α_cap] at hαle; linarith
      refine ⟨hα0, hα200, hρ8, ?_, ?_⟩
      · rw [abs_of_pos (by linarith)]; exact h8.trans_le (min_le_left _ _)
      · rw [abs_neg, abs_of_pos (by linarith)]; exact h8.trans_le (min_le_right _ _)
  · intro k l j
    have hk := hkind l j
    cases h : S1.kind l j with
    | localFill V fill ht _ _ _ _ _ =>
      rw [h] at hk; rw [ht]
      exact (hk.mono_left fill.htor_sub).mono_right
        (((subset_iUnion (fun m => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) k).trans
          subset_union_right).trans (subset_union_left.trans subset_union_left))
    | parallelTorus m sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, _, hsub, hKn_disj, _⟩, _⟩ := hk
      refine (Disjoint.union_left
        (hKn_disj.mono_right (((subset_iUnion (fun m' => SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m') k).trans
          subset_union_right).trans (subset_union_left.trans subset_union_left))) ?_).mono_left hsub
      refine Disjoint.union_right
        (SwarmV5.swarm_round2Prod_parTorus_disjoint_all_exactContractionNecks Qv hLift k m sgn hα0 hα200 hρ0 hρ8 (1 / 16)) ?_
      let jB : PreparedCapIndex (Qv.Q.transverseSurface k) := Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one k).symm)
      have hSlabEq : (Qv.Q.cornerChart k).chart.scaledEmbed ''
          (swarmModelMeridianB.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0}) =
          (Qv.capSmooth k jB).disc.framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 1 = 0} := by
        ext y; constructor
        · rintro ⟨_, ⟨p, hp, rfl⟩, rfl⟩; exact ⟨p, hp, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩
        · rintro ⟨p, hp, rfl⟩; exact ⟨swarmModelMeridianB.framing p, ⟨p, hp, rfl⟩, by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp.1]⟩
      rw [hSlabEq]
      exact SwarmV5.swarm_round2Prod_parTorus_disjoint_all_capB_collarSlab Qv hLift k m (Qv.capSmooth k jB)
        (fun p hp => by rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p hp]) sgn hα0 hα200 hρ0 hρ8
  · intro k j
    have hk := hkind k j
    have hsub_u : Z_exact ∪ Z_caps ⊆ (Z_extra ∪ Z_exact ∪ Sph) ∪ Z_caps :=
      union_subset ((subset_union_right.trans subset_union_left).trans subset_union_left) subset_union_right
    cases h : S1.kind k j with
    | localFill V fill ht _ _ _ _ _ =>
      rw [h] at hk; refine ⟨hk.mono_right hsub_u, ?_⟩; rw [ht]; exact (hk.mono_left fill.htor_sub).mono_right hsub_u
    | parallelTorus l sgn α ρ hα hρ0 hρ _ _ =>
      rw [h] at hk; obtain ⟨hα0, _, hα200, _, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _⟩ := hk
      refine ⟨hα0, hα200, hρ8, ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsub_u⟩, fun m c hml => ?_⟩
      refine (Disjoint.union_left
        (hKn_disj.mono_right ((Set.subset_iUnion₂ m c).trans Set.subset_union_right)) ?_).mono_left hsub
      have hD : Disjoint ((Qv.Q.transverseSurface l).body.thickening ∪ Set.range (Qv.Q.torusPuncture l).framing)
          (Set.range (Qv.capSmooth m c).disc.framing) := by
        rw [Qv.capSmooth_eq m c]
        exact Disjoint.union_left (Qv.cap_foreign_body_clear m l hml c).symm (Qv.cap_puncture_clear m l c).symm
      exact hD.mono_left (SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill V fill ht _ _ _ _ _ =>
      rw [h] at hk; refine ⟨hk.mono_right hsubGuard, ?_⟩; rw [ht]; exact (hk.mono_left fill.htor_sub).mono_right hsubGuard
    | parallelTorus =>
      rw [h] at hk; obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, hsub, hKn_disj, _⟩, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hsub, hKn_disj.mono_right hsubGuard⟩
  · intro k
    have hbase_sub : S1.B.swarmRetainedBase S1.ρ k ⊆
        ((Qv.Q.S.whitney k).extMap ∘ preparedThinMap (S1.ρ k).1 (S1.B.a k)) '' (handleToEuc4 '' Set.univ) := by
      rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩; exact ⟨handleToEuc4 p, ⟨p, trivial, rfl⟩, rfl⟩
    have hρ1 : (S1.ρ k).1 ≤ 1 := (S1.ρ k).2.2.trans (S1.B.base k).ρmax_le
    exact (hAvoid k (S1.B.a k) (S1.ρ k).1 ((le_max_left _ _).trans (ha_ge k)) (S1.B.a_room k).2 (S1.ρ k).2.1
      ((hρ_le k).trans (min_le_left _ _)) hρ1).mono_left hbase_sub
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus => rw [h] at hk; exact cdx24P2_exists_eps_ext_of_extEq hk.2.2.2.2.2.2
  · intro k j
    have hk := hkind k j
    cases h : S1.kind k j with
    | localFill => trivial
    | parallelTorus =>
      rw [h] at hk; obtain ⟨_, _, _, _, _, ⟨K_n, hKn_cpt, _, hKn_disj, hKn_split⟩, _⟩ := hk
      exact ⟨K_n, hKn_cpt, hKn_disj.mono_right hsubGuard, hKn_split⟩

/-- **Protected Two-Shell V3 ClosedLoc Stage-1 Handoff (`sub24Trim_stage1_twoShell_closedLoc_withBounds`)**:
Adds `ownProbe` to produce full `V0Stage1ClearV3_ClosedLoc ε Z_extra S1`. -/
theorem sub24Trim_stage1_twoShell_closedLoc_withBounds
    (η_fill : ControlRadius)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hEx : Sub24ProtStage3Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (oc : Sub24OutwardCaps Qv hLift)
    (sph : ∀ m : Qv.Q.S.κ, Sub24ProtPreSphereOne Qv hLift oc m)
    (δ_local_cap : ∀ k, Fin (SwarmV5.swarmS1Choice Qv k).g → ℝ)
    (hδ_local : ∀ k j, 0 < δ_local_cap k j)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i)
    (a_req ρ_req : Qv.Q.S.κ → ℝ) (ha_req : ∀ k, a_req k < 1 / 2)
    (hρ_req : ∀ k, 0 < ρ_req k)
    (Z_extra : Set M) (hZ_cl : IsClosed Z_extra)
    (hZ_whit : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_extra)
    (hZ_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_extra) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      V0Stage1ClearV3_ClosedLoc ε Z_extra S1 ∧
      (∀ k, a_req k ≤ S1.B.a k) ∧ (∀ k, (S1.ρ k).1 ≤ ρ_req k) ∧
      (∀ k j, (S1.δ k).1 j ≤ δ_local_cap k j) ∧
      (∀ k j m, Disjoint (Set.range (sph m).sphere.core)
        ((S1.t k).torusMap j '' modelPuncturedTorus4D)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ ≤ 9 / 32 →
          (S1.t k).torusMap j z ∉ sub24NarrowClosedShellUnionC Qv (1 / 512)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D, z ∈ torusChordOpenDom →
          9 / 32 ≤ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ →
          ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16 →
          (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)) ∧
      (∀ k j, S1.isParTorus k j →
        ∀ z ∈ modelPuncturedTorus4D,
          ¬ (z ∈ torusChordOpenDom ∧ ‖(euc4ToEuc2Prod (torusChordInv z)).1‖ < 5 / 16) →
          (S1.t k).torusMap j z ∈ sub24NarrowClosedShellUnionC Qv (1 / 256)) ∧
      (∀ k j, S1.isParTorus k j →
        (Qv.Q.S.whitney k).core (SwarmV5.swarmS1PuncPt Qv ⟨k, j⟩) ∉ Qv.swarmClosedTorusCarrier k) := by
  obtain ⟨ownProbe⟩ := s2b_exists_ownBaseProbe Qv hLift
  obtain ⟨S1, hClearU, hExt, hSplitU, hClosedLoc, ha, hρ, hδcap, hTorSph, hFirst, hSecond, hOuter, hParNotCar⟩ :=
    sub24Trim_stage1_twoShell_exactClear_withBounds Qv hLift hEx oc sph δ_local_cap hδ_local ε hε
      a_req ρ_req ha_req hρ_req (hZ_cl.union ownProbe.hZ_closed)
      (fun k => Disjoint.union_right (hZ_whit k) (ownProbe.hZ_whitney k))
      (fun k => Disjoint.union_right (hZ_col k) (ownProbe.hZ_collar k))
  have hClear : P1AStage4Stage1Clear ε Z_extra S1 := by
    refine ⟨hClearU.1, hClearU.2.1, hClearU.2.2.1, ?_,
      fun k => (hClearU.2.2.2.2.1 k).mono_right Set.subset_union_left, hClearU.2.2.2.2.2⟩
    intro k j; have hkj := hClearU.2.2.2.1 k j
    cases hk : S1.kind k j with
    | localFill =>
      rw [hk] at hkj
      exact ⟨hkj.1.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left)),
        hkj.2.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
    | parallelTorus =>
      rw [hk] at hkj; obtain ⟨Kn, hKn_cpt, hKn_sub, hKn_disj⟩ := hkj
      exact ⟨Kn, hKn_cpt, hKn_sub,
        hKn_disj.mono_right (Set.union_subset_union_left _ (Set.union_subset_union_left _ Set.subset_union_left))⟩
  have hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) ownProbe.Z_own_probe :=
    fun m => (hClearU.2.2.2.2.1 m).mono_right Set.subset_union_right
  exact ⟨S1, ⟨⟨hClear, hExt, v0Stage1NeckSplit516_mono_Z Set.subset_union_left hSplitU, ownProbe, hOwn⟩, hClosedLoc⟩,
    ha, hρ, hδcap, hTorSph, hFirst, hSecond, hOuter, hParNotCar⟩

end ProtectedTwoShellHandoff

#print axioms sub24Trim_stage1_twoShell_exactClear_withBounds
#print axioms sub24Trim_stage1_twoShell_closedLoc_withBounds

end Poincare4DModern.Core
