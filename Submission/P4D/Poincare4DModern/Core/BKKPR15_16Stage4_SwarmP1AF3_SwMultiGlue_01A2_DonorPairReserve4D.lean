/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstraV3B_02_TwoHitFingerPushAndExteriorDonor_4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03D2C1_StepDPostLoopHelpers4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Path Alpha — `SwMultiGlue_01A2`: Pairwise-Disjoint Reserved Donor Pairs `(D_{p,+}, D_{p,-})`
(`BKKPR15_16Stage4_SwarmP1AF3_SwMultiGlue_01A2_DonorPairReserve4D`)

Compact (<11 KB), zero-overhead `S2BPuncIdx Sel × Bool` donor-pair wrapper over compiled
`CdxAstraV3B_02.cdxAstraV3B_two_donor_families`, providing global pairwise-disjoint full thickened
tori, `LocallyFinite`, `cdxUltra25B_angularReserveUnion Qv` containment, full-width `v6StepDKbB Qv`
clearance (`hTor_clear`), distinct retained poles, receiving annuli, and full marked-crossing avoidance.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ReservedDonorPairs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {oc : Sub24OutwardCaps Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

lemma swMultiGlue_v6StepDKbB_subset_v0AllCapBdy :
    v6StepDKbB Qv ⊆ v0AllCapBdy Qv :=
  Set.iUnion_mono fun _ => Set.subset_union_right

private lemma swMultiGlue_partnerBase_finite (Sel : Extra05EPunctureSelection G) (k : Qv.Q.S.κ) :
    {p : S2BPuncIdx Sel | cdxAstra25_partnerBase Sel p = k}.Finite := by
  classical
  let J := {i : Fin (S1.T k).stage.toThickened.genus ⊕ Fin (S1.T k).stage.toThickened.genus //
    S1.isParTorus k ((Sum.elim id id i).cast (sep.hG_eq k))}
  let f : J → SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq := fun i => ⟨k, i⟩
  refine ((Set.finite_range f).biUnion fun y _ => s2b_inPunc_finite Sel y).subset ?_
  intro p hp
  have he : (Sel.partner p.1 p.2).1 ∈ Set.range f := by
    generalize h : (Sel.partner p.1 p.2).1 = y
    have hk : y.1 = k := h ▸ hp
    rcases y with ⟨l, i⟩
    change l = k at hk
    subst l
    exact ⟨i, rfl⟩
  exact mem_biUnion he rfl

private lemma swMultiGlue_full_donors_below_point (k : Qv.Q.S.κ) (m : M) :
    ∃ b > (0 : ℝ), ∀ (a w : ℝ) (ha : 0 < a) (hab : a ≤ 1 / 200)
      (hw : 0 < w) (hwb : w ≤ a / 8), a < b →
      m ∉ (SwarmV5.swarmLiftParTorus Qv hLift k false (extra05_abs_le_16_of_le ha hab) hw
        (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D := by
  classical
  by_cases hit : ∃ (a w : ℝ) (ha : 0 < a) (hab : a ≤ 1 / 200) (hw : 0 < w) (hwb : w ≤ a / 8),
      m ∈ (SwarmV5.swarmLiftParTorus Qv hLift k false (extra05_abs_le_16_of_le ha hab) hw
        (extra05_rho_le_32_of_le hab hwb)).torusMap '' swarmFullThickTorus4D
  · obtain ⟨a₀, w₀, ha₀, hab₀, hw₀, hwb₀, hm⟩ := hit
    refine ⟨a₀ / 2, half_pos ha₀, fun a w ha hab hw hwb hlt h => ?_⟩
    exact disjoint_left.mp
      (SwarmV5.swarmLiftParTorus_disjoint_same_label Qv hLift k false false
        ha hab hw hwb ha₀ hab₀ hw₀ hwb₀ (by linarith)) h hm
  · exact ⟨1, zero_lt_one, fun a w ha hab hw hwb _ hm => hit ⟨a, w, ha, hab, hw, hwb, hm⟩⟩

/-- Bool-indexed bank selector `(false ↦ D, true ↦ E)` over two `CdxAstraV3BDonorFamily Sel`. -/
def swMultiGluePairBank {Sel : Extra05EPunctureSelection G}
    (D E : CdxAstraV3BDonorFamily Sel) : Bool → CdxAstraV3BDonorFamily Sel
  | false => D
  | true => E

/-- Joint disjointness + marked-crossing avoidance predicate on a reserved donor pair `(D, E)`. -/
def SwMultiGlueDonorPairGood {Sel : Extra05EPunctureSelection G}
    (D E : CdxAstraV3BDonorFamily Sel) : Prop :=
  (∀ p q, Disjoint ((D.torus p).torusMap '' swarmFullThickTorus4D)
    ((E.torus q).torusMap '' swarmFullThickTorus4D)) ∧
  (∀ s (p q : S2BPuncIdx Sel),
    cdxAstra25_partnerBase Sel q = cdxAstra25_partnerBase Sel p →
    (G.C q.1).disc.core q.2.1 ∉ ((swMultiGluePairBank D E s).torus p).torusMap '' swarmFullThickTorus4D)

theorem swMultiGlue_donorPair_pair_disj_full {Sel : Extra05EPunctureSelection G}
    {D E : CdxAstraV3BDonorFamily Sel} (hGood : SwMultiGlueDonorPairGood D E) :
    Pairwise (Disjoint on fun q : S2BPuncIdx Sel × Bool =>
      ((swMultiGluePairBank D E q.2).torus q.1).torusMap '' swarmFullThickTorus4D) := by
  rintro ⟨p, s⟩ ⟨p', s'⟩ hne
  cases s <;> cases s'
  · exact D.properties.1 (fun h => hne (by subst h; rfl))
  · exact hGood.1 p p'
  · exact (hGood.1 p' p).symm
  · exact E.properties.1 (fun h => hne (by subst h; rfl))

theorem swMultiGlue_donorPair_locally_finite_full {Sel : Extra05EPunctureSelection G}
    (D E : CdxAstraV3BDonorFamily Sel) :
    LocallyFinite (fun q : S2BPuncIdx Sel × Bool =>
      ((swMultiGluePairBank D E q.2).torus q.1).torusMap '' swarmFullThickTorus4D) := by
  intro x
  obtain ⟨U₀, hU₀, hfin₀⟩ := D.properties.2.1 x
  obtain ⟨U₁, hU₁, hfin₁⟩ := E.properties.2.1 x
  refine ⟨U₀ ∩ U₁, Filter.inter_mem hU₀ hU₁, ?_⟩
  have hsub : {q : S2BPuncIdx Sel × Bool |
      ((((swMultiGluePairBank D E q.2).torus q.1).torusMap '' swarmFullThickTorus4D) ∩ (U₀ ∩ U₁)).Nonempty} ⊆
      (fun p => (p, false)) '' {p | ((D.torus p).torusMap '' swarmFullThickTorus4D ∩ U₀).Nonempty} ∪
      (fun p => (p, true)) '' {p | ((E.torus p).torusMap '' swarmFullThickTorus4D ∩ U₁).Nonempty} := by
    rintro ⟨p, s⟩ ⟨y, hy, hy0, hy1⟩
    cases s
    · exact Or.inl ⟨p, ⟨y, hy, hy0⟩, rfl⟩
    · exact Or.inr ⟨p, ⟨y, hy, hy1⟩, rfl⟩
  exact ((hfin₀.image _).union (hfin₁.image _)).subset hsub

theorem swMultiGlue_donorPair_poles_ne {Sel : Extra05EPunctureSelection G}
    {D E : CdxAstraV3BDonorFamily Sel} (hGood : SwMultiGlueDonorPairGood D E)
    {p p' : S2BPuncIdx Sel} {s s' : Bool} (hne : (p, s) ≠ (p', s')) :
    ((swMultiGluePairBank D E s).torus p).torusMap (torusChordMap 0) ≠
    ((swMultiGluePairBank D E s').torus p').torusMap (torusChordMap 0) := by
  have hmem : torusChordMap 0 ∈ swarmFullThickTorus4D := by
    rw [← (show euc2ProdToEuc4 ((0 : Euc 2), 0) = 0 from euc2ProdToEuc4CLM.map_zero)]
    exact SwarmV5.torusChordMap_mem_swarmFullThickTorus4D (by simp) (by simp)
  intro heq
  exact Set.disjoint_left.mp (swMultiGlue_donorPair_pair_disj_full hGood hne)
    ⟨_, hmem, rfl⟩ ⟨_, hmem, heq.symm⟩

theorem swMultiGlue_donorPair_recv_annulus_and_bB_clear {Sel : Extra05EPunctureSelection G}
    {D E : CdxAstraV3BDonorFamily Sel} (hGood : SwMultiGlueDonorPairGood D E)
    (p : S2BPuncIdx Sel) (s : Bool) :
    let T := (swMultiGluePairBank D E s).torus p
    let F := T.torusMap ∘ torusNormalScale (1 / 2)
    let Body := F '' modelPuncturedTorus4D
    let H := F ∘ torusChordMap
    Body ⊆ cdxUltra25B_angularReserveUnion Qv ∧
    Disjoint Body (v6StepDKbB Qv) ∧
    ∃ (c : ℝ) (A : Cdx25B2RegularAnnulus M),
      0 < c ∧ c < 1 / 4 ∧
      (∀ q : attachingRegion, A.F (handleToEuc4 q.1) = H (euc2ProdToEuc4 (c • q.1.1.1, q.1.2.1))) ∧
      (∀ q : attachingRegion, A.F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
        H (euc2ProdToEuc4 ((1 / 4 : ℝ) • q.1.1.1, q.1.2.1))) ∧
      A.F '' cdx25B_annulus ∩ Body = H '' cdxUltra25_literalDonorRimDom ∧
      Disjoint (A.F '' cdx25B_openAnnulus) Body ∧
      (∀ k, Disjoint (Body ∪ A.F '' cdx25B_annulus) (S1.T k).stage.toThickened.thickening) ∧
      Disjoint (Body ∪ A.F '' cdx25B_annulus) (v0AllCapBdy Qv) ∧
      Disjoint (Body ∪ A.F '' cdx25B_annulus) (v6StepDKbB Qv) ∧
      HasControlDiameter r (stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill))
        (Body ∪ A.F '' cdx25B_annulus) ∧
      (∀ p' s', (p', s') ≠ (p, s) →
        Disjoint (Body ∪ A.F '' cdx25B_annulus)
          (((swMultiGluePairBank D E s').torus p').torusMap '' swarmFullThickTorus4D)) ∧
      (∀ k, Disjoint (Body ∪ A.F '' cdx25B_annulus)
        (SwarmV5.swarmRound2ExactDualCore Qv k (sep.M_B1 k))) := by
  intro T F Body H
  obtain ⟨hres, c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hWall, hSmall, hSub⟩ :=
    cdxAstraV3B_donor_receiving_annulus (swMultiGluePairBank D E s) p
  refine ⟨hres, (hWall.mono_left subset_union_left).mono_right swMultiGlue_v6StepDKbB_subset_v0AllCapBdy,
    c, A, hc, hc', hIn, hOut, hRim, hOpen, hSt, hWall,
    hWall.mono_right swMultiGlue_v6StepDKbB_subset_v0AllCapBdy, hSmall,
    fun p' s' hne => (swMultiGlue_donorPair_pair_disj_full hGood (Ne.symm hne)).mono_left hSub,
    fun k => ((swMultiGluePairBank D E s).properties.2.2.2.1 p k).mono_left hSub⟩

/-- Unconditional existence of pairwise-disjoint reserved donor pairs `(D_{p,+}, D_{p,-})` inside
`cdxUltra25B_angularReserveUnion Qv` below any positive per-label cutoff, avoiding all marked
crossing points on each receiving label. -/
theorem swMultiGlue_reserved_donor_pairs_actual (Sel : Extra05EPunctureSelection G)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z : Set M}
    (hClear : V0Stage1ClearV3_ClosedLoc ε (Z ∪ cdxUltra25B_angularReserveUnion Qv) S1)
    (cut : Qv.Q.S.κ → ℝ) (hcut : ∀ k, 0 < cut k) :
    ∃ D E : CdxAstraV3BDonorFamily Sel,
      SwMultiGlueDonorPairGood D E ∧
      (∀ s p, (swMultiGluePairBank D E s).num.offset p ≤ cut (cdxAstra25_partnerBase Sel p)) := by
  classical
  let lab := cdxAstra25_partnerBase Sel
  choose d hd hoff using swMultiGlue_full_donors_below_point (Qv := Qv) (hLift := hLift)
  let J (l : Qv.Q.S.κ) := (swMultiGlue_partnerBase_finite Sel l).toFinset
  let b (l : Qv.Q.S.κ) : ℝ :=
    if h : (J l).Nonempty then
      min (cut l) (((J l).inf' h (fun q => d l ((G.C q.1).disc.core q.2.1))) / 2)
    else cut l
  have hb_pos : ∀ l, 0 < b l := fun l => by
    dsimp only [b]
    split_ifs with h
    · exact lt_min (hcut l) (half_pos ((Finset.lt_inf'_iff h).mpr fun q _ => hd l _))
    · exact hcut l
  have hb_le : ∀ l, b l ≤ cut l := fun l => by
    dsimp only [b]; split_ifs; exact min_le_left _ _; exact le_rfl
  obtain ⟨D, E, hD, hE, hDE⟩ := cdxAstraV3B_two_donor_families Sel hFull hClear b hb_pos
  have hOff (F : CdxAstraV3BDonorFamily Sel) (hF : ∀ p, F.num.offset p ≤ b (lab p))
      (p q : S2BPuncIdx Sel) (hqp : lab q = lab p) :
      (G.C q.1).disc.core q.2.1 ∉ (F.torus p).torusMap '' swarmFullThickTorus4D := by
    have hqJ : q ∈ J (lab p) := (swMultiGlue_partnerBase_finite Sel _).mem_toFinset.mpr hqp
    have hlt : F.num.offset p < d (lab p) ((G.C q.1).disc.core q.2.1) := by
      have hinf : b (lab p) ≤ d (lab p) ((G.C q.1).disc.core q.2.1) / 2 := by
        dsimp only [b]
        rw [dite_eq_left ⟨q, hqJ⟩]
        exact (min_le_right _ _).trans (div_le_div_of_nonneg_right (Finset.inf'_le _ hqJ) (by norm_num))
      linarith [hF p, hd (lab p) ((G.C q.1).disc.core q.2.1)]
    have hcanon : (F.torus p).torusMap =
        (SwarmV5.swarmLiftParTorus Qv hLift (lab p) false
          (extra05_abs_le_16_of_le (F.num.offset_pos p) (F.num.offset_le p))
          (F.num.width_pos p)
          (extra05_rho_le_32_of_le (F.num.offset_le p) (F.num.width_le p))).torusMap :=
      funext (F.torus p).torusMap_eq
    rw [hcanon]
    exact hoff (lab p) _ _ _ (F.num.offset_pos p) (F.num.offset_le p)
      (F.num.width_pos p) (F.num.width_le p) hlt
  refine ⟨D, E, ⟨hDE, fun s p q hqp => ?_⟩, fun s p => ?_⟩
  · cases s
    · exact hOff D hD p q hqp
    · exact hOff E hE p q hqp
  · cases s
    · exact (hD p).trans (hb_le _)
    · exact (hE p).trans (hb_le _)

end ReservedDonorPairs

#print axioms swMultiGlue_v6StepDKbB_subset_v0AllCapBdy
#print axioms swMultiGlue_donorPair_pair_disj_full
#print axioms swMultiGlue_donorPair_locally_finite_full
#print axioms swMultiGlue_donorPair_poles_ne
#print axioms swMultiGlue_donorPair_recv_annulus_and_bB_clear
#print axioms swMultiGlue_reserved_donor_pairs_actual

end Poincare4DModern.Core
