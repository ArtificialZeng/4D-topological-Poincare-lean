import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2_01_Skeleton4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_03_Stage4Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 Stage-4 Sub2 — Module 02: Native Scale Fill Budget, Handoff Assembly & Stage-4 Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_S2_02_NativeScaleAndHandoff4D`)

Unconditionally discharges **2 of the 5** named second-level sublemmas from `01_Skeleton4D` and
bridges `F3S2Round1Stage2HandoffHyp` cleanly to `P1AStage4Sub2_Round1BranchHandoff` (from
`SwarmP1AExtra_03_Stage4Reduction4D`):

1. **Native Scale Inequalities (`NativeScaleInequalities`)**:
   - `f3s2_scale_twoRoundEta_le_chain3_nativeFill`:
     `stage4TwoRoundEta_v4 η_fill t ≤ chainControlRadius (f3s2NativeFillRadius η_fill) 3 t`,
     eliminating the 54× `stage4LoopFillRadius_A3` overflow (`v6attack_scale_loopFill_eq_54_mul_topCap`).
   - `f3s2_scale_pieceRadius_le_nativeFill`:
     `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ f3s2NativeFillRadius η_fill t`.
   - `f3s2_scale_loopFill_twoRoundEta_le_guidePiece`:
     `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ SwarmV5.swarmGuidePieceRadius η_fill t`.
2. **Unconditional Proof of Sublemma 1 (`f3s2_sub1_nativeScaleFillBudget`)**:
   - Directly extracts simultaneous `SwarmFilledPairing` and closed locally-finite union `Z_fill`
     at native `f3s2NativeFillRadius η_fill` (`≤ chain3(topCap)`), completely eliminating the 54×
     `stage4LoopFillRadius_A3` overflow (`v6attack_scale_loopFill_eq_54_mul_topCap`).
3. **Unconditional Proof of Sublemma 5 (`f3s2_sub5_round1BranchHandoffAssembly`)**:
   - Assembles any exact-neck/slab-clear `SwarmV5.SwarmOblig2BBranchResolution` +
     `SwarmV5.SwarmOblig2BStage1KindClear S1` into literal `F3S2Round1Stage2Output S1
     (SwarmV5.swarmGuidePieceRadius η_fill)` via `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches`.
4. **Clean Outward Caps & Stage-4 Reduction Bridge (`OutwardCapsAndStage4Bridge`)**:
   - `F3S2CleanOutwardCaps.isClosed_carrierUnion`, `.disj_whitney`, `.disj_collar`.
   - `exists_f3s2Stage1Clear_of_outCaps` (unconditional Stage-1 existence via
     `SwarmV5Geom.swarmV5Geom_stage1_exactClear_avoiding_closed`).
   - `f3s2_p1aStage4Sub2_of_handoffHyp` (bridges `F3S2Round1Stage2HandoffHyp` directly into
     `P1AStage4Sub2_Round1BranchHandoff Extra P1AStage4Round1CleanInv`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`, with 0 `sorry`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: Native Scale-Budget Inequalities -/

section NativeScaleInequalities

/-- Native `stage4TwoRoundEta_v4 η_fill` sits TWO full `chainControlRadius _ 3` steps below
`SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill)`, i.e., strictly below
`chain3 (f3s2NativeFillRadius η_fill)`, AND every `cornerChart` radius sits below
`f3s2NativeFillRadius η_fill`. -/
theorem f3s2_scale_twoRoundEta_and_piece_le_nativeFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (f3s2NativeFillRadius η_fill) 3 (by omega) t ∧
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ f3s2NativeFillRadius η_fill t := by
  have hsmall (ε : ControlRadius) : stage4PieceRadius_A3 ε t ≤ ε t / 7680 := by
    rw [stage4PieceRadius_eq_div_A3]
    exact div_le_div_of_nonneg_right (stage4TargetRadius_lt_etaFill_A3 ε t).le (by norm_num)
  have h1 : stage4TwoRoundEta_v4 η_fill t ≤
      stage4GropeTargetRadius_A3 η_fill t / (7680 * 7680 * 7680) := by
    unfold stage4TwoRoundEta_v4
    have hp1 := hsmall (stage4PieceRadius_A3 (stage4PieceRadius_A3 η_fill))
    have hp2 := hsmall (stage4PieceRadius_A3 η_fill)
    have hp3 := stage4PieceRadius_eq_div_A3 η_fill t
    linarith [(stage4GropeTargetRadius_A3 η_fill).pos t]
  have htop : SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t =
      stage4GropeTargetRadius_A3 η_fill t / 20736 := by
    unfold SwarmV5.swarmTwoRoundTopCapRadius SwarmV5.swarmTwoRoundBranchSubRadius
      SwarmV5.swarmGuidePieceRadius SwarmV5.swarmGuideGropeTightRadius
    repeat' rw [chainControlRadius_eq_div_of_one_lipschitz _
      (chainControlRadius_one_lipschitz _ (by omega))]
    rw [chainControlRadius_eq_div_of_one_lipschitz _
      (stage4GropeTargetRadius_one_lipschitz_A3 η_fill)]
    norm_num; ring
  have htop_1lip : ∀ x y : HalfLine,
      |SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) x -
        SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) y| ≤
        dist x y := by
    unfold SwarmV5.swarmTwoRoundTopCapRadius
    exact chainControlRadius_one_lipschitz _ (by omega)
  have hc1 : f3s2NativeFillRadius η_fill t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12) := by
    unfold f3s2NativeFillRadius
    rw [chainControlRadius_eq_div_of_one_lipschitz _ htop_1lip, htop]; norm_num; ring
  have hc2 : chainControlRadius (f3s2NativeFillRadius η_fill) 3 (by omega) t =
      stage4GropeTargetRadius_A3 η_fill t / (20736 * 12 * 12) := by
    have hnat_1lip : ∀ x y : HalfLine,
        |f3s2NativeFillRadius η_fill x - f3s2NativeFillRadius η_fill y| ≤ dist x y := by
      unfold f3s2NativeFillRadius
      exact chainControlRadius_one_lipschitz _ (by omega)
    rw [chainControlRadius_eq_div_of_one_lipschitz _ hnat_1lip, hc1]; norm_num; ring
  have hpos : 0 < stage4GropeTargetRadius_A3 η_fill t := (stage4GropeTargetRadius_A3 η_fill).pos t
  have hpiece := hsmall (stage4TwoRoundEta_v4 η_fill)
  constructor
  · rw [hc2]; linarith
  · rw [hc1]; linarith

/-- Native `stage4TwoRoundEta_v4 η_fill` sits strictly below `chain3 (f3s2NativeFillRadius η_fill)`. -/
theorem f3s2_scale_twoRoundEta_le_chain3_nativeFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4TwoRoundEta_v4 η_fill t ≤
      chainControlRadius (f3s2NativeFillRadius η_fill) 3 (by omega) t :=
  (f3s2_scale_twoRoundEta_and_piece_le_nativeFill η_fill t).1

/-- Every Stage-3 `cornerChart` radius `stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill)` sits
strictly below `f3s2NativeFillRadius η_fill` (`= chain3(topCap)`). -/
theorem f3s2_scale_pieceRadius_le_nativeFill (η_fill : ControlRadius) (t : HalfLine) :
    stage4PieceRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤ f3s2NativeFillRadius η_fill t :=
  (f3s2_scale_twoRoundEta_and_piece_le_nativeFill η_fill t).2

/-- `f3s2NativeFillRadius η_fill ≤ swarmTwoRoundTopCapRadius (swarmGuidePieceRadius η_fill)`. -/
theorem f3s2_scale_nativeFill_le_topCap (η_fill : ControlRadius) (t : HalfLine) :
    f3s2NativeFillRadius η_fill t ≤
      SwarmV5.swarmTwoRoundTopCapRadius (SwarmV5.swarmGuidePieceRadius η_fill) t :=
  chainControlRadius_le_self _ (by omega) t

/-- `swarmTwoRoundTopCapRadius η ≤ η`. -/
theorem f3s2_scale_topCap_le_self (η : ControlRadius) (t : HalfLine) :
    SwarmV5.swarmTwoRoundTopCapRadius η t ≤ η t :=
  (chainControlRadius_le_self _ (by omega) t).trans (chainControlRadius_le_self _ (by omega) t)

/-- `f3s2NativeFillRadius η_fill ≤ SwarmV5.swarmGuidePieceRadius η_fill`. -/
theorem f3s2_scale_nativeFill_le_guidePiece (η_fill : ControlRadius) (t : HalfLine) :
    f3s2NativeFillRadius η_fill t ≤ SwarmV5.swarmGuidePieceRadius η_fill t :=
  (f3s2_scale_nativeFill_le_topCap η_fill t).trans (f3s2_scale_topCap_le_self _ t)

/-- `.localFill` Stage-1 open-ball control radius `stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill)`
sits strictly inside `SwarmV5.swarmGuidePieceRadius η_fill` (discharging `hLoopLe` in
`SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches`). -/
theorem f3s2_scale_loopFill_twoRoundEta_le_guidePiece (η_fill : ControlRadius) (t : HalfLine) :
    stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      SwarmV5.swarmGuidePieceRadius η_fill t := by
  have h1 : stage4LoopFillRadius_A3 (stage4TwoRoundEta_v4 η_fill) t ≤
      stage4TwoRoundEta_v4 η_fill t := by
    unfold stage4LoopFillRadius_A3 stage4CapSepRadius_A3
    exact ((chainControlRadius_le_self _ (by omega) t).trans
      (chainControlRadius_le_self _ (by omega) t)).trans
      (stage4TargetRadius_lt_etaFill_A3 (stage4TwoRoundEta_v4 η_fill) t).le
  have h2 : stage4TwoRoundEta_v4 η_fill t ≤ f3s2NativeFillRadius η_fill t :=
    (f3s2_scale_twoRoundEta_le_chain3_nativeFill η_fill t).trans
      (chainControlRadius_le_self _ (by omega) t)
  exact (h1.trans h2).trans (f3s2_scale_nativeFill_le_guidePiece η_fill t)

end NativeScaleInequalities

/-! ## Section 2: Unconditional Discharge of Sublemma 1 (`F3S2Sub1_NativeScaleFillBudget`) -/

section Sublemma1NativeFill

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Native-scale locally-finite closed union of transferred filling discs at
`f3s2NativeFillRadius η_fill` (`≤ chain3(topCap)`), replacing the 54×-overflowing
`stage4LoopFillRadius_A3 η_fill` in `SwarmV5.swarm_guide_twoRound_filled_union_closed`. -/
theorem f3s2_native_filled_union_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r
      (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P) :
    ∃ ε : SwarmV5.SwarmV4CapLabel Qv → ℝ,
      (∀ i, 0 < ε i ∧ ε i ≤ 1 / 4) ∧
      ∀ (F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε),
        ∃ (pair : ∀ a b : F.Idx,
            SwarmV5.SwarmFilledPairing r (f3s2NativeFillRadius η_fill) Qv.Q.bodyObstacle_v4
              (F.cap a).disc.core (F.cap b).disc.core
              {p : ClosedD2 × ClosedD2 |
                (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
                (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
              (fun p => manifoldTransverseSign4D P.orient
                (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1))
          (Z_fill : Set M),
          IsClosed Z_fill ∧
          Disjoint Z_fill Qv.Q.bodyObstacle_v4 ∧
          (∀ (a b : F.Idx) (p : {p : ClosedD2 × ClosedD2 |
              (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
              (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}),
            ∃ D : C(ClosedD2, M),
              (∀ z : BoundaryS1, D (boundaryS1ToD2 z) =
                whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
                  p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
                  ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) z) ∧
              Set.range D ⊆ Z_fill ∧
              HasControlDiameter r (f3s2NativeFillRadius η_fill) (Set.range D)) ∧
          (∀ (hLift : SwarmCliffordModelLiftEq_v5 Qv) (l : Qv.Q.S.κ) (sgn : Bool)
              {α ρ : ℝ} (hα : |α| ≤ 1 / 16) (hρ0 : 0 < ρ) (hρ : ρ ≤ 1 / 32),
            Disjoint
              ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).torusMap ''
                swarmFullThickTorus4D) Z_fill) := by
  classical
  obtain ⟨ε, hε, hThresh⟩ :=
    SwarmV5.swarm_v4_simultaneous_parallel_subcap_filled Qv (f3s2NativeFillRadius η_fill)
      (f3s2_scale_twoRoundEta_le_chain3_nativeFill η_fill)
  refine ⟨ε, hε, fun F => ?_⟩
  have hPairNE (a b : F.Idx) :
      Nonempty (SwarmV5.SwarmFilledPairing r (f3s2NativeFillRadius η_fill) Qv.Q.bodyObstacle_v4
        (F.cap a).disc.core (F.cap b).disc.core
        {p : ClosedD2 × ClosedD2 |
          (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
          (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
        (fun p => manifoldTransverseSign4D P.orient
          (discCoreMap4D (F.cap a).disc) (discCoreMap4D (F.cap b).disc) p.1.1 p.2.1)) :=
    hThresh (F.label a) (F.label b) (F.sgn a) (F.sgn b)
      (F.offset_le a) (F.offset_le b) (F.width_pos a) (F.width_pos b)
      (F.width_le a) (F.width_le b) (F.offset_lt a) (F.offset_lt b)
  let pair (a b : F.Idx) := Classical.choice (hPairNE a b)
  let S_ab (a b : F.Idx) :=
    {p : ClosedD2 × ClosedD2 |
      (F.label a, p.1, F.offset a) ≠ (F.label b, p.2, F.offset b) ∧
      (F.cap a).disc.core p.1 = (F.cap b).disc.core p.2}
  choose D_ab hD_bdry hD_disj hD_small using fun a b (p : S_ab a b) => (pair a b).fill p
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let U_pair (ab : F.Idx × F.Idx) : Set M := ⋃ p : S_ab ab.1 ab.2, Set.range (D_ab ab.1 ab.2 p)
  have hCap_sub_car (a : F.Idx) :
      Set.range (F.cap a).disc.core ⊆ (Qv.Q.transverseSurface (F.label a).1).carrier :=
    ((F.cap a).disc.range_core_subset.trans
      ((Qv.capSmooth (F.label a).1 (F.label a).2).swarmParSubCap_range_subset
        (F.sgn a) (F.offset_le a) (F.width_pos a) (F.width_le a))).trans
      (Qv.swarm_cap_range_sub_carrier (F.label a).1 (F.label a).2)
  have hD_meets_car (a b : F.Idx) (p : S_ab a b) :
      (Set.range (D_ab a b p) ∩ (Qv.Q.transverseSurface (F.label a).1).carrier).Nonempty := by
    refine ⟨D_ab a b p (boundaryS1ToD2 basePointS1), ⟨boundaryS1ToD2 basePointS1, rfl⟩, ?_⟩
    rw [hD_bdry a b p basePointS1]
    have h0 : (basePointS1 : Euc 2) 1 = 0 := rfl
    have h1 : (basePointS1 : Euc 2) 0 = 1 := rfl
    have heq : whitneySegLoop (F.cap a).disc.core (F.cap b).disc.core
        p.1.1 ((pair a b).inv p).1.1 p.1.2 ((pair a b).inv p).1.2
        ((pair a b).hit p) ((pair a b).hit ((pair a b).inv p)) basePointS1 =
        (F.cap a).disc.core p.1.1 := by
      simp only [whitneySegLoop, ContinuousMap.coe_mk, h0, le_refl, ↓reduceIte]
      congr 1; apply Subtype.ext; simp [closedD2Seg, h1]
    rw [heq]; exact hCap_sub_car a ⟨p.1.1, rfl⟩
  have hFin_b (a : F.Idx) : {b : F.Idx | (S_ab a b).Nonempty}.Finite := by
    have hcar_cpt : IsCompact (Qv.Q.transverseSurface (F.label a).1).carrier :=
      (Qv.Q.transverseSurface (F.label a).1).isCompact_carrier
    have hFin_k : {k : Qv.Q.S.κ |
        ((Qv.Q.transverseSurface (F.label a).1).carrier ∩
          (Qv.Q.transverseSurface k).carrier).Nonempty}.Finite := by
      choose U hU_nhds hU_fin using fun x => Qv.Q.transverse_lf x
      obtain ⟨s, hs⟩ := hcar_cpt.elim_nhds_subcover U (fun x _ => hU_nhds x)
      refine (s.finite_toSet.biUnion fun x _ => hU_fin x).subset ?_
      rintro k ⟨y, hy1, hy2⟩
      obtain ⟨x, hx, hyU⟩ := mem_iUnion₂.mp (hs.2 hy1)
      exact mem_biUnion hx ⟨y, hy2, hyU⟩
    refine (hFin_k.biUnion fun k _ => F.finite_fiber k).subset ?_
    rintro b ⟨p, hp⟩
    refine mem_biUnion ?_ rfl
    exact ⟨(F.cap a).disc.core p.1, hCap_sub_car a ⟨p.1, rfl⟩,
      hp.2 ▸ hCap_sub_car b ⟨p.2, rfl⟩⟩
  let U_k (k : Qv.Q.S.κ) : Set M :=
    ⋃ (a : {a : F.Idx // (F.label a).1 = k}),
      ⋃ (b : {b : F.Idx // (S_ab a.1 b).Nonempty}), U_pair (a.1, b.1)
  have hUk_cpt (k : Qv.Q.S.κ) : IsCompact (U_k k) := by
    have : Finite {a : F.Idx // (F.label a).1 = k} := (F.finite_fiber k).to_subtype
    refine isCompact_iUnion fun a => ?_
    have : Finite {b : F.Idx // (S_ab a.1 b).Nonempty} := (hFin_b a.1).to_subtype
    refine isCompact_iUnion fun b => ?_
    have : Finite (S_ab a.1 b.1) := (pair a.1 b.1).finite.to_subtype
    exact isCompact_iUnion fun p => isCompact_range (D_ab a.1 b.1 p).continuous
  have hUk_lf : LocallyFinite U_k := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨C, _, hC⟩ := exists_bound_controlRadius_on_Iic (f3s2NativeFillRadius η_fill) R
    refine ⟨R + C, ?_⟩
    intro k x hx hxr
    rcases mem_iUnion.mp hx with ⟨a, ha⟩
    rcases mem_iUnion.mp ha with ⟨b, hb⟩
    rcases mem_iUnion.mp hb with ⟨p, hp⟩
    obtain ⟨y, hyD, hyCar⟩ := hD_meets_car a.1 b.1 p
    have hd := (hD_small a.1 b.1 p x hp y hyD).le.trans (hC _ hxr)
    have hd' : |(r x).1 - (r y).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
    exact ⟨y, a.2 ▸ hyCar, by linarith [(abs_le.mp hd').1]⟩
  let Z_fill : Set M := ⋃ k : Qv.Q.S.κ, U_k k
  have hZ_closed : IsClosed Z_fill := hUk_lf.isClosed_iUnion fun k => (hUk_cpt k).isClosed
  have hZ_disj : Disjoint Z_fill Qv.Q.bodyObstacle_v4 :=
    disjoint_iUnion_left.mpr fun k =>
      disjoint_iUnion_left.mpr fun a =>
        disjoint_iUnion_left.mpr fun b =>
          disjoint_iUnion_left.mpr fun p => hD_disj a.1 b.1 p
  refine ⟨pair, Z_fill, hZ_closed, hZ_disj, ?_, ?_⟩
  · intro a b p
    refine ⟨D_ab a b p, hD_bdry a b p, ?_, hD_small a b p⟩
    have hne : (S_ab a b).Nonempty := ⟨p.1, p.2⟩
    exact (subset_iUnion (fun p' : S_ab a b => Set.range (D_ab a b p')) p).trans
      ((subset_iUnion (fun b' : {b' : F.Idx // (S_ab a b').Nonempty} => U_pair (a, b'.1)) ⟨b, hne⟩).trans
        ((subset_iUnion (fun a' : {a' : F.Idx // (F.label a').1 = (F.label a).1} =>
            ⋃ (b' : {b' : F.Idx // (S_ab a'.1 b').Nonempty}), U_pair (a'.1, b'.1)) ⟨a, rfl⟩).trans
          (subset_iUnion U_k (F.label a).1)))
  · intro hLift l sgn α ρ hα hρ0 hρ
    exact hZ_disj.symm.mono_left
      ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).subset_body_union_puncture.trans
        ((subset_iUnion (fun m => (Qv.Q.transverseSurface m).body.thickening ∪
          Set.range (Qv.Q.torusPuncture m).framing) l).trans subset_union_right))

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA 1 (`f3s2_sub1_nativeScaleFillBudget`)**:
Proves `F3S2Sub1_NativeScaleFillBudget` directly at native `f3s2NativeFillRadius η_fill`
(`≤ chain3(topCap)`), eliminating the 54× `stage4LoopFillRadius_A3` overflow completely. -/
theorem f3s2_sub1_nativeScaleFillBudget : F3S2Sub1_NativeScaleFillBudget := by
  classical
  intro η_fill M _ _ _ _ r K ι P Qv
  obtain ⟨ε, hε, hClosed⟩ := f3s2_native_filled_union_closed Qv
  refine ⟨ε, hε, fun {hLift} S1 hOff => ?_⟩
  let capIdx (l : Qv.Q.S.κ) (isB : Bool) : PreparedCapIndex (Qv.Q.transverseSurface l) :=
    if isB then Sum.inr ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
    else Sum.inl ((0 : Fin 1).cast (Qv.Q.genus_one l).symm)
  let F : SwarmV5.SwarmSelectedParSubcapFamily Qv ε := {
    Idx := SwarmV5.SwarmCombinedCapIdx S1
    label := Sum.elim
      (fun p => ⟨S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2,
        capIdx (S1.parTorusLabel p.1.1 p.1.2.1 p.1.2.2) p.2⟩)
      (fun p => ⟨p.1, capIdx p.1 p.2⟩)
    finite_fiber := fun l => by
      have h1 := S1.parTorus_finite_fiber l
      have hL : (Sum.inl '' ({x : SwarmV5.SwarmStage1ParPunctureIdx S1 |
          S1.parTorusLabel x.1 x.2.1 x.2.2 = l} ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        (h1.prod (Set.toFinite _)).image Sum.inl
      have hR : (Sum.inr '' (({l} : Set Qv.Q.S.κ) ×ˢ (Set.univ : Set Bool)) :
          Set (SwarmV5.SwarmCombinedCapIdx S1)).Finite :=
        ((Set.finite_singleton l).prod (Set.toFinite _)).image Sum.inr
      refine (hL.union hR).subset ?_
      rintro (⟨x, b⟩ | ⟨m, b⟩) hmem
      · exact Or.inl ⟨(x, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
      · exact Or.inr ⟨(m, b), ⟨hmem, Set.mem_univ b⟩, rfl⟩
    sgn := Sum.elim (fun p => S1.parTorusSgn p.1.1 p.1.2.1 p.1.2.2) (fun _ => false)
    offset := Sum.elim
      (fun p => if p.2 then -(8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
                else 8 * S1.parTorusAlpha p.1.1 p.1.2.1 p.1.2.2)
      (fun _ => 0)
    width := Sum.elim (fun p => S1.parTorusRho p.1.1 p.1.2.1 p.1.2.2) (fun _ => 1 / 32)
    offset_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · have hα := (S1.parTorus_bounds x.1 x.2.1 x.2.2).1
        cases b
        · simp only [Sum.elim_inl, Bool.false_eq_true, ↓reduceIte]
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
        · simp only [Sum.elim_inl, ↓reduceIte]
          rw [abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]; linarith
      · simp
    offset_lt := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · cases b <;> dsimp only [capIdx]
        · exact (hOff x).1
        · exact (hOff x).2
      · simp only [Sum.elim_inr, abs_zero]
        exact (hε _).1
    width_pos := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.1
      · norm_num
    width_le := by
      rintro (⟨x, b⟩ | ⟨m, b⟩)
      · exact (S1.parTorus_bounds x.1 x.2.1 x.2.2).2.2
      · norm_num }
  obtain ⟨pair, Z_fill, hZ_cl, hZ_disj, hFill, hPar⟩ := hClosed F
  exact ⟨F, rfl, pair, Z_fill, hZ_cl, hZ_disj, hFill,
    fun l sgn α ρ hα hρ0 hρ => hPar hLift l sgn hα hρ0 hρ⟩

end Sublemma1NativeFill

/-! ## Section 3: Unconditional Discharge of Sublemma 5 (`F3S2Sub5_Round1BranchHandoffAssembly`) -/

section Sublemma5HandoffAssembly

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **UNCONDITIONAL DISCHARGE OF SUBLEMMA 5 (`f3s2_sub5_round1BranchHandoffAssembly`)**:
Assembles any exact-neck/slab-clear `SwarmV5.SwarmOblig2BBranchResolution` and
`SwarmV5.SwarmOblig2BStage1KindClear S1` into literal `F3S2Round1Stage2Output S1
(SwarmV5.swarmGuidePieceRadius η_fill)` via `SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches`. -/
theorem f3s2_sub5_round1BranchHandoffAssembly : F3S2Sub5_Round1BranchHandoffAssembly := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift S1 hKindClear R hR_exact
  obtain ⟨S2, hBA, hBB, hOA, hOB⟩ :=
    SwarmV5.swarm_oblig2B_stage2_of_pushedDown_branches S1
      (f3s2_scale_loopFill_twoRoundEta_le_guidePiece η_fill) R
  have hLocBall_clear (k l : Qv.Q.S.κ) (j : Fin (S1.T l).stage.toThickened.genus)
      (hnot : ¬ S1.isParTorus l (j.cast (R.hG_eq l))) :
      Disjoint
        ((S1.B.base l).F (S1.ρ l) '' (handleToEuc4 '' {p : StandardHandle |
          ‖(p.1 : Euc 2) - (S1.C l).u (j.cast (R.hG_eq l))‖ < (S1.δ l).1 (j.cast (R.hG_eq l)) ∧
          (p.2 : Euc 2) ∈ OpenD2}))
        (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := by
    have hk := hKindClear l (j.cast (R.hG_eq l))
    cases hkind : S1.kind l (j.cast (R.hG_eq l)) with
    | parallelTorus =>
        exact False.elim (hnot (by simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hkind]))
    | localFill =>
        simp only [hkind] at hk
        refine hk.1.mono ?_ ((subset_iUnion _ k).trans subset_union_left)
        exact Set.image_mono (Set.image_mono (by exact fun _ hp => hp.1.le))
  refine ⟨{
    S2_r1 := S2
    bodyA_exact_clear := fun k l j => by
      refine Disjoint.mono_left (hBA l j) ?_
      unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv
      dsimp only
      split_ifs with h
      · exact (hR_exact k l j h).1.mono_left subset_union_left
      · exact hLocBall_clear k l j h
    bodyB_exact_clear := fun k l j => by
      refine Disjoint.mono_left (hBB l j) ?_
      unfold SwarmV5.SwarmOblig2BBranchResolution.totalBodyEnv
      dsimp only
      split_ifs with h
      · exact (hR_exact k l j h).2.mono_left subset_union_left
      · exact hLocBall_clear k l j h
    openCapsA_exact_clear := fun k l j => by
      refine Disjoint.mono_left (hOA l j) ?_
      unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv
      dsimp only
      split_ifs with h
      · exact (hR_exact k l j h).1.mono_left subset_union_right
      · exact hLocBall_clear k l j h
    openCapsB_exact_clear := fun k l j => by
      refine Disjoint.mono_left (hOB l j) ?_
      unfold SwarmV5.SwarmOblig2BBranchResolution.totalOpenCapsEnv
      dsimp only
      split_ifs with h
      · exact (hR_exact k l j h).2.mono_left subset_union_right
      · exact hLocBall_clear k l j h }⟩

end Sublemma5HandoffAssembly

/-! ## Section 4: Clean Outward Caps & Bridge to `P1AStage4Sub2_Round1BranchHandoff` -/

section OutwardCapsAndStage4Bridge

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Every clean outward cap union `outCaps.carrierUnion` is **closed** (locally finite union of
compact framings anchored on `Qv.Q.transverseSurface k` and `Qv.Q.cornerChart k`). -/
theorem F3S2CleanOutwardCaps.isClosed_carrierUnion
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift) :
    IsClosed outCaps.carrierUnion := by
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have hK_cpt (k : Qv.Q.S.κ) :
      IsCompact (Set.range (outCaps.capA k).disc.framing ∪ Set.range (outCaps.capB k).disc.framing) :=
    (isCompact_range (outCaps.capA k).disc.framing.continuous).union
      (isCompact_range (outCaps.capB k).disc.framing.continuous)
  have hLF : LocallyFinite (fun k : Qv.Q.S.κ =>
      Set.range (outCaps.capA k).disc.framing ∪ Set.range (outCaps.capB k).disc.framing) := by
    have hCar_sub_lf : LocallyFinite (fun k : Qv.Q.S.κ =>
        (Qv.Q.transverseSurface k).carrier ∪ (Qv.Q.cornerChart k).chart.imgBall) := by
      refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
      intro R
      obtain ⟨C, hC0, hC⟩ := exists_bound_controlRadius_on_Iic (stage4PieceRadius_A3 η) R
      refine ⟨R + C, fun k x hx hxr => ?_⟩
      rcases hx with hxCar | hxBall
      · exact ⟨x, hxCar, by linarith⟩
      · let pa : attachingRegion :=
          ⟨(⟨basePointS1.1, sphere_subset_closedBall basePointS1.2⟩,
            ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
        let y₀ : M := (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing pa.1)
        have hy₀_body : y₀ ∈ (Qv.Q.transverseSurface k).body.thickening := by
          rw [hLift.body_thickening_eq k]
          refine ⟨swarmModelMeridianB.framing pa.1, ?_, rfl⟩
          rw [swarmModelMeridianB.agrees_boundary pa]
          exact swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨pa, rfl⟩
        have hy₀_car : y₀ ∈ (Qv.Q.transverseSurface k).carrier := Or.inl (Or.inl hy₀_body)
        have hy₀_ball : y₀ ∈ (Qv.Q.cornerChart k).chart.imgBall := by
          have hsub := (Qv.Q.cornerChart k).chart.scaledEmbed_subset_imgBall
            (Qv.Q.cornerChart k).scale_four.le
          refine hsub ⟨swarmModelMeridianB.framing pa.1, ?_, rfl⟩
          have hmemB : swarmModelMeridianB.framing pa.1 ∈ swarmModelStage.toThickened.thickening := by
            rw [swarmModelMeridianB.agrees_boundary pa]
            exact swarmModelStage.toThickened.basisB_subset swarmModelIdx0 ⟨pa, rfl⟩
          exact Metric.ball_subset_closedBall
            (Metric.ball_subset_ball (by norm_num) (swarmModelStage_thickening_subset_ball2 hmemB))
        have hd := ((Qv.Q.cornerChart k).imgBall_small x hxBall y₀ hy₀_ball).le.trans (hC _ hxr)
        have hd' : |(r x).1 - (r y₀).1| ≤ C := by simpa [Subtype.dist_eq, Real.dist_eq] using hd
        exact ⟨y₀, hy₀_car, by linarith [(abs_le.mp hd').1]⟩
    refine hCar_sub_lf.subset fun k => union_subset ?_ ?_
    · exact (outCaps.capA_range_sub k).trans
        (union_subset_union_left _ (Qv.swarm_cap_range_sub_carrier k _))
    · exact (outCaps.capB_range_sub k).trans
        (union_subset_union_left _ (Qv.swarm_cap_range_sub_carrier k _))
  exact hLF.isClosed_iUnion fun k => (hK_cpt k).isClosed

/-- `outCaps.carrierUnion` avoids every Whitney core. -/
theorem F3S2CleanOutwardCaps.disj_whitney
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.whitney l).core) outCaps.carrierUnion :=
  disjoint_iUnion_right.mpr fun k =>
    disjoint_union_right.mpr ⟨(outCaps.capA_disj_whitney k l).symm, (outCaps.capB_disj_whitney k l).symm⟩

/-- `outCaps.carrierUnion` avoids every outer collar. -/
theorem F3S2CleanOutwardCaps.disj_collar
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift) (l : Qv.Q.S.κ) :
    Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) outCaps.carrierUnion :=
  disjoint_iUnion_right.mpr fun k =>
    disjoint_union_right.mpr ⟨(outCaps.capA_disj_collar k l).symm, (outCaps.capB_disj_collar k l).symm⟩

/-- **Unconditional Stage-1 Existence Avoiding `outCaps.carrierUnion`**:
Proves `F3S2Stage1ClearHyp outCaps ε` is unconditionally inhabited for every positive `ε` and every
`outCaps : F3S2CleanOutwardCaps Qv hLift`. -/
theorem exists_f3s2Stage1Clear_of_outCaps
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (outCaps : F3S2CleanOutwardCaps Qv hLift)
    (ε : SwarmV5.SwarmV4CapLabel Qv → ℝ) (hε : ∀ i, 0 < ε i) :
    ∃ S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift,
      F3S2Stage1ClearHyp outCaps ε S1 := by
  obtain ⟨S1, hPar, hTor, hKind, hExt, hRetOut, hRetOrig⟩ :=
    SwarmV5Geom.swarmV5Geom_stage1_exactClear_avoiding_closed Qv hLift ε hε
      outCaps.isClosed_carrierUnion outCaps.disj_whitney outCaps.disj_collar
  exact ⟨S1, ⟨hPar, hTor, hKind, hExt, hRetOut, hRetOrig⟩⟩

/-- Direct bridge from `P1AStage4Stage1Clear` (`SwarmP1AExtra_03_Stage4Reduction4D`) into
`F3S2Stage1ClearHyp`. -/
lemma f3s2_stage1Clear_of_p1aStage4Stage1Clear
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    (outCaps : F3S2CleanOutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (h : P1AStage4Stage1Clear ε outCaps.carrierUnion S1) :
    F3S2Stage1ClearHyp outCaps ε S1 :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-- **Stage-4 Reduction Bridge (`f3s2_p1aStage4Sub2_of_handoffHyp`)**:
Whenever a Stage-3 `Extra` predicate yields `V6AttackFrontier2Extra Qv` and clean outward caps
`Nonempty (F3S2CleanOutwardCaps Qv hLift)`, our unique named target `F3S2Round1Stage2HandoffHyp`
directly discharges literal `P1AStage4Sub2_Round1BranchHandoff Extra P1AStage4Round1CleanInv` from
`SwarmP1AExtra_03_Stage4Reduction4D`! -/
theorem f3s2_p1aStage4Sub2_of_handoffHyp
    (Extra : P1AStage3ExtraPred)
    (hExtra_to_caps :
      ∀ (η_fill : ControlRadius)
        {M : Type} [MetricSpace M] [SecondCountableTopology M]
        [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
        {r : M → HalfLine} {K : Set M} {ι : Type}
        {P : TwoScaleGenuineSmoothCInfDETInput r
          (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
        (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
        (hLift : SwarmCliffordModelLiftEq_v5 Qv),
        Extra (stage4TwoRoundEta_v4 η_fill) P Qv hLift →
        V6AttackFrontier2Extra Qv ∧ Nonempty (F3S2CleanOutwardCaps Qv hLift))
    (hTarget : F3S2Round1Stage2HandoffHyp) :
    P1AStage4Sub2_Round1BranchHandoff Extra P1AStage4Round1CleanInv := by
  intro η_fill M _ _ _ _ r K ι P Qv hLift hEx
  obtain ⟨hV6, ⟨outCaps⟩⟩ := hExtra_to_caps η_fill Qv hLift hEx
  obtain ⟨ε, hε, hBuild⟩ := hTarget η_fill Qv hLift hV6 outCaps
  refine ⟨ε, outCaps.carrierUnion, fun i => (hε i).1,
    outCaps.isClosed_carrierUnion, outCaps.disj_whitney, outCaps.disj_collar, fun S1 hS1 => ?_⟩
  obtain ⟨out⟩ := hBuild S1 (f3s2_stage1Clear_of_p1aStage4Stage1Clear outCaps hS1)
  exact ⟨out.S2_r1, fun k l j => ⟨out.bodyA_exact_clear k l j, out.bodyB_exact_clear k l j⟩⟩

end OutwardCapsAndStage4Bridge

#print axioms f3s2_sub1_nativeScaleFillBudget
#print axioms f3s2_sub5_round1BranchHandoffAssembly
#print axioms f3s2_p1aStage4Sub2_of_handoffHyp

end Poincare4DModern.Core
