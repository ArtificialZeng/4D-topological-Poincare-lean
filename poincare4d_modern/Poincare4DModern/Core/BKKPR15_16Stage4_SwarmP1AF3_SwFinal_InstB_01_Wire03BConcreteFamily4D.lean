/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_ConcreteIncomingTube4D

/-!
# Endgame Group B Concrete Core Family (`SwFinal_InstB_01`): Unconditional `SwP1Wire_03B` Tubes + `InstA`/`InstC` Simultaneous Clearance
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_01_Wire03BConcreteFamily4D`)

Compact (`≤ 20 KB`), zero-overlap companion to `SwFinal_InstB_ConcreteIncomingTube4D` (Mission `#501` #2)
built directly on compiled `SwP1Wire_03B` + `SwFinal_Room01` + `SwFinal_98` + `SwFinal_InstB`:

1. **`swFinalInstB01_outAll_clear_03B`**:
   From ONLY `SwFinalInstCPack`'s `#29 hOut_lf` and `#33 hOut_obs`, proves
   `OutAll := ⋃ j, (A_out j).F '' cdx25B_annulus` is **closed** and clears ALL Stage-1 thickenings,
   hence clears both `swP1Wire03BRetHalf S1 k` and `swP1Wire03BOpenTor S1 t` (`W1` `Z_user`-ready,
   avoiding any `ForFullD ∩ RetHalf` pole conflict!).
2. **`swFinalInstB01_field23_hIn_obs_of_ownNeckSlab`**:
   1-line `#23 hIn_obs` closer upgrading `Disjoint S (swFinalSlotObs sep x.1 \ ownNeckSlab)` +
   own `exactNeckAndSlab Qv (torOf i).1` clearance (ready for instant plug-in from `SwP1Wire_03C`).
3. **`swFinalInstB01_concrete_wire03B_baseAndOutClear`**:
   Instantiates `SwP1Wire_03B` (via `swFinalInstB_concrete_extFamily_baseClear`) with
   `Z_user ⊇ BaseAll ∪ OutAll` directly from `SwFinalInstAPack` + `SwFinalInstCPack`, producing
   concrete exterior incoming tubes `A_ext` discharging **`#18 hIn_pw`, `#19 hIn_lf`,
   `#20 hIn_disj_allD`, `#24 hIn_zero`, `#25 hIn_N`, `#40 hTop_core_in`**, **`#23 \ ownNeckSlab`**,
   **`hExt_disj_allBase` (`∀ i x`)**, AND **`hExt_disj_allOut` (`∀ i j`, feeding `#36/#37`)**,
   plus `V_ent`, `W2` rims, and `W3` sharp entrance exclusions.
4. **`swFinalInstB01_unconditional_wire03B_coreFamily`**:
   **Zero extra `C/A_out/θ/φ/W/Z` hypotheses** beyond `hFull` + `SwFinalCanonical08F2Good`:
   unconditionally constructs a concrete `SwP1Wire_03B` regular-annulus incoming-tube core family
   `A_in_core` certifying verbatim **`#18 hIn_pw`, `#19 hIn_lf`, `#20 hIn_disj_allD`, `#24 hIn_zero`,
   `#25 hIn_N`, `#40 hTop_core_in`** (6 full verbatim fields) + **`#23 \ ownNeckSlab`** + `V_ent` + `W2/W3`!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1500000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section InstB01Concrete

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

private lemma swFinalInstB01_retHalf_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (k : Qv.Q.S.κ) :
    swP1Wire03BRetHalf S1 k ⊆ (S1.T k).stage.toThickened.thickening := by
  rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨huHalf, huRet⟩, hv⟩, rfl⟩, rfl⟩
  let p : StandardHandle := (⟨u, mem_closedBall_zero_iff.mpr (huHalf.le.trans (by norm_num))⟩, ⟨v, hv⟩)
  rw [S1.stage1_thickening_eq]
  exact Or.inl ⟨handleToEuc4 p, ⟨p, huRet, rfl⟩, rfl⟩

private lemma swFinalInstB01_openTor_sub_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
    swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening := fun _ hy =>
  S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)

/-! ## Section 1: Outgoing-Tube Union `W1` Clearance (`OutAll`) & `#23` Own-NeckSlab Connector -/

/-- **Outgoing-Tube Global Union `W1` Clearance (`swFinalInstB01_outAll_clear_03B`)**:
From ONLY `SwFinalInstCPack`'s `#29 hOut_lf` and `#33 hOut_obs`, proves
`OutAll := ⋃ j, (A_out j).F '' cdx25B_annulus` is **closed** and disjoint from EVERY Stage-1
thickening `(S1.T m).stage.toThickened.thickening`, hence clears BOTH `swP1Wire03BRetHalf S1 k`
and `swP1Wire03BOpenTor S1 t` (plugs directly into `SwP1Wire_03B`'s `Z_user` for `#36/#37`!). -/
theorem swFinalInstB01_outAll_clear_03B
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hOut_lf : LocallyFinite (fun j : Bool × S2BPuncIdx Sel => (A_out j).F '' cdx25B_annulus))
    (hOut_obs : ∀ x (j : Fin (swFinalGroupF_g Sel x)),
      Disjoint ((A_out (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus) (swFinalSlotObs sep x.1)) :
    let OutAll : Set M := ⋃ j : Bool × S2BPuncIdx Sel, (A_out j).F '' cdx25B_annulus
    IsClosed OutAll ∧
    (∀ m : Qv.Q.S.κ, Disjoint ((S1.T m).stage.toThickened.thickening) OutAll) ∧
    (∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) OutAll) ∧
    (∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) OutAll) := by
  intro OutAll
  have hOut_cl : IsClosed OutAll :=
    hOut_lf.isClosed_iUnion fun j => (cdx25B_regular_annulus_compact (A_out j)).isClosed
  have hStage1_disj (m : Qv.Q.S.κ) :
      Disjoint ((S1.T m).stage.toThickened.thickening) OutAll := by
    refine disjoint_iUnion_right.mpr fun i => ?_
    obtain ⟨⟨x, j⟩, hEq⟩ := (swFinalGroupF_slot_bijective Sel).2 i
    have hObs : Disjoint ((A_out i).F '' cdx25B_annulus) (swFinalSlotObs sep x.1) := by
      simpa [hEq] using hOut_obs x j
    refine (hObs.mono_right ?_).symm
    by_cases hmx : m = x.1.1
    · subst hmx
      exact subset_union_right.trans (subset_union_left.trans subset_union_left)
    · exact ((Set.subset_iUnion (fun l : {l : Qv.Q.S.κ // l ≠ x.1.1} =>
        (S1.T l.1).stage.toThickened.thickening) ⟨m, hmx⟩).trans
        (subset_union_left.trans (subset_union_left.trans
          (subset_union_left.trans (subset_union_left.trans subset_union_left))))).trans
        (subset_union_left.trans (subset_union_left.trans subset_union_left))
  exact ⟨hOut_cl, hStage1_disj,
    fun k => (hStage1_disj k).mono_left (swFinalInstB01_retHalf_sub_stage1 S1 k),
    fun t => (hStage1_disj t.1).mono_left (swFinalInstB01_openTor_sub_stage1 S1 t)⟩

/-- **1-Line `#23 hIn_obs` Own-NeckSlab Connector (`swFinalInstB01_field23_hIn_obs_of_ownNeckSlab`)**:
Combines `#23 \ ownNeckSlab` with own `SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k` clearance
(e.g. from `SwP1Wire_03C`) directly into verbatim `Disjoint S (swFinalSlotObs sep x)`. -/
theorem swFinalInstB01_field23_hIn_obs_of_ownNeckSlab
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq}
    {k : Qv.Q.S.κ} {S : Set M}
    (hDiff : Disjoint S (swFinalSlotObs sep x \ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    (hOwn : Disjoint S (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k)) :
    Disjoint S (swFinalSlotObs sep x) := by
  refine Set.disjoint_left.mpr fun y hy hObs => ?_
  by_cases hk : y ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k
  · exact Set.disjoint_left.mp hOwn hy hk
  · exact Set.disjoint_left.mp hDiff hy ⟨hObs, hk⟩

/-! ## Section 2: Concrete `SwP1Wire_03B` Family Clearing BOTH `InstA` (`BaseAll`) AND `InstC` (`OutAll`) -/

/-- **Concrete `BaseAll + OutAll`-Clear `SwP1Wire_03B` Family
(`swFinalInstB01_concrete_wire03B_baseAndOutClear`)**:
Directly from `SwFinalCanonical08F2Good` + `SwFinalInstAPack` (`BaseAll`) + `SwFinalInstCPack` (`OutAll`),
constructs real concrete `SwP1Wire_03B` exterior incoming tubes `A_ext` discharging verbatim:
- **`#18 hIn_pw`**, **`#19 hIn_lf`**, **`#20 hIn_disj_allD`**, **`#24 hIn_zero`**, **`#25 hIn_N`**,
  **`#40 hTop_core_in`**, **`#23 \ ownNeckSlab`**,
- **`hExt_disj_allBase`** (`∀ i x`, feeding `#21/#22`),
- **`hExt_disj_allOut`** (`∀ i j`, feeding `#36/#37` with ZERO `ForFullD ∩ RetHalf` conflict!),
- plus open rooms `V_ent`, exact `W2` entrance/pole rims, and all 3 `W3` sharp entrance exclusions. -/
theorem swFinalInstB01_concrete_wire03B_baseAndOutClear
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hInstA : SwFinalInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p)
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (hInstC : SwFinalInstCPack sep Sel R CA_ext CB_ext b_q b_w A_out)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i)
    (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hout : ∀ i, (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i|)
    (ρ_cap R_hi_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i)
    (W_user : Bool × S2BPuncIdx Sel → Set M)
    (hWu_open : ∀ i, IsOpen (W_user i))
    (hWu_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_user i)
    (hWu_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_user i)
    {Z_extra : Set M} (hZex_cl : IsClosed Z_extra)
    (hZex_retHalf : ∀ k : Qv.Q.S.κ, Disjoint (swP1Wire03BRetHalf S1 k) Z_extra)
    (hZex_torOpen : ∀ t : SwarmV5.SwarmStage1ParPunctureIdx S1, Disjoint (swP1Wire03BOpenTor S1 t) Z_extra) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    ∃ (z_p : J → ClosedD2) (A_ext : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' cdx25B_annulus) ∧
      (∀ i j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
      (∀ (i : J) (x : SwFinalGroupFPosIdx Sel),
        Disjoint ((A_ext i).F '' cdx25B_annulus) (swFinalBasePunc C u δ x)) ∧
      (∀ i j : J, Disjoint ((A_ext i).F '' cdx25B_annulus) ((A_out j).F '' cdx25B_annulus)) ∧
      (∀ (i : J) (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
        Disjoint ((A_ext i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        (A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x) ∧
      (∀ i j : J, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_ext j).F '' cdx25B_annulus)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        Disjoint ((A_ext (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus)
          (swFinalSlotObs sep x.1 \ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv (torOf (swFinalGroupF_slot Sel x j)).1)) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧
        IsOpen (V_ent i) ∧ (A_ext i).F '' cdx25B_annulus ⊆ V_ent i ∧ V_ent i ⊆ W_user i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_ext j).F '' cdx25B_annulus)) ∧
        (∀ j : J, Disjoint (V_ent i) ((A_out j).F '' cdx25B_annulus)) ∧
        Disjoint (V_ent i) Z_extra ∧
        (∀ q : attachingRegion,
          (A_ext i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                  (rotAngle2D (φ_exit i) torusBaseE0)
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_ext i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
          1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_ext i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
              (A_ext i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i →
            s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_ext i).F z ≠
                (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) := by
  intro J torOf
  obtain ⟨hOut_cl, -, hOut_ret, hOut_tor⟩ := swFinalInstB01_outAll_clear_03B hInstC.hOut_lf hInstC.hOut_obs
  let OutAll : Set M := ⋃ j : J, (A_out j).F '' cdx25B_annulus
  obtain ⟨z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent,
      hPw, hLf, hD, hBase, hZero, hN, hTop, hObsDiff, hEach⟩ :=
    swFinalInstB_concrete_extFamily_baseClear hFull hGood
      hInstA.hC_punc_lower hInstA.hBase_lf hInstA.hBase_P1
      isB sgn flipW θ_exit φ_exit hθ_lo hθ_hi hφ_lt hout ρ_cap R_hi_cap hρcap hRhicap
      W_user hWu_open hWu_retHalf hWu_torOpen
      (Z_extra := OutAll ∪ Z_extra) (hOut_cl.union hZex_cl)
      (fun k => (hOut_ret k).union_right (hZex_retHalf k))
      (fun t => (hOut_tor t).union_right (hZex_torOpen t))
  refine ⟨z_p, A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent,
    hPw, hLf, hD, hBase, fun i j => ?_, hZero, hN, hTop, hObsDiff, fun i => ?_⟩
  · have hV := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hZ := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact (hZ.mono_left hV).mono_right
      ((Set.subset_iUnion (fun l : J => (A_out l).F '' cdx25B_annulus) j).trans subset_union_left)
  · rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hVo, hSubV, hVW, hVoth, hVZ, hIn, hOut, hW3⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hVo, hSubV, hVW, hVoth,
      fun j => hVZ.mono_right
        ((Set.subset_iUnion (fun l : J => (A_out l).F '' cdx25B_annulus) j).trans subset_union_left),
      hVZ.mono_right subset_union_right, hIn, hOut, hW3⟩

/-! ## Section 3: Unconditional Zero-Extra-Hypothesis Concrete `SwP1Wire_03B` Core Family -/

/-- **Unconditional Concrete `SwP1Wire_03B` Incoming-Tube Core Family
(`swFinalInstB01_unconditional_wire03B_coreFamily`)**:
With **ZERO** extra assumptions beyond `hFull` + `SwFinalCanonical08F2Good`, unconditionally
constructs a concrete regular 4D incoming-tube core family `A_in_core : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M`
on canonical A/B exit angles (`isB i := !(Sel.partner i.2.1 i.2.2).1.2.1.isLeft`, `sgn i := i.1`)
certifying ALL **6** unconditional Group B/E2 verbatim ledger fields:
- **`#18 hIn_pw`**, **`#19 hIn_lf`**, **`#20 hIn_disj_allD`**, **`#24 hIn_zero`**,
  **`#25 hIn_N`**, **`#40 hTop_core_in`**,
PLUS **`#23 \ ownNeckSlab`** (all of `swFinalSlotObs sep x.1` except own `exactNeckAndSlab Qv (torOf i).1`,
ready for 1-line plug-in via `swFinalInstB01_field23_hIn_obs_of_ownNeckSlab` once `SwP1Wire_03C` lands),
exact `W2` entrance/pole rims, open seam rooms `V_ent`, and `W3` sharp entrance exclusions! -/
theorem swFinalInstB01_unconditional_wire03B_coreFamily
    {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {b_clif : Qv.Q.S.κ → ℝ}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext b_clif) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 :=
      s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let isB : J → Bool := fun i => !(Sel.partner i.2.1 i.2.2).1.2.1.isLeft
    let θ_exit : J → ℝ := fun i => if isB i then (if i.1 then -1 else 0) else -(1 / 2)
    let φ_exit : J → ℝ := fun i => if isB i then -1 else (if i.1 then -1 else 1)
    ∃ (z_p : J → ClosedD2) (A_in_core : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi : J → ℝ) (V_ent : J → Set M),
      -- `#18` (`hIn_pw`)
      Pairwise (Disjoint on fun i : J => (A_in_core i).F '' cdx25B_annulus) ∧
      -- `#19` (`hIn_lf`)
      LocallyFinite (fun i : J => (A_in_core i).F '' cdx25B_annulus) ∧
      -- `#20` (`hIn_disj_allD`)
      (∀ i j : J, Disjoint ((A_in_core i).F '' cdx25B_annulus) (swFinalThinDonor R j)) ∧
      -- `#24` (`hIn_zero`)
      (∀ (i : J) (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
        Disjoint ((A_in_core i).F '' cdx25B_annulus) (Set.range (G.C y.1).disc.core)) ∧
      -- `#25` (`hIn_N`)
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        (A_in_core (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus ⊆ swFinalRoom01_N_br Sel R x) ∧
      -- `#40` (`hTop_core_in`)
      (∀ i j : J, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_in_core j).F '' cdx25B_annulus)) ∧
      -- `#23` minus own `exactNeckAndSlab` (1-line closure via `swFinalInstB01_field23_hIn_obs_of_ownNeckSlab`)
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        Disjoint ((A_in_core (swFinalGroupF_slot Sel x j)).F '' cdx25B_annulus)
          (swFinalSlotObs sep x.1 \ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv (torOf (swFinalGroupF_slot Sel x j)).1)) ∧
      ∀ i : J,
        let t := torOf i
        let Φ_B := (S1.B.base t.1).F (S1.ρ t.1)
        ‖(z_p i).1‖ < Qv.Q.bandStart t.1 ∧
        (Qv.Q.S.whitney t.1).core (z_p i) = ((R i.1).torus i.2).torusMap (torusChordMap 0) ∧
        (∀ m : Fin (S1.C t.1).g, (S1.δ t.1).1 m < ‖(z_p i).1 - (S1.C t.1).u m‖) ∧
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < 9 / 8 ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ 1 ∧ 1 < R_hi i ∧ R_hi i < 9 / 8 ∧
        IsOpen (V_ent i) ∧ (A_in_core i).F '' cdx25B_annulus ⊆ V_ent i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_in_core j).F '' cdx25B_annulus)) ∧
        (∀ q : attachingRegion,
          (A_in_core i).F (handleToEuc4 q.1) =
            (S1.t t.1).torusMap t.2.1
              (if isB i then
                torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
                  (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0))
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
              else
                torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
                  (rotAngle2D (φ_exit i) torusBaseE0)
                  ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion,
          (A_in_core i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
            Φ_B (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D true (tgReflX2D (b_pole i) q.1.2.1),
              R_hi i • q.1.1.1))) := by
  intro J torOf isB θ_exit φ_exit
  have hpi := Real.pi_gt_three
  have hθ_lo (i : J) : -Real.pi + 3 / 8 ≤ θ_exit i := by
    dsimp only [θ_exit]; split_ifs <;> linarith
  have hθ_hi (i : J) : θ_exit i ≤ 7 / 16 := by
    dsimp only [θ_exit]; split_ifs <;> norm_num
  have hφ_lt (i : J) : |φ_exit i| < Real.pi - 1 / 4 := by
    dsimp only [φ_exit]; split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
  have hout (i : J) : (1 / 2 : ℝ) ≤ |θ_exit i| ∨ (1 / 2 : ℝ) ≤ |φ_exit i| := by
    right; dsimp only [φ_exit]; split_ifs <;> norm_num
  obtain ⟨hZero_cl, hZero_ret, hZero_tor⟩ := swFinalInstB_zeroCores_clear_03B Sel
  let W_room (i : J) : Set M := swFinalInstB_W_room Sel R (fun _ => Set.univ) i
  have hWp (i : J) := swFinalInstB_W_room_props hFull hGood.h04A (fun _ => Set.univ)
    (fun _ => isOpen_univ) (fun _ => subset_univ _) (fun _ => subset_univ _) i
  obtain ⟨z_p, A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03B_canonical04A_exitRim_to_pole_tubes hFull hGood.h04A
      isB (fun i => i.1) (fun _ => true) θ_exit φ_exit hθ_lo hθ_hi hφ_lt hout
      (fun _ => 1) (fun _ => 9 / 8) (fun _ => zero_lt_one) (fun _ => by norm_num)
      W_room (fun i => (hWp i).1) (fun i => (hWp i).2.1) (fun i => (hWp i).2.2.1)
      hZero_cl hZero_ret hZero_tor
  refine ⟨z_p, A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, V_ent, hPw, hLf,
    fun i j => ?_, fun i y => ?_, fun x j => ?_, fun i j => ?_, fun x j => ?_, fun i => ?_⟩
  · -- `#20` (`hIn_disj_allD`)
    have hDisj := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hDisj.mono_right ((Set.subset_iUnion (swFinalThinDonor R) j).trans
      (subset_union_right.trans (subset_union_left.trans subset_union_left)))
  · -- `#24` (`hIn_zero`)
    have hDisj := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    exact hDisj.mono_right ((Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} =>
      Set.range (G.C z.1).disc.core) y).trans subset_union_right)
  · -- `#25` (`hIn_N`)
    let i := swFinalGroupF_slot Sel x j
    have hSubV := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVW := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hWN : W_room i ⊆ swFinalRoom01_N_br Sel R x := by
      simpa [i, swFinalGroupF_owner_slot] using (hWp i).2.2.2.1
    exact (hSubV.trans hVW).trans hWN
  · -- `#40` (`hTop_core_in`)
    have hDisj := (hEach j).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hTopSub : swFinalTopOpenCore CA_ext CB_ext i ⊆
        ⋃ l : J, Set.range (CA_ext l).disc.framing ∪ Set.range (CB_ext l).disc.framing :=
      (Set.union_subset_union
        ((Set.image_subset_range _ _).trans (CA_ext i).disc.range_core_subset)
        ((Set.image_subset_range _ _).trans (CB_ext i).disc.range_core_subset)).trans
        (Set.subset_iUnion (fun l : J => Set.range (CA_ext l).disc.framing ∪ Set.range (CB_ext l).disc.framing) i)
    exact (hDisj.mono_right (hTopSub.trans
      (subset_union_right.trans (subset_union_left.trans (subset_union_left.trans subset_union_left))))).symm
  · -- `#23` minus own `exactNeckAndSlab`
    let i := swFinalGroupF_slot Sel x j
    have hSubV := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.1
    have hVW := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hDisj := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
    have hForNS := (hWp i).2.2.2.2.2
    refine Set.disjoint_left.mpr fun pt hpt ⟨hObs, hNotOwn⟩ => ?_
    have hptW : pt ∈ W_room i := hVW (hSubV hpt)
    refine Set.disjoint_left.mp hDisj hpt ?_
    have hObs_sub := swFinalGroupB_obs_subset_swP1Wire03_clear sep x.1
      (Z_glob := (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪ extra05E_crescentUnion Qv)
      subset_union_left subset_union_right hObs
    rcases hObs_sub with ((((((hS1 | hWh) | hM1) | hKb) | hLoc) | hCol) | (hNS | hCr))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh))))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1)))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hKb))))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hLoc)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCol))))
    · exfalso
      rcases mem_iUnion.mp hNS with ⟨m, hm⟩
      by_cases hmt : m = (torOf i).1
      · exact hNotOwn (hmt ▸ hm)
      · exact Set.disjoint_left.mp (hForNS m hmt) hptW hm
    · exact Or.inl (Or.inr hCr)
  · rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, hVo, hSubV, -, hVoth, -, hIn, hOut, -, -⟩
    exact ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11.trans_le (min_le_left _ _), hVo, hSubV, hVoth, hIn, hOut⟩

end InstB01Concrete

#print axioms Poincare4DModern.Core.swFinalInstB01_outAll_clear_03B
#print axioms Poincare4DModern.Core.swFinalInstB01_field23_hIn_obs_of_ownNeckSlab
#print axioms Poincare4DModern.Core.swFinalInstB01_concrete_wire03B_baseAndOutClear
#print axioms Poincare4DModern.Core.swFinalInstB01_unconditional_wire03B_coreFamily

end Poincare4DModern.Core
