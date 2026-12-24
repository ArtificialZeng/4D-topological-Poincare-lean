/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03B0_Step2PhiStrAndAvoidDiscs4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_ConcreteIncomingTube4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Concrete `SwP1Wire_03C3` Exterior Family (`SwFinal_InstB_03B`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03B_Step2Wire03C3ExtFamily4D`)

Compact (`≤ 30 KB`), zero-`SwFinal_99B`-import Step 2 exterior-tube engine pairing with
`SwFinal_InstB_03A`..`03A5`: instantiates `SwP1Wire_03C3` over `SwFinal_InstB_03B0`
with `W_room`, `TopAll ∪ D_thin_all ∪ extra05E_crescentUnion ∪ NeckSlabAll ∪ swFinalZeroCores ∪ BaseAll ∪ Z_slot_extra`,
corridor-weakened `hZse_cor`, middle-band `K_hi`, and caller `Z_adapt`, exporting `A_ext`, `W_str` pole rims,
gap-free wide `2 * ρ_cap` ceiling on `(R_hi, 1 + ε_post/4]`, strict `ρ_eff < ρ_cap`, full unconditional `hExt_obs`,
`W2/W3`, and `Z_adapt` dichotomies.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical
local notation "p2e" => euc2ProdToEuc4
local notation "e2p" => euc4ToEuc2Prod
local notation "Ann" => cdx25B_annulus

section Step2Wire03C3ExtFamily

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Step 2 Concrete `SwP1Wire_03C3` Exterior Tube Family (`swFinalInstB03B_step2_wire03C3_extFamily`)**. -/
theorem swFinalInstB03B_step2_wire03C3_extFamily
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
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧
        ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hBase_lf : LocallyFinite (swFinalBasePunc C u δ))
    (hBase_P1 : ∀ x, Disjoint (swFinalBasePunc C u δ x) (swBBPush06ParBranchP1Obs sep x.1))
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_far ρ_graph ε_post : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (ρ_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hCorner : ∀ l : Qv.Q.S.κ,
      0 < δ₀ l ∧ δ_far l ≤ δ₀ l ∧ 0 < ε_post l ∧ ε_post l < 1 / 2 ∧
      ‖(x₀ l).1‖ + 4 * δ₀ l < Qv.Q.bandStart l ∧
      (∀ m : Fin (S1.C l).g, (S1.δ l).1 m + 4 * δ₀ l < ‖(x₀ l).1 - (S1.C l).u m‖) ∧
      ContDiff ℝ ∞ (a_k l) ∧ (∀ v : Euc 2, ‖a_k l v - (x₀ l).1‖ ≤ δ₀ l / 4) ∧
      (∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 → ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8) ∧
      (∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
        (Φ_l l).toEquiv (p2e (u, v)) = p2e (u + (a_k l v - (x₀ l).1), v)) ∧
      (1 + ε_post l) * (S1.ρ l).1 ≤ ρ_graph l ∧
      (∀ u v : Euc 2, ‖u‖ ≤ 1 → ‖v‖ ≤ ρ_graph l →
        ((Qv.Q.S.whitney l).extMap (p2e (u, v)) ∈ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv l ↔ u = a_k l v)))
    (hSlot : ∀ i : Bool × S2BPuncIdx Sel, let l := cdxAstra25_partnerBase Sel i.2
      0 < ρ_cap i ∧ ρ_cap i ≤ δ_far l / 16 ∧
      ‖(swFinal03_z_p R i).1 - (x₀ l).1‖ < δ_far l / 4 ∧
      2 * ρ_cap i < ‖(swFinal03_z_p R i).1 - (x₀ l).1‖)
    (hZp_pw : ∀ i j : Bool × S2BPuncIdx Sel, j ≠ i →
      cdxAstra25_partnerBase Sel j.2 = cdxAstra25_partnerBase Sel i.2 →
      2 * ρ_cap i + 2 * ρ_cap j < ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit R_v_cap r_turn_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i) (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hNoBack : ∀ i,
      (isB i = false → (sgn i = true → φ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → (3 / 4) ≤ φ_exit i)) ∧
      (isB i = true → (sgn i = true → θ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → -(1 / 2) ≤ θ_exit i ∧ (3 / 4) ≤ |φ_exit i|)))
    (hRvcap : ∀ i, 1 < R_v_cap i) (hrturn0 : ∀ i, 0 < r_turn_cap i)
    (W_user : Bool × S2BPuncIdx Sel → Set M) (hWu_open : ∀ i, IsOpen (W_user i))
    (hWu_retHalf : ∀ i, swP1Wire03BRetHalf S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_user i)
    (hWu_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_user i)
    (Z_adapt : Bool × S2BPuncIdx Sel → Set M) (hZadapt_cl : ∀ i, IsClosed (Z_adapt i))
    (hZadapt_retBase : ∀ i, Disjoint (S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1) (Z_adapt i))
    (hZadapt_torFar : ∀ i,
      let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      let s_dir : ℝ := if sgn i then 1 else -1
      let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
      let otherAng : ℝ := if isB i then φ_exit i else θ_exit i
      ∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        (0 < s_dir * ((if isB i then a 0 else a 1) - exitAng) ∨
          (1 / 16 : ℝ) < |(if isB i then a 1 else a 0) - otherAng|) →
        ‖v‖ ≤ 1 →
        (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_adapt i)
    (Z_slot_extra : Bool × S2BPuncIdx Sel → Set M) (hZse_cl : ∀ i, IsClosed (Z_slot_extra i))
    (hZse_cor : ∀ i : Bool × S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      ∀ a ∈ swP1Wire03C2A0Corridor (isB i) (sgn i) (θ_exit i) (φ_exit i),
        |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
        (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
          ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
        ∀ v : Euc 2, ‖v‖ ≤ 1 →
          (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_slot_extra i)
    (hZse_retAvoid : ∀ (Φ_str : Qv.Q.S.κ → SmoothEucDiffeo 4)
      (n_av : Bool × S2BPuncIdx Sel → ℕ) (u_av : ∀ i, Fin (n_av i) → Euc 2) (r_av : ∀ i, Fin (n_av i) → ℝ),
      (∀ l z, euc4SndCLM ((Φ_str l).toEquiv z) = euc4SndCLM z) →
      (∀ l u v, ¬ (u ∈ Metric.ball (x₀ l).1 ((15 / 4 : ℝ) * δ₀ l) ∧ ‖v‖ < 7 / 4) →
        (Φ_str l).toEquiv (p2e (u, v)) = p2e (u, v)) →
      (∀ l u v, u ∈ Metric.closedBall (x₀ l).1 ((1 / 2 : ℝ) * δ₀ l) → ‖v‖ ≤ 1 + ε_post l →
        (S1.B.base l).F (S1.ρ l) ((Φ_str l).toEquiv (p2e (u, v))) =
          (Qv.Q.S.whitney l).extMap ((Φ_l l).toEquiv (p2e (u, (S1.ρ l).1 • v)))) →
      (∀ i, ∃ a₀ : Fin (n_av i), u_av i a₀ = (x₀ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 ∧ 0 < r_av i a₀) →
      (∀ i j, j ≠ i → cdxAstra25_partnerBase Sel j.2 = cdxAstra25_partnerBase Sel i.2 →
        ∃ a : Fin (n_av i), u_av i a = (swFinal03_z_p R j).1 ∧ r_av i a = 2 * ρ_cap j) →
      ∀ i, Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1) S1
        (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 (u_av i) (r_av i)) (Z_slot_extra i))
    (hLowBand_clear : ∀ i : Bool × S2BPuncIdx Sel,
      let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
      ∀ u' ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i),
      ∀ v' : Euc 2, 1 < ‖v'‖ → ‖v'‖ ≤ 1 + ε_post t.1 / 4 →
        let y := ((Qv.Q.S.whitney t.1).extMap ∘ (Φ_l t.1).toEquiv) (p2e (u', (S1.ρ t.1).1 • v'))
        y ∉ S1.B.swarmRetainedBase S1.ρ t.1 ∧ y ∉ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    ∃ (A_ext : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi δ_ceil : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_ext i).F '' Ann) ∧
      LocallyFinite (fun i : J => (A_ext i).F '' Ann) ∧
      (∀ i j : J, Disjoint ((A_ext i).F '' Ann) (swFinalThinDonor R j)) ∧
      (∀ (i : J) (x : SwFinalGroupFPosIdx Sel), Disjoint ((A_ext i).F '' Ann) (swFinalBasePunc C u δ x)) ∧
      (∀ (i : J) (y : {y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P y = ∅}),
        Disjoint ((A_ext i).F '' Ann) (Set.range (G.C y.1).disc.core)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        (A_ext (swFinalGroupF_slot Sel x j)).F '' Ann ⊆ swFinalRoom01_N_br Sel R x) ∧
      (∀ i j : J, Disjoint (swFinalTopOpenCore CA_ext CB_ext i) ((A_ext j).F '' Ann)) ∧
      (∀ x (j : Fin (swFinalGroupF_g Sel x)),
        Disjoint ((A_ext (swFinalGroupF_slot Sel x j)).F '' Ann) (swFinalSlotObs sep x.1)) ∧
      ∀ i : J,
        let t := torOf i
        let W_str : Euc4 → M := (Qv.Q.S.whitney t.1).extMap ∘ (Φ_l t.1).toEquiv
        let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit i, φ_exit i]
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < min (9 / 8) (R_v_cap i) ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i < ρ_cap i ∧ 1 < R_hi i ∧ R_hi i < 1 + ε_post t.1 / 4 ∧
        0 < δ_ceil i ∧ R_hi i + δ_ceil i = 1 + ε_post t.1 / 4 ∧
        IsOpen (V_ent i) ∧ (A_ext i).F '' Ann ⊆ V_ent i ∧ V_ent i ⊆ W_user i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_ext j).F '' Ann)) ∧
        Disjoint (V_ent i) (Z_slot_extra i) ∧
        (∀ q : attachingRegion, (A_ext i).F (handleToEuc4 q.1) = (S1.t t.1).torusMap t.2.1
          (if isB i then torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
              (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0)) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
            else torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
              (rotAngle2D (φ_exit i) torusBaseE0) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion, (A_ext i).F (p2e ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          W_str (p2e ((swFinal03_z_p R i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
            (R_hi i * (S1.ρ t.1).1) • q.1.1.1))) ∧
        (∀ u' ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i), ∀ v' : Euc 2,
          R_hi i < ‖v'‖ → ‖v'‖ ≤ 1 + ε_post t.1 / 4 →
          W_str (p2e (u', (S1.ρ t.1).1 • v')) ∉ (A_ext i).F '' Ann) ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → 1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i → (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ (A_ext i).F '' Ann) ∧
          (‖v‖ < R_v i + 2 * δ_eff i → s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ (A_ext i).F '' Ann) ∧
          (‖v‖ < R_v i + 2 * δ_eff i → s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ Ann, 1 < ‖(e2p z).1‖ →
              (A_ext i).F z ≠ (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v))))) ∧
        (∀ z ∈ Ann, (A_ext i).F z ∉ Z_adapt i ∨
          ∃ a v : Euc 2, ‖a - a_start‖ < r_turn_cap i ∧ R_v i - δ_eff i ≤ ‖v‖ ∧ ‖v‖ < R_v_cap i ∧
            0 ≤ s_dir * ((if isB i then a 0 else a 1) - exitAng) ∧
            (1 < ‖(e2p z).1‖ → 0 < s_dir * ((if isB i then a 0 else a 1) - exitAng)) ∧
            (A_ext i).F z = (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (p2e (a, v)))) := by
  classical
  intro J torOf
  have hBaseEq (i : J) : cdxAstra25_partnerBase Sel i.2 = (torOf i).1 := by
    dsimp only [cdxAstra25_partnerBase, torOf]
    rcases (Sel.partner i.2.1 i.2.2).1 with ⟨k, ⟨j | j, h⟩⟩ <;> rfl
  obtain ⟨Φ_str, hΦ_snd, hΦ_out, hΦ_flat, hΦ_Wstr⟩ :=
    swFinalInstB03B_exists_widePhiStr_of_graphClamp S1 x₀ δ₀ δ_far ε_post a_k Φ_l
      fun l => let h := hCorner l; ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.2.2.1⟩
  obtain ⟨n_av, u_av, r_av, hrav0, huav_half, huav_pw, huav_punc, hru_ret, hHasX0, hHasSib⟩ :=
    swFinalInstB03B_sameBase_avoidDiscs (sep := sep) Sel R x₀ δ₀ δ_far ρ_cap
      (fun l => let h := hCorner l; ⟨h.1, h.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1⟩) hSlot hZp_pw
  have hufix_half (l : Qv.Q.S.κ) : ‖(x₀ l).1‖ + (15 / 4 : ℝ) * δ₀ l < 1 / 2 := by
    linarith [(hCorner l).1, (hCorner l).2.2.2.2.1, Qv.Q.bandStart_lt_half l]
  have hufix_punc (l : Qv.Q.S.κ) (m : Fin (S1.C l).g) :
      (S1.δ l).1 m + (15 / 4 : ℝ) * δ₀ l < ‖(x₀ l).1 - (S1.C l).u m‖ := by
    linarith [(hCorner l).1, (hCorner l).2.2.2.2.2.1 m]
  have hRetAv_sub_retHalf (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆ swP1Wire03BRetHalf S1 (torOf i).1 :=
    swP1Wire03C0_retHalfAvoid_subset_retHalf _ S1 _ _ _ _ (hufix_half _) (hufix_punc _) (hΦ_snd _) (hΦ_out _)
  have hRetAv_sub_retBase (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆ S1.B.swarmRetainedBase S1.ρ (torOf i).1 :=
    swP1Wire03C3_retHalfAvoid_subset_retBase _ S1 _ _ _ _ (hufix_half _) (hufix_punc _) (hΦ_snd _) (hΦ_out _)
  have hRetAv_sub_S1 (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆ (S1.T (torOf i).1).stage.toThickened.thickening :=
    (hRetAv_sub_retBase i).trans (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  have hOpenTor_sub_S1 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
    fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)
  let TopAll : Set M := ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
  let D_thin_all : Set M := ⋃ j : J, swFinalThinDonor R j
  let BaseAll : Set M := ⋃ x : SwFinalGroupFPosIdx Sel, swFinalBasePunc C u δ x
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear hGood.h04A
  have hTop_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening TopAll :=
    (hTop_disj.mono_right (subset_union_left.trans'
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans (subset_union_left.trans subset_union_left)))).symm
  obtain ⟨hDthin_cl, hDthin_S1⟩ := swP1Wire03C_thinDonor_isClosed_and_S1 hGood.h04A
  have hCres_cl : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have hCr_sub : extra05E_crescentUnion Qv ⊆ (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    subset_union_right.trans subset_union_left
  have hCar : oc.toF3S2.clean.carrierUnion ⊆ (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  obtain ⟨hZero_cl, hZero_ret, hZero_tor⟩ := swFinalInstB_zeroCores_clear_03B Sel
  obtain ⟨hBase_cl, hBase_ret, hBase_tor⟩ := swFinalInstB_baseAll_clear_03B hC_punc_lower hBase_lf hBase_P1
  have hW_props (i : J) := swFinalInstB_W_room_props hFull hGood.h04A W_user hWu_open hWu_retHalf hWu_torOpen i
  obtain ⟨own, hOwn⟩ := hGood.h04A.hClear.1.2.2.2
  let NeckSlabAll : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
  have hNeck_cl : IsClosed NeckSlabAll := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hNeck_ret (i : J) : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) NeckSlabAll := by
    refine disjoint_iUnion_right.mpr fun m => ?_
    by_cases hmk : m = (torOf i).1
    · rw [hmk]; have hc := hCorner (torOf i).1
      exact swP1Wire03C1C_retHalfAvoid_disj_ownNeckSlab own hOwn (torOf i).1 (Φ_str (torOf i).1) (x₀ (torOf i).1)
        hc.1 hc.2.2.1 hc.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.1 hc.2.2.2.2.2.2.2.2.2.2.2
        (hΦ_snd (torOf i).1) (hΦ_out (torOf i).1)
        (fun v hv => by simpa [add_sub_cancel] using hΦ_flat (torOf i).1 (x₀ (torOf i).1).1 v (Metric.mem_closedBall_self (by linarith [hc.1])) hv)
        (u_av i) (r_av i) (hHasX0 i)
    · exact (extra05E_retBase_clear_foreignNeckSlab_of_probe probe
        (fun l => (hGood.h04A.hClear.1.1.2.2.2.2.1 l).mono_right ((subset_union_right.trans subset_union_left).trans subset_union_left))
        m (torOf i).1 hmk).mono_left (hRetAv_sub_retBase i)
  have hNeck_tor (i : J) : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) NeckSlabAll :=
    (disjoint_iUnion_right.mpr fun m => (sep.hM1_clear_stage1Tor m (torOf i).1 (torOf i).2.1).mono_right fun _ hy =>
      Or.inr (by rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]; exact Or.inl hy)).mono_left
      (image_mono sdiff_subset)
  let Z_stat : Set M := TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ NeckSlabAll ∪ swFinalZeroCores G Sel ∪ BaseAll
  let Z_ind (i : J) : Set M := Z_stat ∪ Z_slot_extra i
  have hZind_cl (i : J) : IsClosed (Z_ind i) :=
    (((((hTop_cl.union hDthin_cl).union hCres_cl).union hNeck_cl).union hZero_cl).union hBase_cl).union (hZse_cl i)
  have hZind_ret (i : J) : Disjoint (swP1Wire03C0RetHalfAvoid (Φ_str (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) (Z_ind i) :=
    (((((((hTop_S1 _).mono_left (hRetAv_sub_S1 i)).union_right ((hDthin_S1 _).mono_left (hRetAv_sub_S1 i))).union_right
      (((hGood.h04A.hClear.1.1.2.2.2.2.1 _).mono_right hCr_sub).mono_left (hRetAv_sub_retBase i))).union_right
      (hNeck_ret i)).union_right ((hZero_ret _).mono_left (hRetAv_sub_retHalf i))).union_right
      ((hBase_ret _).mono_left (hRetAv_sub_retHalf i))).union_right
      (hZse_retAvoid Φ_str n_av u_av r_av hΦ_snd hΦ_out hΦ_Wstr hHasX0 hHasSib i)
  have hZstat_tor (i : J) : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) Z_stat :=
    ((((((hTop_S1 _).mono_left (hOpenTor_sub_S1 _)).union_right ((hDthin_S1 _).mono_left (hOpenTor_sub_S1 _))).union_right
      ((s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
        hCr_sub hGood.h04A.hClear.1.1 (torOf i).2.2).mono_left (image_mono sdiff_subset))).union_right
      (hNeck_tor i)).union_right (hZero_tor _)).union_right (hBase_tor _)
  have hZind_cor (i : J) : ∀ a ∈ swP1Wire03C2A0Corridor (isB i) (sgn i) (θ_exit i) (φ_exit i),
      |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      ∀ v : Euc 2, ‖v‖ ≤ 1 → (S1.t (torOf i).1).torusMap (torOf i).2.1 (sub24Prot_torAngleChart (p2e (a, v))) ∉ Z_ind i := by
    intro a hcor ha0 ha1 hq v hv hmem
    rcases hmem with hs | he
    · exact swP1Wire03C2_corridor_of_torOpen S1 (torOf i).1 (torOf i).2.1 (hZstat_tor i) a v ha0 ha1 hq hv hs
    · exact hZse_cor i a hcor ha0 ha1 hq v hv he
  let K_hi (i : J) (ε_c : ℝ) : Set M :=
    ((Qv.Q.S.whitney (torOf i).1).extMap ∘ (Φ_l (torOf i).1).toEquiv) ''
      {z : Euc4 | (e2p z).1 ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i) ∧
        (1 + ε_c) * (S1.ρ (torOf i).1).1 ≤ ‖(e2p z).2‖ ∧ ‖(e2p z).2‖ ≤ (1 + ε_post (torOf i).1 / 4) * (S1.ρ (torOf i).1).1}
  have hKhi_all (i : J) (ε_c : ℝ) (hεc : 0 < ε_c) :=
    swP1Wire03C_lowBand_Khi_props S1 (torOf i).1 (torOf i).2.1 (Φ_l (torOf i).1)
      (swFinal03_z_p R i).1 (2 * ρ_cap i) (ε_post (torOf i).1) ε_c hεc (hLowBand_clear i)
  obtain ⟨A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, δ_ceil, ε_hi_cut, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03C3_simultaneous_exitRim_to_pole_tubes (sep := sep) Sel hFull hCar hGood.h04A.hClear hGood.h04A.hHalf
      Φ_str (fun l => (x₀ l).1) (fun l => (15 / 4 : ℝ) * δ₀ l) hufix_half hufix_punc hΦ_snd hΦ_out
      n_av u_av r_av hrav0 huav_half huav_pw huav_punc isB sgn flipW θ_exit φ_exit hθ_lo hθ_hi hφ_lt hNoBack
      (swFinal03_z_p R) (fun i => 2 * ρ_cap i) (fun i => ρ_cap i / 2) (fun i => 1 + ε_post (torOf i).1 / 4) R_v_cap r_turn_cap
      (fun i => by linarith [(hSlot i).1]) hru_ret (fun i => half_pos (hSlot i).1)
      (fun i => by linarith [(hCorner (torOf i).1).2.2.1]) hRvcap hrturn0
      (swFinalInstB_W_room Sel R W_user) (fun i => (hW_props i).1)
      (fun i => (hRetAv_sub_retHalf i).trans (hW_props i).2.1) (fun i => (hW_props i).2.2.1)
      Z_ind hZind_cl hZind_ret hZind_cor K_hi (fun i ε_c hεc => (hKhi_all i ε_c hεc).1)
      (fun i ε_c hεc => (hKhi_all i ε_c hεc).2.1) (fun i ε_c hεc => (hKhi_all i ε_c hεc).2.2)
      Z_adapt hZadapt_cl (fun i => (hZadapt_retBase i).mono_left (hRetAv_sub_retBase i)) hZadapt_torFar
  have hDisjAll (i : J) := (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  have hInWAll (i : J) : (A_ext i).F '' Ann ⊆ swFinalInstB_W_room Sel R W_user i :=
    (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.1.trans (hEach i).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1
  let δ_ceil' (i : J) : ℝ := (1 + ε_post (torOf i).1 / 4) - R_hi i
  refine ⟨A_ext, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, δ_ceil', V_ent, hPw, hLf, ?_, ?_, ?_, ?_, ?_, ?_, fun i => ?_⟩
  · intro i j; exact (hDisjAll i).mono_right
      ((Set.subset_iUnion (swFinalThinDonor R) j).trans
        (((subset_union_right.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))).trans subset_union_left).trans subset_union_right))
  · intro i x; exact (hDisjAll i).mono_right
      ((Set.subset_iUnion (swFinalBasePunc C u δ) x).trans ((subset_union_right.trans subset_union_left).trans subset_union_right))
  · intro i y; exact (hDisjAll i).mono_right
      ((Set.subset_iUnion (fun z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // Sel.P z = ∅} => Set.range (G.C z.1).disc.core) y).trans
        (((subset_union_right.trans subset_union_left).trans subset_union_left).trans subset_union_right))
  · intro x j
    have hSub : (A_ext (swFinalGroupF_slot Sel x j)).F '' Ann ⊆
        swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (swFinalGroupF_slot Sel x j)) :=
      (hInWAll _).trans (hW_props _).2.2.2.1
    rwa [swFinalGroupF_owner_slot] at hSub
  · intro k i
    refine (hDisjAll i).symm.mono_left ?_
    refine (Set.union_subset_union
      ((Set.image_subset_range _ _).trans (CA_ext k).disc.range_core_subset)
      ((Set.image_subset_range _ _).trans (CB_ext k).disc.range_core_subset)).trans ?_
    exact (Set.subset_iUnion (fun m : J => Set.range (CA_ext m).disc.framing ∪ Set.range (CB_ext m).disc.framing) k).trans
      (((subset_union_left.trans (subset_union_left.trans (subset_union_left.trans (subset_union_left.trans subset_union_left)))).trans subset_union_left).trans subset_union_right)
  · intro x j
    let idx := swFinalGroupF_slot Sel x j
    have hDisj := hDisjAll idx
    refine Set.disjoint_left.mpr fun pt hpt hObs => ?_
    have h7 := swFinalGroupB_obs_subset_swP1Wire03_clear sep x.1
      (Z_glob := NeckSlabAll ∪ extra05E_crescentUnion Qv) Set.subset_union_left Set.subset_union_right hObs
    rcases h7 with ((((((hS1 | hWh) | hM1) | hKbB) | hLoc) | hCol) | (hNS | hCr))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh))))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1)))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inl (Or.inr hKbB))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inl (Or.inr hLoc)))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inl (Or.inr hCol))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hNS)))))
    · exact Set.disjoint_left.mp hDisj hpt (Or.inr (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hCr))))))
  · rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, hεc0, hεc_le, hKhi_disj, hVo, hSubV, hVW, hVoth, hVdisj, hIn, hOut, _, hCeil, hW3, hAd⟩
    have hRhi_lt : R_hi i < 1 + ε_post (torOf i).1 / 4 := (lt_min_iff.mp h8).2
    have hδc'0 : 0 < δ_ceil' i := sub_pos.mpr hRhi_lt
    have hClosed_in_wide : ∀ u' ∈ Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i),
        u' ∈ Metric.closedBall (x₀ (torOf i).1).1 ((1 / 2 : ℝ) * δ₀ (torOf i).1) := fun u' hu' => by
      have hud : ‖u' - (swFinal03_z_p R i).1‖ ≤ 2 * ρ_cap i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
      have hs := hSlot i; dsimp only at hs; rw [hBaseEq i] at hs
      have ht := norm_add_le (u' - (swFinal03_z_p R i).1) ((swFinal03_z_p R i).1 - (x₀ (torOf i).1).1)
      rw [sub_add_sub_cancel] at ht
      rw [Metric.mem_closedBall, dist_eq_norm]; linarith [hs.2.1, hs.2.2.1, (hCorner (torOf i).1).2.1]
    have hρ_lt : ρ_eff i < ρ_cap i := (h6.trans (min_le_right _ _)).trans_lt (half_lt_self (hSlot i).1)
    refine ⟨h1, h2, h3, h4, h5, hρ_lt, h7, hRhi_lt, hδc'0, by dsimp only [δ_ceil']; ring,
      hVo, hSubV, hVW.trans (hW_props i).2.2.2.2.1, hVoth,
      hVdisj.mono_right (subset_union_right.trans subset_union_right), hIn, fun q => ?_, fun u' hu' v' hv1 hv2 => ?_, hW3, hAd⟩
    · rw [hOut q]; dsimp only [Function.comp_apply]
      have hu_cb : (swFinal03_z_p R i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1) ∈
          Metric.closedBall (swFinal03_z_p R i).1 (2 * ρ_cap i) := by
        rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h5.le,
          tgReflY2D_norm, tgReflX2D_norm]
        exact (mul_le_of_le_one_right h5.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans (by linarith [hρ_lt, (hSlot i).1])
      have hv_ep : ‖R_hi i • q.1.1.1‖ ≤ 1 + ε_post (torOf i).1 := by
        rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]
        linarith [(hCorner (torOf i).1).2.2.1]
      rw [hΦ_Wstr (torOf i).1 _ _ (hClosed_in_wide _ hu_cb) hv_ep, smul_smul, mul_comm (S1.ρ (torOf i).1).1]
    · by_cases hle : ‖v'‖ ≤ R_hi i + δ_ceil i
      · have hv_ep : ‖v'‖ ≤ 1 + ε_post (torOf i).1 := by linarith [(hCorner (torOf i).1).2.2.1]
        dsimp only [Function.comp_apply]
        rw [← hΦ_Wstr (torOf i).1 u' v' (hClosed_in_wide u' hu') hv_ep]
        exact hCeil u' hu' v' hv1 hle
      · push Not at hle
        have hρ0 : 0 < (S1.ρ (torOf i).1).1 := (S1.ρ (torOf i).1).2.1
        have hmemK : ((Qv.Q.S.whitney (torOf i).1).extMap ∘ (Φ_l (torOf i).1).toEquiv)
            (p2e (u', (S1.ρ (torOf i).1).1 • v')) ∈ K_hi i (ε_hi_cut i) := by
          refine ⟨p2e (u', (S1.ρ (torOf i).1).1 • v'), ⟨?_, ?_, ?_⟩, rfl⟩
          · simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using hu'
          · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, mul_comm (1 + ε_hi_cut i)]
            exact mul_le_mul_of_nonneg_left (by linarith) hρ0.le
          · rw [euc4ToEuc2Prod_euc2ProdToEuc4, norm_smul, Real.norm_of_nonneg hρ0.le, mul_comm (1 + ε_post (torOf i).1 / 4)]
            exact mul_le_mul_of_nonneg_left hv2 hρ0.le
        exact Set.disjoint_right.mp hKhi_disj hmemK

end Step2Wire03C3ExtFamily

#print axioms swFinalInstB03B_step2_wire03C3_extFamily

end Poincare4DModern.Core
