/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Batteries.Tactic.OpenPrivate
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0EnvA_4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# `CLAUDE-CMD-43` Step 0B: Low-Slot Bounds, `d_thin` Core Clearance & Pairwise-Disjoint `LowSlot`
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_Step0EnvB_4D`)

Slice 2 (`≤ 30 KB`) of Step 0: constructs `(Φ_l, ρ_cap, d_thin, V_op, TopFace)` from
`sw99BS0_retAndRim_setup` and `SwFinal99BStep0CoreGraph`, proving `LowSlot` ball/compactness/
pairwise-disjointness plus `d_thin` clearance of both same-corner `TopFace j` (`j ≠ i`) and
`S1.B.swarmRetainedBase S1.ρ l \ ((Qv.Q.S.whitney l).extMap '' V_op l)`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

open private partnerBase_finite from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxAstra25_TransferGeometry4D
open private swOutEnv_isCompact_eucBox swOutEnv_norm_sub_z0 swOutEnv_scale_torusChordMap
  from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_OutEnv_StaticPoleBoxEnvelope4D
open private swInstCross_isOpen_image_of_bij from Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstCross_ConcreteCrossPack4D

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section Step0EnvB

local notation "e2p" => euc4ToEuc2Prod
local notation "p2e" => euc2ProdToEuc4
local notation "pB" => cdxAstra25_partnerBase
local notation "rCyl" => swFinalOutEnv_retCyl

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Produces `(ρ_cap, d_thin)` with `LowSlot` ball/compactness/pairwise-disjointness and `d_thin`
clearance of same-corner `TopFace j` (`j ≠ i`) and `S1.B.swarmRetainedBase S1.ρ l \ W '' V_op l`. -/
theorem sw99BS0_lowSlot_and_dThin_setup
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {b_q b_w_base : Qv.Q.S.κ → Bool} {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv b_q b_w_base x₀ δ₀ ρ_graph a_k φ_cut)
    (hCG : SwFinal99BStep0CoreGraph (Qv := Qv) r_res cut_extra α_cut δ_W δ_far x₀ a_k φ_cut)
    {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq)) (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA : SwFinal99BThinCap R false} {CB : SwFinal99BThinCap R true} {b_clif : Qv.Q.S.κ → ℝ}
    (hGood : SwFinalCanonical08F2Good r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA CB b_clif)
    {ε_post : Qv.Q.S.κ → ℝ}
    (hHdon_cont : ∀ i : Bool × S2BPuncIdx Sel,
      ContinuousOn ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap)
        {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ ‖(e2p w).2‖ ≤ 1})
    (hε_p : ∀ l : Qv.Q.S.κ, 0 < ε_post l ∧ ε_post l < 1 / 2) :
    let J_don := Bool × S2BPuncIdx Sel
    let r_u : Qv.Q.S.κ → ℝ := fun l => 2 * δ₀ l
    let Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4 := fun l => sw99BS0_mkShear (x₀ l) (a_k l) (hQv.hS2B l).2.2.2.2.2.2.1
    let V_op : Qv.Q.S.κ → Set Euc4 := fun l =>
      ball (p2e ((x₀ l).1, 0)) (δ_far l) ∩ {w : Euc4 | ‖(e2p w).1 - (x₀ l).1‖ < r_u l ∧ ‖(e2p w).2‖ < (1 + ε_post l) * (S1.ρ l).1}
    ∃ (ρ_cap d_thin : J_don → ℝ),
      (∀ l : Qv.Q.S.κ, IsOpen ((Qv.Q.S.whitney l).extMap '' V_op l)) ∧
      (∀ i : J_don, let l := pB Sel i.2
        0 < d_thin i ∧ d_thin i ≤ 1 / 2 ∧ d_thin i < b_clif l ∧
        0 < ρ_cap i ∧ ρ_cap i ≤ δ_far l / 16 ∧
        ‖(swFinal03_z_p R i).1 - (x₀ l).1‖ + 2 * ρ_cap i < r_u l ∧
        2 * ρ_cap i < ‖(swFinal03_z_p R i).1 - (x₀ l).1‖) ∧
      (∀ i : J_don, let l := pB Sel i.2
        ∀ z : Euc4, ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
          ‖(e2p z).1 - ((swFinal03_z_p R i).1 +
            swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
              φ_cut l ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap i →
          let zW := (Φ_l l).toEquiv z
          zW ∈ ball (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
          ‖(e2p zW).1 - (x₀ l).1‖ < δ_far l ∧ ‖(e2p zW).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1) ∧
      (∀ i : J_don, swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i ⊆
        rCyl Qv (pB Sel i.2) (x₀ (pB Sel i.2)) (r_u (pB Sel i.2)) ((1 + ε_post (pB Sel i.2)) * (S1.ρ (pB Sel i.2)).1)) ∧
      (∀ i : J_don, IsCompact (swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i)) ∧
      (∀ i j : J_don, i ≠ j → pB Sel i.2 = pB Sel j.2 →
        ρ_cap i ≤ (c_z (pB Sel i.2) / 16) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|) ∧
      (∀ i j : J_don, j ≠ i → pB Sel j.2 = pB Sel i.2 →
        let l := pB Sel j.2
        Disjoint (swFinal99BDonThin R d_thin i)
          ((Qv.Q.S.whitney l).extMap '' {w : Euc4 | w ∈ closedBall (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
            ‖(e2p w).2‖ = (1 + ε_post l) * (S1.ρ l).1 ∧
            ‖(e2p w).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p w).2 +
              (a_k l (e2p w).2 - (x₀ l).1))‖ ≤ 2 * ρ_cap j})) ∧
      (∀ i : J_don, let l := pB Sel i.2
        Disjoint (swFinal99BDonThin R d_thin i)
          (S1.B.swarmRetainedBase S1.ρ l \ ((Qv.Q.S.whitney l).extMap '' V_op l))) := by
  classical
  intro J_don r_u Φ_l V_op
  have hP := hQv.hP; have hδ₀0 (l : Qv.Q.S.κ) : 0 < δ₀ l := (hQv.hS2B l).2.1
  have hδfar_δ₀ (l : Qv.Q.S.κ) : δ_far l ≤ δ₀ l := (hQv.hClamp l).1
  have hInjW (l : Qv.Q.S.κ) : InjOn (Qv.Q.S.whitney l).extMap (ball (p2e ((x₀ l).1, 0)) (δ_W l)) :=
    (hQv.hClamp l).2.2.2.2.1
  have hε0 (l : Qv.Q.S.κ) : 0 < ε_post l := (hε_p l).1
  have hε12 (l : Qv.Q.S.κ) : ε_post l < 1 / 2 := (hε_p l).2
  have hRmid_le (l : Qv.Q.S.κ) : (1 + ε_post l) * (S1.ρ l).1 ≤ (3 / 2 : ℝ) * ρ_user l := by
    nlinarith [hε12 l, (S1.ρ l).2.1, hGood.h04A.hρ l]
  have hFin_fib (l : Qv.Q.S.κ) : Finite {i : J_don // pB Sel i.2 = l} :=
    Set.Finite.to_subtype (s := {i : J_don | pB Sel i.2 = l})
      ((Set.finite_univ.prod (partnerBase_finite Sel l)).subset fun i hi => ⟨trivial, hi⟩)
  have hOff_lt (i : J_don) : (R i.1).num.offset i.2 < α_cut (pB Sel i.2) :=
    (hGood.h04A.hCut i).trans_lt (hP.hcut_lt_αcut _)
  have hzp_near (i : J_don) : ‖(swFinal03_z_p R i).1 - (x₀ (pB Sel i.2)).1‖ < δ_far (pB Sel i.2) / 4 :=
    hQv.hz_near (pB Sel i.2) ((R i.1).num.offset_pos i.2) (hGood.h04A.hCut i)
      ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
      ((R i.1).torus i.2) (swFinal03_z_p R i) (swFinal03_z_p_props R i).2.2.2.1
  have hzp_pos (i : J_don) : 0 < ‖(swFinal03_z_p R i).1 - (x₀ (pB Sel i.2)).1‖ :=
    hCG.hzp_pos (pB Sel i.2) ((R i.1).num.offset_pos i.2) (hGood.h04A.hCut i)
      ((R i.1).num.offset_bd i.2) ((R i.1).num.width_pos i.2) ((R i.1).num.width_bd i.2)
      ((R i.1).torus i.2) (swFinal03_z_p R i) (swFinal03_z_p_props R i).2.2.2.1
  have hgap_ex (i : J_don) : ∃ g : ℝ, 0 < g ∧ ∀ j : J_don, i ≠ j → pB Sel i.2 = pB Sel j.2 →
      g ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
    have hfin : {j : J_don | pB Sel j.2 = pB Sel i.2}.Finite :=
      (Set.finite_univ.prod (partnerBase_finite Sel (pB Sel i.2))).subset fun j hj => ⟨trivial, hj⟩
    let fib : Finset J_don := hfin.toFinset.erase i
    by_cases hne : fib.Nonempty
    · refine ⟨fib.inf' hne fun j => |(R i.1).num.offset i.2 - (R j.1).num.offset j.2|,
        (Finset.lt_inf'_iff hne).mpr fun j hj => ?_, fun j hij hl => ?_⟩
      · have hj' := Finset.mem_erase.mp hj
        exact abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hGood hj'.1.symm
          (hfin.mem_toFinset.mp hj'.2).symm).2.2)
      · exact Finset.inf'_le (fun k => |(R i.1).num.offset i.2 - (R k.1).num.offset k.2|)
          (Finset.mem_erase.mpr ⟨hij.symm, hfin.mem_toFinset.mpr hl.symm⟩)
    · exact ⟨1, one_pos, fun j hij hl => (hne ⟨j, Finset.mem_erase.mpr ⟨hij.symm, hfin.mem_toFinset.mpr hl.symm⟩⟩).elim⟩
  choose gap_α hgap0 hgap_le using hgap_ex
  let ρ_cap : J_don → ℝ := fun i =>
    let l := pB Sel i.2
    min (δ_far l / 16) (min (‖(swFinal03_z_p R i).1 - (x₀ l).1‖ / 4) ((c_z l / 16) * gap_α i))
  have hρcap0 (i : J_don) : 0 < ρ_cap i :=
    lt_min (div_pos (hP.hδfar_pos _) (by norm_num))
      (lt_min (div_pos (hzp_pos i) (by norm_num)) (mul_pos (div_pos (hP.hcz_pos _) (by norm_num)) (hgap0 i)))
  have hρcap_far (i : J_don) : ρ_cap i ≤ δ_far (pB Sel i.2) / 16 := min_le_left _ _
  have hρcap_zp (i : J_don) : ρ_cap i ≤ ‖(swFinal03_z_p R i).1 - (x₀ (pB Sel i.2)).1‖ / 4 :=
    (min_le_right _ _).trans (min_le_left _ _)
  have hρcap_gap (i : J_don) : ρ_cap i ≤ (c_z (pB Sel i.2) / 16) * gap_α i :=
    (min_le_right _ _).trans (min_le_right _ _)
  let LowEuc (i : J_don) : Set Euc4 :=
    let l := pB Sel i.2
    {z : Euc4 | ‖(e2p z).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 ∧
      ‖(e2p z).1 - ((swFinal03_z_p R i).1 +
        swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖ •
          φ_cut l ((R i.1).num.offset i.2) (e2p z).2)‖ ≤ 2 * ρ_cap i}
  have hLow_ball (i : J_don) (z : Euc4) (hz : z ∈ LowEuc i) :
      let l := pB Sel i.2; let zW := (Φ_l l).toEquiv z
      zW ∈ ball (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
      ‖(e2p zW).1 - (x₀ l).1‖ < δ_far l ∧ ‖(e2p zW).2‖ ≤ (1 + ε_post l) * (S1.ρ l).1 := by
    let l := pB Sel i.2; let zW := (Φ_l l).toEquiv z
    set u := (e2p z).1; set v := (e2p z).2
    set s := swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖v‖
    have hs : 0 ≤ s ∧ s ≤ 1 := swP1MidJ_02D1_shearBump_mem_Icc _ _ _
    have hv_le : ‖v‖ ≤ (3 / 2 : ℝ) * ρ_user l := hz.1.trans (hRmid_le l)
    have hαb : (R i.1).num.offset i.2 ∈ ball (0 : ℝ) (α_cut l) := by
      rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]; exact hOff_lt i
    have hφv : ‖φ_cut l ((R i.1).num.offset i.2) v‖ ≤ L_φ l * ‖v‖ :=
      (hQv.hClamp l).2.2.2.2.2.1 _ hαb v (mem_closedBall_zero_iff.mpr (by linarith [hv_le, hP.hρ_le_quarter l]))
    have hakv : ‖a_k l v - (x₀ l).1‖ ≤ δ_far l / 8 := (hQv.hClamp l).2.2.2.1 v hv_le
    have hzW1 : (e2p zW).1 = u + (a_k l v - (x₀ l).1) := by
      change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).1 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    have hzW2 : (e2p zW).2 = v := by
      change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).2 = _
      rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
    set a := u - ((swFinal03_z_p R i).1 + s • φ_cut l ((R i.1).num.offset i.2) v)
    set b := (swFinal03_z_p R i).1 - (x₀ l).1
    set c := s • φ_cut l ((R i.1).num.offset i.2) v
    set d := a_k l v - (x₀ l).1
    have hid : (e2p zW).1 - (x₀ l).1 = a + b + c + d := by rw [hzW1]; dsimp only [a, b, c, d]; abel
    have hdu : ‖(e2p zW).1 - (x₀ l).1‖ ≤ 2 * ρ_cap i + ‖b‖ + L_φ l * ‖v‖ + δ_far l / 8 := by
      have h1 : ‖a + b + c + d‖ ≤ ‖a‖ + ‖b‖ + ‖c‖ + ‖d‖ := by
        linarith [norm_add_le (a + b + c) d, norm_add_le (a + b) c, norm_add_le a b]
      have hc : ‖c‖ ≤ L_φ l * ‖v‖ := by
        dsimp only [c]; rw [norm_smul, Real.norm_of_nonneg hs.1]; exact (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans hφv
      rw [hid]; linarith [hz.2, hakv]
    have hLv : (1 + L_φ l) * ‖v‖ < δ_far l / 4 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv_le (by linarith [hP.hLφ_pos l])) (hP.hδfar_bd l)
    have hball : ‖zW - p2e ((x₀ l).1, 0)‖ < (3 / 4 : ℝ) * δ_far l := by
      have hns := swOutEnv_norm_sub_z0 (x₀ l).1 zW; rw [hzW2] at hns; linarith [hρcap_far i, hzp_near i]
    have hdu_lt : ‖(e2p zW).1 - (x₀ l).1‖ < δ_far l := by
      linarith [hdu, hLv, norm_nonneg v, hρcap_far i, hzp_near i, hP.hδfar_pos l]
    exact ⟨by rwa [Metric.mem_ball, dist_eq_norm], hdu_lt, by rw [hzW2]; exact hz.1⟩
  have hLow_sub_rCyl (i : J_don) : swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i ⊆
      rCyl Qv (pB Sel i.2) (x₀ (pB Sel i.2)) (r_u (pB Sel i.2)) ((1 + ε_post (pB Sel i.2)) * (S1.ρ (pB Sel i.2)).1) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨_, hdu, hdv⟩ := hLow_ball i z hz
    exact ⟨(Φ_l (pB Sel i.2)).toEquiv z, ⟨by linarith [hdu, hδfar_δ₀ (pB Sel i.2), hδ₀0 (pB Sel i.2)], hdv⟩, rfl⟩
  have hLow_cpt (i : J_don) : IsCompact (swFinal99BLowSlot R ε_post φ_cut Φ_l ρ_cap i) := by
    let l := pB Sel i.2
    have hφ_cont : Continuous (φ_cut l ((R i.1).num.offset i.2)) :=
      hCG.hφ_cont l _ (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]; exact hOff_lt i)
    have hsb_cont : Continuous (fun z : Euc4 =>
        swP1MidJ_02D1_shearBump ((1 + ε_post l / 2) * (S1.ρ l).1) ((1 + ε_post l) * (S1.ρ l).1) ‖(e2p z).2‖) := by
      unfold swP1MidJ_02D1_shearBump
      exact (Real.smoothTransition.contDiff (n := (0 : ℕ∞))).continuous.comp (((euc4SndCLM.continuous.norm.pow 2).sub continuous_const).div_const _)
    have hcl : IsClosed (LowEuc i) :=
      (isClosed_le euc4SndCLM.continuous.norm continuous_const).inter
        (isClosed_le ((euc4FstCLM.continuous.sub (continuous_const.add
          (hsb_cont.smul (hφ_cont.comp euc4SndCLM.continuous)))).norm) continuous_const)
    have hbd : LowEuc i ⊆ closedBall (p2e ((x₀ l).1, 0)) (2 * δ_far l + 1) := fun z hz => by
      obtain ⟨_, hdu, _⟩ := hLow_ball i z hz
      have h1 : (e2p ((Φ_l l).toEquiv z)).1 = (e2p z).1 + (a_k l (e2p z).2 - (x₀ l).1) := by
        change (e2p (p2e (euc4FstCLM z + (a_k l (euc4SndCLM z) - (x₀ l).1), euc4SndCLM z))).1 = _
        rw [euc4ToEuc2Prod_euc2ProdToEuc4]; rfl
      have hak : ‖a_k l (e2p z).2 - (x₀ l).1‖ ≤ δ_far l / 8 := (hQv.hClamp l).2.2.2.1 _ (hz.1.trans (hRmid_le l))
      have hdu' : ‖(e2p z).1 - (x₀ l).1‖ ≤ ‖(e2p ((Φ_l l).toEquiv z)).1 - (x₀ l).1‖ + ‖a_k l (e2p z).2 - (x₀ l).1‖ := by
        have hid : (e2p z).1 - (x₀ l).1 = ((e2p ((Φ_l l).toEquiv z)).1 - (x₀ l).1) - (a_k l (e2p z).2 - (x₀ l).1) := by
          rw [h1]; abel
        rw [hid]; exact norm_sub_le _ _
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hns := swOutEnv_norm_sub_z0 (x₀ l).1 z
      have hv1 : ‖(e2p z).2‖ ≤ 1 := by linarith [hz.1, hRmid_le l, hP.hρ_le_quarter l]
      linarith [hP.hδfar_pos l]
    exact ((isCompact_closedBall _ _).of_isClosed_subset hcl hbd).image
      ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp (Φ_l l).contDiff_toFun.continuous)
  have hVop_img_open (l : Qv.Q.S.κ) : IsOpen ((Qv.Q.S.whitney l).extMap '' V_op l) :=
    swInstCross_isOpen_image_of_bij
      (Metric.isOpen_ball.inter ((isOpen_lt (euc4FstCLM.continuous.sub continuous_const).norm continuous_const).inter
        (isOpen_lt euc4SndCLM.continuous.norm continuous_const)))
      (fun _ hw => Metric.ball_subset_ball (hP.hδfar_le l) hw.1)
      (Qv.Q.S.whitney l).contMDiff_extMap.contMDiffOn (hCG.hW_bij l)
  let TopFace (j : J_don) : Set M :=
    let l := pB Sel j.2
    (Qv.Q.S.whitney l).extMap '' {w : Euc4 | w ∈ closedBall (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
      ‖(e2p w).2‖ = (1 + ε_post l) * (S1.ρ l).1 ∧
      ‖(e2p w).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p w).2 +
        (a_k l (e2p w).2 - (x₀ l).1))‖ ≤ 2 * ρ_cap j}
  have hTopFace_cl (j : J_don) : IsClosed (TopFace j) := by
    let l := pB Sel j.2
    have hφ_cont : Continuous (φ_cut l ((R j.1).num.offset j.2)) :=
      hCG.hφ_cont l _ (by rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R j.1).num.offset_pos j.2)]; exact hOff_lt j)
    have hcl : IsClosed {w : Euc4 | w ∈ closedBall (p2e ((x₀ l).1, 0)) ((3 / 4 : ℝ) * δ_far l) ∧
        ‖(e2p w).2‖ = (1 + ε_post l) * (S1.ρ l).1 ∧
        ‖(e2p w).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p w).2 +
          (a_k l (e2p w).2 - (x₀ l).1))‖ ≤ 2 * ρ_cap j} :=
      isClosed_closedBall.inter ((isClosed_eq euc4SndCLM.continuous.norm continuous_const).inter
        (isClosed_le ((euc4FstCLM.continuous.sub ((continuous_const.add (hφ_cont.comp euc4SndCLM.continuous)).add
          (((hQv.hS2B l).2.2.2.2.2.2.1.continuous.comp euc4SndCLM.continuous).sub continuous_const))).norm) continuous_const))
    exact ((isCompact_closedBall _ _).of_isClosed_subset hcl fun _ h => h.1).image
      (Qv.Q.S.whitney l).contMDiff_extMap.continuous |>.isClosed
  obtain ⟨Z_far, hZfar_disj, hCoreDecomp⟩ := hCG.hZfar
  have hdThin_ex (i : J_don) : ∃ d : ℝ, 0 < d ∧ d ≤ 1 / 2 ∧ d < b_clif (pB Sel i.2) ∧
      (∀ j : J_don, j ≠ i → pB Sel j.2 = pB Sel i.2 → Disjoint (swFinal99BDonThin R (fun _ => d) i) (TopFace j)) ∧
      Disjoint (swFinal99BDonThin R (fun _ => d) i)
        (S1.B.swarmRetainedBase S1.ρ (pB Sel i.2) \ ((Qv.Q.S.whitney (pB Sel i.2)).extMap '' V_op (pB Sel i.2))) := by
    let l := pB Sel i.2
    let S_out : Set M := S1.B.swarmRetainedBase S1.ρ l \ ((Qv.Q.S.whitney l).extMap '' V_op l)
    let TopU : Set M := ⋃ j : {j : J_don // pB Sel j.2 = l ∧ j ≠ i}, TopFace j.1
    let Bad : Set M := TopU ∪ S_out
    have hTopU_cl : IsClosed TopU := by
      have : Finite {j : J_don // pB Sel j.2 = l} := hFin_fib l
      have : Finite {j : J_don // pB Sel j.2 = l ∧ j ≠ i} :=
        Finite.of_injective (fun j : {j : J_don // pB Sel j.2 = l ∧ j ≠ i} => (⟨j.1, j.2.1⟩ : {j : J_don // pB Sel j.2 = l}))
          fun _ _ h => Subtype.ext (congrArg (fun x : {j : J_don // pB Sel j.2 = l} => x.1) h)
      exact isClosed_iUnion_of_finite fun j => hTopFace_cl j.1
    have hSout_cl : IsClosed S_out :=
      (s2b_isCompact_swarmRetainedBase S1 l).isClosed.inter (hVop_img_open l).isClosed_compl
    have hBad_cl : IsClosed Bad := hTopU_cl.union hSout_cl
    have hCore_miss : ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
        {w : Euc4 | ‖(e2p w).1‖ ≤ 1 / 4 ∧ (e2p w).2 = 0} ⊆ Badᶜ := by
      rintro _ ⟨w, ⟨hq, hv0⟩, rfl⟩ hBad
      have hw_eq : w = p2e ((e2p w).1, 0) := by rw [← hv0, Prod.mk.eta, euc2ProdToEuc4_euc4ToEuc2Prod]
      rw [hw_eq] at hBad
      have hdec := hCoreDecomp l ((R i.1).num.offset_pos i.2) (hGood.h04A.hCut i)
        ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
        ((R i.1).num.width_bd i.2) ((R i.1).torus i.2) (swFinal03_z_p R i) (swFinal03_z_p_props R i).2.2.2.1
        (e2p w).1 hq
      rcases hBad with hTopU | ⟨hRet, hNotV⟩
      · rcases mem_iUnion.mp hTopU with ⟨⟨j, hjl, hji⟩, ⟨wj, ⟨hwj_b, hwj_v, hwj_u⟩, hEq_j⟩⟩
        rcases hdec with ⟨_, hmemZ⟩ | ⟨wi, hwi_b, hwi_eq, hwi_u⟩
        · exact disjoint_left.mp (hZfar_disj l) ⟨wj, by
            have h1 : dist wj (p2e ((x₀ l).1, 0)) ≤ (3 / 4 : ℝ) * δ_far l := Metric.mem_closedBall.mp (hjl ▸ hwj_b)
            rw [Metric.mem_ball]; linarith [hP.hδfar_pos l], rfl⟩
            (by rw [show (Qv.Q.S.whitney l).extMap wj = _ from hjl ▸ hEq_j]; exact hmemZ)
        · have hwj_W : wj ∈ ball (p2e ((x₀ l).1, 0)) (δ_W l) := by
            have h1 : dist wj (p2e ((x₀ l).1, 0)) ≤ (3 / 4 : ℝ) * δ_far l := Metric.mem_closedBall.mp (hjl ▸ hwj_b)
            rw [Metric.mem_ball]; linarith [hP.hδfar_pos l, hP.hδfar_le l]
          have hw_id : wi = wj := hInjW l hwi_b hwj_W (hwi_eq.symm.trans (hjl ▸ hEq_j).symm)
          subst hw_id
          have hsep : c_z l * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| ≤
              ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖ :=
            hQv.hcz_sep l _ _ ((R i.1).num.offset_pos i.2) (hOff_lt i) ((R j.1).num.offset_pos j.2) (hjl ▸ hOff_lt j)
              ((R i.1).num.offset_bd i.2) ((R j.1).num.offset_bd j.2) ((R i.1).num.width_pos i.2)
              ((R i.1).num.width_bd i.2) ((R j.1).num.width_pos j.2) ((R j.1).num.width_bd j.2)
              ((R i.1).torus i.2) (hjl ▸ (R j.1).torus j.2) (swFinal03_z_p R i) (swFinal03_z_p R j)
              (swFinal03_z_p_props R i).2.2.2.1
              (Eq.rec (motive := fun l' (h : pB Sel j.2 = l') =>
                (Qv.Q.S.whitney l').core (swFinal03_z_p R j) = (h ▸ (R j.1).torus j.2).torusMap (torusChordMap 0))
                (swFinal03_z_p_props R j).2.2.2.1 hjl)
          have hαi_c : (R i.1).num.offset i.2 ∈ ball (0 : ℝ) (α_cut l) := by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]; exact hOff_lt i
          have hαj_c : (R j.1).num.offset j.2 ∈ ball (0 : ℝ) (α_cut l) := by
            rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R j.1).num.offset_pos j.2)]; exact hjl ▸ hOff_lt j
          have hvj_eq : ‖(e2p wi).2‖ = (1 + ε_post l) * (S1.ρ l).1 := by rw [hwj_v, hjl]
          have hvj_le : ‖(e2p wi).2‖ ≤ (3 / 2 : ℝ) * ρ_user l := by rw [hvj_eq]; exact hRmid_le l
          have hlip := (hQv.hClamp l).2.2.2.2.2.2 _ hαi_c _ hαj_c (e2p wi).2
            (mem_closedBall_zero_iff.mpr (by linarith [hvj_le, hP.hρ_le_quarter l]))
          have htri : ‖(swFinal03_z_p R i).1 - (swFinal03_z_p R j).1‖ ≤
              ‖(e2p wi).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p wi).2 + (a_k l (e2p wi).2 - (x₀ l).1))‖ +
              ‖φ_cut l ((R i.1).num.offset i.2) (e2p wi).2 - φ_cut l ((R j.1).num.offset j.2) (e2p wi).2‖ := by
            have hid : (swFinal03_z_p R i).1 - (swFinal03_z_p R j).1 =
                ((e2p wi).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p wi).2 + (a_k l (e2p wi).2 - (x₀ l).1))) -
                (φ_cut l ((R i.1).num.offset i.2) (e2p wi).2 - φ_cut l ((R j.1).num.offset j.2) (e2p wi).2) := by
              rw [hwi_u]; abel
            rw [hid]; exact norm_sub_le _ _
          have hαd_pos : 0 < |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| :=
            abs_pos.mpr (sub_ne_zero.mpr (swFinal03_sameBase_offset_and_pole_ne hGood hji.symm hjl.symm).2.2)
          have hgj : gap_α j ≤ |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
            rw [abs_sub_comm]; exact hgap_le j i hji hjl
          have hρj_bd : 2 * ρ_cap j ≤ (c_z l / 8) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
            have h1 := hρcap_gap j; rw [hjl] at h1; nlinarith [hP.hcz_pos l]
          have hL_bd : L_αv l * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| * ‖(e2p wi).2‖ <
              (c_z l / 4) * |(R i.1).num.offset i.2 - (R j.1).num.offset j.2| := by
            have h1 : L_αv l * ‖(e2p wi).2‖ < c_z l / 4 := by have := hP.hcz_bd l; nlinarith [hP.hLαv_pos l]
            nlinarith
          have hwj_u' : ‖(e2p wi).1 - ((swFinal03_z_p R j).1 + φ_cut l ((R j.1).num.offset j.2) (e2p wi).2 + (a_k l (e2p wi).2 - (x₀ l).1))‖ ≤ 2 * ρ_cap j := by
            simpa [hjl] using hwj_u
          nlinarith [hP.hcz_pos l]
      · rcases hdec with ⟨hqr, _⟩ | ⟨wi, hwi_b, hwi_eq, hwi_u⟩
        · have hmemZres : (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) (torusChordMap (p2e ((e2p w).1, 0))) ∈ Z_res := by
            dsimp only [Function.comp_apply]
            have hsc : torusNormalScale (1 / 2) (torusChordMap (p2e ((e2p w).1, 0))) = torusChordMap (p2e ((e2p w).1, 0)) := by
              have h1 := swOutEnv_scale_torusChordMap (d := 1 / 2) (z := p2e ((e2p w).1, 0))
                (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
              simpa [euc4ToEuc2Prod_euc2ProdToEuc4] using h1
            rw [hsc]
            exact hGood.h04A.hCont l false ((R i.1).num.offset_pos i.2) ((R i.1).num.offset_le i.2)
              ((R i.1).num.width_pos i.2) ((R i.1).num.width_le i.2) ((R i.1).num.offset_bd i.2)
              ((R i.1).num.width_bd i.2) ((R i.1).torus i.2)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact hqr)
              (by rw [euc4ToEuc2Prod_euc2ProdToEuc4]; linarith) (by simp [euc4ToEuc2Prod_euc2ProdToEuc4])
          exact disjoint_left.mp (hGood.h04A.hRet l) hRet hmemZres
        · rw [hwi_eq] at hRet hNotV
          by_cases hvg : (S1.ρ l).1 < ‖(e2p wi).2‖
          · exact hQv.hRetBase_clear l S1 (hGood.h04A.hρ l) wi hwi_b hvg hRet
          · push Not at hvg
            have hαi_c : (R i.1).num.offset i.2 ∈ ball (0 : ℝ) (α_cut l) := by
              rw [mem_ball_zero_iff, Real.norm_eq_abs, abs_of_pos ((R i.1).num.offset_pos i.2)]; exact hOff_lt i
            have hv_le : ‖(e2p wi).2‖ ≤ (3 / 2 : ℝ) * ρ_user l := by nlinarith [hGood.h04A.hρ l, (S1.ρ l).2.1]
            have hφv : ‖φ_cut l ((R i.1).num.offset i.2) (e2p wi).2‖ ≤ L_φ l * ‖(e2p wi).2‖ :=
              (hQv.hClamp l).2.2.2.2.2.1 _ hαi_c _ (mem_closedBall_zero_iff.mpr (by linarith [hv_le, hP.hρ_le_quarter l]))
            have hakv : ‖a_k l (e2p wi).2 - (x₀ l).1‖ ≤ δ_far l / 8 := (hQv.hClamp l).2.2.2.1 _ hv_le
            have hdu : ‖(e2p wi).1 - (x₀ l).1‖ ≤ ‖(swFinal03_z_p R i).1 - (x₀ l).1‖ + L_φ l * ‖(e2p wi).2‖ + δ_far l / 8 := by
              have hid : (e2p wi).1 - (x₀ l).1 = ((swFinal03_z_p R i).1 - (x₀ l).1) + φ_cut l ((R i.1).num.offset i.2) (e2p wi).2 + (a_k l (e2p wi).2 - (x₀ l).1) := by
                rw [hwi_u]; abel
              rw [hid]
              linarith [norm_add_le (((swFinal03_z_p R i).1 - (x₀ l).1) + φ_cut l ((R i.1).num.offset i.2) (e2p wi).2) (a_k l (e2p wi).2 - (x₀ l).1),
                norm_add_le ((swFinal03_z_p R i).1 - (x₀ l).1) (φ_cut l ((R i.1).num.offset i.2) (e2p wi).2)]
            have hLv : (1 + L_φ l) * ‖(e2p wi).2‖ < δ_far l / 4 :=
              lt_of_le_of_lt (mul_le_mul_of_nonneg_left hv_le (by linarith [hP.hLφ_pos l])) (hP.hδfar_bd l)
            exact hNotV ⟨wi, ⟨by rw [Metric.mem_ball, dist_eq_norm]; have hns := swOutEnv_norm_sub_z0 (x₀ l).1 wi; linarith [hzp_near i, hP.hδfar_pos l],
              by dsimp only [r_u]; linarith [hzp_near i, norm_nonneg (e2p wi).2, hδfar_δ₀ l, hδ₀0 l],
              by nlinarith [hε0 l, (S1.ρ l).2.1]⟩, rfl⟩
    obtain ⟨d₀, hd₀0, hd₀_le, hd₀_sub⟩ := sw99BS0_exists_dThin (hHdon_cont i) hBad_cl.isOpen_compl hCore_miss
    let d : ℝ := min d₀ (b_clif l / 2)
    refine ⟨d, lt_min hd₀0 (half_pos (hGood.hb_clif_pos l)), (min_le_left _ _).trans hd₀_le,
      (min_le_right _ _).trans_lt (half_lt_self (hGood.hb_clif_pos l)),
      fun j hji hjl => disjoint_left.mpr fun _ ⟨w, ⟨hq, hv⟩, hEq⟩ hT =>
        hd₀_sub ⟨w, ⟨hq, hv.trans (min_le_left _ _)⟩, hEq⟩ (Or.inl (mem_iUnion.mpr ⟨⟨j, hjl, hji⟩, hT⟩)),
      disjoint_left.mpr fun _ ⟨w, ⟨hq, hv⟩, hEq⟩ hS =>
        hd₀_sub ⟨w, ⟨hq, hv.trans (min_le_left _ _)⟩, hEq⟩ (Or.inr hS)⟩
  choose d_thin hd0 hd_le hd_clif hd_missTop hd_missSout using hdThin_ex
  refine ⟨ρ_cap, d_thin, hVop_img_open,
    fun i => ⟨hd0 i, hd_le i, hd_clif i, hρcap0 i, hρcap_far i,
      by dsimp only [r_u]; linarith [hzp_near i, hρcap_far i, hδfar_δ₀ (pB Sel i.2), hδ₀0 (pB Sel i.2)],
      by linarith [hρcap_zp i, hzp_pos i]⟩,
    fun i z h1 h2 => hLow_ball i z ⟨h1, h2⟩, hLow_sub_rCyl, hLow_cpt,
    fun i j hij hl => (hρcap_gap i).trans
      (mul_le_mul_of_nonneg_left (hgap_le i j hij hl) (by linarith [hP.hcz_pos (pB Sel i.2)])),
    hd_missTop, hd_missSout⟩

end Step0EnvB

#print axioms Poincare4DModern.Core.sw99BS0_lowSlot_and_dThin_setup

end Poincare4DModern.Core
