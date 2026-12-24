/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A_Step2AdaptAndSplice4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Slot & Separation Glue Lemmas (`SwFinal_InstB_03A4`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A4_Step2SlotGlue4D`)

Compact (`≤ 20 KB`), zero-`SwFinal_99B`-import bridge between `SwFinal_99B` Step-0/Step-1 contracts
and `SwFinal_InstB_03A` / `SwFinal_InstB_03B`:
1. `swFinalInstB03A4_Uslot_disj_allS1T`: `swFinalRoom01_U_slot_req` clears every Stage-1 thickening.
2. `swFinalInstB03A4_Zadapt_props_of_Uslot`: derives all `03B` `Z_adapt` properties directly from
   `hBend_Uslot` + `15:45` `SwFinal_99B`'s `hStrip_Uslot` (zero extra `hΦ_ext_S1` needed).
3. `swFinalInstB03A4_sameBase_zp_sep_of_Kslot_pw`: derives `hZp_pw` from `hKslot_pw` + `v = 0` low-slot discs.
4. `swFinalInstB03A4_ceil_sub_Zout`: certifies `hCeil_sub_Zout` for `r_u_ceil = ρ_cap`, `δ_ceil ≤ ε_post / 4`.
5. `swFinalInstB03A4_sameTor_tp_sep_of_Phi_pw`: derives `(3/16) * lam p₁ ≤ |(t_p p₂ + lam p₂ * w 0) - t_p p₁|`
   on any same-torus, same-`isB` sibling puncture `p₂ ≠ p₁` directly from `hΦ_pw` + `hΦ_eval`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section SlotGlue

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Every point of `swFinalRoom01_U_slot_req ... i` lies outside ALL Stage-1 thickenings `(S1.T m)`. -/
theorem swFinalInstB03A4_Uslot_disj_allS1T
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    (i : Bool × S2BPuncIdx Sel) {y : M}
    (hy : y ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) (m : Qv.Q.S.κ) :
    y ∉ (S1.T m).stage.toThickened.thickening := by
  intro hm
  have hnotObs : y ∉ swFinalSlotObs sep (swFinalGroupF_owner Sel i).1 := hy.1.1.2
  apply hnotObs
  by_cases hmeq : m = (swFinalGroupF_owner Sel i).1.1
  · subst hmeq; exact Or.inl (Or.inl (Or.inr hm))
  · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (mem_iUnion.mpr ⟨⟨m, hmeq⟩, hm⟩))))))))

/-- Derives all `03B` `Z_adapt` properties directly from `hBend_Uslot` + `15:45` `SwFinal_99B` `hStrip_Uslot`. -/
theorem swFinalInstB03A4_Zadapt_props_of_Uslot
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) false)}
    {CB_ext : ∀ i : Bool × S2BPuncIdx Sel,
      SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
        (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) true)}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M} {A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (i : Bool × S2BPuncIdx Sel)
    (hlam0 : 0 < lam i.2) (hlam_le : lam i.2 ≤ 1 / 4)
    (ht : if swFinalGroupA4IsB Sel i.2
      then -(5 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(1 / 4))
    (hΦ_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub i.2) swFinalGroupA4Usub)
    (hΦ_tor_iff : ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub i.2 z ∈ (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2 ''
        modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hStrip_Uslot : ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM w‖ →
      Φ_sub i.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i)
    (hΦ_eval : ∀ (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      Φ_sub i.2 (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel i.2).1).torusMap (swFinalGroupA4Tor Sel i.2).2 (if swFinalGroupA4IsB Sel i.2 then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam i.2 * s₁) (rotAngle2D (t_p i.2) torusBaseE0))
            ((1 + c_tot i.2 * (r_v - 1)) • tgReflX2D false u_d)
        else
          torusThickMap (rotAngle2D (lam i.2 * s₁) (rotAngle2D (t_p i.2) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot i.2 * (r_v - 1)) • u_d)))
    (hBend_Uslot : (A_bend i).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext i) :
    let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1;
    let isB := swFinalGroupA4IsB Sel i.2;
    let θ_exit := swFinalSeamAB_thetaExit isB i.1 (t_p i.2);
    let φ_exit := swFinalSeamAB_phiExit isB i.1 (t_p i.2);
    let s_dir : ℝ := if i.1 then 1 else -1;
    let exitAng : ℝ := if isB then θ_exit else φ_exit;
    let otherAng : ℝ := if isB then φ_exit else θ_exit;
    IsClosed (swFinalInstB03AZadapt Φ_sub A_bend i) ∧
    Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (swFinalInstB03AZadapt Φ_sub A_bend i) ∧
    (∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      (0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
        (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) →
      ‖v‖ ≤ 1 →
      (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
        swFinalInstB03AZadapt Φ_sub A_bend i) :=
  swFinalInstB03A_Zadapt_props (c_tot := c_tot) i hlam0 hlam_le ht hΦ_cd hΦ_tor_iff
    (fun z hz h1 h2 hgt => swFinalInstB03A4_Uslot_disj_allS1T i (hStrip_Uslot z hz h1 h2 hgt) _)
    hΦ_eval
    (Set.disjoint_left.mpr fun _ hy => swFinalInstB03A4_Uslot_disj_allS1T i (hBend_Uslot hy) _)

omit [MetricSpace M] [SecondCountableTopology M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M] in
/-- Derives same-base `z_p` separation `2 * ρ_cap i + 2 * ρ_cap j < ‖z_p i - z_p j‖` directly from
`hKslot_pw` and the `v = 0` discs inside `K_out_slot` (works for both `φ_cut` and `φ_str`). -/
theorem swFinalInstB03A4_sameBase_zp_sep_of_Kslot_pw
    {J : Type} {κ : Type} (pB : J → κ) (W_str : κ → Euc4 → M)
    (z_p : J → Euc 2) (ρ_cap : J → ℝ) (K_out_slot : J → Set M)
    (hρ0 : ∀ i, 0 < ρ_cap i)
    (hKslot_pw : Pairwise (Disjoint on K_out_slot))
    (hLow_zero : ∀ i (u' : Euc 2), ‖u' - z_p i‖ ≤ 2 * ρ_cap i →
      W_str (pB i) (euc2ProdToEuc4 (u', 0)) ∈ K_out_slot i)
    {i j : J} (hji : j ≠ i) (hbase : pB j = pB i) :
    2 * ρ_cap i + 2 * ρ_cap j < ‖z_p i - z_p j‖ := by
  by_contra hnot
  have hle : ‖z_p i - z_p j‖ ≤ 2 * ρ_cap i + 2 * ρ_cap j := le_of_not_gt hnot
  have hsum0 : 0 < 2 * ρ_cap i + 2 * ρ_cap j := by linarith [hρ0 i, hρ0 j]
  let s : ℝ := (2 * ρ_cap i) / (2 * ρ_cap i + 2 * ρ_cap j)
  let m : Euc 2 := z_p i + s • (z_p j - z_p i)
  have hs0 : 0 ≤ s := div_nonneg (by linarith [hρ0 i]) hsum0.le
  have h1ms : 1 - s = (2 * ρ_cap j) / (2 * ρ_cap i + 2 * ρ_cap j) := by
    dsimp only [s]; rw [one_sub_div hsum0.ne']; ring
  have hm_i : ‖m - z_p i‖ ≤ 2 * ρ_cap i := by
    have hEq : m - z_p i = s • (z_p j - z_p i) := by dsimp only [m]; abel
    rw [hEq, norm_smul, Real.norm_of_nonneg hs0, norm_sub_rev]
    dsimp only [s]; rw [div_mul_eq_mul_div, div_le_iff₀ hsum0]; nlinarith [hρ0 i]
  have hm_j : ‖m - z_p j‖ ≤ 2 * ρ_cap j := by
    have hEq : m - z_p j = -((1 - s) • (z_p j - z_p i)) := by
      dsimp only [m]; rw [sub_smul, one_smul]; abel
    have h1ms0 : 0 ≤ 1 - s := by rw [h1ms]; exact div_nonneg (by linarith [hρ0 j]) hsum0.le
    rw [hEq, norm_neg, norm_smul, Real.norm_of_nonneg h1ms0, norm_sub_rev, h1ms,
      div_mul_eq_mul_div, div_le_iff₀ hsum0]; nlinarith [hρ0 j]
  have hmi : W_str (pB i) (euc2ProdToEuc4 (m, 0)) ∈ K_out_slot i := hLow_zero i m hm_i
  have hmj : W_str (pB i) (euc2ProdToEuc4 (m, 0)) ∈ K_out_slot j := hbase ▸ hLow_zero j m hm_j
  exact Set.disjoint_left.mp (hKslot_pw hji.symm) hmi hmj

/-- Certifies `hCeil_sub_Zout` for `r_u_ceil := ρ_cap` and `δ_ceil ≤ ε_post / 4`. -/
theorem swFinalInstB03A4_ceil_sub_Zout
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (x₀ : Qv.Q.S.κ → ClosedD2) (δ₀ δ_far ε_post : Qv.Q.S.κ → ℝ)
    (a_k : Qv.Q.S.κ → Euc 2 → Euc 2) (Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4)
    (z_p : Bool × S2BPuncIdx Sel → Euc 2) (ρ_cap R_0 δ_ceil : Bool × S2BPuncIdx Sel → ℝ)
    (Z_out_env : Set M) (i : Bool × S2BPuncIdx Sel)
    (hCorner : let l := cdxAstra25_partnerBase Sel i.2;
      0 < δ₀ l ∧ δ_far l ≤ δ₀ l ∧ 0 < ε_post l ∧
      (∀ v : Euc 2, ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 → ‖a_k l v - (x₀ l).1‖ ≤ δ₀ l / 4) ∧
      (∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
        (Φ_l l).toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u + (a_k l v - (x₀ l).1), v)))
    (hSlot : let l := cdxAstra25_partnerBase Sel i.2;
      ρ_cap i ≤ δ_far l / 16 ∧ ‖z_p i - (x₀ l).1‖ < δ_far l / 4)
    (hR0_lt : R_0 i < 1 + ε_post (cdxAstra25_partnerBase Sel i.2) / 4)
    (hδc_le : δ_ceil i ≤ ε_post (cdxAstra25_partnerBase Sel i.2) / 4)
    (hRetCyl_sub_Z : let l := cdxAstra25_partnerBase Sel i.2;
      ∀ u v : Euc 2, ‖u - (x₀ l).1‖ ≤ 2 * δ₀ l → ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 →
        (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, v)) ∈ Z_out_env) :
    let l := cdxAstra25_partnerBase Sel i.2;
    ((Qv.Q.S.whitney l).extMap ∘ (Φ_l l).toEquiv) ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall (z_p i) (ρ_cap i) ∧
        R_0 i * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (R_0 i + δ_ceil i) * (S1.ρ l).1} ⊆
      Z_out_env := by
  intro l
  rintro _ ⟨z, ⟨hu', _, hv_hi⟩, rfl⟩
  let u := (euc4ToEuc2Prod z).1; let v := (euc4ToEuc2Prod z).2
  have hzeq : z = euc2ProdToEuc4 (u, v) := (euc2ProdToEuc4_euc4ToEuc2Prod z).symm
  have hρl0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
  have hv_le : ‖v‖ ≤ (1 + ε_post l) * (S1.ρ l).1 := by
    have hsum : R_0 i + δ_ceil i ≤ 1 + ε_post l := by linarith [hCorner.2.2.1]
    exact hv_hi.trans (mul_le_mul_of_nonneg_right hsum hρl0.le)
  have hu_le : ‖u - (x₀ l).1‖ ≤ (5 / 16 : ℝ) * δ₀ l := by
    have hd : ‖u - z_p i‖ ≤ ρ_cap i := by simpa [Metric.mem_closedBall, dist_eq_norm] using hu'
    have ht := norm_add_le (u - z_p i) (z_p i - (x₀ l).1); rw [sub_add_sub_cancel] at ht
    linarith [hSlot.1, hSlot.2, hCorner.2.1]
  dsimp only [Function.comp_apply]
  rw [hzeq, hCorner.2.2.2.2 u v (by linarith [hCorner.1]) hv_le]
  refine hRetCyl_sub_Z (u + (a_k l v - (x₀ l).1)) v ?_ hv_le
  have ht2 := norm_add_le (u - (x₀ l).1) (a_k l v - (x₀ l).1)
  have hsub : u + (a_k l v - (x₀ l).1) - (x₀ l).1 = (u - (x₀ l).1) + (a_k l v - (x₀ l).1) := by abel
  rw [hsub]; linarith [hCorner.2.2.2.1 v hv_le, hCorner.1]

/-- Automatic same-torus `t_p` separation `(3/16) * lam p₁ ≤ |(t_p p₂ + lam p₂ * w 0) - t_p p₁|`
from `hΦ_pw` + `hΦ_eval` alone (zero extra `SwFinal_99B` hypothesis). -/
theorem swFinalInstB03A4_sameTor_tp_sep_of_Phi_pw
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ} {Φ_sub : S2BPuncIdx Sel → Euc4 → M}
    (hlam0 : ∀ p, 0 < lam p)
    (hΦ_pw : Pairwise (Disjoint on fun p => Φ_sub p '' swFinalGroupA4Usub))
    (hΦ_eval : ∀ p (s₁ s₂ r_v : ℝ) (u_d : Euc 2), 3 / 4 ≤ r_v → ‖u_d‖ = 1 →
      Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u_d)) =
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (if swFinalGroupA4IsB Sel p then
          torusThickMap (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0)
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u_d)
        else
          torusThickMap (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            (rotAngle2D s₂ torusAntiE0)
            ((1 + c_tot p * (r_v - 1)) • u_d)))
    {p₁ p₂ : S2BPuncIdx Sel} (hpne : p₁ ≠ p₂)
    (htor : swFinalGroupA4Tor Sel p₁ = swFinalGroupA4Tor Sel p₂)
    (hisB : swFinalGroupA4IsB Sel p₁ = swFinalGroupA4IsB Sel p₂)
    {isPos : Bool} {w : Euc4} (hw : w ∈ swFinalInstB03AStripBox isPos) :
    (3 / 16 : ℝ) * lam p₁ ≤ |(t_p p₂ + lam p₂ * w 0) - t_p p₁| := by
  by_contra hnot
  have hlt : |(t_p p₂ + lam p₂ * w 0) - t_p p₁| < (3 / 16 : ℝ) * lam p₁ := lt_of_not_ge hnot
  let s₁ : ℝ := ((t_p p₂ + lam p₂ * w 0) - t_p p₁) / lam p₁
  have hs1 : |s₁| < 3 / 16 := by
    dsimp only [s₁]; rw [abs_div, abs_of_pos (hlam0 p₁), div_lt_iff₀ (hlam0 p₁)]; linarith
  have hw1 : |w 1| < 11 / 16 := by
    rcases hw with ⟨_, hw1, _, _⟩
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1 <;>
      exact abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
  have hw0 : |w 0| < 3 / 16 := by linarith [hw.1]
  have he0 : ‖torusBaseE0‖ = 1 := norm_torusBaseE0
  let w₁ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, w 1], (1 : ℝ) • torusBaseE0)
  let w₂ : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], (1 : ℝ) • torusBaseE0)
  have hw1U : w₁ ∈ swFinalGroupA4Usub := ⟨by simpa [w₁, euc2ProdToEuc4] using hs1,
    by simpa [w₁, euc2ProdToEuc4] using hw1,
    by have : euc4SndCLM w₁ = torusBaseE0 := by simp [w₁, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
       rw [this, he0]; norm_num⟩
  have hw2U : w₂ ∈ swFinalGroupA4Usub := ⟨by simpa [w₂, euc2ProdToEuc4] using hw0,
    by simpa [w₂, euc2ProdToEuc4] using hw1,
    by have : euc4SndCLM w₂ = torusBaseE0 := by simp [w₂, euc4SndCLM, euc4ToEuc2Prod_euc2ProdToEuc4]
       rw [this, he0]; norm_num⟩
  have hPhi_eq : Φ_sub p₁ w₁ = Φ_sub p₂ w₂ := by
    dsimp only [w₁, w₂]
    rw [hΦ_eval p₁ s₁ (w 1) 1 torusBaseE0 (by norm_num) he0,
        hΦ_eval p₂ (w 0) (w 1) 1 torusBaseE0 (by norm_num) he0]
    have hrot : rotAngle2D (lam p₁ * s₁) (rotAngle2D (t_p p₁) torusBaseE0) =
        rotAngle2D (lam p₂ * w 0) (rotAngle2D (t_p p₂) torusBaseE0) := by
      rw [← rotAngle2D_add, ← rotAngle2D_add]
      have hlam_s1 : lam p₁ * s₁ = (t_p p₂ + lam p₂ * w 0) - t_p p₁ := mul_div_cancel₀ _ (hlam0 p₁).ne'
      rw [hlam_s1]; congr 1; ring
    rw [htor]
    simp only [sub_self, mul_zero, add_zero, one_smul, hisB, hrot]
  exact Set.disjoint_left.mp (hΦ_pw hpne) ⟨w₁, hw1U, rfl⟩ ⟨w₂, hw2U, hPhi_eq.symm⟩

end SlotGlue

#print axioms Poincare4DModern.Core.swFinalInstB03A4_Uslot_disj_allS1T
#print axioms Poincare4DModern.Core.swFinalInstB03A4_Zadapt_props_of_Uslot
#print axioms Poincare4DModern.Core.swFinalInstB03A4_sameBase_zp_sep_of_Kslot_pw
#print axioms Poincare4DModern.Core.swFinalInstB03A4_ceil_sub_Zout
#print axioms Poincare4DModern.Core.swFinalInstB03A4_sameTor_tp_sep_of_Phi_pw

end Poincare4DModern.Core
