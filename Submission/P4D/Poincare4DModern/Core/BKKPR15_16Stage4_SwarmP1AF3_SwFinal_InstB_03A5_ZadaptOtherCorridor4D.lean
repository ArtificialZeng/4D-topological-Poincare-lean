/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A4_Step2SlotGlue4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Other-Slot `Z_adapt` Universal Corridor Clearance (`SwFinal_InstB_03A5`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A5_ZadaptOtherCorridor4D`)

Compact (`≤ 22 KB`), zero-`SwFinal_99B`-import certificate for `⋃ j ≠ i, Z_adapt j`:
- `swFinalInstB03A4_corridorPred`: 4-clause torus-angle corridor predicate (`|a 1| < 3/4`,
  `|a 0 + 5/8| < 1/4 ∧ |a 1| < 2 + 3/8`, `5/4 < |a 1| < 2 + 3/8`, or initial escape strip
  `|other - t_p| < (3/16)*lam` with exit-side separation).
- `swFinalInstB03AZadaptOther`: `⋃ j ≠ i, swFinalInstB03AZadapt Φ_sub A_bend j`.
- `swFinalInstB03A4_Zadapt_other_props`: closedness, `retBase` disjointness, and universal
  corridor clearance on `‖v‖ ≤ 1` (zero extra `SwFinal_99B` hypothesis).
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

/-- Universal 4-clause torus-angle corridor predicate (cleared by `⋃ j ≠ i, Z_adapt j` on `‖v‖ ≤ 1`). -/
def swFinalInstB03A4_corridorPred (isB isPos : Bool) (t_p lam : ℝ) (a : Euc 2) : Prop :=
  |a 1| < 3 / 4 ∨
  (|a 0 + 5 / 8| < 1 / 4 ∧ |a 1| < 2 + 3 / 8) ∨
  (5 / 4 < |a 1| ∧ |a 1| < 2 + 3 / 8) ∨
  (|(if isB then a 1 else a 0) - t_p| < (3 / 16 : ℝ) * lam ∧
    if isB then (if isPos then a 0 < -(3 / 8 : ℝ) else -(2 : ℝ) < a 0)
    else (if isPos then a 1 < -(5 / 4 : ℝ) else (5 / 4 : ℝ) < a 1))

section ZadaptOtherCorridor

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Union of all other-slot `Z_adapt j` barriers (`j ≠ i`). -/
def swFinalInstB03AZadaptOther
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  ⋃ (j : Bool × S2BPuncIdx Sel) (_ : j ≠ i), swFinalInstB03AZadapt Φ_sub A_bend j

/-- Closedness, `retBase` clearance, and universal 4-clause corridor clearance of
`swFinalInstB03AZadaptOther Φ_sub A_bend i = ⋃ j ≠ i, Z_adapt j`. -/
theorem swFinalInstB03A4_Zadapt_other_props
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
    (hlam0 : ∀ p, 0 < lam p) (hlam_le : ∀ p, lam p ≤ 1 / 4)
    (ht : ∀ p, if swFinalGroupA4IsB Sel p
      then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4))
    (hΦ_cd : ∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub)
    (hΦ_pw : Pairwise (Disjoint on fun p => Φ_sub p '' swFinalGroupA4Usub))
    (hΦ_sub_N : ∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)))
    (hΦ_tor_iff : ∀ p, ∀ z ∈ swFinalGroupA4Usub,
      Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 ''
        modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1)
    (hStrip_Uslot : ∀ j : Bool × S2BPuncIdx Sel, ∀ w ∈ swFinalGroupA4Usub, 3 / 8 ≤ |w 1| → |w 1| ≤ 5 / 8 →
      1 < ‖euc4SndCLM w‖ → Φ_sub j.2 w ∈ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext j)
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
    (hBend_Uslot : ∀ j, (A_bend j).F '' cdx25B_annulus ⊆ swFinalRoom01_U_slot_req sep G Sel R CA_ext CB_ext j)
    (i : Bool × S2BPuncIdx Sel) :
    let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1;
    IsClosed (swFinalInstB03AZadaptOther Φ_sub A_bend i) ∧
    Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (swFinalInstB03AZadaptOther Φ_sub A_bend i) ∧
    (∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      ‖v‖ ≤ 1 →
      swFinalInstB03A4_corridorPred (swFinalGroupA4IsB Sel i.2) i.1 (t_p i.2) (lam i.2) a →
      (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
        swFinalInstB03AZadaptOther Φ_sub A_bend i) := by
  intro t
  have hZ_props (j : Bool × S2BPuncIdx Sel) :=
    swFinalInstB03A4_Zadapt_props_of_Uslot (c_tot := c_tot) j (hlam0 j.2) (hlam_le j.2) (ht j.2)
      (hΦ_cd j.2) (hΦ_tor_iff j.2) (hStrip_Uslot j) (hΦ_eval j.2) (hBend_Uslot j)
  have hBox_subU (b : Bool) : swFinalInstB03AStripBox b ⊆ swFinalGroupA4Usub := fun w ⟨hw0, hw1, _, hhi⟩ => by
    refine ⟨by linarith, ?_, by linarith⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1 <;>
      exact abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
  have hBox_abs (b : Bool) {w : Euc4} (hw : w ∈ swFinalInstB03AStripBox b) :
      3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
    rcases hw with ⟨_, hw1, _, _⟩
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1
    · rw [abs_of_neg (by linarith [hw1.2])]; constructor <;> linarith [hw1.1, hw1.2]
    · rw [abs_of_pos (by linarith [hw1.1])]; constructor <;> linarith [hw1.1, hw1.2]
  have hZ_sub_N (j : Bool × S2BPuncIdx Sel) :
      swFinalInstB03AZadapt Φ_sub A_bend j ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel j) :=
    union_subset ((hBend_Uslot j).trans fun _ h => h.1.1.1)
      ((image_mono (hBox_subU j.1)).trans (hΦ_sub_N j.2))
  have hZoth_eq : swFinalInstB03AZadaptOther Φ_sub A_bend i =
      ⋃ j : {j : Bool × S2BPuncIdx Sel // j ≠ i}, swFinalInstB03AZadapt Φ_sub A_bend j.1 := by
    ext y; simp [swFinalInstB03AZadaptOther]
  refine ⟨?_, ?_, ?_⟩
  · rw [hZoth_eq]
    have hlf : LocallyFinite fun j : {j : Bool × S2BPuncIdx Sel // j ≠ i} => swFinalInstB03AZadapt Φ_sub A_bend j.1 :=
      ((swFinalRoom01_ownerN_br_lf Sel R).comp_injective Subtype.val_injective).subset fun j => hZ_sub_N j.1
    exact hlf.isClosed_iUnion fun j => (hZ_props j.1).1
  · rw [hZoth_eq]; refine disjoint_iUnion_right.mpr fun ⟨j, _⟩ => ?_
    let tj := s2bParBranchTorusIdx (Sel.partner j.2.1 j.2.2).1
    by_cases hk : tj.1 = t.1
    · have h : Disjoint (S1.B.swarmRetainedBase S1.ρ tj.1) (swFinalInstB03AZadapt Φ_sub A_bend j) := (hZ_props j).2.1
      rwa [← hk]
    · refine Set.disjoint_left.mpr fun y hyRet hyZ => ?_
      have hyT : y ∈ (S1.T t.1).stage.toThickened.thickening := by rw [S1.stage1_thickening_eq]; exact Or.inl hyRet
      rcases hyZ with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
      · exact swFinalInstB03A4_Uslot_disj_allS1T j (hBend_Uslot j ⟨z, hz, rfl⟩) t.1 hyT
      · by_cases hgt : 1 < ‖euc4SndCLM w‖
        · exact swFinalInstB03A4_Uslot_disj_allS1T j
            (hStrip_Uslot j w (hBox_subU j.1 hw) (hBox_abs j.1 hw).1 (hBox_abs j.1 hw).2 hgt) t.1 hyT
        · have hmemTor : Φ_sub j.2 w ∈ (S1.t tj.1).torusMap tj.2.1 '' modelPuncturedTorus4D :=
            (hΦ_tor_iff j.2 w (hBox_subU j.1 hw)).mpr (not_lt.mp hgt)
          have hyTj : Φ_sub j.2 w ∈ (S1.T tj.1).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨tj.2.1, hmemTor⟩)
          exact Set.disjoint_left.mp (S1.stage1_pw hk) hyTj hyT
  · intro a v ha0 ha1 hgt16 hv1 hCorr hmem
    rw [hZoth_eq] at hmem; rcases mem_iUnion.mp hmem with ⟨⟨j, hji⟩, hjmem⟩
    let θ_a : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ_a : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hyTor : (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∈
        (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
      ⟨_, ⟨((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hgt16.le, trivial⟩, rfl⟩, by
        simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ_a, φ_a]⟩
    have hyT : (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∈
        (S1.T t.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyTor⟩)
    rcases hjmem with ⟨z, hz, hEq⟩ | ⟨w, hw, hEq⟩
    · exact swFinalInstB03A4_Uslot_disj_allS1T j (hBend_Uslot j ⟨z, hz, rfl⟩) t.1 (hEq ▸ hyT)
    · by_cases hgt : 1 < ‖euc4SndCLM w‖
      · exact swFinalInstB03A4_Uslot_disj_allS1T j
          (hStrip_Uslot j w (hBox_subU j.1 hw) (hBox_abs j.1 hw).1 (hBox_abs j.1 hw).2 hgt) t.1 (hEq ▸ hyT)
      · have hsn : ‖euc4SndCLM w‖ = 1 := le_antisymm (not_lt.mp hgt) hw.2.2.1
        let tj := s2bParBranchTorusIdx (Sel.partner j.2.1 j.2.2).1
        have hyTorJ : Φ_sub j.2 w ∈ (S1.t tj.1).torusMap tj.2.1 '' modelPuncturedTorus4D :=
          (hΦ_tor_iff j.2 w (hBox_subU j.1 hw)).mpr hsn.le
        have htk : tj.1 = t.1 := by
          by_contra hne
          have hyTj : Φ_sub j.2 w ∈ (S1.T tj.1).stage.toThickened.thickening := by
            rw [S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨tj.2.1, hyTorJ⟩)
          exact Set.disjoint_left.mp (S1.stage1_pw hne) hyTj (hEq ▸ hyT)
        have htorEq : swFinalGroupA4Tor Sel j.2 = swFinalGroupA4Tor Sel i.2 := by
          have h1 : tj.1 = t.1 := htk
          have h2 : HEq tj.2.1 t.2.1 := by
            generalize tj = p1 at h1 hyTorJ ⊢
            generalize t = p2 at h1 hyTor hEq ⊢
            cases p1 with
            | mk k1 j1 =>
              cases p2 with
              | mk k2 j2 =>
                dsimp only at h1; subst h1
                have hjeq : j1.1 = j2.1 := by
                  by_contra hne; exact Set.disjoint_left.mp ((S1.t k1).htor_pw hne) hyTorJ (hEq ▸ hyTor)
                exact heq_of_eq hjeq
          exact Sigma.ext h1 h2
        have hweq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], euc4SndCLM w) := by
          ext k; fin_cases k <;> simp [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod]
        have hPhie := hΦ_eval j.2 (w 0) (w 1) 1 (euc4SndCLM w) (by norm_num) hsn
        simp only [sub_self, mul_zero, add_zero, one_smul] at hPhie
        rw [← hweq, htorEq] at hPhie
        rw [hPhie] at hEq
        let isBj := swFinalGroupA4IsB Sel j.2
        let θ_w : BoundaryS1 := ⟨if isBj then rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0
            else rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by cases isBj <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let φ_w : BoundaryS1 := ⟨if isBj then rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0)
            else rotAngle2D (w 1) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by cases isBj <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let u_w : ClosedD2 := ⟨if isBj then tgReflX2D false (euc4SndCLM w) else euc4SndCLM w,
          mem_closedBall_zero_iff.mpr (by cases isBj <;> simp only [Bool.false_eq_true, ↓reduceIte, tgReflX2D_norm, hsn, le_refl])⟩
        have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
        have hpi315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
        have hEq_tor : torusThickMap θ_w.1 φ_w.1 u_w.1 = torusThickMap θ_a.1 φ_a.1 v := by
          have hgt_w : (1 / 16 : ℝ) < ‖θ_w.1 - torusBaseE0‖ ^ 2 + ‖φ_w.1 - torusBaseE0‖ ^ 2 := by
            have htj' := ht j.2; have hlamj0 := hlam0 j.2; have hw0l := abs_le.mp hw.1
            cases hBj : isBj
            · simp only [θ_w, φ_w, hBj, Bool.false_eq_true, ↓reduceIte]
              rw [swFinalInstB03A_rotAnti_sub, swFinalInstB03A_dist_sq_rot_e0, Real.cos_sub_pi]
              have hw1a : |w 1| ≤ 133 / 256 := by
                rcases hw with ⟨_, hw1, _, _⟩
                cases hP : j.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1 <;>
                  exact abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
              have hcp : 0 < Real.cos (w 1) :=
                Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1a).1], by linarith [(abs_le.mp hw1a).2]⟩
              nlinarith [sq_nonneg ‖rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0) - torusBaseE0‖]
            · simp only [θ_w, φ_w, hBj, ↓reduceIte]
              have htB : -(5 / 4 : ℝ) ≤ t_p j.2 - lam j.2 / 4 ∧ t_p j.2 + lam j.2 / 4 ≤ -(3 / 4) := by simpa [isBj, hBj] using htj'
              have hr : rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0) =
                  rotAngle2D (t_p j.2 + lam j.2 * w 0) torusBaseE0 := by rw [add_comm (t_p j.2), rotAngle2D_add]
              rw [hr, swFinalInstB03A_dist_sq_rot_e0]
              have hcl : Real.cos (t_p j.2 + lam j.2 * w 0) < Real.sqrt 3 / 2 := by
                rw [← Real.cos_neg, ← Real.cos_pi_div_six]
                exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by nlinarith [htB.2], by nlinarith [htB.1]⟩ (by nlinarith [htB.2])
              have hsq3 : Real.sqrt 3 / 2 < 15 / 16 := by
                have h3 : Real.sqrt 3 < 15 / 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
                linarith
              nlinarith [sq_nonneg ‖rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 - torusBaseE0‖]
          have hm1 : torusThickMap θ_w.1 φ_w.1 u_w.1 ∈ modelPuncturedTorus4D :=
            ⟨((θ_w, φ_w), u_w), ⟨hgt_w.le, trivial⟩, rfl⟩
          have hm2 : torusThickMap θ_a.1 φ_a.1 v ∈ modelPuncturedTorus4D :=
            ⟨((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hgt16.le, trivial⟩, rfl⟩
          have hEq' : (S1.t t.1).torusMap t.2.1 (torusThickMap θ_w.1 φ_w.1 u_w.1) =
              (S1.t t.1).torusMap t.2.1 (torusThickMap θ_a.1 φ_a.1 v) := by
            have hl : torusThickMap θ_w.1 φ_w.1 u_w.1 = (if isBj then
                torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
                  (rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0)) (tgReflX2D false (euc4SndCLM w))
              else
                torusThickMap (rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0))
                  (rotAngle2D (w 1) torusAntiE0) (euc4SndCLM w)) := by
              dsimp only [θ_w, φ_w, u_w]; cases isBj <;> rfl
            have hr : torusThickMap θ_a.1 φ_a.1 v = sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)) := by
              simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ_a, φ_a]
            rw [hl, hr]; exact hEq
          exact (S1.t t.1).htor_inj t.2.1 hm1 hm2 hEq'
        have hpair := torusThickMap_injOn (a₁ := ((θ_w, φ_w), u_w))
          (a₂ := ((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) hEq_tor
        have hθe : θ_w.1 = rotAngle2D (a 0) torusBaseE0 := congrArg (fun x => x.1.1.1) hpair
        have hφe : φ_w.1 = rotAngle2D (a 1) torusBaseE0 := congrArg (fun x => x.1.2.1) hpair
        have hrot_tp : rotAngle2D (lam j.2 * w 0) (rotAngle2D (t_p j.2) torusBaseE0) =
            rotAngle2D (t_p j.2 + lam j.2 * w 0) torusBaseE0 := by rw [add_comm (t_p j.2), rotAngle2D_add]
        have hw0_le := abs_le.mp hw.1
        have hlamj0 := hlam0 j.2; have hlamj1 := hlam_le j.2
        have htj := ht j.2; have hti := ht i.2
        have hlami0 := hlam0 i.2; have hlami1 := hlam_le i.2
        cases hBj : isBj
        · have htjA : -(3 / 4 : ℝ) ≤ t_p j.2 - lam j.2 / 4 ∧ t_p j.2 + lam j.2 / 4 ≤ -(1 / 4) := by simpa [isBj, hBj] using htj
          have ha0_eq : a 0 = t_p j.2 + lam j.2 * w 0 := by
            have hbo : |t_p j.2 + lam j.2 * w 0| < Real.pi := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            have hθ' : rotAngle2D (t_p j.2 + lam j.2 * w 0) torusBaseE0 = rotAngle2D (a 0) torusBaseE0 := by
              rw [← hrot_tp]; simpa [θ_w, hBj] using hθe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi hbo (by linarith) hθ').symm
          have ha1_eq : a 1 = if j.1 then w 1 - Real.pi else w 1 + Real.pi := by
            have hφ' : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (a 1) torusBaseE0 := by simpa [φ_w, hBj] using hφe
            rcases hw with ⟨_, hw1, _, _⟩
            cases hPj : j.1 <;> simp only [hPj, Bool.false_eq_true, ↓reduceIte] at hw1 ⊢
            · rw [swFinalInstB03A_rotAnti_add] at hφ'
              exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi (abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩)
                (by linarith) hφ').symm
            · rw [swFinalInstB03A_rotAnti_sub] at hφ'
              exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi (abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩)
                (by linarith) hφ').symm
          have ha1_big : 2 + 3 / 8 < |a 1| ∧ (if j.1 then a 1 < -(2 + 3 / 8 : ℝ) else 2 + 3 / 8 < a 1) := by
            rcases hw with ⟨_, hw1, _, _⟩
            cases hPj : j.1 <;> simp only [hPj, Bool.false_eq_true, ↓reduceIte] at hw1 ha1_eq ⊢
            · rw [ha1_eq, abs_of_pos (by linarith [hw1.1])]; constructor <;> linarith [hw1.1]
            · rw [ha1_eq, abs_of_neg (by linarith [hw1.2])]; constructor <;> linarith [hw1.2]
          rcases hCorr with h1 | ⟨_, h2⟩ | ⟨_, h3⟩ | ⟨h4a, h4b⟩
          · linarith [ha1_big.1]
          · linarith [ha1_big.1]
          · linarith [ha1_big.1]
          · cases hBi : swFinalGroupA4IsB Sel i.2
            · simp only [hBi, Bool.false_eq_true, ↓reduceIte] at h4a h4b
              by_cases hp : j.2 = i.2
              · have hb : j.1 ≠ i.1 := fun h => hji (Prod.ext h hp)
                have hbig := ha1_big.2
                cases h1 : j.1 <;> cases h2 : i.1 <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hb hbig h4b
                · exact hb rfl
                · linarith
                · linarith
                · exact hb rfl
              · have hsep := swFinalInstB03A4_sameTor_tp_sep_of_Phi_pw (c_tot := c_tot) hlam0 hΦ_pw hΦ_eval
                  (Ne.symm hp) htorEq.symm (by rw [hBi, ← hBj]) hw
                rw [ha0_eq] at h4a; linarith
            · simp only [hBi, ↓reduceIte] at h4a hti
              have hlt := (abs_lt.mp h4a).1; have hgt2 := (abs_lt.mp h4a).2
              have habs : |a 1| < 2 + 3 / 8 := abs_lt.mpr ⟨by nlinarith [hti.1], by nlinarith [hti.2]⟩
              linarith [ha1_big.1]
        · have htjB : -(5 / 4 : ℝ) ≤ t_p j.2 - lam j.2 / 4 ∧ t_p j.2 + lam j.2 / 4 ≤ -(3 / 4) := by simpa [isBj, hBj] using htj
          have ha1_eq : a 1 = t_p j.2 + lam j.2 * w 0 := by
            have hbo : |t_p j.2 + lam j.2 * w 0| < Real.pi := abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            have hφ' : rotAngle2D (t_p j.2 + lam j.2 * w 0) torusBaseE0 = rotAngle2D (a 1) torusBaseE0 := by
              rw [← hrot_tp]; simpa [φ_w, hBj] using hφe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi hbo (by linarith) hφ').symm
          have ha1_band : -(5 / 4 : ℝ) ≤ a 1 ∧ a 1 ≤ -(3 / 4) := by rw [ha1_eq]; constructor <;> nlinarith
          have ha1_abs : 3 / 4 ≤ |a 1| ∧ |a 1| ≤ 5 / 4 := by
            rw [abs_of_neg (by linarith [ha1_band.2])]; constructor <;> linarith [ha1_band.1, ha1_band.2]
          have ha0_eq : a 0 = if j.1 then swV3BGlue06ThetaAng (w 1) - Real.pi else swV3BGlue06ThetaAng (w 1) + Real.pi := by
            have hθ' : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 = rotAngle2D (a 0) torusBaseE0 := by
              simpa [θ_w, hBj] using hθe
            rcases hw with ⟨_, hw1, _, _⟩
            cases hPj : j.1 <;> simp only [hPj, Bool.false_eq_true, ↓reduceIte] at hw1 ⊢
            · rw [swFinalInstB03A_rotAnti_add] at hθ'
              exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi
                (abs_lt.mpr ⟨by dsimp [swV3BGlue06ThetaAng]; linarith [hw1.1], by dsimp [swV3BGlue06ThetaAng]; linarith [hw1.2]⟩)
                (by linarith) hθ').symm
            · rw [swFinalInstB03A_rotAnti_sub] at hθ'
              exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi
                (abs_lt.mpr ⟨by dsimp [swV3BGlue06ThetaAng]; linarith [hw1.1], by dsimp [swV3BGlue06ThetaAng]; linarith [hw1.2]⟩)
                (by linarith) hθ').symm
          have ha0_side : if j.1 then a 0 < -(2 : ℝ) else -(3 / 8 : ℝ) < a 0 := by
            rcases hw with ⟨_, hw1, _, _⟩
            cases hPj : j.1 <;> simp only [hPj, Bool.false_eq_true, ↓reduceIte, swV3BGlue06ThetaAng] at hw1 ha0_eq ⊢ <;>
              linarith [hw1.1, hw1.2]
          rcases hCorr with h1 | ⟨h2, _⟩ | ⟨h3, _⟩ | ⟨h4a, h4b⟩
          · linarith [ha1_abs.1]
          · have h2l := (abs_lt.mp h2).1; have h2r := (abs_lt.mp h2).2
            cases hPj : j.1 <;> simp only [hPj, Bool.false_eq_true, ↓reduceIte] at ha0_side <;> linarith
          · linarith [ha1_abs.2]
          · cases hBi : swFinalGroupA4IsB Sel i.2
            · simp only [hBi, Bool.false_eq_true, ↓reduceIte] at h4b
              cases hPi : i.1 <;> simp only [hPi, Bool.false_eq_true, ↓reduceIte] at h4b <;>
                linarith [ha1_band.1, ha1_band.2]
            · simp only [hBi, ↓reduceIte] at h4a h4b
              by_cases hp : j.2 = i.2
              · have hb : j.1 ≠ i.1 := fun h => hji (Prod.ext h hp)
                cases h1 : j.1 <;> cases h2 : i.1 <;> simp only [h1, h2, Bool.false_eq_true, ↓reduceIte] at hb ha0_side h4b
                · exact hb rfl
                · linarith
                · linarith
                · exact hb rfl
              · have hsep := swFinalInstB03A4_sameTor_tp_sep_of_Phi_pw (c_tot := c_tot) hlam0 hΦ_pw hΦ_eval
                  (Ne.symm hp) htorEq.symm (by rw [hBi, ← hBj]) hw
                rw [ha1_eq] at h4a; linarith

end ZadaptOtherCorridor

#print axioms Poincare4DModern.Core.swFinalInstB03A4_Zadapt_other_props

end Poincare4DModern.Core
