/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A1_ExitAnglesAndAdapter4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Step 2 Compact `Z_adapt` Barrier & `Φ_sub`-Inversion Disjointness (`SwFinal_InstB_03A2`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_InstB_03A2_ZadaptBarrierAndDisj4D`)

Compact (`≤ 26 KB`), `SwFinal_99B`-independent slice 2 of Step-2 adapter/splice assembly:
1. `swFinalInstB03AStripBox` & `swFinalInstB03AZadapt`: closed per-slot adapter barrier covering
   both `A_bend i` and `A_adapt i` independently of `SwP1Wire_03C3`'s output radii `(R_v, δ_eff, q_eff)`.
2. `swFinalInstB03A_Zadapt_props`: proves `IsClosed`, `Disjoint (S1.B.swarmRetainedBase S1.ρ l)`,
   and `SwP1Wire_03C3`'s `hZadapt_torFar` across all 4 cases (`A±, B±`).
3. `swFinalInstB03A_bend_adapt_disj_ext`: proves `hBend_ownExt` and `hAdapt_open_ownExt` directly
   from `SwP1Wire_03C3`'s `Z_adapt` dichotomy and `InjOn (Φ_sub i.2) swFinalGroupA4Usub` (zero `r_inj`).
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

section ZadaptBarrierAndDisj

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Closed compact box in `swFinalGroupA4Usub` covering `A_adapt i` independently of `(R_v, δ_eff, q_eff)`. -/
def swFinalInstB03AStripBox (isPos : Bool) : Set Euc4 :=
  {w : Euc4 | |w 0| ≤ 1 / 8 ∧
    (if isPos then 33 / 64 ≤ w 1 ∧ w 1 ≤ 133 / 256 else -(133 / 256) ≤ w 1 ∧ w 1 ≤ -(33 / 64)) ∧
    1 ≤ ‖euc4SndCLM w‖ ∧ ‖euc4SndCLM w‖ ≤ 17 / 16}

/-- Closed per-slot `Z_adapt i` barrier passed into `SwP1Wire_03C3` (covers both `A_bend i` and `A_adapt i`). -/
def swFinalInstB03AZadapt
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
    (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M)
    (i : Bool × S2BPuncIdx Sel) : Set M :=
  (A_bend i).F '' cdx25B_annulus ∪ Φ_sub i.2 '' swFinalInstB03AStripBox i.1

private lemma sw03A2_stripBox_compact_sub (isPos : Bool) :
    IsCompact (swFinalInstB03AStripBox isPos) ∧ swFinalInstB03AStripBox isPos ⊆ swFinalGroupA4Usub := by
  have hcl1 : IsClosed {w : Euc4 | if isPos then 33 / 64 ≤ w 1 ∧ w 1 ≤ 133 / 256
      else -(133 / 256) ≤ w 1 ∧ w 1 ≤ -(33 / 64)} := by
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte]
    · exact (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 4)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 4)).continuous continuous_const)
    · exact (isClosed_le continuous_const (EuclideanSpace.proj (1 : Fin 4)).continuous).inter
        (isClosed_le (EuclideanSpace.proj (1 : Fin 4)).continuous continuous_const)
  have hcl : IsClosed (swFinalInstB03AStripBox isPos) :=
    (isClosed_le (EuclideanSpace.proj (0 : Fin 4)).continuous.abs continuous_const).inter
      (hcl1.inter ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter
        (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
  have hsubU : swFinalInstB03AStripBox isPos ⊆ swFinalGroupA4Usub := fun w ⟨hw0, hw1, _, hhi⟩ => by
    refine ⟨by linarith, ?_, by linarith⟩
    cases isPos <;> simp only [Bool.false_eq_true, ↓reduceIte] at hw1
    · exact abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
    · exact abs_lt.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
  have hbdd : swFinalInstB03AStripBox isPos ⊆ Metric.closedBall (0 : Euc4) 3 := fun w hw => by
    obtain ⟨h0, h1, h2⟩ := hsubU hw
    rw [Metric.mem_closedBall, dist_zero_right]
    have hsq : ‖w‖ ^ 2 = (w 0) ^ 2 + (w 1) ^ 2 + ‖euc4SndCLM w‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
      simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
    have h0sq : (w 0) ^ 2 ≤ (3 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [h0, abs_nonneg (w 0)]
    have h1sq : (w 1) ^ 2 ≤ (11 / 16 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [h1, abs_nonneg (w 1)]
    nlinarith [hsq, h0sq, h1sq, h2, norm_nonneg w, norm_nonneg (euc4SndCLM w)]
  exact ⟨(isCompact_closedBall _ _).of_isClosed_subset hcl hbdd, hsubU⟩

/-- Certifies `IsClosed`, `hZadapt_retBase`, and `hZadapt_torFar` for `swFinalInstB03AZadapt` (`SwP1Wire_03C3`). -/
theorem swFinalInstB03A_Zadapt_props
    {oc : Sub24OutwardCaps Qv hLift} {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G}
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
    (hStrip_S1 : ∀ z ∈ swFinalGroupA4Usub, 3 / 8 ≤ |z 1| → |z 1| ≤ 5 / 8 → 1 < ‖euc4SndCLM z‖ →
      Φ_sub i.2 z ∉ (S1.T (swFinalGroupA4Tor Sel i.2).1).stage.toThickened.thickening)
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
    (hBend_S1 : Disjoint ((A_bend i).F '' cdx25B_annulus) ((S1.T (swFinalGroupA4Tor Sel i.2).1).stage.toThickened.thickening)) :
    let t := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let isB := swFinalGroupA4IsB Sel i.2
    let θ_exit := swFinalSeamAB_thetaExit isB i.1 (t_p i.2)
    let φ_exit := swFinalSeamAB_phiExit isB i.1 (t_p i.2)
    let s_dir : ℝ := if i.1 then 1 else -1
    let exitAng : ℝ := if isB then θ_exit else φ_exit
    let otherAng : ℝ := if isB then φ_exit else θ_exit
    IsClosed (swFinalInstB03AZadapt Φ_sub A_bend i) ∧
    Disjoint (S1.B.swarmRetainedBase S1.ρ t.1) (swFinalInstB03AZadapt Φ_sub A_bend i) ∧
    (∀ a v : Euc 2, |a 0| < Real.pi - 1 / 8 → |a 1| < Real.pi - 1 / 8 →
      (1 / 16 : ℝ) < ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
        ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 →
      (0 < s_dir * ((if isB then a 0 else a 1) - exitAng) ∨
        (1 / 16 : ℝ) < |(if isB then a 1 else a 0) - otherAng|) →
      ‖v‖ ≤ 1 →
      (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉
        swFinalInstB03AZadapt Φ_sub A_bend i) := by
  intro t isB θ_exit φ_exit s_dir exitAng otherAng
  have ht_eq1 : t.1 = (swFinalGroupA4Tor Sel i.2).1 := rfl
  have ht_eq2 : t.2.1 = (swFinalGroupA4Tor Sel i.2).2 := rfl
  obtain ⟨hBox_cpt, hBox_sub⟩ := sw03A2_stripBox_compact_sub i.1
  have hpi3 : (3 : ℝ) < Real.pi := Real.pi_gt_three
  have hpi315 : Real.pi < (3.15 : ℝ) := Real.pi_lt_d2
  have hStrip_norm_gt : ∀ w ∈ swFinalInstB03AStripBox i.1, ‖euc4SndCLM w‖ = 1 →
      let θ_w := if isB then rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0
        else rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0)
      let φ_w := if isB then rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0)
        else rotAngle2D (w 1) torusAntiE0
      (1 / 16 : ℝ) < ‖θ_w - torusBaseE0‖ ^ 2 + ‖φ_w - torusBaseE0‖ ^ 2 := fun w hw _ => by
    dsimp only
    rcases hw with ⟨hw0, hw1, _, _⟩
    cases hB : isB
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hrot : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (w 1 - Real.pi) torusBaseE0 := swFinalInstB03A_rotAnti_sub (w 1)
      rw [hrot, swFinalInstB03A_dist_sq_rot_e0, Real.cos_sub_pi]
      have hw1_abs : |w 1| ≤ 133 / 256 := by
        cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1
        · exact abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
        · exact abs_le.mpr ⟨by linarith [hw1.1], by linarith [hw1.2]⟩
      have hcos_pos : 0 < Real.cos (w 1) :=
        Real.cos_pos_of_mem_Ioo ⟨by linarith [(abs_le.mp hw1_abs).1], by linarith [(abs_le.mp hw1_abs).2]⟩
      nlinarith [sq_nonneg ‖rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0) - torusBaseE0‖]
    · simp only [↓reduceIte]
      have htB : -(5 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(3 / 4) := by
        simpa [isB, hB] using ht
      have hrot : rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0) =
          rotAngle2D (t_p i.2 + lam i.2 * w 0) torusBaseE0 := by rw [add_comm (t_p i.2), rotAngle2D_add]
      rw [hrot, swFinalInstB03A_dist_sq_rot_e0]
      have hβ_lo : 3 / 4 ≤ -(t_p i.2 + lam i.2 * w 0) := by
        rcases abs_le.mp hw0 with ⟨h1, h2⟩; nlinarith [htB.2, hlam0]
      have hβ_hi : -(t_p i.2 + lam i.2 * w 0) ≤ 5 / 4 := by
        rcases abs_le.mp hw0 with ⟨h1, h2⟩; nlinarith [htB.1, hlam0]
      have hcos_lt : Real.cos (t_p i.2 + lam i.2 * w 0) < Real.sqrt 3 / 2 := by
        rw [← Real.cos_neg, ← Real.cos_pi_div_six]
        exact Real.strictAntiOn_cos ⟨by positivity, by linarith⟩ ⟨by linarith, by linarith⟩ (by linarith)
      have hsq3 : Real.sqrt 3 / 2 < 15 / 16 := by
        have h3 : Real.sqrt 3 < 15 / 8 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
        linarith
      nlinarith [sq_nonneg ‖rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 - torusBaseE0‖]
  have hPhi_eq_strip : ∀ w ∈ swFinalInstB03AStripBox i.1, ‖euc4SndCLM w‖ = 1 →
      Φ_sub i.2 w = (S1.t t.1).torusMap t.2.1 (if isB then
        torusThickMap (rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0)
          (rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0)) (tgReflX2D false (euc4SndCLM w))
      else
        torusThickMap (rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0))
          (rotAngle2D (w 1) torusAntiE0) (euc4SndCLM w)) := fun w _ hsn => by
    have hweq : w = euc2ProdToEuc4 (WithLp.toLp 2 ![w 0, w 1], (1 : ℝ) • euc4SndCLM w) := by
      ext j; fin_cases j <;> simp [euc2ProdToEuc4, euc4SndCLM, euc4ToEuc2Prod]
    conv_lhs => rw [hweq]
    have he := hΦ_eval (w 0) (w 1) 1 (euc4SndCLM w) (by norm_num) hsn
    simp only [sub_self, mul_zero, add_zero, one_smul] at he ⊢
    exact he
  refine ⟨(cdx25B_regular_annulus_compact (A_bend i)).isClosed.union
      (hBox_cpt.image_of_continuousOn (hΦ_cd.continuousOn.mono hBox_sub)).isClosed, ?_, ?_⟩
  · refine Set.disjoint_left.mpr fun y hyRet hyZ => ?_
    have hyS1 : y ∈ (S1.T t.1).stage.toThickened.thickening := by
      rw [S1.stage1_thickening_eq]; exact Or.inl hyRet
    rcases hyZ with ⟨z, hz, rfl⟩ | ⟨w, hw, rfl⟩
    · exact Set.disjoint_left.mp hBend_S1 ⟨z, hz, rfl⟩ hyS1
    · by_cases hgt : 1 < ‖euc4SndCLM w‖
      · have habs : 3 / 8 ≤ |w 1| ∧ |w 1| ≤ 5 / 8 := by
          rcases hw with ⟨_, hw1, _, _⟩
          cases hP : i.1 <;> simp only [hP, Bool.false_eq_true, ↓reduceIte] at hw1
          · rw [abs_of_neg (by linarith [hw1.2])]; constructor <;> linarith [hw1.1, hw1.2]
          · rw [abs_of_pos (by linarith [hw1.1])]; constructor <;> linarith [hw1.1, hw1.2]
        exact hStrip_S1 w (hBox_sub hw) habs.1 habs.2 hgt hyS1
      · have hsn : ‖euc4SndCLM w‖ = 1 := le_antisymm (not_lt.mp hgt) hw.2.2.1
        have hmemTor : Φ_sub i.2 w ∈ (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
          (hΦ_tor_iff w (hBox_sub hw)).mpr hsn.le
        have hInter : Φ_sub i.2 w ∈
            ((S1.B.base t.1).F (S1.ρ t.1) '' (handleToEuc4 ''
              {p : StandardHandle | ∀ l, (S1.δ t.1).1 l ≤ ‖(p.1 : Euc 2) - (S1.C t.1).u l‖})) ∩
              ((S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D) := ⟨hyRet, hmemTor⟩
        rw [(S1.t t.1).hbase_inter_torus t.2.1] at hInter
        rcases hInter with ⟨_, ⟨p, hp, rfl⟩, hEqp⟩
        let u_s : Euc 2 := ((S1.δ t.1).1 t.2.1)⁻¹ • ((p.1 : Euc 2) - (S1.C t.1).u t.2.1)
        have hδpos : 0 < (S1.δ t.1).1 t.2.1 := (S1.C t.1).size_pos (S1.δ t.1) t.2.1
        have hus_n : ‖u_s‖ = 1 := by
          dsimp only [u_s]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hδpos.le), hp, inv_mul_cancel₀ hδpos.ne']
        let q_s : attachingRegion := ⟨(⟨u_s, mem_closedBall_zero_iff.mpr hus_n.le⟩, p.2),
          mem_sphere_zero_iff_norm.mpr hus_n⟩
        have hpeq : p = (⟨(S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • q_s.1.1.1, by
            rw [mem_closedBall_zero_iff]
            calc ‖(S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • q_s.1.1.1‖
                ≤ ‖(S1.C t.1).u t.2.1‖ + ‖(S1.δ t.1).1 t.2.1 • q_s.1.1.1‖ := norm_add_le _ _
              _ = ‖(S1.C t.1).u t.2.1‖ + (S1.δ t.1).1 t.2.1 := by
                  rw [norm_smul, Real.norm_of_nonneg hδpos.le, mem_sphere_zero_iff_norm.mp q_s.2, mul_one]
              _ ≤ 1 := ((S1.C t.1).size_in (S1.δ t.1) t.2.1).le⟩, q_s.1.2) := by
          refine Prod.ext (Subtype.ext ?_) rfl
          change (p.1 : Euc 2) = (S1.C t.1).u t.2.1 + (S1.δ t.1).1 t.2.1 • (((S1.δ t.1).1 t.2.1)⁻¹ • ((p.1 : Euc 2) - (S1.C t.1).u t.2.1))
          rw [smul_smul, mul_inv_cancel₀ hδpos.ne', one_smul, add_sub_cancel]
        rw [hpeq, (S1.t t.1).hseam_glue t.2.1 q_s] at hEqp
        rw [hPhi_eq_strip w hw hsn] at hEqp
        let hsp := (S1.t t.1).seamParam t.2.1 ⟨q_s.1.1.1, q_s.2⟩
        have hbd : ‖hsp.1.1.1 - torusBaseE0‖ ^ 2 + ‖hsp.1.2.1 - torusBaseE0‖ ^ 2 = 1 / 16 := hsp.2
        have hm1 : torusThickMap hsp.1.1.1 hsp.1.2.1 q_s.1.2.1 ∈ modelPuncturedTorus4D :=
          ⟨((hsp.1.1, hsp.1.2), q_s.1.2), ⟨hbd.ge, trivial⟩, rfl⟩
        have hgt := hStrip_norm_gt w hw hsn
        let θ_w : BoundaryS1 := ⟨if isB then rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0
            else rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let φ_w : BoundaryS1 := ⟨if isB then rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0)
            else rotAngle2D (w 1) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let u_w : ClosedD2 := ⟨if isB then tgReflX2D false (euc4SndCLM w) else euc4SndCLM w,
          mem_closedBall_zero_iff.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, tgReflX2D_norm, hsn, le_refl])⟩
        have hEq_tor : torusThickMap hsp.1.1.1 hsp.1.2.1 q_s.1.2.1 = torusThickMap θ_w.1 φ_w.1 u_w.1 := by
          have hm2 : torusThickMap θ_w.1 φ_w.1 u_w.1 ∈ modelPuncturedTorus4D := ⟨((θ_w, φ_w), u_w), ⟨hgt.le, trivial⟩, rfl⟩
          have hEqp' : (S1.t t.1).torusMap t.2.1 (torusThickMap hsp.1.1.1 hsp.1.2.1 q_s.1.2.1) =
              (S1.t t.1).torusMap t.2.1 (torusThickMap θ_w.1 φ_w.1 u_w.1) := by
            convert hEqp using 2; dsimp only [θ_w, φ_w, u_w]; cases isB <;> rfl
          exact (S1.t t.1).htor_inj t.2.1 hm1 hm2 hEqp'
        have hpair := torusThickMap_injOn (a₁ := ((hsp.1.1, hsp.1.2), q_s.1.2)) (a₂ := ((θ_w, φ_w), u_w)) hEq_tor
        have hθe : hsp.1.1 = θ_w := congrArg (fun x => x.1.1) hpair
        have hφe : hsp.1.2 = φ_w := congrArg (fun x => x.1.2) hpair
        rw [hθe, hφe] at hbd; linarith
  · intro a v ha0 ha1 hgt16 hfar hv1 hmem
    let θ_a : BoundaryS1 := ⟨rotAngle2D (a 0) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    let φ_a : BoundaryS1 := ⟨rotAngle2D (a 1) torusBaseE0,
      mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
    have hyTor : (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∈
        (S1.t t.1).torusMap t.2.1 '' modelPuncturedTorus4D :=
      ⟨_, ⟨((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hgt16.le, trivial⟩, rfl⟩, by
        simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ_a, φ_a]⟩
    rcases hmem with ⟨z, hz, hEq⟩ | ⟨w, hw, hEq⟩
    · have hyS1 : (A_bend i).F z ∈ (S1.T t.1).stage.toThickened.thickening := by
        rw [hEq, S1.stage1_thickening_eq]; exact Or.inr (mem_iUnion.mpr ⟨t.2.1, hyTor⟩)
      exact Set.disjoint_left.mp hBend_S1 ⟨z, hz, rfl⟩ hyS1
    · by_cases hgt : 1 < ‖euc4SndCLM w‖
      · exact not_le_of_gt hgt ((hΦ_tor_iff w (hBox_sub hw)).mp (hEq ▸ hyTor))
      · have hsn : ‖euc4SndCLM w‖ = 1 := le_antisymm (not_lt.mp hgt) hw.2.2.1
        rw [hPhi_eq_strip w hw hsn] at hEq
        let θ_w : BoundaryS1 := ⟨if isB then rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0
            else rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0),
          mem_sphere_zero_iff_norm.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let φ_w : BoundaryS1 := ⟨if isB then rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0)
            else rotAngle2D (w 1) torusAntiE0,
          mem_sphere_zero_iff_norm.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte,
            norm_rotAngle2D, norm_torusAntiE0, norm_torusBaseE0])⟩
        let u_w : ClosedD2 := ⟨if isB then tgReflX2D false (euc4SndCLM w) else euc4SndCLM w,
          mem_closedBall_zero_iff.mpr (by cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte, tgReflX2D_norm, hsn, le_refl])⟩
        have hEq_tor : torusThickMap θ_w.1 φ_w.1 u_w.1 = torusThickMap θ_a.1 φ_a.1 v := by
          have hm1 : torusThickMap θ_w.1 φ_w.1 u_w.1 ∈ modelPuncturedTorus4D :=
            ⟨((θ_w, φ_w), u_w), ⟨(hStrip_norm_gt w hw hsn).le, trivial⟩, rfl⟩
          have hm2 : torusThickMap θ_a.1 φ_a.1 v ∈ modelPuncturedTorus4D :=
            ⟨((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩), ⟨hgt16.le, trivial⟩, rfl⟩
          have hEq' : (S1.t t.1).torusMap t.2.1 (torusThickMap θ_w.1 φ_w.1 u_w.1) =
              (S1.t t.1).torusMap t.2.1 (torusThickMap θ_a.1 φ_a.1 v) := by
            convert hEq using 2
            · dsimp only [θ_w, φ_w, u_w]; cases isB <;> rfl
            · simp [sub24Prot_torAngleChart, euc4ToEuc2Prod_euc2ProdToEuc4, θ_a, φ_a]
          exact (S1.t t.1).htor_inj t.2.1 hm1 hm2 hEq'
        have hpair := torusThickMap_injOn (a₁ := ((θ_w, φ_w), u_w))
          (a₂ := ((θ_a, φ_a), ⟨v, mem_closedBall_zero_iff.mpr hv1⟩)) hEq_tor
        have hθe : θ_w.1 = rotAngle2D (a 0) torusBaseE0 := congrArg (fun x => x.1.1.1) hpair
        have hφe : φ_w.1 = rotAngle2D (a 1) torusBaseE0 := congrArg (fun x => x.1.2.1) hpair
        have ht_lo : if isB then -(5 / 4 : ℝ) ≤ t_p i.2 else -(3 / 4 : ℝ) ≤ t_p i.2 := by
          cases hB : isB
          · have h' : -(3 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(1 / 4) := by simpa [isB, hB] using ht
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith
          · have h' : -(5 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(3 / 4) := by simpa [isB, hB] using ht
            simp only [↓reduceIte]; linarith
        have ht_hi : if isB then t_p i.2 ≤ -(3 / 4 : ℝ) else t_p i.2 ≤ -(1 / 4 : ℝ) := by
          cases hB : isB
          · have h' : -(3 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(1 / 4) := by simpa [isB, hB] using ht
            simp only [Bool.false_eq_true, ↓reduceIte]; linarith
          · have h' : -(5 / 4 : ℝ) ≤ t_p i.2 - lam i.2 / 4 ∧ t_p i.2 + lam i.2 / 4 ≤ -(3 / 4) := by simpa [isB, hB] using ht
            simp only [↓reduceIte]; linarith
        obtain ⟨_, _, _, _, hAnti, _, _, hMono⟩ := swFinalSeamAB_exitAngles_W2_and_antiEq isB i.1 ht_lo ht_hi
        have hw1_le : s_dir * (w 1 - swFinalSeamAB_s2Wire i.1) ≤ 0 := by
          rcases hw with ⟨_, hw1, _, _⟩
          cases hP : i.1 <;> simp only [hP, s_dir, swFinalSeamAB_s2Wire, Bool.false_eq_true, ↓reduceIte] at hw1 ⊢ <;>
            linarith [hw1.1, hw1.2]
        have hEx_le := hMono (w 1) hw1_le
        have hOther_eq : (if isB then a 1 else a 0) = t_p i.2 + lam i.2 * w 0 := by
          have hrot : rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0) =
              rotAngle2D (t_p i.2 + lam i.2 * w 0) torusBaseE0 := by rw [add_comm (t_p i.2), rotAngle2D_add]
          have hbo : |t_p i.2 + lam i.2 * w 0| < Real.pi := by
            rcases abs_le.mp hw.1 with ⟨h1, h2⟩
            cases hB : isB <;> simp only [hB, Bool.false_eq_true, ↓reduceIte] at ht_lo ht_hi <;>
              exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
          cases hB : isB
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hθ' : rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0) = rotAngle2D (a 0) torusBaseE0 := by
              simpa [θ_w, hB] using hθe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi hbo (by linarith) (hrot.symm.trans hθ')).symm
          · simp only [↓reduceIte]
            have hφ' : rotAngle2D (lam i.2 * w 0) (rotAngle2D (t_p i.2) torusBaseE0) = rotAngle2D (a 1) torusBaseE0 := by
              simpa [φ_w, hB] using hφe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi hbo (by linarith) (hrot.symm.trans hφ')).symm
        have hExit_eq : (if isB then a 0 else a 1) = swFinalSeamAB_exitAngOfS2 isB i.1 (w 1) := by
          have hEx_abs : |swFinalSeamAB_exitAngOfS2 isB i.1 (w 1)| < Real.pi := by
            rcases hw with ⟨_, hw1, _, _⟩
            cases hB : isB <;> cases hP : i.1 <;>
              simp only [hP, Bool.false_eq_true, ↓reduceIte, swFinalSeamAB_exitAngOfS2, swV3BGlue06ThetaAng] at hw1 ⊢ <;>
              exact abs_lt.mpr ⟨by linarith [hw1.1, hw1.2], by linarith [hw1.1, hw1.2]⟩
          have hAnti_w := hAnti (w 1)
          cases hB : isB
          · simp only [Bool.false_eq_true, ↓reduceIte]
            have hA' : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (swFinalSeamAB_exitAngOfS2 false i.1 (w 1)) torusBaseE0 := by
              simpa [hB] using hAnti_w
            have hφ' : rotAngle2D (w 1) torusAntiE0 = rotAngle2D (a 1) torusBaseE0 := by simpa [φ_w, hB] using hφe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi (by simpa [hB] using hEx_abs) (by linarith) (hA'.symm.trans hφ')).symm
          · simp only [↓reduceIte]
            have hA' : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 =
                rotAngle2D (swFinalSeamAB_exitAngOfS2 true i.1 (w 1)) torusBaseE0 := by simpa [hB] using hAnti_w
            have hθ' : rotAngle2D (swV3BGlue06ThetaAng (w 1)) torusAntiE0 = rotAngle2D (a 0) torusBaseE0 := by
              simpa [θ_w, hB] using hθe
            exact (swFinalInstB03A_rotAngle_eq_of_abs_lt_pi (by simpa [hB] using hEx_abs) (by linarith) (hA'.symm.trans hθ')).symm
        rcases hfar with hfar1 | hfar2
        · rw [hExit_eq] at hfar1; linarith
        · have hoth_val : otherAng = t_p i.2 := by
            cases hB : isB <;> simp [otherAng, θ_exit, φ_exit, swFinalSeamAB_thetaExit, swFinalSeamAB_phiExit, hB]
          rw [hOther_eq, hoth_val, add_sub_cancel_left, abs_mul, abs_of_pos hlam0] at hfar2
          nlinarith [hw.1]

end ZadaptBarrierAndDisj

#print axioms Poincare4DModern.Core.swFinalInstB03A_Zadapt_props

end Poincare4DModern.Core
