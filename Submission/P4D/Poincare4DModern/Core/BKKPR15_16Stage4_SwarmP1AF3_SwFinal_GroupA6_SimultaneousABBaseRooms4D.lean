/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA1_BPartnerDockAndWedgeRooms4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA4_UnifiedABPerCrossingPack4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_98B_V3BInteriorWallContract4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Endgame Group A6: Simultaneous A+B Crossing Rooms & `SwFinal_98B` `InstA` Bridge
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA6_SimultaneousABBaseRooms4D`)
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

section GroupA6

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {r_res ρ_user cut_extra : Qv.Q.S.κ → ℝ}
  {oc : Sub24OutwardCaps Qv hLift} {probe : Sub24ForeignBaseProbe Qv hLift}
  {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1} {Z_res : Set M}
  {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}

private abbrev Ga6Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Exact open base-cap envelope matching `SwFinal98BInstAPack` (`#13–#16, #38, #39`) + `Z_extra`. -/
def swFinalGroupA6UbaseExact
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i, Ga6Cap R false i) (CB_ext : ∀ i, Ga6Cap R true i)
    (Z_extra : Set M) (x : SwFinalGroupFPosIdx Sel) : Set M :=
  swFinalRoom01_N_br Sel R x ∩ (swBBPush06ParBranchP1Obs sep x.1)ᶜ ∩
    (swFinalZeroCores G Sel)ᶜ ∩ (swFinalTopAll CA_ext CB_ext)ᶜ ∩
    (swFinalE1ThinDonorUnion R)ᶜ ∩ Z_extraᶜ

/-- Closed per-crossing docking obstacle union cleared by `swFinalGroupA4Wedge Sel p`. -/
def swFinalGroupA6ZDockFull
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i, Ga6Cap R false i) (CB_ext : ∀ i, Ga6Cap R true i)
    (Z_extra : Set M) (p : S2BPuncIdx Sel) : Set M :=
  ((swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R) ∪ (Z_extra ∪ stage3WhitneyObstacle P Qv.Q.S.F')) ∪
  (((⋃ l : {l : Qv.Q.S.κ // l ≠ (swFinalGroupA4Tor Sel p).1}, (S1.T l.1).stage.toThickened.thickening) ∪
      S1.B.swarmRetainedBase S1.ρ (swFinalGroupA4Tor Sel p).1) ∪
    ((⋃ j' : {j' : Fin (S1.C (swFinalGroupA4Tor Sel p).1).g // j' ≠ (swFinalGroupA4Tor Sel p).2},
        (S1.t (swFinalGroupA4Tor Sel p).1).torusMap j'.1 '' modelPuncturedTorus4D) ∪
      s2bLocalFillGropeUnion S1)) ∪
  (((⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m))) ∪
    (extra05E_crescentUnion Qv ∪
      ((⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ (Sel.partner p.1 p.2).1},
          Set.range (G.C z.1).disc.core) ∪
        (⋃ z : {z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq // z ≠ (Sel.partner p.1 p.2).1},
          Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z.1).map))))

/-- Open per-crossing base room `swFinalRoom01_N_br Sel R (owner p) \ swFinalGroupA6ZDockFull`. -/
def swFinalGroupA6BaseRoom
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep))
    (Sel : Extra05EPunctureSelection G) (R : Bool → CdxAstraV3BDonorFamily Sel)
    (CA_ext : ∀ i, Ga6Cap R false i) (CB_ext : ∀ i, Ga6Cap R true i)
    (Z_extra : Set M) (p : S2BPuncIdx Sel) : Set M :=
  swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)) ∩
    (swFinalGroupA6ZDockFull sep G Sel R CA_ext CB_ext Z_extra p)ᶜ

private lemma ga6_isClosed_exactDual :
    IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) := by
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hEq : (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ExactDualCore Qv m (sep.M_B1 m)) =
      (⋃ m : Qv.Q.S.κ, Set.range (sep.M_B1 m).disc.core) ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) := by
    ext y; simp only [mem_union, mem_iUnion]
    constructor
    · rintro ⟨m, hE⟩
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)] at hE
      rcases hE with h | ⟨u, _, rfl⟩; exact Or.inr ⟨m, h⟩; exact Or.inl ⟨m, u, rfl⟩
    · rintro (⟨m, u, rfl⟩ | ⟨m, h⟩)
      · exact ⟨m, Or.inr ⟨u, rfl⟩⟩
      · refine ⟨m, ?_⟩
        rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]
        exact Or.inl h
  rw [hEq]
  exact (((s2b_sep_MB1_lf sep).subset fun m => (sep.M_B1 m).disc.range_core_subset).isClosed_iUnion
    fun m => (isCompact_range (sep.M_B1 m).disc.core.continuous).isClosed).union
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1

private lemma ga6_wedge_pt_far (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel) {t lam : ℝ}
    (htp : if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(3 / 4))
    {m : M} (hm : m ∈ swFinalGroupA4Wedge Sel p t lam) :
    ∃ (θ φ : BoundaryS1) (v : ClosedD2),
      ((7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) ∧
      m = (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap θ.1 φ.1 v.1) := by
  unfold swFinalGroupA4Wedge at hm; split_ifs at hm with hB
  · rcases hm with ⟨_, ⟨zB, hzB, rfl⟩, rfl⟩
    let θ : BoundaryS1 := ⟨rotAngle2D (swV3BGlue06ThetaAng (zB 1)) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (t + zB 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
    refine ⟨θ, φ, ⟨WithLp.toLp 2 ![-(zB 2), zB 3], by
      rw [mem_closedBall_zero_iff, show ‖(WithLp.toLp 2 ![-(zB 2), zB 3] : Euc 2)‖ = ‖euc4SndCLM zB‖ by
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_two, Fin.sum_univ_two]
        simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]]; exact hzB.2.2⟩, ?_, rfl⟩
    have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
      cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hS] at hB ⊢
    rw [hL] at htp; simp only [Bool.false_eq_true, ↓reduceIte] at htp
    have hsin : (1 / 2 : ℝ) < Real.sin (-(t + zB 0)) := by
      rw [← Real.sin_pi_div_six]
      exact Real.strictMonoOn_sin ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).2, htp.2], by linarith [Real.pi_gt_three, (abs_le.mp hzB.1).1, htp.1]⟩
        (by linarith [Real.pi_lt_four, (abs_le.mp hzB.1).2, htp.2])
    rw [Real.sin_neg] at hsin
    have h1 : ((φ : Euc 2) - torusBaseE0) 1 = Real.sin (t + zB 0) := by simp [φ, rotAngle2D, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h1] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    have h14 : (1 / 4 : ℝ) < (Real.sin (t + zB 0)) ^ 2 := by nlinarith
    have h49 : (7 / 16 : ℝ) ^ 2 < 1 / 4 := by norm_num
    linarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 0), sq_nonneg ‖(θ : Euc 2) - torusBaseE0‖]
  · rcases hm with ⟨_, ⟨zA, hzA, rfl⟩, rfl⟩
    let φ : BoundaryS1 := ⟨rotAngle2D (zA 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
    refine ⟨⟨rotAngle2D (t + zA 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩,
      φ, ⟨euc4SndCLM zA, mem_closedBall_zero_iff.mpr hzA.2.2⟩, ?_, rfl⟩
    have hcos : (1 / 2 : ℝ) < Real.cos (zA 1) := by
      have hle := Real.one_sub_sq_div_two_le_cos (x := zA 1)
      have hsq : (zA 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (zA 1), hzA.2.1]
      linarith
    have h0 : ((φ : Euc 2) - torusBaseE0) 0 = -Real.cos (zA 1) - 1 := by simp [φ, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((φ : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    have h32 : (3 / 2 : ℝ) ^ 2 ≤ (-Real.cos (zA 1) - 1) ^ 2 := by nlinarith
    linarith [sq_nonneg (((φ : Euc 2) - torusBaseE0) 1), sq_nonneg ‖rotAngle2D (t + zA 0) torusBaseE0 - torusBaseE0‖]

private lemma ga6_farPt_not_retBase (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (θ φ : BoundaryS1) (v : ClosedD2)
    (hfar : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) :
    (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ S1.B.swarmRetainedBase S1.ρ k := by
  intro hRetB
  have h16 : (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 := by norm_num
  have hz_mod : torusThickMap θ.1 φ.1 v.1 ∈ modelPuncturedTorus4D :=
    ⟨((θ, φ), v), ⟨by change (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩
  have hmem : (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∈
      S1.B.swarmRetainedBase S1.ρ k ∩ ((S1.t k).torusMap j '' modelPuncturedTorus4D) := ⟨hRetB, _, hz_mod, rfl⟩
  dsimp only [P1ASeparatedBaseFamilies_piece_v5.swarmRetainedBase] at hmem
  rw [(S1.t k).hbase_inter_torus j] at hmem
  rcases hmem with ⟨_, ⟨p, hp, rfl⟩, hpEq⟩
  let u_s : BoundaryS1 := ⟨((S1.δ k).1 j)⁻¹ • ((p.1 : Euc 2) - (S1.C k).u j),
    mem_sphere_zero_iff_norm.mpr (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ((S1.δ k).2 j).1.le), hp, inv_mul_cancel₀ ((S1.δ k).2 j).1.ne'])⟩
  have hu_rec : (S1.C k).u j + (S1.δ k).1 j • u_s.1 = p.1.1 := by
    dsimp only [u_s]; rw [smul_smul, mul_inv_cancel₀ ((S1.δ k).2 j).1.ne', one_smul, add_sub_cancel]
  have hp_eq' : (S1.B.base k).F (S1.ρ k) (handleToEuc4 p) = (S1.t k).torusMap j
      (torusThickMap ((S1.t k).seamParam j u_s).1.1.1 ((S1.t k).seamParam j u_s).1.2.1 p.2.1) := by
    convert (S1.t k).hseam_glue j ⟨(⟨u_s.1, mem_closedBall_zero_iff.mpr (mem_sphere_zero_iff_norm.mp u_s.2).le⟩, p.2), u_s.2⟩ using 2
    exact congrArg handleToEuc4 (Prod.ext (Subtype.ext hu_rec.symm) rfl)
  rw [hp_eq'] at hpEq
  have hz_s := (S1.t k).htor_inj j
    ⟨(((S1.t k).seamParam j u_s).1, p.2), ⟨le_of_eq ((S1.t k).seamParam j u_s).2.symm, trivial⟩, rfl⟩ hz_mod hpEq
  have hinv_s := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp ((S1.t k).seamParam j u_s).1.1.2)
    (mem_sphere_zero_iff_norm.mp ((S1.t k).seamParam j u_s).1.2.2) (mem_closedBall_zero_iff.mp p.2.2)
  have hinv_z := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp θ.2)
    (mem_sphere_zero_iff_norm.mp φ.2) (mem_closedBall_zero_iff.mp v.2)
  have hθEq : ((S1.t k).seamParam j u_s).1.1.1 = θ.1 := by have h := congrArg torusThickInvTheta hz_s; rwa [hinv_s.1, hinv_z.1] at h
  have hφEq : ((S1.t k).seamParam j u_s).1.2.1 = φ.1 := by have h := congrArg torusThickInvPhi hz_s; rwa [hinv_s.2.1, hinv_z.2.1] at h
  have hval : ‖(((S1.t k).seamParam j u_s).1.1 : Euc 2) - torusBaseE0‖ ^ 2 +
      ‖(((S1.t k).seamParam j u_s).1.2 : Euc 2) - torusBaseE0‖ ^ 2 = 1 / 16 := ((S1.t k).seamParam j u_s).2
  rw [hθEq, hφEq] at hval; linarith

private lemma ga6_farPt_not_allCollars (hExt : V0Stage1ExtClear S1) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
    (hpar : S1.isParTorus k j) (θ φ : BoundaryS1) (v : ClosedD2)
    (hfar : (7 / 16 : ℝ) ^ 2 < ‖(θ : Euc 2) - torusBaseE0‖ ^ 2 + ‖(φ : Euc 2) - torusBaseE0‖ ^ 2) (m : Qv.Q.S.κ) :
    (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) ∉ Set.range (Qv.Q.S.outerCollar m).collarMap := by
  have hE := hExt k j
  cases hk : S1.kind k j with
  | localFill => simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus l sgn α ρ_par hα hρ0 hρ _ _ =>
    rw [hk] at hE; obtain ⟨ε_ext, hε0, hEq⟩ := hE
    rw [(hEq θ φ v.1 hfar (by linarith [mem_closedBall_zero_iff.mp v.2])).2]
    exact Set.disjoint_left.mp ((SwarmV5.swarmLiftParTorus Qv hLift l sgn hα hρ0 hρ).disjoint_collars m)
      ⟨_, ⟨θ.1, φ.1, v.1, mem_sphere_zero_iff_norm.mp θ.2, mem_sphere_zero_iff_norm.mp φ.2, mem_closedBall_zero_iff.mp v.2, rfl⟩, rfl⟩

private lemma ga6_basisMap_mem (isRight : Bool) (q : attachingRegion) :
    (if isRight then torusBasisBMap q else torusBasisAMap q) ∈ modelPuncturedTorus4D := by
  have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
  have hcos : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
    have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
    have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
      rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
    linarith
  let u : BoundaryS1 := ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
  have hu : (1 / 16 : ℝ) ≤ ‖(u : Euc 2) - torusBaseE0‖ ^ 2 := by
    have h0 : ((u : Euc 2) - torusBaseE0) 0 = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) - 1 := by simp [u, rotAngle2D, torusAntiE0, torusBaseE0]
    have hsq := EuclideanSpace.norm_sq_eq ((u : Euc 2) - torusBaseE0)
    rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
    nlinarith [sq_nonneg (((u : Euc 2) - torusBaseE0) 1)]
  cases isRight
  · exact ⟨((⟨q.1.1.1, q.2⟩, u), ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
  · exact ⟨((u, ⟨q.1.1.1, q.2⟩), ⟨rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
      ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩

private lemma ga6_wedgeA_clear_otherBdry_core (Sel : Extra05EPunctureSelection G) (p : S2BPuncIdx Sel)
    (hA : swFinalGroupA4IsB Sel p = false) {t lam : ℝ} (htp : -(3 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(1 / 4))
    (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hne : z ≠ (Sel.partner p.1 p.2).1) :
    Disjoint (swFinalGroupA4Wedge Sel p t lam) (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map) ∧
    Disjoint (swFinalGroupA4Wedge Sel p t lam) (Set.range (G.C z).disc.core) := by
  let k := (swFinalGroupA4Tor Sel p).1; let j := (swFinalGroupA4Tor Sel p).2
  have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = true := by
    cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hS] at hA ⊢
  have htp' : if ((Sel.partner p.1 p.2).1).2.1.isLeft then -(3 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(3 / 4) := by simpa [hL] using htp
  have h16 : (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 := by norm_num
  have hW_tor : swFinalGroupA4Wedge Sel p t lam ⊆ (S1.t k).torusMap j '' modelPuncturedTorus4D := by
    intro m hm; obtain ⟨θ, φ, v, hfar, rfl⟩ := ga6_wedge_pt_far Sel p htp' hm
    exact ⟨_, ⟨((θ, φ), v), ⟨by change (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩, rfl⟩
  have hTor_T : (S1.t k).torusMap j '' modelPuncturedTorus4D ⊆ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]
    exact (Set.subset_iUnion (fun i => (S1.t k).torusMap i '' modelPuncturedTorus4D) j).trans subset_union_right
  have hBdry : Disjoint (swFinalGroupA4Wedge Sel p t lam)
      (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map) := by
    rw [Set.disjoint_left]; rintro m hmW ⟨q, hqEq⟩
    have hBeq := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) z q
    let j_z : Fin (S1.C z.1).g := (s2bParBranchTorusIdx z).2.1
    have hq_tor : m = (S1.t z.1).torusMap j_z (if z.2.1.isRight then torusBasisBMap q else torusBasisAMap q) := by
      rw [← hqEq]; cases hR : z.2.1.isRight
      · simp only [Bool.false_eq_true, ↓reduceIte]; exact hBeq.1 hR
      · simp only [↓reduceIte]; exact hBeq.2 hR
    by_cases hzk : z.1 = k
    · rcases z with ⟨k_z, ⟨s_z, hp_z⟩⟩; dsimp only at hzk; subst hzk
      by_cases hzj : (s2bParBranchTorusIdx (⟨k, ⟨s_z, hp_z⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)).2.1 = j
      · have hsR : s_z.isRight = true := by
          by_contra hF; have hsF : s_z.isRight = false := Bool.eq_false_iff.mpr hF
          apply hne
          have hgen : ∀ (yp : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq), yp.1 = k →
              (Sum.elim id id yp.2.1).val = (Sum.elim id id s_z).val → yp.2.1.isRight = false →
              (⟨k, ⟨s_z, hp_z⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) = yp := by
            rintro ⟨ky, ⟨sy, hpy⟩⟩ rfl hjy hRy
            cases s_z with
            | inr _ => simp at hsF
            | inl j₁ =>
              cases sy with
              | inr _ => simp at hRy
              | inl j₂ => have hjj : j₁ = j₂ := Fin.ext (by simpa using hjy.symm); subst hjj; rfl
          exact hgen (Sel.partner p.1 p.2).1 rfl
            (by have h1 := congrArg Fin.val hzj; simpa [j, swFinalGroupA4Tor, s2bParBranchTorusIdx] using h1.symm) hA
        unfold swFinalGroupA4Wedge at hmW; simp only [hA, Bool.false_eq_true, ↓reduceIte] at hmW
        rcases hmW with ⟨_, ⟨zA, hzA, rfl⟩, hmEq⟩
        have hAmod : swAlphaBody07TorusDockAModel t zA ∈ modelPuncturedTorus4D := by
          let φA : BoundaryS1 := ⟨rotAngle2D (zA 1) torusAntiE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusAntiE0]⟩
          refine ⟨((⟨rotAngle2D (t + zA 0) torusBaseE0, by rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩, φA),
            ⟨euc4SndCLM zA, mem_closedBall_zero_iff.mpr hzA.2.2⟩), ⟨?_, Set.mem_univ _⟩, rfl⟩
          have hcosA : (1 / 2 : ℝ) < Real.cos (zA 1) := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := zA 1)
            have h2 : (zA 1) ^ 2 ≤ (3 / 4 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg (zA 1), hzA.2.1]
            linarith
          have h0 : ((φA : Euc 2) - torusBaseE0) 0 = -Real.cos (zA 1) - 1 := by simp [φA, rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq ((φA : Euc 2) - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg (((φA : Euc 2) - torusBaseE0) 1), sq_nonneg ‖rotAngle2D (t + zA 0) torusBaseE0 - torusBaseE0‖]
        have hmod := (S1.t k).htor_inj j hAmod (by simpa [hsR] using ga6_basisMap_mem s_z.isRight q)
          (by rw [hmEq, hq_tor]; simp only [j_z, hzj, hsR, ↓reduceIte])
        have hinvA := torusThickInv_leftInverse (by rw [norm_rotAngle2D, norm_torusBaseE0] : ‖rotAngle2D (t + zA 0) torusBaseE0‖ = 1)
          (by rw [norm_rotAngle2D, norm_torusAntiE0] : ‖rotAngle2D (zA 1) torusAntiE0‖ = 1) hzA.2.2
        have hinvB := torusThickInv_leftInverse
          (by rw [norm_rotAngle2D, norm_torusAntiE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0‖ = 1)
          (mem_sphere_zero_iff_norm.mp q.2)
          (by rw [norm_rotAngle2D, norm_torusAntiE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 1) torusAntiE0‖ ≤ 1)
        have hθEq : rotAngle2D (t + zA 0) torusBaseE0 = rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0 := by
          have h := congrArg torusThickInvTheta hmod; dsimp only [swAlphaBody07TorusDockAModel, torusBasisBMap] at h; rwa [hinvA.1, hinvB.1] at h
        have h0Eq : Real.cos (t + zA 0) = -Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
          simpa [rotAngle2D, torusBaseE0, torusAntiE0] using congrArg (fun u : Euc 2 => u 0) hθEq
        have hq0 : |(q.1.2 : Euc 2) 0| ≤ 1 :=
          (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q.1.2.2)
        have hcosQ : (1 / 2 : ℝ) < Real.cos ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) := by
          have h1 := Real.one_sub_sq_div_two_le_cos (x := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0)
          have h2 : ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by
            rw [← sq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; nlinarith [abs_nonneg ((q.1.2 : Euc 2) 0), hq0]
          linarith
        have hpos : 0 < Real.cos (t + zA 0) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [Real.pi_gt_three, (abs_le.mp hzA.1).1, htp.1], by linarith [Real.pi_gt_three, (abs_le.mp hzA.1).2, htp.2]⟩
        linarith
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw (Ne.symm hzj)) (hW_tor hmW) ⟨_, ga6_basisMap_mem s_z.isRight q, hq_tor.symm⟩
    · have hm_Tz : m ∈ (S1.T z.1).stage.toThickened.thickening := by
        rw [hq_tor, S1.stage1_thickening_eq z.1]
        exact Or.inr (Set.mem_iUnion.mpr ⟨j_z, _, ga6_basisMap_mem z.2.1.isRight q, rfl⟩)
      exact Set.disjoint_left.mp (S1.stage1_pw (Ne.symm hzk)) (hTor_T (hW_tor hmW)) hm_Tz
  refine ⟨hBdry, Set.disjoint_left.mpr fun m hmW ⟨u, hu⟩ => ?_⟩
  subst hu
  by_cases hu1 : ‖(u : Euc 2)‖ < 1
  · exact G.open_disj z u (mem_ball_zero_iff.mpr hu1) (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨k, hTor_T (hW_tor hmW)⟩)))
  · let qa : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩),
      mem_sphere_zero_iff_norm.mpr (le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hu1))⟩
    exact Set.disjoint_left.mp hBdry hmW ⟨qa, ((G.C z).disc.agrees_boundary qa).symm⟩

section PublicTheorems

variable {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
  {CA_ext : ∀ i, Ga6Cap R false i} {CB_ext : ∀ i, Ga6Cap R true i}

/-- **Theorem 1**: `swFinalGroupA6ZDockFull` is closed, `swFinalGroupA6BaseRoom` is open inside
`swFinalRoom01_N_br (owner p)`, clears all listed obstacles + all `S1.B.swarmRetainedBase S1.ρ m`,
and any point outside `T_{y p} ∪ range (G.C (y p)).core` lands in `swFinalGroupA6UbaseExact`. -/
theorem swFinalGroupA6_baseRoom_open_and_Ubase_bridge
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra) (p : S2BPuncIdx Sel) :
    let U := swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p
    IsClosed (swFinalGroupA6ZDockFull sep G Sel R CA_ext CB_ext Z_extra p) ∧
    IsOpen U ∧
    U ⊆ swFinalRoom01_N_br Sel R (swFinalGroupF_owner Sel (true, p)) ∧
    Disjoint U (swFinalTopAll CA_ext CB_ext) ∧
    Disjoint U (swFinalE1ThinDonorUnion R) ∧
    Disjoint U Z_extra ∧
    Disjoint U (stage3WhitneyObstacle P Qv.Q.S.F') ∧
    (∀ m : Qv.Q.S.κ, Disjoint U (S1.B.swarmRetainedBase S1.ρ m)) ∧
    (∀ z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq, z ≠ (Sel.partner p.1 p.2).1 →
      Disjoint U (Set.range (G.C z).disc.core) ∧
      Disjoint U (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map)) ∧
    (∀ m ∈ U,
      m ∉ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D →
      (∀ l : Qv.Q.S.κ, m ∉ (S1.T l).stage.toThickened.thickening) ∧
      (m ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
        m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel (true, p)))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
    (isClosed_le continuous_const (continuous_norm.comp (continuous_subtype_val.comp continuous_fst))).isCompact
  have hAtt_cpt : IsCompact (Set.univ : Set attachingRegion) := by
    have : CompactSpace attachingRegion := isCompact_iff_compactSpace.mp
      (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
    exact isCompact_univ
  have hZcl : IsClosed (swFinalGroupA6ZDockFull sep G Sel R CA_ext CB_ext Z_extra p) := by
    unfold swFinalGroupA6ZDockFull
    refine (((((swV3BSub32_04B_topAll_isClosed_and_clear h04A).1.union
        (swFinalE1_donorUnions_closed_and_clear h04A).2.1).union
      (hZ_cl.union Qv.Q.S.isClosed_obstacleW)).union
      ((((s2b_stage1_thickening_lf S1).comp_injective Subtype.val_injective).isClosed_iUnion
          fun l => (S1.T l.1).stage.toThickened.isCompact_thickening.isClosed).union
        (s2b_isCompact_swarmRetainedBase S1 _).isClosed |>.union
        ((isClosed_iUnion_of_finite fun j' : {j' : Fin (S1.C (swFinalGroupA4Tor Sel p).1).g // j' ≠ (swFinalGroupA4Tor Sel p).2} =>
            (s2b_isCompact_modelPuncturedTorus4D.image_of_continuousOn
              (((S1.t (swFinalGroupA4Tor Sel p).1).htor_cd j'.1).continuousOn.mono
                ((S1.t (swFinalGroupA4Tor Sel p).1).htor_dom j'.1))).isClosed).union
          (s2bLocalFillGropeUnion_isClosed S1)))).union
      (((Qv.Q.S.outerCollar_lf.isClosed_iUnion fun m =>
          (isCompact_range (Qv.Q.S.outerCollar m).isEmbedding.continuous).isClosed).union
        (ga6_isClosed_exactDual (oc := oc) (sep := sep))).union
      ((extra05E_crescentUnion_isClosed Qv hLift hFull).union
        ((((G.lf.comp_injective Subtype.val_injective).subset fun z => (G.C z.1).disc.range_core_subset).isClosed_iUnion
            fun z => (isCompact_range (G.C z.1).disc.core.continuous).isClosed).union
          (((G.lf.comp_injective Subtype.val_injective).subset fun z => by
              rintro _ ⟨q, rfl⟩; exact ⟨q.1, (G.C z.1).disc.agrees_boundary q⟩).isClosed_iUnion fun z => by
              rw [← Set.image_univ]
              exact (hAtt_cpt.image (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z.1).isEmbedding.continuous).isClosed)))))
  have hnotT_all (m : M) (hm : m ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p)
      (hnotTor : m ∉ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D)
      (l : Qv.Q.S.κ) : m ∉ (S1.T l).stage.toThickened.thickening := by
    intro hTl; by_cases hlk : l = (swFinalGroupA4Tor Sel p).1
    · subst hlk; rw [S1.stage1_thickening_eq] at hTl
      rcases hTl with hRet | hTorU
      · exact hm.2 (Or.inl (Or.inr (Or.inl (Or.inr hRet))))
      · rcases Set.mem_iUnion.mp hTorU with ⟨j', hj'⟩
        by_cases hjEq : j' = (swFinalGroupA4Tor Sel p).2
        · subst hjEq; exact hnotTor hj'
        · exact hm.2 (Or.inl (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨j', hjEq⟩, hj'⟩)))))
    · exact hm.2 (Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨l, hlk⟩, hTl⟩)))))
  refine ⟨hZcl, ((swFinalRoom01_N_br_props Sel R).1 _).inter hZcl.isOpen_compl, Set.inter_subset_left,
    Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inl (Or.inl (Or.inl (Or.inl h)))),
    Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inl (Or.inl (Or.inl (Or.inr h)))),
    Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inl (Or.inl (Or.inr (Or.inl h)))),
    Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inl (Or.inl (Or.inr (Or.inr h)))),
    fun k_r => Set.disjoint_left.mpr fun m hm h => ?_,
    fun z hz => ⟨
      Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, h⟩))))),
      Set.disjoint_left.mpr fun _ hm h => hm.2 (Or.inr (Or.inr (Or.inr (Or.inr (Set.mem_iUnion.mpr ⟨⟨z, hz⟩, h⟩)))))⟩,
    fun m hm hnotTor => ⟨hnotT_all m hm hnotTor, fun hnotC => ?_⟩⟩
  · by_cases hk : k_r = (swFinalGroupA4Tor Sel p).1
    · subst hk; exact hm.2 (Or.inl (Or.inr (Or.inl (Or.inr h))))
    · have hT : m ∈ (S1.T k_r).stage.toThickened.thickening := by rw [S1.stage1_thickening_eq]; exact Or.inl h
      exact hm.2 (Or.inl (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨k_r, hk⟩, hT⟩)))))
  · refine ⟨⟨⟨⟨⟨hm.1, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
    · rintro (((((hForT | hLoc) | hOwnCol) | hForCol) | hDual) | hCr)
      · rcases Set.mem_iUnion.mp hForT with ⟨⟨l, _⟩, hTl⟩; exact hnotT_all m hm hnotTor l hTl
      · exact hm.2 (Or.inl (Or.inr (Or.inr (Or.inr hLoc))))
      · exact hm.2 (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨_, Set.image_subset_range _ _ hOwnCol⟩))))
      · rcases Set.mem_iUnion.mp hForCol with ⟨⟨l, _⟩, hCol⟩; exact hm.2 (Or.inr (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨l, hCol⟩))))
      · exact hm.2 (Or.inr (Or.inl (Or.inr hDual)))
      · exact hm.2 (Or.inr (Or.inr (Or.inl hCr)))
    · intro hZero; rcases Set.mem_iUnion.mp hZero with ⟨⟨z, _⟩, hz⟩
      by_cases hzy : z = (Sel.partner p.1 p.2).1
      · subst hzy; exact hnotC hz
      · exact hm.2 (Or.inr (Or.inr (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨z, hzy⟩, hz⟩)))))
    · exact fun h => hm.2 (Or.inl (Or.inl (Or.inl (Or.inl h))))
    · exact fun h => hm.2 (Or.inl (Or.inl (Or.inl (Or.inr h))))
    · exact fun h => hm.2 (Or.inl (Or.inl (Or.inr (Or.inl h))))

/-- **Theorem 2**: Every A/B docking wedge sits inside `swFinalGroupA6BaseRoom ... Z_extra p`. -/
theorem swFinalGroupA6_wedge_subset_baseRoom
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M}
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra)
    (p : S2BPuncIdx Sel) {t lam : ℝ} (hlam : 0 < lam ∧ lam ≤ 1 / 4)
    (htp : if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(3 / 4)) :
    swFinalGroupA4Wedge Sel p t lam ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p := by
  let k := (swFinalGroupA4Tor Sel p).1; let j := (swFinalGroupA4Tor Sel p).2
  have hpar : S1.isParTorus k j := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
  have h16 : (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 := by norm_num
  have hOther (z : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (hzy : z ≠ (Sel.partner p.1 p.2).1) :
      Disjoint (swFinalGroupA4Wedge Sel p t lam) (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) z).map) ∧
      Disjoint (swFinalGroupA4Wedge Sel p t lam) (Set.range (G.C z).disc.core) := by
    cases hB : swFinalGroupA4IsB Sel p
    · have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = true := by
        cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hS] at hB ⊢
      exact ga6_wedgeA_clear_otherBdry_core Sel p hB (by simpa [hL] using htp) z hzy
    · have hL : ((Sel.partner p.1 p.2).1).2.1.isLeft = false := by
        cases hS : ((Sel.partner p.1 p.2).1).2.1 <;> simp [swFinalGroupA4IsB, hS] at hB ⊢
      have htpB : -(5 / 4 : ℝ) ≤ t - lam / 4 ∧ t + lam / 4 ≤ -(3 / 4) := by simpa [hL] using htp
      have hGA1 := (swFinalGroupA1_parB_wedge_clear_canonical04A_obs h04A).2.2.2.2
        ⟨p, hL⟩ (t_p := t) (lam := lam) (by linarith [hlam.1, htpB.1]) (by linarith [hlam.1, htpB.2]) (hlam.2.trans (by norm_num))
      have hEqW : swFinalGroupA4Wedge Sel p t lam =
          swV3BGlue07TorusWedgeB Qv hLift S1 (swFinalGroupA1ParBTorus Sel ⟨p, hL⟩).1
            (swFinalGroupA1ParBTorus Sel ⟨p, hL⟩).2 t lam := by
        simp only [swFinalGroupA4Wedge, hB, ↓reduceIte]; rfl
      rw [hEqW]; exact ⟨hGA1.2.2.2.2.1 z hzy, hGA1.2.2.2.1 z hzy⟩
  intro m hmW
  obtain ⟨θ, φ, v, hfar, hmEq⟩ := ga6_wedge_pt_far Sel p htp hmW
  have hm_tor : m ∈ (S1.t k).torusMap j '' modelPuncturedTorus4D :=
    ⟨_, ⟨((θ, φ), v), ⟨by change (1 / 16 : ℝ) ≤ _; linarith, Set.mem_univ _⟩, rfl⟩, hmEq.symm⟩
  have hm_T : m ∈ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq k]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hm_tor⟩)
  refine ⟨(swFinalRoom01_N_br_props Sel R).2.2.2.2.2.1 (swFinalGroupF_owner Sel (true, p)) p.2 hm_T, ?_⟩
  rintro ((((hTop | hDon) | (hZex | hObs)) | ((hForT | hRet) | (hOthTor | hLoc))) |
    ((hCol | hDual) | (hCr | (hCore | hBdry))))
  · exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 ((swV3BSub32_04B_topAll_isClosed_and_clear h04A).2.mono_right subset_union_left)).1 k).symm hm_T hTop
  · rcases Set.mem_iUnion.mp hDon with ⟨i, hi⟩
    exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 (h04A.hDon i).2.2.2.2.2.1).1 k).symm hm_T hi
  · exact Set.disjoint_left.mp (hZ_tori k j) hm_tor hZex
  · exact Set.disjoint_left.mp ((S1.t k).htor_K j) hm_tor hObs
  · rcases Set.mem_iUnion.mp hForT with ⟨⟨l, hlk⟩, hl⟩; exact Set.disjoint_left.mp (S1.stage1_pw hlk.symm) hm_T hl
  · exact ga6_farPt_not_retBase k j θ φ v hfar (hmEq ▸ hRet)
  · rcases Set.mem_iUnion.mp hOthTor with ⟨⟨j', hj'⟩, hj'm⟩; exact Set.disjoint_left.mp ((S1.t k).htor_pw hj'.symm) hm_tor hj'm
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 hpar) hm_tor hLoc
  · rcases Set.mem_iUnion.mp hCol with ⟨m_c, hm_c⟩
    exact ga6_farPt_not_allCollars h04A.hClear.1.2.1 k j hpar θ φ v hfar m_c (hmEq ▸ hm_c)
  · rcases Set.mem_iUnion.mp hDual with ⟨m_d, hm_d⟩; exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m_d k j) hm_tor (Or.inr hm_d)
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (fun _ h => Or.inl (Or.inr h)) h04A.hClear.1.1 hpar) hm_tor hCr
  · rcases Set.mem_iUnion.mp hCore with ⟨⟨z, hzy⟩, hz⟩; exact Set.disjoint_left.mp (hOther z hzy).2 hmW hz
  · rcases Set.mem_iUnion.mp hBdry with ⟨⟨z, hzy⟩, hz⟩; exact Set.disjoint_left.mp (hOther z hzy).1 hmW hz

/-- **Theorem 3**: Pairwise-disjoint, locally-finite open rooms `W_cross p ⊆ BaseRoom p` covering all A+B wedges. -/
theorem swFinalGroupA6_simultaneous_pwDisj_AB_baseRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    ∃ W_cross : S2BPuncIdx Sel → Set M,
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, swFinalGroupA4Wedge Sel p (t_p p) (lam p) ⊆ W_cross p) ∧
      (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross := by
  obtain ⟨hW_cpt, _, hW_pw, hW_lf⟩ := swFinalGroupA4_wedge_compact_pw_lf Sel t_p lam hlam htp hsep
  exact swFinal_exists_pairwiseDisjoint_lf_openRooms
    (fun p => swFinalGroupA4Wedge Sel p (t_p p) (lam p)) (swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra)
    (fun p => (hW_cpt p).isClosed) hW_pw hW_lf
    (fun p => (swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZ_cl p).2.1)
    (fun p => swFinalGroupA6_wedge_subset_baseRoom hFull h04A hZ_tori p (hlam p) (htp p))

/-- **Theorem 4**: Simultaneous A+B regular docks inside `W_cross p ⊆ BaseRoom p` with exterior `UbaseExact`. -/
theorem swFinalGroupA6_simultaneous_AB_docks_in_baseRooms
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    (hZ_tori : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.C k).g), Disjoint ((S1.t k).torusMap j '' modelPuncturedTorus4D) Z_extra)
    (t_p lam : S2BPuncIdx Sel → ℝ) (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4)
    (htp : ∀ p, if ((Sel.partner p.1 p.2).1).2.1.isLeft then
        -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 4)
      else -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4))
    (hsep : ∀ p q : S2BPuncIdx Sel, p ≠ q →
      (Sel.partner p.1 p.2).1 = (Sel.partner q.1 q.2).1 → lam p / 4 + lam q / 4 < |t_p p - t_p q|) :
    ∃ (W_cross : S2BPuncIdx Sel → Set M) (c_tot : S2BPuncIdx Sel → ℝ)
      (Φ_sub : S2BPuncIdx Sel → Euc4 → M) (U_entry : S2BPuncIdx Sel → Set M),
      (∀ p, IsOpen (W_cross p)) ∧ (∀ p, W_cross p ⊆ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra p) ∧
      Pairwise (Disjoint on W_cross) ∧ LocallyFinite W_cross ∧
      (∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16) ∧
      (∀ p, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_sub p) swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_sub p z) ∘ Φ_sub p) z)) ∧
      (∀ p, Set.InjOn (Φ_sub p) swFinalGroupA4Usub) ∧ (∀ p, Φ_sub p '' swFinalGroupA4Usub ⊆ W_cross p) ∧
      Pairwise (Disjoint on fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      LocallyFinite (fun p : S2BPuncIdx Sel => Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub,
        Φ_sub p z ∈ (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D ↔ ‖euc4SndCLM z‖ ≤ 1) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, ((3 / 8 ≤ |z 1| ∧ |z 1| ≤ 5 / 8) ∨ (1 < ‖euc4SndCLM z‖ ∧ |z 3| ≤ 1 / 2)) → Φ_sub p z ∉ v6StepDKbB Qv) ∧
      (∀ p, swFinalGroupA4IsB Sel p = false → Disjoint (Φ_sub p '' swFinalGroupA4Usub) (v6StepDKbB Qv)) ∧
      (∀ p (s₁ s₂ r_v : ℝ) (u : Euc 2), 3 / 4 ≤ r_v → ‖u‖ = 1 →
        (swFinalGroupA4IsB Sel p = false → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0)) (rotAngle2D s₂ torusAntiE0) ((1 + c_tot p * (r_v - 1)) • u))) ∧
        (swFinalGroupA4IsB Sel p = true → Φ_sub p (euc2ProdToEuc4 (WithLp.toLp 2 ![s₁, s₂], r_v • u)) =
          (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 (torusThickMap
            (rotAngle2D (swV3BGlue06ThetaAng s₂) torusAntiE0) (rotAngle2D (lam p * s₁) (rotAngle2D (t_p p) torusBaseE0))
            ((1 + c_tot p * (r_v - 1)) • tgReflX2D false u)))) ∧
      (∀ p, IsOpen (U_entry p) ∧ U_entry p ⊆ Φ_sub p '' swFinalGroupA4Usub) ∧
      (∀ p, (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) (Sel.partner p.1 p.2).1).map
        ⟨(⟨rotAngle2D (t_p p) torusBaseE0, by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩,
          ⟨0, mem_closedBall_self zero_le_one⟩), by change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1; rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩ ∈ U_entry p) ∧
      (∀ p, ∀ z ∈ swFinalGroupA4Usub, 1 < ‖euc4SndCLM z‖ →
        (∀ l : Qv.Q.S.κ, Φ_sub p z ∉ (S1.T l).stage.toThickened.thickening) ∧
        (Φ_sub p z ∉ Set.range (G.C (Sel.partner p.1 p.2).1).disc.core →
          Φ_sub p z ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra (swFinalGroupF_owner Sel (true, p)))) := by
  obtain ⟨W_cross, hW_open, hW_wedge, hW_base, hW_pw, hW_lf⟩ :=
    swFinalGroupA6_simultaneous_pwDisj_AB_baseRooms hFull h04A hZ_cl hZ_tori t_p lam hlam htp hsep
  obtain ⟨c_tot, Φ_sub, U_entry, hct, hcd, hbij, hinj, hsubW, hpw, hlf, hMod, hWall, hWallA, hEval, hUent, hMem⟩ :=
    swFinalGroupA4_unified_AB_docks hFull h04A t_p lam hlam htp hsep W_cross hW_open hW_wedge
  refine ⟨W_cross, c_tot, Φ_sub, U_entry, hW_open, hW_base, hW_pw, hW_lf,
    hct, hcd, hbij, hinj, hsubW, hpw, hlf, hMod, hWall, hWallA, hEval, hUent, hMem, fun p z hz hgt1 => ?_⟩
  exact (swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZ_cl p).2.2.2.2.2.2.2.2.2
    (Φ_sub p z) (hW_base p (hsubW p ⟨z, hz, rfl⟩)) (by rw [hMod p z hz]; exact not_le.mpr hgt1)

/-- **Theorem 5**: 1-shot `SwFinal98BInstAPack` + `Disjoint (BasePunc C x) Z_extra` closer. -/
theorem swFinalGroupA6_instAPack_of_baseRoom_decomp
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_extra : Set M} (hZ_cl : IsClosed Z_extra)
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2} {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    (hCollar : SwFinalGroupA3CollarFields Sel R_src u δ ε_p)
    (hC_inj : ∀ x, Set.InjOn (C x).disc.extMap
      (handleToEuc4 '' {p : StandardHandle | ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖}))
    (hC_punc_lower : ∀ x, Disjoint
      ((C x).disc.framing '' {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2 ∧ ∀ j : Fin (swFinalGroupF_g Sel x), δ x j ≤ ‖(p.1 : Euc 2) - u x j‖})
      (S1.T x.1.1).stage.toThickened.thickening)
    (hV3B_baseWall : SwFinal98BV3BBaseWall sep Sel C R_src u δ ε_p)
    (hBase_pw : Pairwise (Disjoint on swFinalBasePunc C u δ))
    (hDecomp : ∀ x (m : M), m ∈ swFinalBasePunc C u δ x →
      m ∈ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra x ∨
      ∃ u_p : Sel.P x.1, m ∈ swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_extra ⟨x.1, u_p⟩ ∧
        m ∉ (S1.t (swFinalGroupA4Tor Sel ⟨x.1, u_p⟩).1).torusMap (swFinalGroupA4Tor Sel ⟨x.1, u_p⟩).2 '' modelPuncturedTorus4D ∧
        m ∉ Set.range (G.C (Sel.partner x.1 u_p).1).disc.core) :
    (∀ x, swFinalBasePunc C u δ x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra x) ∧
    (∀ x, Disjoint (swFinalBasePunc C u δ x) Z_extra) ∧
    SwFinal98BInstAPack sep Sel R CA_ext CB_ext C R_src u δ ε_p := by
  have hSub : ∀ x, swFinalBasePunc C u δ x ⊆ swFinalGroupA6UbaseExact sep G Sel R CA_ext CB_ext Z_extra x := by
    intro x m hm; rcases hDecomp x m hm with hU | ⟨u_p, hmB, hnotT, hnotC⟩
    · exact hU
    · have hown : swFinalGroupF_owner Sel (true, (⟨x.1, u_p⟩ : S2BPuncIdx Sel)) = x := Subtype.ext rfl
      have hres := (swFinalGroupA6_baseRoom_open_and_Ubase_bridge hFull h04A hZ_cl ⟨x.1, u_p⟩).2.2.2.2.2.2.2.2.2 m hmB hnotT
      rw [hown] at hres; exact hres.2 hnotC
  refine ⟨hSub, fun x => Set.disjoint_left.mpr fun _ hm => (hSub x hm).2,
    { hCollar := hCollar, hC_inj := hC_inj, hC_punc_lower := hC_punc_lower,
      hV3B_baseWall := hV3B_baseWall, hBase_pw := hBase_pw,
      hBase_lf := (swFinalRoom01_N_br_lf Sel R).subset fun x _ hm => (hSub x hm).1.1.1.1.1,
      hBase_P1 := fun x => Set.disjoint_left.mpr fun _ hm => (hSub x hm).1.1.1.1.2,
      hBase_zero := fun x y => Set.disjoint_right.mpr fun _ hm hy => (hSub x hm).1.1.1.2 (Set.mem_iUnion.mpr ⟨y, hy⟩),
      hBase_N := fun x _ hm => (hSub x hm).1.1.1.1.1,
      hD_disj_allBase := fun i x => Set.disjoint_right.mpr fun _ hm hi => (hSub x hm).1.2 (Set.mem_iUnion.mpr ⟨i, hi⟩),
      hTop_core_base := fun i x => swFinal_topOpenCore_disj_of_topAll (Set.disjoint_left.mpr fun _ hm => (hSub x hm).1.1.2) i }⟩

end PublicTheorems

end GroupA6

#print axioms swFinalGroupA6_baseRoom_open_and_Ubase_bridge
#print axioms swFinalGroupA6_wedge_subset_baseRoom
#print axioms swFinalGroupA6_simultaneous_pwDisj_AB_baseRooms
#print axioms swFinalGroupA6_simultaneous_AB_docks_in_baseRooms
#print axioms swFinalGroupA6_instAPack_of_baseRoom_decomp

end Poincare4DModern.Core
