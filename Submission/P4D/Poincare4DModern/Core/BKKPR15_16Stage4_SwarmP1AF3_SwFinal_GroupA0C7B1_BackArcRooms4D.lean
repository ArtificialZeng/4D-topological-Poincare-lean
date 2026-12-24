/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7A_BackArcChart4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Group A0C7B1: Back-Arc Compactness, Global Pairwise Disjointness & Base-Room Inclusion
(`BKKPR15_16Stage4_SwarmP1AF3_SwFinal_GroupA0C7B1_BackArcRooms4D`)

Zero `SwFinal_99B*` dependency module defining `swA0C7BackArcDom`, `swA0C7BackArc`,
`swA0C7BackShellDom`, and proving compactness, torus inclusion, global pairwise disjointness,
local finiteness, and inclusion in the open base room `U_req p`.
All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section GroupA0C7B1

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

private abbrev A0C7B1Cap {Sel : Extra05EPunctureSelection G}
    (R : Bool → CdxAstraV3BDonorFamily Sel) (isB : Bool) (i : Bool × S2BPuncIdx Sel) :=
  SmoothCap4D (sub25BInj_thinDonorBoundary ((R i.1).torus i.2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1) isB)

/-- Compact core domain `{|z 0| ≤ 1/16, |z 1| ≤ L_p - 5/32, ‖snd4 z‖ = 1}` of `B_arc p`. -/
def swA0C7BackArcDom (isB : Bool) : Set Euc4 :=
  {z : Euc4 | |z 0| ≤ 1 / 16 ∧ |z 1| ≤ swA0C7BackL isB - 5 / 32 ∧ ‖euc4SndCLM z‖ = 1}

/-- Compact back-arc carrier `B_arc p` inside the Stage-1 torus `(S1.t k).torusMap j '' modelPuncturedTorus4D`. -/
def swA0C7BackArc
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    (Sel : Extra05EPunctureSelection G)
    (t_p lam c_tot : S2BPuncIdx Sel → ℝ) (p : S2BPuncIdx Sel) : Set M :=
  swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) '' swA0C7BackArcDom (swFinalGroupA4IsB Sel p)

/-- Exterior shell domain `{|z 0| ≤ 1/16, |z 1| ≤ L_p - 5/32, 1 < ‖snd4 z‖² ≤ 1 + 2 * δ}`. -/
def swA0C7BackShellDom (isB : Bool) (δ : ℝ) : Set Euc4 :=
  {z : Euc4 | |z 0| ≤ 1 / 16 ∧ |z 1| ≤ swA0C7BackL isB - 5 / 32 ∧
    1 < ‖euc4SndCLM z‖ ^ 2 ∧ ‖euc4SndCLM z‖ ^ 2 ≤ 1 + 2 * δ}

private lemma a0c7b1_rotBase_ne_rotAnti {a q0 : ℝ} (ha : |a| ≤ Real.pi - 1 / 4) (hq : |q0| ≤ 1 / 8) :
    rotAngle2D a torusBaseE0 ≠ rotAngle2D q0 torusAntiE0 := by
  intro hEq
  have hpi : rotAngle2D a torusBaseE0 = rotAngle2D (a - Real.pi) torusAntiE0 := by
    ext i; fin_cases i <;> simp [rotAngle2D, torusBaseE0, torusAntiE0, Real.cos_sub_pi, Real.sin_sub_pi]
  rw [hpi] at hEq
  have hdiff : rotAngle2D (a - q0 - Real.pi) torusAntiE0 = torusAntiE0 := by
    have h1 := congrArg (rotAngle2D (-q0)) hEq
    rw [swA0C7_rotAngle2D_add, swA0C7_rotAngle2D_add, add_neg_cancel, rotAngle2D_zero] at h1
    simpa [sub_eq_add_neg, add_assoc, add_comm, add_left_comm] using h1
  have hcos : Real.cos (a - q0) = -1 := by
    have h0 := congrArg (fun v : Euc 2 => v 0) hdiff
    simp [rotAngle2D, torusAntiE0, Real.cos_sub_pi] at h0; linarith
  have hab : |a - q0| ≤ Real.pi - 1 / 8 := by
    have := abs_le.mp ha; have := abs_le.mp hq; rw [abs_le]; constructor <;> linarith
  have hlt : Real.cos Real.pi < Real.cos |a - q0| :=
    Real.strictAntiOn_cos ⟨abs_nonneg _, by linarith [(abs_le.mp hab).2]⟩ ⟨Real.pi_pos.le, le_rfl⟩ (by linarith [(abs_le.mp hab).2])
  rw [Real.cos_abs, Real.cos_pi] at hlt; linarith

private lemma a0c7b1_farPt_not_retBase (k : Qv.Q.S.κ) (j : Fin (S1.C k).g) (θ φ : BoundaryS1) (v : ClosedD2)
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

private lemma a0c7b1_farPt_not_allCollars (hExt : V0Stage1ExtClear S1) (k : Qv.Q.S.κ) (j : Fin (S1.C k).g)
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

lemma swA0C7_backArcDom_sub_Uback (isB : Bool) :
    swA0C7BackArcDom isB ⊆ swA0C7Uback (swA0C7BackL isB) := fun _ hz =>
  ⟨by linarith [hz.1], by linarith [hz.2.1], by linarith [hz.2.2], by linarith [hz.2.2]⟩

lemma swA0C7_backArcDom_isCompact (isB : Bool) : IsCompact (swA0C7BackArcDom isB) := by
  have hcl : IsClosed (swA0C7BackArcDom isB) :=
    (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 4)).continuous.abs continuous_const).inter
      ((isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 4)).continuous.abs continuous_const).inter
        (isClosed_eq euc4SndCLM.continuous.norm continuous_const))
  refine (isCompact_closedBall (0 : Euc4) 5).of_isClosed_subset hcl fun z hz => ?_
  rw [mem_closedBall_zero_iff]
  have hsq : ‖z‖ ^ 2 = (z 0) ^ 2 + (z 1) ^ 2 + ‖euc4SndCLM z‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
    simp [euc4SndCLM, euc4ToEuc2Prod, Real.norm_eq_abs, sq_abs]; ring
  have hL : swA0C7BackL isB ≤ 4 := by
    unfold swA0C7BackL; cases isB <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> linarith [Real.pi_lt_four]
  have h0 : (z 0) ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 0), hz.1]
  have h1 : (z 1) ^ 2 ≤ 16 := by rw [← sq_abs]; nlinarith [abs_nonneg (z 1), hz.2.1, swA0C7BackL_ge_quarter isB]
  rw [hz.2.2] at hsq; nlinarith [norm_nonneg z]

lemma swA0C7_backArc_sub_torus {Sel : Extra05EPunctureSelection G} {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2))
    (p : S2BPuncIdx Sel) :
    swA0C7BackArc S1 Sel t_p lam c_tot p ⊆
      (S1.t (swFinalGroupA4Tor Sel p).1).torusMap (swFinalGroupA4Tor Sel p).2 '' modelPuncturedTorus4D := by
  rintro _ ⟨z, hz, rfl⟩
  rw [swA0C7_psiBack_eq_torAngleChart]
  obtain ⟨_, hnv, _, _, hfar, _⟩ :=
    swA0C7_backCoord_mem_and_far _ (hlam p) (hct p) (htp p) (swA0C7_backArcDom_sub_Uback _ hz)
  rw [hz.2.2, sub_self, mul_zero, add_zero] at hnv
  let w := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z
  let θ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 0) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let φ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 1) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  exact ⟨_, ⟨((θ, φ), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hnv.le⟩),
    ⟨by change (1 / 16 : ℝ) ≤ _; linarith [show (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 by norm_num], Set.mem_univ _⟩, rfl⟩, rfl⟩

lemma swA0C7_backArc_sub_Ureq
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : ∀ i, A0C7B1Cap R false i} {CB_ext : ∀ i, A0C7B1Cap R true i}
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    {Z_out_env Z_flank : Set M} {Z_extra_back : S2BPuncIdx Sel → Set M}
    {t_p lam c_tot : S2BPuncIdx Sel → ℝ}
    (hlam : ∀ p, 0 < lam p ∧ lam p ≤ 1 / 4) (hct : ∀ p, 0 < c_tot p ∧ c_tot p ≤ 1 / 16)
    (htp : ∀ p, if swFinalGroupA4IsB Sel p then -(5 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(3 / 4)
      else -(3 / 4 : ℝ) ≤ t_p p - lam p / 4 ∧ t_p p + lam p / 4 ≤ -(1 / 2))
    (hZout_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_out_env)
    (hZflank_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) Z_flank)
    (hZeb_arc : ∀ p, Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Z_extra_back p))
    (p : S2BPuncIdx Sel) :
    swA0C7BackArc S1 Sel t_p lam c_tot p ⊆
      swFinalGroupA6BaseRoom sep G Sel R CA_ext CB_ext Z_out_env p ∩
        (Set.range (G.C (Sel.partner p.1 p.2).1).disc.core)ᶜ ∩ (Z_extra_back p)ᶜ ∩ Z_flankᶜ := by
  have hArc_sub_tor := swA0C7_backArc_sub_torus (S1 := S1) (Sel := Sel) hlam hct htp
  have hArc_not_parBdry_all (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Set.range (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map) := by
    rw [Set.disjoint_left]; rintro m ⟨z, hz, rfl⟩ ⟨q_att, hqEq⟩
    let k := (swFinalGroupA4Tor Sel p).1; let j := (swFinalGroupA4Tor Sel p).2
    have hm_tor := hArc_sub_tor p ⟨z, hz, rfl⟩
    have hq_tor := swFinalA0C6_parBdry_mem_torus sep y q_att; rw [hqEq] at hq_tor
    by_cases hky : y.1 = k
    · rcases y with ⟨k_y, ⟨s_y, hp_y⟩⟩; dsimp only at hky; subst hky
      by_cases hjy : (s2bParBranchTorusIdx (⟨k, ⟨s_y, hp_y⟩⟩ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)).2.1 = j
      · have hBeq := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) ⟨k, ⟨s_y, hp_y⟩⟩ q_att
        set q0 : ℝ := (1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 0
        have hq0_8 : |q0| ≤ 1 / 8 := by
          have h1 : |(q_att.1.2 : Euc 2) 0| ≤ 1 :=
            (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le q_att.1.2.1 (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp q_att.1.2.2)
          dsimp only [q0]; rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)]; linarith
        have hnq0 : ‖rotAngle2D q0 torusAntiE0‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
        obtain ⟨_, hnv, _, _, hfar, _⟩ := swA0C7_backCoord_mem_and_far _ (hlam p) (hct p) (htp p) (swA0C7_backArcDom_sub_Uback _ hz)
        rw [hz.2.2, sub_self, mul_zero, add_zero] at hnv
        set w := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z
        let θw : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 0) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        let φw : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 1) torusBaseE0,
          mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
        have hpt_mod : sub24Prot_torAngleChart w ∈ modelPuncturedTorus4D :=
          ⟨((θw, φw), ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hnv.le⟩),
            ⟨by change (1 / 16 : ℝ) ≤ _; linarith [show (1 / 16 : ℝ) ≤ (7 / 16 : ℝ) ^ 2 by norm_num], Set.mem_univ _⟩, rfl⟩
        have hinv1 := torusThickInv_leftInverse
          (by rw [norm_rotAngle2D ((euc4ToEuc2Prod w).1 0), norm_torusBaseE0])
          (by rw [norm_rotAngle2D ((euc4ToEuc2Prod w).1 1), norm_torusBaseE0]) hnv.le
        have hEq_tor : (S1.t k).torusMap j (sub24Prot_torAngleChart w) = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) ⟨k, ⟨s_y, hp_y⟩⟩).map q_att := by
          rw [← swA0C7_psiBack_eq_torAngleChart, hqEq]
        have hanti_q : (1 / 16 : ℝ) ≤ ‖rotAngle2D q0 torusAntiE0 - torusBaseE0‖ ^ 2 := by
          have hcos : (1 / 2 : ℝ) < Real.cos q0 := by
            have h1 := Real.one_sub_sq_div_two_le_cos (x := q0)
            have hsq : q0 ^ 2 ≤ (1 / 8 : ℝ) ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg q0]
            linarith
          have h0 : (rotAngle2D q0 torusAntiE0 - torusBaseE0) 0 = -Real.cos q0 - 1 := by simp [rotAngle2D, torusAntiE0, torusBaseE0]
          have hsq := EuclideanSpace.norm_sq_eq (rotAngle2D q0 torusAntiE0 - torusBaseE0)
          rw [Fin.sum_univ_two, h0] at hsq; simp only [Real.norm_eq_abs, sq_abs] at hsq
          nlinarith [sq_nonneg ((rotAngle2D q0 torusAntiE0 - torusBaseE0) 1)]
        have ha0_bd : |(euc4ToEuc2Prod w).1 0| ≤ Real.pi - 1 / 4 := by
          cases hB : swFinalGroupA4IsB Sel p
          · have htpA := htp p; rw [hB] at htpA; simp only [Bool.false_eq_true, ↓reduceIte] at htpA
            have hls : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hz.1]
            dsimp only [w, swA0C7BackCoord]; rw [hB]
            simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hls).1, (abs_le.mp hls).2, htpA.1, htpA.2, (hlam p).1, Real.pi_gt_three]
          · have hz1 := abs_le.mp (by simpa [swA0C7BackL, hB] using hz.2.1)
            dsimp only [w, swA0C7BackCoord]; rw [hB]
            simp only [↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_zero]
            rw [abs_le]; constructor <;> linarith [Real.pi_gt_three]
        have ha1_bd : |(euc4ToEuc2Prod w).1 1| ≤ Real.pi - 1 / 4 := by
          cases hB : swFinalGroupA4IsB Sel p
          · have hz1 := abs_le.mp (by simpa [swA0C7BackL, hB] using hz.2.1)
            dsimp only [w, swA0C7BackCoord]; rw [hB]
            simp only [Bool.false_eq_true, ↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [abs_le]; constructor <;> linarith
          · have htpB := htp p; rw [hB] at htpB; simp only [↓reduceIte] at htpB
            have hls : |lam p * z 0| ≤ lam p / 16 := by rw [abs_mul, abs_of_pos (hlam p).1]; nlinarith [(hlam p).1, hz.1]
            dsimp only [w, swA0C7BackCoord]; rw [hB]
            simp only [↓reduceIte, euc4ToEuc2Prod_euc2ProdToEuc4, Matrix.cons_val_one, Matrix.cons_val_zero]
            rw [abs_le]; constructor <;> linarith [(abs_le.mp hls).1, (abs_le.mp hls).2, htpB.1, htpB.2, (hlam p).1, Real.pi_gt_three]
        cases hR : s_y.isRight
        · rw [hBeq.1 hR, hjy] at hEq_tor
          have hA_mod : torusBasisAMap q_att ∈ modelPuncturedTorus4D :=
            ⟨((⟨q_att.1.1.1, q_att.2⟩, ⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩),
              ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0,
                by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩),
              ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q_att.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
          have hmod := (S1.t k).htor_inj j hpt_mod hA_mod hEq_tor
          have hinv2 := torusThickInv_leftInverse (mem_sphere_zero_iff_norm.mp q_att.2) hnq0
            (le_of_eq (by rw [norm_rotAngle2D, norm_torusBaseE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusBaseE0‖ = 1))
          have hφEq : rotAngle2D ((euc4ToEuc2Prod w).1 1) torusBaseE0 = rotAngle2D q0 torusAntiE0 := by
            have h := congrArg torusThickInvPhi hmod; simp only [sub24Prot_torAngleChart, torusBasisAMap] at h
            rwa [hinv1.2.1, hinv2.2.1] at h
          exact a0c7b1_rotBase_ne_rotAnti ha1_bd hq0_8 hφEq
        · rw [hBeq.2 hR, hjy] at hEq_tor
          have hB_mod : torusBasisBMap q_att ∈ modelPuncturedTorus4D :=
            ⟨((⟨rotAngle2D q0 torusAntiE0, mem_sphere_zero_iff_norm.mpr hnq0⟩, ⟨q_att.1.1.1, q_att.2⟩),
              ⟨rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusAntiE0,
                by rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusAntiE0]⟩),
              ⟨by change (1 / 16 : ℝ) ≤ _; nlinarith [sq_nonneg ‖q_att.1.1.1 - torusBaseE0‖], Set.mem_univ _⟩, rfl⟩
          have hmod := (S1.t k).htor_inj j hpt_mod hB_mod hEq_tor
          have hinv2 := torusThickInv_leftInverse hnq0 (mem_sphere_zero_iff_norm.mp q_att.2)
            (le_of_eq (by rw [norm_rotAngle2D, norm_torusAntiE0] : ‖rotAngle2D ((1 / 8 : ℝ) * (q_att.1.2 : Euc 2) 1) torusAntiE0‖ = 1))
          have hθEq : rotAngle2D ((euc4ToEuc2Prod w).1 0) torusBaseE0 = rotAngle2D q0 torusAntiE0 := by
            have h := congrArg torusThickInvTheta hmod; simp only [sub24Prot_torAngleChart, torusBasisBMap] at h
            rwa [hinv1.1, hinv2.1] at h
          exact a0c7b1_rotBase_ne_rotAnti ha0_bd hq0_8 hθEq
      · exact Set.disjoint_left.mp ((S1.t k).htor_pw hjy) hq_tor hm_tor
    · exact Set.disjoint_left.mp (S1.torus_pw_cross hky)
        (Set.mem_iUnion.mpr ⟨_, hq_tor⟩) (Set.mem_iUnion.mpr ⟨j, hm_tor⟩)
  have hArc_not_core_all (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) :
      Disjoint (swA0C7BackArc S1 Sel t_p lam c_tot p) (Set.range (G.C y).disc.core) := by
    rw [Set.disjoint_left]; rintro m hmA ⟨u, rfl⟩
    by_cases hlt : ‖(u : Euc 2)‖ < 1
    · have hm_T : (G.C y).disc.core u ∈ (S1.T (swFinalGroupA4Tor Sel p).1).stage.toThickened.thickening := by
        rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨(swFinalGroupA4Tor Sel p).2, hArc_sub_tor p hmA⟩)
      exact G.open_disj y u (mem_ball_zero_iff.mpr hlt) (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨_, hm_T⟩)))
    · have heq1 : ‖(u : Euc 2)‖ = 1 := le_antisymm (mem_closedBall_zero_iff.mp u.2) (not_lt.mp hlt)
      let qy : attachingRegion := ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr heq1⟩
      exact Set.disjoint_left.mp (hArc_not_parBdry_all y) hmA ⟨qy, ((G.C y).disc.agrees_boundary qy).symm⟩
  rintro m ⟨z, hz, rfl⟩
  let k := (swFinalGroupA4Tor Sel p).1; let j := (swFinalGroupA4Tor Sel p).2
  have hpar : S1.isParTorus k j := (s2bParBranchTorusIdx (Sel.partner p.1 p.2).1).2.2
  have hm_tor := hArc_sub_tor p ⟨z, hz, rfl⟩
  have hm_T : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z ∈ (S1.T k).stage.toThickened.thickening := by
    rw [S1.stage1_thickening_eq]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hm_tor⟩)
  obtain ⟨_, hnv, _, _, hfar, _⟩ := swA0C7_backCoord_mem_and_far _ (hlam p) (hct p) (htp p) (swA0C7_backArcDom_sub_Uback _ hz)
  rw [hz.2.2, sub_self, mul_zero, add_zero] at hnv
  set w := swA0C7BackCoord (swFinalGroupA4IsB Sel p) (t_p p) (lam p) (c_tot p) z
  let θ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 0) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let φ : BoundaryS1 := ⟨rotAngle2D ((euc4ToEuc2Prod w).1 1) torusBaseE0,
    mem_sphere_zero_iff_norm.mpr (by rw [norm_rotAngle2D, norm_torusBaseE0])⟩
  let v : ClosedD2 := ⟨(euc4ToEuc2Prod w).2, mem_closedBall_zero_iff.mpr hnv.le⟩
  have hmEq : swA0C7PsiBack S1 Sel p (t_p p) (lam p) (c_tot p) z = (S1.t k).torusMap j (torusThickMap θ.1 φ.1 v.1) :=
    swA0C7_psiBack_eq_torAngleChart Sel p (t_p p) (lam p) (c_tot p) z
  refine ⟨⟨⟨⟨(swFinalRoom01_N_br_props Sel R).2.2.2.2.2.1 (swFinalGroupF_owner Sel (true, p)) p.2 hm_T, ?_⟩,
    fun h => Set.disjoint_left.mp (hArc_not_core_all (Sel.partner p.1 p.2).1) ⟨z, hz, rfl⟩ h⟩,
    fun h => Set.disjoint_left.mp (hZeb_arc p) ⟨z, hz, rfl⟩ h⟩,
    fun h => Set.disjoint_left.mp (hZflank_arc p) ⟨z, hz, rfl⟩ h⟩
  rintro ((((hTop | hDon) | (hZex | hObs)) | ((hForT | hRet) | (hOthTor | hLoc))) |
    ((hCol | hDual) | (hCr | (hCore | hBdry))))
  · exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 ((swV3BSub32_04B_topAll_isClosed_and_clear h04A).2.mono_right subset_union_left)).1 k).symm hm_T hTop
  · rcases Set.mem_iUnion.mp hDon with ⟨i, hi⟩
    exact Set.disjoint_left.mp ((swV3BSub32_04B_staticObs_unpack S1 (h04A.hDon i).2.2.2.2.2.1).1 k).symm hm_T hi
  · exact Set.disjoint_left.mp (hZout_arc p) ⟨z, hz, rfl⟩ hZex
  · exact Set.disjoint_left.mp ((S1.t k).htor_K j) hm_tor hObs
  · rcases Set.mem_iUnion.mp hForT with ⟨⟨l, hlk⟩, hl⟩; exact Set.disjoint_left.mp (S1.stage1_pw hlk.symm) hm_T hl
  · exact a0c7b1_farPt_not_retBase k j θ φ v hfar (hmEq ▸ hRet)
  · rcases Set.mem_iUnion.mp hOthTor with ⟨⟨j', hj'⟩, hj'm⟩; exact Set.disjoint_left.mp ((S1.t k).htor_pw hj'.symm) hm_tor hj'm
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_localFillGrope S1 hpar) hm_tor hLoc
  · rcases Set.mem_iUnion.mp hCol with ⟨m_c, hm_c⟩
    exact a0c7b1_farPt_not_allCollars h04A.hClear.1.2.1 k j hpar θ φ v hfar m_c (hmEq ▸ hm_c)
  · rcases Set.mem_iUnion.mp hDual with ⟨m_d, hm_d⟩; exact Set.disjoint_left.mp (sep.hM1_clear_stage1Tor m_d k j) hm_tor (Or.inr hm_d)
  · exact Set.disjoint_left.mp (s2b_stage1ParTorus_clear_crescent Qv hLift
      hFull.toExtraCore.cornerChart_imgBall_pairwise_disjoint (fun _ h => Or.inl (Or.inr h)) h04A.hClear.1.1 hpar) hm_tor hCr
  · rcases Set.mem_iUnion.mp hCore with ⟨⟨y, _⟩, hy⟩; exact Set.disjoint_left.mp (hArc_not_core_all y) ⟨z, hz, rfl⟩ hy
  · rcases Set.mem_iUnion.mp hBdry with ⟨⟨y, _⟩, hy⟩; exact Set.disjoint_left.mp (hArc_not_parBdry_all y) ⟨z, hz, rfl⟩ hy

end GroupA0C7B1

#print axioms Poincare4DModern.Core.swA0C7_backArc_sub_Ureq

end Poincare4DModern.Core
