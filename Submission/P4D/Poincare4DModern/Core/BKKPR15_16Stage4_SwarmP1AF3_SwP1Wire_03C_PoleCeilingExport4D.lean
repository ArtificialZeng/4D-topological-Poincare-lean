/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C3_SimultaneousPoleCeil4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Canonical `04A` Wide-Straightened Pole-Ceiling & `Z_adapt` Export (`SwP1Wire_03C`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwP1Wire_03C_PoleCeilingExport4D`)

Compact (`≤ 22 KB`) top-level companion export of `SwP1Wire_03C` delivering ALL THREE upgrades
without modifying `SwP1Wire_01..03B`:
1. `swP1Wire03C_rescaledWhitneyDiffeo`: conjugates any Whitney-scale normal-preserving `Φ_l`
   (`SwFinal_99B` Step 0) into `Φ_str` so `Φ_B ∘ Φ_str = W_ext ∘ Φ_l ∘ (u, ρ • v)` on `‖u‖ ≤ S1.B.a k`.
2. `swP1Wire03C_canonical04A_wideStraight_exitRim_to_pole_tubes`: 1-call `SwV3BSub32Canonical04AGood`
   + `S2BOwnBaseProbe` export using `Φ_wide` (`03C0`), automatically clearing `TopAll`, `D_thin_all`,
   `extra05E_crescentUnion Qv`, ALL `⋃ m, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m`, and
   per-index `Z_user i`, while exporting `swP1Wire03C0WhitneyStraightMap own` (`W_str`) pole rims,
   wide product-cylinder pole ceilings (`#499`), `W3` sharp entrance bounds, and `Z_adapt i` dichotomies (`#504` #3).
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

section PoleCeilingExport03C

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- Closedness and Stage-1 clearance of the thin-donor union. -/
lemma swP1Wire03C_thinDonor_isClosed_and_S1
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
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext) :
    let D_thin : Set M := ⋃ j : Bool × S2BPuncIdx Sel,
      (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    IsClosed D_thin ∧ (∀ k : Qv.Q.S.κ, Disjoint (S1.T k).stage.toThickened.thickening D_thin) := by
  have hSub (j : Bool × S2BPuncIdx Sel) :
      (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D ⊆
        ((R j.1).torus j.2).torusMap '' swarmFullThickTorus4D := by
    rintro _ ⟨z, hz, rfl⟩; obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
    refine ⟨torusThickMap θ φ ((1 / 2 : ℝ) • v), ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ,
      by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩, ?_⟩
    change _ = ((R j.1).torus j.2).torusMap (torusNormalScale (1 / 2) (torusThickMap θ φ v))
    rw [torusNormalScale_torusThickMap hθ hφ hv]
  refine ⟨(h04A.hR_lf.subset hSub).isClosed_iUnion fun j => ?_, fun k => disjoint_iUnion_right.mpr fun j =>
    ((h04A.hDon j).2.2.2.2.2.1.mono_right ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans
      (subset_union_left.trans subset_union_left))).symm⟩
  have hcd : ContinuousOn (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) modelPuncturedTorus4D :=
    ((R j.1).torus j.2).htor_cd.continuousOn.comp
      ((contDiffOn_torusNormalScale (1 / 2)).continuousOn.mono fun z hz =>
        (swarmFullThickTorus4D_subset_openDom (modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz)).1)
      fun z hz => ((R j.1).torus j.2).htor_dom_full (by
        obtain ⟨θ, φ, v, hθ, hφ, hv, rfl⟩ := modelPuncturedTorus4D_subset_swarmFullThickTorus4D hz
        rw [torusNormalScale_torusThickMap hθ hφ hv]
        exact ⟨θ, φ, (1 / 2 : ℝ) • v, hθ, hφ, by rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]; linarith, rfl⟩)
  exact (SwarmV5.swarm_isCompact_modelPuncturedTorus4D.image_of_continuousOn hcd).isClosed

/-- Compactness and clearance of the middle-band cylinder `K_hi` on `closedBall z_p r_u × [(1 + ε_c)*ρ, (1 + ε_post/4)*ρ]`. -/
lemma swP1Wire03C_lowBand_Khi_props
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (l : Qv.Q.S.κ) (j : Fin (S1.C l).g) (Φ_l : SmoothEucDiffeo 4)
    (z_p : Euc 2) (r_u ε_post ε_c : ℝ) (hεc : 0 < ε_c)
    (hClear : ∀ u' ∈ Metric.closedBall z_p r_u, ∀ v' : Euc 2, 1 < ‖v'‖ → ‖v'‖ ≤ 1 + ε_post / 4 →
      let y := ((Qv.Q.S.whitney l).extMap ∘ Φ_l.toEquiv) (euc2ProdToEuc4 (u', (S1.ρ l).1 • v'))
      y ∉ S1.B.swarmRetainedBase S1.ρ l ∧ y ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D) :
    let K_hi : Set M := ((Qv.Q.S.whitney l).extMap ∘ Φ_l.toEquiv) ''
      {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall z_p r_u ∧
        (1 + ε_c) * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε_post / 4) * (S1.ρ l).1}
    IsClosed K_hi ∧ Disjoint (S1.B.swarmRetainedBase S1.ρ l) K_hi ∧
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D) K_hi := by
  intro K_hi
  have hcl : IsClosed K_hi := by
    have hB : IsCompact (euc2ProdToEuc4 '' (Metric.closedBall z_p r_u ×ˢ
        Metric.closedBall (0 : Euc 2) ((1 + ε_post / 4) * (S1.ρ l).1))) :=
      ((isCompact_closedBall _ _).prod (isCompact_closedBall _ _)).image euc2ProdToEuc4CLM.continuous
    have hDcpt : IsCompact {z : Euc4 | (euc4ToEuc2Prod z).1 ∈ Metric.closedBall z_p r_u ∧
        (1 + ε_c) * (S1.ρ l).1 ≤ ‖(euc4ToEuc2Prod z).2‖ ∧ ‖(euc4ToEuc2Prod z).2‖ ≤ (1 + ε_post / 4) * (S1.ρ l).1} :=
      hB.of_isClosed_subset
        ((isClosed_closedBall.preimage euc4FstCLM.continuous).inter
          ((isClosed_le continuous_const euc4SndCLM.continuous.norm).inter (isClosed_le euc4SndCLM.continuous.norm continuous_const)))
        fun z hz => ⟨euc4ToEuc2Prod z, ⟨hz.1, mem_closedBall_zero_iff.mpr hz.2.2⟩, euc2ProdToEuc4_euc4ToEuc2Prod z⟩
    exact (hDcpt.image ((Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp Φ_l.contDiff_toFun.continuous)).isClosed
  have hpt : ∀ y ∈ K_hi, y ∉ S1.B.swarmRetainedBase S1.ρ l ∧ y ∉ (S1.t l).torusMap j '' modelPuncturedTorus4D := by
    rintro _ ⟨z, ⟨hu, hv1, hv2⟩, rfl⟩
    have hρ0 : 0 < (S1.ρ l).1 := (S1.ρ l).2.1
    let v' : Euc 2 := ((S1.ρ l).1)⁻¹ • (euc4ToEuc2Prod z).2
    have hnv' : ‖v'‖ = ((S1.ρ l).1)⁻¹ * ‖(euc4ToEuc2Prod z).2‖ := by
      dsimp only [v']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hρ0.le)]
    have hv1' : 1 < ‖v'‖ := by rw [hnv', inv_mul_eq_div, one_lt_div hρ0]; nlinarith
    have hv2' : ‖v'‖ ≤ 1 + ε_post / 4 := by rw [hnv', inv_mul_eq_div, div_le_iff₀ hρ0]; exact hv2
    have hzEq : euc2ProdToEuc4 ((euc4ToEuc2Prod z).1, (S1.ρ l).1 • v') = z := by
      dsimp only [v']; rw [smul_smul, mul_inv_cancel₀ hρ0.ne', one_smul, euc2ProdToEuc4_euc4ToEuc2Prod]
    simpa [hzEq] using hClear (euc4ToEuc2Prod z).1 hu v' hv1' hv2'
  exact ⟨hcl, Set.disjoint_right.mpr fun y hy => (hpt y hy).1, Set.disjoint_right.mpr fun y hy => (hpt y hy).2⟩

/-- **1-Call Canonical `04A` Wide-Straightened Pole-Ceiling & `Z_adapt` Export (`swP1Wire03C_canonical04A_wideStraight_exitRim_to_pole_tubes`)**. -/
theorem swP1Wire03C_canonical04A_wideStraight_exitRim_to_pole_tubes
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
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (h04A : SwV3BSub32Canonical04AGood r_res ρ_user cut_extra oc probe ε S1 sep Z_res G Sel R CA_ext CB_ext)
    (own : S2BOwnBaseProbe Qv hLift)
    (hOwn : ∀ m : Qv.Q.S.κ, Disjoint (S1.B.swarmRetainedBase S1.ρ m) own.Z_own_probe)
    (n_ex : Bool × S2BPuncIdx Sel → ℕ)
    (u_ex : ∀ i : Bool × S2BPuncIdx Sel, Fin (n_ex i) → Euc 2)
    (r_ex : ∀ i : Bool × S2BPuncIdx Sel, Fin (n_ex i) → ℝ)
    (r_x0 : Bool × S2BPuncIdx Sel → ℝ)
    (hrx0_pos : ∀ i, 0 < r_x0 i)
    (hrx0_le : ∀ i, r_x0 i ≤ own.δ₀ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1)
    (hrex_pos : ∀ i a, 0 < r_ex i a) (huex_half : ∀ i a, ‖u_ex i a‖ + r_ex i a < 1 / 2)
    (huex_pw : ∀ i, Pairwise fun a b : Fin (n_ex i) => r_ex i a + r_ex i b < ‖u_ex i a - u_ex i b‖)
    (huex_x0 : ∀ i (a : Fin (n_ex i)),
      r_x0 i + r_ex i a < ‖(own.x₀ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 - u_ex i a‖)
    (huex_punc : ∀ i (m : Fin (S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).g) (a : Fin (n_ex i)),
      (S1.δ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).1 m + r_ex i a <
        ‖(S1.C (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1).u m - u_ex i a‖)
    (isB sgn flipW : Bool × S2BPuncIdx Sel → Bool)
    (θ_exit φ_exit : Bool × S2BPuncIdx Sel → ℝ)
    (hθ_lo : ∀ i, -Real.pi + 3 / 8 ≤ θ_exit i) (hθ_hi : ∀ i, θ_exit i ≤ 7 / 16)
    (hφ_lt : ∀ i, |φ_exit i| < Real.pi - 1 / 4)
    (hNoBack : ∀ i,
      (isB i = false → (sgn i = true → φ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → (3 / 4) ≤ φ_exit i)) ∧
      (isB i = true → (sgn i = true → θ_exit i ≤ -(3 / 4)) ∧ (sgn i = false → -(1 / 2) ≤ θ_exit i ∧ (3 / 4) ≤ |φ_exit i|)))
    (z_p : Bool × S2BPuncIdx Sel → ClosedD2)
    (r_u_req ρ_cap R_hi_cap R_v_cap r_turn_cap : Bool × S2BPuncIdx Sel → ℝ)
    (hru0 : ∀ i, 0 < r_u_req i)
    (hru_in_wide : ∀ i, let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      Metric.closedBall (z_p i).1 (r_u_req i) ⊆ Metric.closedBall (own.x₀ k).1 ((3 / 16 : ℝ) * own.δ₀ k))
    (hru_clear : ∀ i, ∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i),
      let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      r_x0 i < ‖u - (own.x₀ k).1‖ ∧ ∀ a : Fin (n_ex i), r_ex i a < ‖u - u_ex i a‖)
    (hρcap : ∀ i, 0 < ρ_cap i) (hRhicap : ∀ i, 1 < R_hi_cap i) (hRvcap : ∀ i, 1 < R_v_cap i) (hrturn0 : ∀ i, 0 < r_turn_cap i)
    (W_room : Bool × S2BPuncIdx Sel → Set M) (hW_open : ∀ i, IsOpen (W_room i))
    (hW_retBase : ∀ i, S1.B.swarmRetainedBase S1.ρ (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1 ⊆ W_room i)
    (hW_torOpen : ∀ i, swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1) ⊆ W_room i)
    (Z_user : Bool × S2BPuncIdx Sel → Set M) (hZuser_cl : ∀ i, IsClosed (Z_user i))
    (hZuser_retAvoid : ∀ i, ∀ Φ_w : SmoothEucDiffeo 4,
      let k := (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1).1
      (∀ z : Euc4, euc4SndCLM (Φ_w.toEquiv z) = euc4SndCLM z) →
      (∀ u v : Euc 2, ¬ (u ∈ Metric.ball (own.x₀ k).1 ((15 / 4 : ℝ) * own.δ₀ k) ∧ ‖v‖ < 7 / 4) →
        Φ_w.toEquiv (euc2ProdToEuc4 (u, v)) = euc2ProdToEuc4 (u, v)) →
      (∀ u v : Euc 2, u ∈ Metric.closedBall (own.x₀ k).1 ((3 / 16 : ℝ) * own.δ₀ k) → ‖v‖ ≤ 3 / 2 →
        (S1.B.base k).F (S1.ρ k) (Φ_w.toEquiv (euc2ProdToEuc4 (u, v))) =
          swP1Wire03C0WhitneyStraightMap own k (euc2ProdToEuc4 (u, (S1.ρ k).1 • v))) →
      Disjoint (swP1Wire03C0RetHalfAvoid Φ_w S1 k (Fin.cons (own.x₀ k).1 (u_ex i)) (Fin.cons (r_x0 i) (r_ex i))) (Z_user i))
    (hZuser_torOpen : ∀ i, Disjoint (swP1Wire03BOpenTor S1 (s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1)) (Z_user i))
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
        (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ Z_adapt i) :
    let J := Bool × S2BPuncIdx Sel
    let torOf (i : J) : SwarmV5.SwarmStage1ParPunctureIdx S1 := s2bParBranchTorusIdx (Sel.partner i.2.1 i.2.2).1
    let TopAll : Set M := ⋃ j : J, Set.range (CA_ext j).disc.framing ∪ Set.range (CB_ext j).disc.framing
    let D_thin_all : Set M := ⋃ j : J, (((R j.1).torus j.2).torusMap ∘ torusNormalScale (1 / 2)) '' modelPuncturedTorus4D
    let NeckSlabAll : Set M := ⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m
    let Z_canon (i : J) : Set M :=
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪
        TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ NeckSlabAll ∪ Z_user i
    ∃ (A_full : J → Cdx25B2RegularAnnulus M) (b_pole : J → Bool)
      (R_v δ_eff q_eff ρ_eff R_hi δ_ceil : J → ℝ) (V_ent : J → Set M),
      Pairwise (Disjoint on fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      LocallyFinite (fun i : J => (A_full i).F '' cdx25B_annulus) ∧
      ∀ i : J,
        let t := torOf i
        let W_str : Euc4 → M := swP1Wire03C0WhitneyStraightMap own t.1
        let a_start : Euc 2 := WithLp.toLp 2 ![θ_exit i, φ_exit i]
        let s_dir : ℝ := if sgn i then 1 else -1
        let exitAng : ℝ := if isB i then θ_exit i else φ_exit i
        1 < R_v i - δ_eff i ∧ R_v i + 2 * δ_eff i < min (9 / 8) (R_v_cap i) ∧ 0 < δ_eff i ∧ 0 < q_eff i ∧
        0 < ρ_eff i ∧ ρ_eff i ≤ min (r_u_req i) (ρ_cap i) ∧ 1 < R_hi i ∧ R_hi i < min (9 / 8) (R_hi_cap i) ∧ 0 < δ_ceil i ∧
        IsOpen (V_ent i) ∧ (A_full i).F '' cdx25B_annulus ⊆ V_ent i ∧ V_ent i ⊆ W_room i ∧
        (∀ j : J, j ≠ i → Disjoint (V_ent i) ((A_full j).F '' cdx25B_annulus)) ∧
        Disjoint (V_ent i) (Z_canon i) ∧
        (∀ q : attachingRegion, (A_full i).F (handleToEuc4 q.1) = (S1.t t.1).torusMap t.2.1
          (if isB i then torusThickMap (rotAngle2D (θ_exit i) torusBaseE0)
              (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (φ_exit i) torusBaseE0)) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1)
            else torusThickMap (rotAngle2D (q_eff i * q.1.2.1 0) (rotAngle2D (θ_exit i) torusBaseE0))
              (rotAngle2D (φ_exit i) torusBaseE0) ((R_v i + δ_eff i * q.1.2.1 1) • q.1.1.1))) ∧
        (∀ q : attachingRegion, (A_full i).F (euc2ProdToEuc4 ((3 / 2 : ℝ) • q.1.1.1, q.1.2.1)) =
          W_str (euc2ProdToEuc4 ((z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1),
            ((S1.ρ t.1).1 * R_hi i) • q.1.1.1))) ∧
        Disjoint ((A_full i).F '' cdx25B_annulus) (Z_canon i) ∧
        (∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i), ∀ v : Euc 2, R_hi i < ‖v‖ → ‖v‖ ≤ R_hi i + δ_ceil i →
          W_str (euc2ProdToEuc4 (u, (S1.ρ t.1).1 • v)) ∉ (A_full i).F '' cdx25B_annulus) ∧
        (∀ a v : Euc 2, |a 0| < Real.pi → |a 1| < Real.pi →
          (1 / 16 : ℝ) ≤ ‖rotAngle2D (a 0) torusBaseE0 - torusBaseE0‖ ^ 2 +
            ‖rotAngle2D (a 1) torusBaseE0 - torusBaseE0‖ ^ 2 → 1 < ‖v‖ →
          (‖v‖ < R_v i - δ_eff i → (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i → s_dir * ((if isB i then a 0 else a 1) - exitAng) < 0 →
            (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))) ∉ (A_full i).F '' cdx25B_annulus) ∧
          (‖v‖ < R_v i + 2 * δ_eff i → s_dir * ((if isB i then a 0 else a 1) - exitAng) ≤ 0 →
            ∀ z ∈ cdx25B_annulus, 1 < ‖(euc4ToEuc2Prod z).1‖ →
              (A_full i).F z ≠ (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v))))) ∧
        (∀ z ∈ cdx25B_annulus, (A_full i).F z ∉ Z_adapt i ∨
          ∃ a v : Euc 2, ‖a - a_start‖ < r_turn_cap i ∧ R_v i - δ_eff i ≤ ‖v‖ ∧ ‖v‖ < R_v_cap i ∧
            0 ≤ s_dir * ((if isB i then a 0 else a 1) - exitAng) ∧
            (1 < ‖(euc4ToEuc2Prod z).1‖ → 0 < s_dir * ((if isB i then a 0 else a 1) - exitAng)) ∧
            (A_full i).F z = (S1.t t.1).torusMap t.2.1 (sub24Prot_torAngleChart (euc2ProdToEuc4 (a, v)))) := by
  classical
  intro J torOf TopAll D_thin_all NeckSlabAll Z_canon
  choose Φ_wide ε_max hεmax0 _ hΦw_snd hΦw_out _ hΦw_Wstr hΦw_str using
    fun k : Qv.Q.S.κ => swP1Wire03C0_exists_wideStraightenedBaseChart (S1 := S1) own hOwn k
  have hufix_half (k : Qv.Q.S.κ) : ‖(own.x₀ k).1‖ + (15 / 4 : ℝ) * own.δ₀ k < 1 / 2 := by
    have hb := own.hx₀_band k; have hlt := Qv.Q.bandStart_lt_half k; have hδ := own.hδ₀_pos k; linarith
  have hufix_punc (k : Qv.Q.S.κ) (m : Fin (S1.C k).g) :
      (S1.δ k).1 m + (15 / 4 : ℝ) * own.δ₀ k < ‖(own.x₀ k).1 - (S1.C k).u m‖ := by
    linarith [own.hx₀_punc k m, ((S1.δ k).2 m).2, own.hδ₀_pos k]
  let u_av (i : J) : Fin (n_ex i + 1) → Euc 2 := Fin.cons (own.x₀ (torOf i).1).1 (u_ex i)
  let r_av (i : J) : Fin (n_ex i + 1) → ℝ := Fin.cons (r_x0 i) (r_ex i)
  have hrav0 (i : J) : ∀ a, 0 < r_av i a := Fin.cases (hrx0_pos i) (hrex_pos i)
  have huav_half (i : J) : ∀ a, ‖u_av i a‖ + r_av i a < 1 / 2 :=
    Fin.cases (by dsimp only [u_av, r_av]; simp only [Fin.cons_zero]; linarith [hufix_half (torOf i).1, hrx0_le i, own.hδ₀_pos (torOf i).1])
      (fun a => by dsimp only [u_av, r_av]; simp only [Fin.cons_succ]; exact huex_half i a)
  have huav_pw (i : J) : Pairwise fun a b : Fin (n_ex i + 1) => r_av i a + r_av i b < ‖u_av i a - u_av i b‖ := by
    intro a b; revert b
    refine Fin.cases ?_ (fun p => ?_) a
    · refine Fin.cases (fun h => absurd rfl h) (fun q _ => ?_)
      simpa [u_av, r_av] using huex_x0 i q
    · refine Fin.cases (fun _ => ?_) (fun q hab => ?_)
      · simp only [u_av, r_av, Fin.cons_zero, Fin.cons_succ]; rw [norm_sub_rev]; linarith [huex_x0 i p]
      · simpa [u_av, r_av] using huex_pw i (fun h => hab (congrArg Fin.succ h))
  have huav_punc (i : J) (m : Fin (S1.C (torOf i).1).g) : ∀ a, (S1.δ (torOf i).1).1 m + r_av i a < ‖(S1.C (torOf i).1).u m - u_av i a‖ :=
    Fin.cases (by simp only [u_av, r_av, Fin.cons_zero]; rw [norm_sub_rev]; linarith [hufix_punc (torOf i).1 m, hrx0_le i, own.hδ₀_pos (torOf i).1])
      (fun a => by simpa [u_av, r_av] using huex_punc i m a)
  have hru_ret (i : J) : ∀ u ∈ Metric.closedBall (z_p i).1 (r_u_req i),
      ‖u‖ < 1 / 2 ∧ (∀ m : Fin (S1.C (torOf i).1).g, (S1.δ (torOf i).1).1 m < ‖u - (S1.C (torOf i).1).u m‖) ∧
        (∀ a : Fin (n_ex i + 1), r_av i a < ‖u - u_av i a‖) := fun u hu => by
    have hw : ‖u - (own.x₀ (torOf i).1).1‖ ≤ (3 / 16 : ℝ) * own.δ₀ (torOf i).1 := by
      simpa [Metric.mem_closedBall, dist_eq_norm] using hru_in_wide i hu
    have hδ0 := own.hδ₀_pos (torOf i).1
    refine ⟨?_, fun m => ?_, Fin.cases (by simpa [u_av, r_av] using (hru_clear i u hu).1) (fun a => by simpa [u_av, r_av] using (hru_clear i u hu).2 a)⟩
    · have ht := norm_add_le (u - (own.x₀ (torOf i).1).1) (own.x₀ (torOf i).1).1; rw [sub_add_cancel] at ht
      linarith [hufix_half (torOf i).1]
    · have ht := norm_add_le ((own.x₀ (torOf i).1).1 - u) (u - (S1.C (torOf i).1).u m)
      rw [sub_add_sub_cancel, norm_sub_rev (own.x₀ (torOf i).1).1 u] at ht
      linarith [hufix_punc (torOf i).1 m]
  obtain ⟨hTop_cl, hTop_disj⟩ := swV3BSub32_04B_topAll_isClosed_and_clear h04A
  have hTop_S1 (k : Qv.Q.S.κ) : Disjoint (S1.T k).stage.toThickened.thickening TopAll :=
    (hTop_disj.mono_right (subset_union_left.trans'
      ((Set.subset_iUnion (fun m => (S1.T m).stage.toThickened.thickening) k).trans (subset_union_left.trans subset_union_left)))).symm
  obtain ⟨hDthin_cl, hDthin_S1⟩ := swP1Wire03C_thinDonor_isClosed_and_S1 h04A
  have hCres_cl : IsClosed (extra05E_crescentUnion Qv) := extra05E_crescentUnion_isClosed Qv hLift hFull
  have hCr_sub : extra05E_crescentUnion Qv ⊆ (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    subset_union_right.trans subset_union_left
  have hCar : oc.toF3S2.clean.carrierUnion ⊆ (oc.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) ∪ Z_res :=
    (subset_union_left.trans subset_union_left).trans subset_union_left
  have hNeck_cl : IsClosed NeckSlabAll :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hNeck_retAvoid (i : J) :
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) NeckSlabAll :=
    swP1Wire03C0_wideStraight_retHalfAvoid_clear_allNeckSlab probe
      (v0Stage1ClearV3_mono_Z subset_union_left h04A.hClear.1) own (torOf i).1 (Φ_wide (torOf i).1) (u_av i) (r_av i)
      (hεmax0 (torOf i).1) ⟨0, by simp [u_av], by simp [r_av]; exact hrx0_pos i⟩
      (hΦw_snd (torOf i).1) (hΦw_out (torOf i).1) (hΦw_str (torOf i).1)
  have hNeck_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint (swP1Wire03BOpenTor S1 t) NeckSlabAll :=
    (disjoint_iUnion_right.mpr fun m => (sep.hM1_clear_stage1Tor m t.1 t.2.1).mono_right fun _ hy =>
      Or.inr (by rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv m (sep.M_B1 m) (sep.validMB1.hCollar m)]; exact Or.inl hy)).mono_left
      (image_mono sdiff_subset)
  have hRetAv_sub_retBase (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆
        S1.B.swarmRetainedBase S1.ρ (torOf i).1 :=
    swP1Wire03C3_retHalfAvoid_subset_retBase _ S1 _ _ _ _ (hufix_half _) (hufix_punc _) (hΦw_snd _) (hΦw_out _)
  have hCres_retAv (i : J) :
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) (extra05E_crescentUnion Qv) :=
    ((h04A.hClear.1.1.2.2.2.2.1 (torOf i).1).mono_right hCr_sub).mono_left (hRetAv_sub_retBase i)
  have hCres_tor (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      Disjoint (swP1Wire03BOpenTor S1 t) (extra05E_crescentUnion Qv) :=
    (s2b_stage1ParTorus_clear_crescent Qv hLift hFull.cornerChart_imgBall_pairwise_disjoint
      hCr_sub h04A.hClear.1.1 t.2.2).mono_left (image_mono sdiff_subset)
  let Z_ind (i : J) : Set M := TopAll ∪ D_thin_all ∪ extra05E_crescentUnion Qv ∪ NeckSlabAll ∪ Z_user i
  have hZind_cl (i : J) : IsClosed (Z_ind i) := (((hTop_cl.union hDthin_cl).union hCres_cl).union hNeck_cl).union (hZuser_cl i)
  have hRetAv_sub_S1 (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆
        (S1.T (torOf i).1).stage.toThickened.thickening :=
    (hRetAv_sub_retBase i).trans (by rw [S1.stage1_thickening_eq]; exact subset_union_left)
  have hOpenTor_sub_S1 (t : SwarmV5.SwarmStage1ParPunctureIdx S1) :
      swP1Wire03BOpenTor S1 t ⊆ (S1.T t.1).stage.toThickened.thickening :=
    fun _ hy => S1.stage1_thickening_eq t.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, image_mono sdiff_subset hy⟩)
  have hZind_retAv (i : J) :
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) (Z_ind i) :=
    (((((hTop_S1 (torOf i).1).mono_left (hRetAv_sub_S1 i)).union_right
      ((hDthin_S1 (torOf i).1).mono_left (hRetAv_sub_S1 i))).union_right
        (hCres_retAv i)).union_right (hNeck_retAvoid i)).union_right
      (hZuser_retAvoid i (Φ_wide (torOf i).1) (hΦw_snd _) (hΦw_out _) (hΦw_Wstr _))
  have hZind_torOpen (i : J) : Disjoint (swP1Wire03BOpenTor S1 (torOf i)) (Z_ind i) :=
    (((((hTop_S1 (torOf i).1).mono_left (hOpenTor_sub_S1 (torOf i))).union_right
      ((hDthin_S1 (torOf i).1).mono_left (hOpenTor_sub_S1 (torOf i)))).union_right
        (hCres_tor (torOf i))).union_right (hNeck_tor (torOf i))).union_right (hZuser_torOpen i)
  have hW_retAv (i : J) :
      swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i) ⊆ W_room i :=
    (hRetAv_sub_retBase i).trans (hW_retBase i)
  have hZadapt_retAv (i : J) :
      Disjoint (swP1Wire03C0RetHalfAvoid (Φ_wide (torOf i).1) S1 (torOf i).1 (u_av i) (r_av i)) (Z_adapt i) :=
    (hZadapt_retBase i).mono_left (hRetAv_sub_retBase i)
  obtain ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, δ_ceil, ε_hi_cut, V_ent, hPw, hLf, hEach⟩ :=
    swP1Wire03C3_simultaneous_exitRim_to_pole_tubes (sep := sep) Sel hFull hCar h04A.hClear h04A.hHalf
      Φ_wide (fun k => (own.x₀ k).1) (fun k => (15 / 4 : ℝ) * own.δ₀ k) hufix_half hufix_punc hΦw_snd hΦw_out
      (fun i => n_ex i + 1) u_av r_av hrav0 huav_half huav_pw huav_punc
      isB sgn flipW θ_exit φ_exit hθ_lo hθ_hi hφ_lt hNoBack z_p r_u_req ρ_cap R_hi_cap R_v_cap r_turn_cap
      hru0 hru_ret hρcap hRhicap hRvcap hrturn0 W_room hW_open hW_retAv hW_torOpen
      Z_ind hZind_cl hZind_retAv (fun i a _ ha0 ha1 hq v hv => swP1Wire03C2_corridor_of_torOpen S1 (torOf i).1 (torOf i).2.1 (hZind_torOpen i) a v ha0 ha1 hq hv)
      (fun _ _ => ∅) (fun _ _ _ => isClosed_empty) (fun _ _ _ => disjoint_empty _) (fun _ _ _ => disjoint_empty _)
      Z_adapt hZadapt_cl hZadapt_retAv hZadapt_torFar
  let δ_ceil' (i : J) : ℝ := min (δ_ceil i) (3 / 2 - R_hi i)
  refine ⟨A_full, b_pole, R_v, δ_eff, q_eff, ρ_eff, R_hi, δ_ceil', V_ent, hPw, hLf, fun i => ?_⟩
  rcases hEach i with ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, _, _, _, hVo, hSubV, hVW, hVoth, hVdisj, hIn, hOut, hDisj, hCeil, hW3, hAd⟩
  have hRhi_lt98 : R_hi i < 9 / 8 := (lt_min_iff.mp h8).1
  have hδc'0 : 0 < δ_ceil' i := lt_min h9 (by linarith)
  have hCanon_sub : Z_canon i ⊆
      (⋃ m : Qv.Q.S.κ, (S1.T m).stage.toThickened.thickening) ∪ stage3WhitneyObstacle P Qv.Q.S.F' ∪
        (⋃ m : Qv.Q.S.κ, Set.range (sep.M_A1 m).disc.core ∪ Set.range (sep.M_B1 m).disc.core) ∪
        v6StepDKbB Qv ∪ s2bLocalFillGropeUnion S1 ∪
        (⋃ m : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar m).collarMap) ∪ Z_ind i := by
    intro y hbad
    rcases hbad with ((((((((((hS1 | hWh) | hM1) | hKbB) | hLoc) | hCol) | hTop) | hD) | hCr) | hNk) | hZu)
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hS1)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hWh)))))
    · exact Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hM1))))
    · exact Or.inl (Or.inl (Or.inl (Or.inr hKbB)))
    · exact Or.inl (Or.inl (Or.inr hLoc))
    · exact Or.inl (Or.inr hCol)
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inl hTop))))
    · exact Or.inr (Or.inl (Or.inl (Or.inl (Or.inr hD))))
    · exact Or.inr (Or.inl (Or.inl (Or.inr hCr)))
    · exact Or.inr (Or.inl (Or.inr hNk))
    · exact Or.inr (Or.inr hZu)
  refine ⟨h1, h2, h3, h4, h5, h6, h7, h8, hδc'0, hVo, hSubV, hVW, hVoth, hVdisj.mono_right hCanon_sub, hIn,
    fun q => ?_, hDisj.mono_right hCanon_sub, fun u hu v hv1 hv2 => ?_, hW3, hAd⟩
  · rw [hOut q]; dsimp only [Function.comp_apply]
    have hu_wide : (z_p i).1 + ρ_eff i • tgReflY2D (flipW i) (tgReflX2D (b_pole i) q.1.2.1) ∈
        Metric.closedBall (own.x₀ (torOf i).1).1 ((3 / 16 : ℝ) * own.δ₀ (torOf i).1) := hru_in_wide i (by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg h5.le,
        tgReflY2D_norm, tgReflX2D_norm]
      exact (mul_le_of_le_one_right h5.le (mem_closedBall_zero_iff.mp q.1.2.2)).trans (h6.trans (min_le_left _ _)))
    have hv_32 : ‖R_hi i • q.1.1.1‖ ≤ 3 / 2 := by
      rw [norm_smul, Real.norm_of_nonneg (by linarith), mem_sphere_zero_iff_norm.mp q.2, mul_one]; linarith
    rw [hΦw_Wstr (torOf i).1 _ _ hu_wide hv_32, smul_smul]
  · have hv_32 : ‖v‖ ≤ 3 / 2 := by have : δ_ceil' i ≤ 3 / 2 - R_hi i := min_le_right _ _; linarith
    rw [← hΦw_Wstr (torOf i).1 u v (hru_in_wide i hu) hv_32]
    exact hCeil u hu v hv1 (hv2.trans (by have : δ_ceil' i ≤ δ_ceil i := min_le_left _ _; linarith))

end PoleCeilingExport03C

#print axioms swP1Wire03C_thinDonor_isClosed_and_S1
#print axioms swP1Wire03C_lowBand_Khi_props
#print axioms swP1Wire03C_canonical04A_wideStraight_exitRim_to_pole_tubes

end Poincare4DModern.Core
