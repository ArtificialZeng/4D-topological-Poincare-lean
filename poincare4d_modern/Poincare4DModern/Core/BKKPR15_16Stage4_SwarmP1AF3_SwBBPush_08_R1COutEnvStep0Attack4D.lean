/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_SwFinal_99B_ChainDAGToHP1Av34D

/-!
# R1-C Attack Audit: `SwFinal_OutEnv`, `SwFinal_99A`, & Pre-Freeze `SwFinal_99B` (`SwBBPush_08`)
(`BKKPR15_16Stage4_SwarmP1AF3_SwBBPush_08_R1COutEnvStep0Attack4D`)

Machine-checked formal refutations and obstructions for `CLAUDE-CMD-40/41` R1-C (`#530` #2, `#537` #4):
1. `swBBPush08_step0_emptySet_loophole`: `SwFinal99AZOutEnvClear sep G ∅` holds unconditionally
   (vacuous empty-set loophole in `SwFinal_99A`'s `hStep0`).
2. `swBBPush08_step3_unsatisfiable_at_empty_ZoutEnv`: whenever `i : Bool × S2BPuncIdx Sel` exists,
   `SwFinal99AStep3OutAndCrossPack ... ∅ ...` is false.
3. `swBBPush08_outEnv_retCyl_hits_stage1`: `swFinalOutEnv_retCyl Qv l x₀ r_u ρ_v` meets
   `(S1.T l).stage.toThickened.thickening` at `Qv.Q.q l`.
4. `swBBPush08_outEnv_thinBox_hits_stage1`: `H_don '' {‖w.1‖ ≤ 1/4 ∧ ‖w.2‖ ≤ d_thin}` meets
   `(S1.T l).stage.toThickened.thickening` at the donor pole `H_don 0`.
5. `swBBPush08_outEnv_refutes_step0_hStage1`: for any `Z_out_env := ⋃ j, K_out_env j` matching
   `SwFinal_OutEnv`, `¬ SwFinal99AZOutEnvClear sep G Z_out_env` whenever `i` exists (fails `hStage1`).
6. `swBBPush08_closure_of_openPoleCollar_hits_stage1`: any closed `Z : Set M` containing the
   open-floor pole rays `R ∈ (1, 1 + ε)` at `swFinal03_z_p R i` meets `(S1.T l)` at `R = 1`.
7. `swBBPush08_99B_step0Env_nonempty`: confirms `SwFinal99BStep0Env` closes the `Z_out_env = ∅`
   loophole whenever `i : Bool × S2BPuncIdx Sel` exists.
8. `swBBPush08_99B_qvGraphClamp_zeroPhiCut_loophole`: pre-freeze degeneracy loophole in `SwFinal_99B`
   (`#555`) — `SwFinal99BQvGraphClamp` imposes only norm upper bounds on `φ_cut` with zero equation
   linking `φ_cut` to `SwP1MidJ_02D` / donor tori, so `φ_cut := fun _ _ _ => 0` satisfies
   `SwFinal99BQvGraphClamp` unconditionally from any witness.
9. `swBBPush08_99B_step1_unsatisfiable_of_zeroPuncPartner`: pre-freeze blocker in `SwFinal_99B`
   (`#555`) — `SwFinal99BStep1InstAPack` is unconditionally `False` whenever ANY crossing
   `p : S2BPuncIdx Sel` has a zero-puncture partner (`Sel.P (Sel.partner p.1 p.2).1 = ∅`),
   because `hDock_A4` simultaneously forces `Φ_sub p '' Usub` to be disjoint from `swFinalZeroCores G Sel`
   and evaluates `Φ_sub p` inside `Usub` to `(extra05E_sub25_parBdry y).map q_p ∈ swFinalZeroCores G Sel`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
set_option maxHeartbeats 1200000
set_option maxRecDepth 4096

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section R1CAttack

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type} {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Attack 1 (Empty-Set Loophole in `hStep0`)**:
`SwFinal99AZOutEnvClear sep G ∅` holds unconditionally because `SwFinal99AZOutEnvClear` carries no
non-emptiness or lower-bound constraint on `Z_out_env`. -/
theorem swBBPush08_step0_emptySet_loophole
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) :
    SwFinal99AZOutEnvClear sep G (∅ : Set M) :=
  { hClosed := isClosed_empty
    hAllCores := empty_disjoint _
    hStage1 := fun _ => empty_disjoint _
    hParBdry := fun _ => empty_disjoint _
    hStage1Tori := fun _ _ => empty_disjoint _ }

/-- **Attack 2 (`hStep3` Unsatisfiable at `Z_out_env = ∅`)**:
Whenever a puncture index `i : Bool × S2BPuncIdx Sel` exists, `SwFinal99AStep3OutAndCrossPack` at
`Z_out_env = ∅` is false (`swFinalCrossABOutUnion A_out` is nonempty, contradicting `⊆ ∅`).
Hence `hStep3` in `SwFinal_99A`, which universally quantifies over arbitrary `Z_out_env : Set M`,
is unsatisfiable on any instance with a puncture (even if restricted to `SwFinal99AZOutEnvClear`). -/
theorem swBBPush08_step3_unsatisfiable_at_empty_ZoutEnv
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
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
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {b_q b_w : Bool × S2BPuncIdx Sel → Bool}
    {A_in A_out : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (i : Bool × S2BPuncIdx Sel) :
    ¬ SwFinal99AStep3OutAndCrossPack sep Sel R CA_ext CB_ext (∅ : Set M) C u δ b_q b_w A_in A_out := by
  intro h3
  have hmem_ann : handleToEuc4 extra05E_baseAttPt.1 ∈ cdx25B_annulus := by
    refine ⟨?_, ?_, ?_⟩
    · rw [show (euc4ToEuc2Prod (handleToEuc4 extra05E_baseAttPt.1)).1 = extra05E_baseAttPt.1.1.1 from
        by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
        mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2]
    · rw [show (euc4ToEuc2Prod (handleToEuc4 extra05E_baseAttPt.1)).1 = extra05E_baseAttPt.1.1.1 from
        by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4],
        mem_sphere_zero_iff_norm.mp extra05E_baseAttPt.2]
      norm_num
    · rw [show (euc4ToEuc2Prod (handleToEuc4 extra05E_baseAttPt.1)).2 = extra05E_baseAttPt.1.2.1 from
        by simp [handleToEuc4, euc4ToEuc2Prod_euc2ProdToEuc4]]
      exact mem_closedBall_zero_iff.mp extra05E_baseAttPt.1.2.2
  have hmem_out : (A_out i).F (handleToEuc4 extra05E_baseAttPt.1) ∈ swFinalCrossABOutUnion A_out :=
    Set.mem_iUnion.mpr ⟨i, handleToEuc4 extra05E_baseAttPt.1, hmem_ann, rfl⟩
  exact h3.hOut_sub_Zenv hmem_out

/-- **Attack 3a (`K_ret` Hits `(S1.T l).stage.toThickened.thickening` at `Qv.Q.q l`)**:
For any `x₀ : ClosedD2` in the retained base of `l` with `(Qv.Q.S.whitney l).core x₀ = Qv.Q.q l`
and `0 ≤ r_u`, `0 ≤ ρ_v`, `Qv.Q.q l` lies in BOTH `swFinalOutEnv_retCyl Qv l x₀ r_u ρ_v` AND
`(S1.T l).stage.toThickened.thickening`. -/
theorem swBBPush08_outEnv_retCyl_hits_stage1
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift) (l : Qv.Q.S.κ)
    (x₀ : ClosedD2) (hx₀_q : (Qv.Q.S.whitney l).core x₀ = Qv.Q.q l)
    (hx₀_a : ‖(x₀ : Euc 2)‖ ≤ S1.B.a l)
    (hx₀_ret : ∀ m : Fin (S1.C l).g, (S1.δ l).1 m ≤ ‖(x₀ : Euc 2) - (S1.C l).u m‖)
    {r_u ρ_v : ℝ} (hru0 : 0 ≤ r_u) (hρv0 : 0 ≤ ρ_v) :
    Qv.Q.q l ∈ swFinalOutEnv_retCyl Qv l x₀ r_u ρ_v ∧
    Qv.Q.q l ∈ (S1.T l).stage.toThickened.thickening := by
  constructor
  · refine ⟨euc2ProdToEuc4 (x₀.1, 0), ?_, ?_⟩
    · change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x₀.1, 0))).1 - x₀.1‖ ≤ r_u ∧
        ‖(euc4ToEuc2Prod (euc2ProdToEuc4 (x₀.1, 0))).2‖ ≤ ρ_v
      simp only [euc4ToEuc2Prod_euc2ProdToEuc4, sub_self, norm_zero]
      exact ⟨hru0, hρv0⟩
    · rw [← hx₀_q]
      exact (Qv.Q.S.whitney l).extMap_eq (x₀, ⟨0, mem_closedBall_self zero_le_one⟩)
  · rw [← hx₀_q]
    exact swFinalGroupD_pole_mem_stage1 S1 l x₀ hx₀_a hx₀_ret

/-- **Attack 3b (`K_thin_box` Hits `(S1.T l).stage.toThickened.thickening` at Donor Pole `H_don 0`)**:
Even without `swFinalOutEnv_retCyl`, the donor puncture box
`H_don '' {w | ‖w.1‖ ≤ 1/4 ∧ ‖w.2‖ ≤ d_thin}` (`0 ≤ d_thin`) contains the donor pole `H_don 0`,
which unconditionally lies in `(S1.T l).stage.toThickened.thickening` (`l = partnerBase i.2`). -/
theorem swBBPush08_outEnv_thinBox_hits_stage1
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (R : Bool → CdxAstraV3BDonorFamily Sel)
    (i : Bool × S2BPuncIdx Sel) {d_thin : ℝ} (hd0 : 0 ≤ d_thin) :
    let l := cdxAstra25_partnerBase Sel i.2
    let H_don := (((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap
    H_don 0 ∈ H_don '' {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin} ∧
    H_don 0 ∈ (S1.T l).stage.toThickened.thickening := by
  intro l H_don
  have h0_eq : euc4ToEuc2Prod (0 : Euc4) = ((0 : Euc 2), (0 : Euc 2)) := by
    rw [show (0 : Euc4) = euc2ProdToEuc4 (0, 0) from by ext k; fin_cases k <;> rfl,
      euc4ToEuc2Prod_euc2ProdToEuc4]
  have h0_mem : (0 : Euc4) ∈ {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin} := by
    change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod (0 : Euc4)).2‖ ≤ d_thin
    rw [h0_eq]; simp only [norm_zero]; exact ⟨by norm_num, hd0⟩
  have hH0_eq : H_don 0 = ((R i.1).torus i.2).torusMap (torusChordMap 0) := by
    change ((R i.1).torus i.2).torusMap (torusNormalScale (1 / 2) (torusChordMap 0)) = _
    congr 1
    have h0_le : |(0 : Euc 2) 0| ≤ 2 := by simp
    have h1_le : |(0 : Euc 2) 1| ≤ 2 := by simp
    have hv0 : ‖(0 : Euc 2)‖ ≤ 1 := by simp
    unfold torusChordMap
    rw [h0_eq, torusNormalScale_torusThickMap (norm_chordS1 h0_le) (norm_chordS1 h1_le) hv0, smul_zero]
  obtain ⟨_, _, hz_a, hhit, hstrict⟩ := swFinal03_z_p_props R i
  refine ⟨⟨0, h0_mem, rfl⟩, ?_⟩
  rw [hH0_eq, ← hhit]
  exact swFinalGroupD_pole_mem_stage1 S1 l (swFinal03_z_p R i) hz_a.le (fun m => (hstrict m).le)

/-- **Attack 4 (`SwFinal_OutEnv` Formally Refutes `SwFinal99AZOutEnvClear.hStage1`)**:
For ANY `K_out_env` matching `SwFinal_OutEnv.swFinalOutEnv_staticEnvelope_exists` (containing the
donor puncture box `H_don '' {‖w.1‖ ≤ 1/4 ∧ ‖w.2‖ ≤ d_thin i}` with `0 ≤ d_thin i`), whenever
`i : Bool × S2BPuncIdx Sel` exists, `Z_out_env := ⋃ j, K_out_env j` intersects
`(S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening` and therefore
`¬ SwFinal99AZOutEnvClear sep G Z_out_env`! -/
theorem swBBPush08_outEnv_refutes_step0_hStage1
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (R : Bool → CdxAstraV3BDonorFamily Sel)
    {d_thin : Bool × S2BPuncIdx Sel → ℝ} {K_out_env : Bool × S2BPuncIdx Sel → Set M}
    (i : Bool × S2BPuncIdx Sel) (hd0 : 0 ≤ d_thin i)
    (hSub : ((((R i.1).torus i.2).torusMap ∘ torusNormalScale (1 / 2)) ∘ torusChordMap) ''
      {w : Euc4 | ‖(euc4ToEuc2Prod w).1‖ ≤ 1 / 4 ∧ ‖(euc4ToEuc2Prod w).2‖ ≤ d_thin i} ⊆ K_out_env i) :
    ¬ Disjoint (⋃ j : Bool × S2BPuncIdx Sel, K_out_env j)
        (S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening ∧
    ¬ SwFinal99AZOutEnvClear sep G (⋃ j : Bool × S2BPuncIdx Sel, K_out_env j) := by
  obtain ⟨hInBox, hInS1⟩ := swBBPush08_outEnv_thinBox_hits_stage1 R i hd0
  have hNotDisj : ¬ Disjoint (⋃ j : Bool × S2BPuncIdx Sel, K_out_env j)
      (S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening := fun hDisj =>
    Set.disjoint_left.mp hDisj (Set.mem_iUnion.mpr ⟨i, hSub hInBox⟩) hInS1
  exact ⟨hNotDisj, fun hEnv => hNotDisj (hEnv.hStage1 (cdxAstra25_partnerBase Sel i.2))⟩

/-- **Attack 5 (Closure Obstruction on Any Open-Floor Static Pole-Collar Envelope)**:
Even if `K_ret` and `K_thin_box` are both removed/hollowed, ANY closed `Z : Set M` containing the
open-floor pole ray `{(S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((swFinal03_z_p R i).1, R • e₀)) | 1 < R ∧ R < 1 + ε}`
(`ε > 0`) contains its `R → 1⁺` limit in `S1.B.swarmRetainedBase S1.ρ l ⊆ (S1.T l).stage.toThickened.thickening`,
refuting `SwFinal99AZOutEnvClear sep G Z`! -/
theorem swBBPush08_closure_of_openPoleCollar_hits_stage1
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} (R : Bool → CdxAstraV3BDonorFamily Sel)
    (i : Bool × S2BPuncIdx Sel) {ε : ℝ} (hε0 : 0 < ε) {Z : Set M}
    (hZ_cl : IsClosed Z)
    (hRay : ∀ t : ℝ, 1 < t → t < 1 + ε →
      let l := cdxAstra25_partnerBase Sel i.2
      (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 ((swFinal03_z_p R i).1, t • extra05E_baseAttPt.1.1.1)) ∈ Z) :
    ¬ Disjoint Z (S1.T (cdxAstra25_partnerBase Sel i.2)).stage.toThickened.thickening ∧
    ¬ SwFinal99AZOutEnvClear sep G Z := by
  let l := cdxAstra25_partnerBase Sel i.2
  let z_p := swFinal03_z_p R i
  let e₀ : ClosedD2 := extra05E_baseAttPt.1.1
  let ρ_l : ℝ := (S1.ρ l).1
  obtain ⟨_, _, hz_a, _, hstrict⟩ := swFinal03_z_p_props R i
  have hρ0 : 0 < ρ_l := (S1.ρ l).2.1
  let seqT : ℕ → ℝ := fun n => 1 + (ε / 2) / (n + 1 : ℝ)
  have hseqT_gt (n : ℕ) : 1 < seqT n := by
    dsimp only [seqT]; linarith [div_pos (half_pos hε0) (by positivity : (0 : ℝ) < n + 1)]
  have hseqT_lt (n : ℕ) : seqT n < 1 + ε := by
    dsimp only [seqT]
    have h1 : (ε / 2) / (n + 1 : ℝ) ≤ ε / 2 := div_le_self (half_pos hε0).le (by linarith)
    linarith
  have hseqT_lim : Tendsto seqT atTop (𝓝 (1 : ℝ)) := by
    have h1 : Tendsto (fun n : ℕ => (ε / 2) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 ((ε / 2) * 0)) :=
      tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (ε / 2)
    have h2 : Tendsto (fun n : ℕ => 1 + (ε / 2) * ((1 : ℝ) / ((n : ℝ) + 1))) atTop (𝓝 (1 + (ε / 2) * 0)) :=
      tendsto_const_nhds.add h1
    simpa [seqT, div_eq_mul_inv] using h2
  let γ : ℝ → M := fun t => (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (z_p.1, (t * ρ_l) • e₀.1))
  have hγ_cont : Continuous γ :=
    (Qv.Q.S.whitney l).contMDiff_extMap.continuous.comp <|
      euc2ProdToEuc4CLM.continuous.comp <|
        continuous_const.prodMk ((continuous_id.mul continuous_const).smul continuous_const)
  have hγ_eq (t : ℝ) : (S1.B.base l).F (S1.ρ l) (euc2ProdToEuc4 (z_p.1, t • e₀.1)) = γ t := by
    rw [sub24_08E_baseF_eq_whitneyExt_linear S1 l hz_a.le]
    dsimp only [γ, ρ_l]
    rw [smul_smul, mul_comm]
  have hγ1_Z : γ 1 ∈ Z :=
    hZ_cl.mem_of_tendsto (hγ_cont.continuousAt.tendsto.comp hseqT_lim)
      (Eventually.of_forall fun n => by
        change γ (seqT n) ∈ Z; rw [← hγ_eq]; exact hRay (seqT n) (hseqT_gt n) (hseqT_lt n))
  have hγ1_S1 : γ 1 ∈ (S1.T l).stage.toThickened.thickening := by
    rw [← hγ_eq 1, one_smul, S1.stage1_thickening_eq]
    exact Or.inl ⟨handleToEuc4 (z_p, e₀), ⟨(z_p, e₀), fun m => (hstrict m).le, rfl⟩, rfl⟩
  have hNotDisj : ¬ Disjoint Z (S1.T l).stage.toThickened.thickening :=
    fun hDisj => Set.disjoint_left.mp hDisj hγ1_Z hγ1_S1
  exact ⟨hNotDisj, fun hEnv => hNotDisj (hEnv.hStage1 l)⟩

/-! ## Section 2: Pre-Freeze Audit of Revised `SwFinal_99B` (`#555`) -/

/-- **Check 6 (`SwFinal_99B` Closes the `Z_out_env = ∅` Loophole)**:
Whenever `i : Bool × S2BPuncIdx Sel` exists, any `SwFinal99BStep0Env ... Z_out_env` forces
`Z_out_env.Nonempty` (specifically, the donor pole `H_don 0 ∈ swFinal99BDonThin R d_thin i ⊆ Z_out_env`). -/
theorem swBBPush08_99B_step0Env_nonempty
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {r_unell δ_far b_clif : Qv.Q.S.κ → ℝ}
    {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    {r_u ε_post : Qv.Q.S.κ → ℝ} {Φ_l : Qv.Q.S.κ → SmoothEucDiffeo 4}
    {d_thin r_exp ρ_cap : Bool × S2BPuncIdx Sel → ℝ}
    {K_out_slot K_out_env : Bool × S2BPuncIdx Sel → Set M} {Z_out_env : Set M}
    (i : Bool × S2BPuncIdx Sel)
    (hEnv : SwFinal99BStep0Env (sep := sep) (Sel := Sel) R CA_ext CB_ext r_unell δ_far b_clif
      x₀ δ₀ ρ_graph a_k φ_cut r_u ε_post Φ_l d_thin r_exp ρ_cap K_out_slot K_out_env Z_out_env) :
    Z_out_env.Nonempty := by
  obtain ⟨hInThin, _⟩ := swBBPush08_outEnv_thinBox_hits_stage1 R i (hEnv.hSlotParams i).1.le
  exact ⟨_, hEnv.hK_sub_Z i (by rw [hEnv.hKenv_eq i]; exact Or.inl (Or.inl (Or.inr hInThin)))⟩

/-- **Attack 7 (Pre-Freeze Loophole in `SwFinal_99B`: Unconstrained `φ_cut := 0` in `SwFinal99BQvGraphClamp`)**:
`SwFinal99BQvGraphClamp` constrains `φ_cut` solely by two norm upper bounds (`L_φ`, `L_αv`) with zero
identity linking `φ_cut` to `SwP1MidJ_02D` / `SwarmLiftedParallelTorus` / `a_k`. Consequently,
replacing `φ_cut` by `fun _ _ _ => 0` preserves `SwFinal99BQvGraphClamp` unconditionally, decoupling
`swFinal99BLowSlot ⊆ K_out_slot` from the actual donor shear consumed by `hStep3`. -/
theorem swBBPush08_99B_qvGraphClamp_zeroPhiCut_loophole
    {r_res ρ_user cut_extra α_cut r_pole R_col r_unell δ_W δ_far c_z L_φ L_αv : Qv.Q.S.κ → ℝ}
    {x₀ : Qv.Q.S.κ → ClosedD2} {δ₀ ρ_graph : Qv.Q.S.κ → ℝ}
    {a_k : Qv.Q.S.κ → Euc 2 → Euc 2} {φ_cut : Qv.Q.S.κ → ℝ → Euc 2 → Euc 2}
    (hQv : SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv x₀ δ₀ ρ_graph a_k φ_cut) :
    SwFinal99BQvGraphClamp (hLift := hLift) r_res ρ_user cut_extra α_cut r_pole R_col r_unell
      δ_W δ_far c_z L_φ L_αv x₀ δ₀ ρ_graph a_k (fun _ _ _ => 0) :=
  { hP := hQv.hP
    hS2B := hQv.hS2B
    hClamp := fun l =>
      ⟨(hQv.hClamp l).1, (hQv.hClamp l).2.1, (hQv.hClamp l).2.2.1, (hQv.hClamp l).2.2.2.1,
        fun _ _ v _ => by
          simp only [norm_zero]
          exact mul_nonneg (hQv.hP.hLφ_pos l).le (norm_nonneg v),
        fun α₁ _ α₂ _ v _ => by
          simp only [sub_self, norm_zero]
          exact mul_nonneg (mul_nonneg (hQv.hP.hLαv_pos l).le (abs_nonneg (α₁ - α₂))) (norm_nonneg v)⟩
    hcz_sep := hQv.hcz_sep
    hz_near := hQv.hz_near
    hRetBase_clear := hQv.hRetBase_clear }

/-- **Attack 8 (Pre-Freeze Blocker in `SwFinal_99B`: `SwFinal99BStep1InstAPack` Is Unconditionally `False`
on Any Zero-Puncture Partner)**:
Whenever ANY crossing `p : S2BPuncIdx Sel` has a zero-puncture partner `y := (Sel.partner p.1 p.2).1`
with `Sel.P y = ∅` (both A-partner and B-partner cases), `SwFinal99BStep1InstAPack.hDock_A4` is
self-contradictory:
- its `3/4 ≤ r_v` formula evaluates `Φ_sub p` at a point `z₀ ∈ swFinalGroupA4Usub` (`(0, 0, 1, 0)` for A;
  `(0, 57/200, 1, 0)` for B) to `(extra05E_sub25_parBdry y).map q_p = (G.C y).disc.core q_p.1.1`,
  which lies in `swFinalZeroCores G Sel`;
- its disjointness clause simultaneously asserts `Disjoint (Φ_sub p '' Usub) (... ∪ swFinalZeroCores G Sel ∪ ...)`.
Hence `¬ SwFinal99BStep1InstAPack ...` holds unconditionally with zero extra hypotheses. -/
theorem swBBPush08_99B_step1_unsatisfiable_of_zeroPuncPartner
    {oc : Sub24OutwardCaps Qv hLift}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    {sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift oc S1}
    {G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)}
    {Sel : Extra05EPunctureSelection G} {R : Bool → CdxAstraV3BDonorFamily Sel}
    {CA_ext : SwFinal99BThinCap R false} {CB_ext : SwFinal99BThinCap R true}
    {Z_out_env : Set M}
    {C : ∀ x : SwFinalGroupFPosIdx Sel, SmoothCap4D (extra05E_sub25_parBdry x.1)}
    {R_src : SwFinalGroupFPosIdx Sel → ℝ}
    {u : ∀ x, Fin (swFinalGroupF_g Sel x) → Euc 2}
    {δ ε_p : ∀ x, Fin (swFinalGroupF_g Sel x) → ℝ}
    {t_p lam c_tot scale dv_fac : S2BPuncIdx Sel → ℝ} {σ_n : S2BPuncIdx Sel → Bool}
    {Φ_sub : S2BPuncIdx Sel → Euc4 → M} {A_bend : Bool × S2BPuncIdx Sel → Cdx25B2RegularAnnulus M}
    (p : S2BPuncIdx Sel) (hy : Sel.P (Sel.partner p.1 p.2).1 = ∅) :
    ¬ SwFinal99BStep1InstAPack (sep := sep) (Sel := Sel) R CA_ext CB_ext Z_out_env C R_src u δ ε_p
        t_p lam c_tot scale dv_fac σ_n Φ_sub A_bend := by
  intro h1
  obtain ⟨_, _, _, _, _, _, _, _, hDisj, _, _, hForm⟩ := h1.hDock_A4
  let y := (Sel.partner p.1 p.2).1
  let u_p : ClosedD2 := ⟨rotAngle2D (t_p p) torusBaseE0, by
    rw [mem_closedBall_zero_iff, norm_rotAngle2D, norm_torusBaseE0]⟩
  let q_p : attachingRegion := ⟨(u_p, ⟨0, mem_closedBall_self zero_le_one⟩), by
    change rotAngle2D (t_p p) torusBaseE0 ∈ Metric.sphere (0 : Euc 2) 1
    rw [mem_sphere_zero_iff_norm, norm_rotAngle2D, norm_torusBaseE0]⟩
  have hcore_mem : (extra05E_sub25_parBdry y).map q_p ∈ swFinalZeroCores G Sel :=
    Set.mem_iUnion.mpr ⟨⟨y, hy⟩, u_p, (G.C y).disc.agrees_boundary q_p⟩
  have hobs_mem : (extra05E_sub25_parBdry y).map q_p ∈
      swFinalTopAll CA_ext CB_ext ∪ swFinalE1ThinDonorUnion R ∪
        stage3WhitneyObstacle P Qv.Q.S.F' ∪ swFinalZeroCores G Sel ∪ Z_out_env :=
    Or.inl (Or.inr hcore_mem)
  have hrot0 (v : Euc 2) : rotAngle2D 0 v = v := by
    ext k; fin_cases k <;> simp [rotAngle2D]
  have hbasis := swFinalGroupA4_s2bParBdry_eq_torusBasis (oc := oc) (sep := sep) y q_p
  cases hB : swFinalGroupA4IsB Sel p with
  | false =>
    let zA : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 0], (1 : ℝ) • torusBaseE0)
    have hzA : zA ∈ swFinalGroupA4Usub := by
      refine ⟨?_, ?_, ?_⟩
      · simp [zA, euc2ProdToEuc4]
      · simp [zA, euc2ProdToEuc4]
      · change ‖(euc4ToEuc2Prod zA).2‖ < 2
        rw [show (euc4ToEuc2Prod zA).2 = (1 : ℝ) • torusBaseE0 from by
          simp [zA, euc4ToEuc2Prod_euc2ProdToEuc4]]
        rw [one_smul, norm_torusBaseE0]; norm_num
    have hEqA : Φ_sub p zA = (extra05E_sub25_parBdry y).map q_p := by
      have hF := (hForm p 0 0 1 torusBaseE0 (by norm_num) norm_torusBaseE0).1 hB
      have hB' : y.2.1.isRight = false := hB
      have hPar := hbasis.1 hB'
      change Φ_sub p zA = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q_p
      rw [hF, hPar]
      congr 1
      simp only [mul_zero, sub_self, one_smul, add_zero, hrot0, torusBasisAMap, q_p, u_p,
        WithLp.ofLp_zero, Pi.zero_apply]
    exact Set.disjoint_left.mp (hDisj p) ⟨zA, hzA, hEqA⟩ hobs_mem
  | true =>
    let zB : Euc4 := euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 57 / 200], (1 : ℝ) • torusBaseE0)
    have hzB : zB ∈ swFinalGroupA4Usub := by
      refine ⟨?_, ?_, ?_⟩
      · simp [zB, euc2ProdToEuc4]
      · change |(euc2ProdToEuc4 (WithLp.toLp 2 ![(0 : ℝ), 57 / 200], (1 : ℝ) • torusBaseE0)) 1| < 11 / 16
        simp [euc2ProdToEuc4]; norm_num
      · change ‖(euc4ToEuc2Prod zB).2‖ < 2
        rw [show (euc4ToEuc2Prod zB).2 = (1 : ℝ) • torusBaseE0 from by
          simp [zB, euc4ToEuc2Prod_euc2ProdToEuc4]]
        rw [one_smul, norm_torusBaseE0]; norm_num
    have hθB : swV3BGlue06ThetaAng (57 / 200) = 0 := by unfold swV3BGlue06ThetaAng; norm_num
    have hreflB : tgReflX2D false torusBaseE0 = torusAntiE0 := by
      ext k; fin_cases k <;> simp [tgReflX2D, torusBaseE0, torusAntiE0]
    have hEqB : Φ_sub p zB = (extra05E_sub25_parBdry y).map q_p := by
      have hF := (hForm p 0 (57 / 200) 1 torusBaseE0 (by norm_num) norm_torusBaseE0).2 hB
      have hB' : y.2.1.isRight = true := hB
      have hPar := hbasis.2 hB'
      change Φ_sub p zB = (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq) y).map q_p
      rw [hF, hPar]
      congr 1
      simp only [hθB, hreflB, mul_zero, sub_self, one_smul, add_zero, hrot0, torusBasisBMap, q_p, u_p,
        WithLp.ofLp_zero, Pi.zero_apply]
    exact Set.disjoint_left.mp (hDisj p) ⟨zB, hzB, hEqB⟩ hobs_mem

end R1CAttack

#print axioms Poincare4DModern.Core.swBBPush08_step0_emptySet_loophole
#print axioms Poincare4DModern.Core.swBBPush08_step3_unsatisfiable_at_empty_ZoutEnv
#print axioms Poincare4DModern.Core.swBBPush08_outEnv_retCyl_hits_stage1
#print axioms Poincare4DModern.Core.swBBPush08_outEnv_thinBox_hits_stage1
#print axioms Poincare4DModern.Core.swBBPush08_outEnv_refutes_step0_hStage1
#print axioms Poincare4DModern.Core.swBBPush08_closure_of_openPoleCollar_hits_stage1
#print axioms Poincare4DModern.Core.swBBPush08_99B_step0Env_nonempty
#print axioms Poincare4DModern.Core.swBBPush08_99B_qvGraphClamp_zeroPhiCut_loophole
#print axioms Poincare4DModern.Core.swBBPush08_99B_step1_unsatisfiable_of_zeroPuncPartner

end Poincare4DModern.Core
