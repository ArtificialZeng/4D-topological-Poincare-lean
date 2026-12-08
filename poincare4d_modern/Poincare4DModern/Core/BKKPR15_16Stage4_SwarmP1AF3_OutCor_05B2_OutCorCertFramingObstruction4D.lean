import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_OutCor_05B1_BodyTwistCert4D

/-!
# Frontier #3 Stage-4 `Sub2.5` — `OutCor_05B2`: Formal `Spin(4)` Framing-Parity Obstruction on `Sub25SealOutCorBodyCert`
(`BKKPR15_16Stage4_SwarmP1AF3_OutCor_05B2_OutCorCertFramingObstruction4D`)

Delivers the decisive **CLAUDE_LEAD_MSG_27 §3.2** formal compatibility audit of
`Sub25SealOutCorBodyCert` (`sub25SealOutCorSpec` in `Sub25Seal_01_ConcreteSub25Assembly4D` and
`Frontier_Swarm_V13`), proving that `Sub25SealOutCorBodyCert` is **TOO COARSE** to simultaneously
support concrete `ChildB` or `ChildA` factories:

1. `outCor_widePinchedA_basisA_tube_sub_Mopp`: verifies on our actual constructed wide Case-A
   pinched shells that the ENTIRE unit normal `S¹`-tube around `bA j₀` lies inside `M_opp`!
2. `outCor_not_both_childB_of_twistB` & **`outCor_not_concreteChildBFactory_outCorSpec_of_triv`**:
   if there exists ANY admissible input `(η_fill, M, ..., S1, hClear, sep, G, Sel)` whose obstacle
   complement `(stage3WhitneyObstacle P Qv.Q.S.F')ᶜ` lies in an `OutCorTangentTriv W`-trivialized
   open set `W` (automatic on `Euc4` with `W = univ`, and on `S⁴` whenever `stage3WhitneyObstacle`
   is nonempty via a stereographic chart!) and ANY `Sub25SealOutCorBodyCert`-certified body with at
   least one punctured branch, then **`¬ Sub25SealConcreteChildBFactory sub25SealOutCorSpec`**!
3. `outCor_not_both_childA_of_twistA` & **`outCor_not_concreteChildAFactory_outCorSpec_of_triv`**:
   under the same trivialization + `basisA` normal-tube containment,
   **`¬ Sub25SealConcreteChildAFactory sub25SealOutCorSpec`**!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option maxRecDepth 4096
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

section ObstructionTheorems

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1}
  {G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
    (extra05E_sub25_initCap sep) P.orient
    (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep)}

/-- On every selected wide Case-A shell (`S2BGlobalShellPlan`, `|τ| ≤ 1/32`, `|s| ≤ 1/64`),
NOT ONLY `torusBasisAMap q` but the ENTIRE unit normal `S¹`-tube
`v ↦ torusThickMap q.1.1 (rotAngle2D ((1/8) * q.1.2 0) torusAntiE0) v` (`‖v‖ = 1`) maps into
`Set.range M_opp.disc.framing`! Hence `outCorTwistTorus false false` preserves `hBA_sub_Mopp`
on actual constructed wide Case-A shells. -/
theorem outCor_widePinchedA_basisA_tube_sub_Mopp
    {η_tor : ControlRadius} {Sel : Extra05EPunctureSelection G}
    {V : S2BParTorusVoronoiData η_tor Qv hLift S1} {ρ_B : Qv.Q.S.κ → ℝ}
    (Plan : S2BGlobalShellPlan η_tor Qv hLift S1 sep G Sel V ρ_B)
    (p : S2BPuncIdx Sel)
    (hA : (Sel.partner p.1 p.2).1.2.1.isRight = false)
    (hτ : |Plan.τ_star p| ≤ 1 / 32)
    (hs : |Plan.s_star p| ≤ 1 / 64)
    (sgn : Bool) (q : attachingRegion) (v : Euc 2) (hv : ‖v‖ = 1) :
    let y := (Sel.partner p.1 p.2).1
    let t := s2bParBranchTorusIdx y
    let T := (S1.t t.1).torusMap t.2.1
    let cap := r2bChildAMOppCap sep (r2bChildATargetLabel sep y) y.2.1.isRight
    T (cdxUltra25_widePinchedA (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn
      (torusThickMap q.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0) v)) ∈
      Set.range cap.disc.framing := by
  dsimp only
  let y := (Sel.partner p.1 p.2).1
  let t := s2bParBranchTorusIdx y
  let yopp := s2bBranchOfTor sep.hG_eq t (!y.2.1.isRight)
  have hp := Plan.hp_params p
  have hθ : ‖(q.1.1 : Euc 2)‖ = 1 := mem_sphere_zero_iff_norm.mp q.2
  have hv0 : |v 0| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 0).trans_eq hv).trans_lt (by norm_num)
  have hv1 : |v 1| < 5 / 4 := ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v 1).trans_eq hv).trans_lt (by norm_num)
  have ha : |(1 / 8 : ℝ) * (q.1.2 : Euc 2) 0| ≤ 1 / 4 := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
    linarith
  rw [cdxUltra25_widePinchedA_longitudeCollar_eq hp sgn hθ ha hv0 hv1]
  let w_ref := tgReflY2D (!sgn) v
  let t0 := (1 / 8 : ℝ) * (q.1.2 : Euc 2) 0
  let w_in : Euc 2 := WithLp.toLp 2 ![8 * (Plan.τ_star p + Plan.ε_t1 p * w_ref 1),
    8 * (Plan.s_star p + (t0 - (1 / 2 : ℝ) * Real.sin t0))]
  let d := Plan.ε_s p + Plan.ε_t0 p * w_ref 0
  have hPinch : s2bShellPinched false (Plan.τ_star p) (Plan.φ_star p) (Plan.s_star p)
      (Plan.ε_s p) (Plan.ε_t0 p) (Plan.ε_t1 p) sgn
      (torusThickMap q.1.1.1 (rotAngle2D t0 torusAntiE0) v) =
      s2bCollarOutPt (!y.2.1.isRight) (rotAngle2D (Plan.φ_star p) (-q.1.1.1)) w_in d := by
    unfold s2bShellPinched
    rw [s2bPinchTorus_on_thick (by linarith), s2bPinch2D_rotAngle2D_anti]
    have hφ' : ‖rotAngle2D (t0 - (1 / 2 : ℝ) * Real.sin t0) torusAntiE0‖ = 1 := by
      rw [norm_rotAngle2D, norm_torusAntiE0]
    change s2bShellMidA _ _ _ _ _ _ sgn _ = _
    rw [s2bShellMidA_on_thick _ _ _ _ _ _ sgn hθ hφ' (by linarith) (by linarith)]
    have hyA : y.2.1.isRight = false := hA
    have h80 : (1 / 8 : ℝ) * w_in 0 = Plan.τ_star p + Plan.ε_t1 p * w_ref 1 := by
      dsimp only [w_in]; simp only [Matrix.cons_val_zero]; ring
    have h81 : (1 / 8 : ℝ) * w_in 1 = Plan.s_star p + (t0 - (1 / 2 : ℝ) * Real.sin t0) := by
      dsimp only [w_in]; simp only [Matrix.cons_val_one, Matrix.cons_val_zero]; ring
    simp only [s2bCollarOutPt, hyA, Bool.not_false, ↓reduceIte, h80, h81]
    have hd_eq : 1 + Plan.ε_s p + Plan.ε_t0 p * w_ref 0 = 1 + d := by dsimp only [d]; ring
    rw [hd_eq]
    congr 1; congr 1
    ext i; fin_cases i <;> simp [rotAngle2D, Real.cos_add, Real.sin_add] <;> ring
  have hwref_norm : ‖w_ref‖ = 1 := by
    have hsq : ‖w_ref‖ ^ 2 = 1 := by
      have hvs : ‖v‖ ^ 2 = 1 := by rw [hv]; norm_num
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two] at hvs ⊢
      cases sgn <;> simp [w_ref, tgReflY2D] at hvs ⊢ <;> linarith
    nlinarith [norm_nonneg w_ref]
  have hw0_le : |w_ref 0| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w_ref 0).trans_eq hwref_norm
  have hw1_le : |w_ref 1| ≤ 1 := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w_ref 1).trans_eq hwref_norm
  have hdlo : 0 < d := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hw0_le).1 hp.hεt0_pos.le
    dsimp only [d]; linarith [hp.hεs0, hp.hεt0_le, hp.hεt1_le]
  have hdhi : d < Plan.δ_col_opp t y.2.1.isRight := by
    have := mul_le_mul_of_nonneg_left (abs_le.mp hw0_le).2 hp.hεt0_pos.le
    exact (show d ≤ Plan.ε_s p + Plan.ε_t0 p by dsimp only [d]; linarith).trans_lt (Plan.hShell_col_opp p)
  have hwin_lt : ‖w_in‖ ≤ 13 / 16 := by
    have ht0 : |t0| ≤ 1 / 8 := by
      dsimp only [t0]; rw [abs_mul, abs_of_pos (by norm_num)]
      have := (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (q.1.2 : Euc 2) 0).trans (mem_closedBall_zero_iff.mp q.1.2.2)
      linarith
    have hpinch_bd : |t0 - (1 / 2 : ℝ) * Real.sin t0| ≤ 5 / 64 := by linarith [s2b_pinch_anti_angle_bound ht0]
    have hc0 : |w_in 0| ≤ 33 / 128 := by
      simp only [w_in, Matrix.cons_val_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      have h1 := abs_add_le (Plan.τ_star p) (Plan.ε_t1 p * w_ref 1)
      rw [abs_mul, abs_of_pos hp.hεt1_pos] at h1
      have h2 := mul_le_mul_of_nonneg_left hw1_le hp.hεt1_pos.le
      linarith [h1, h2, hτ, hp.hεt1_le, hp.hεs_le]
    have hc1 : |w_in 1| ≤ 3 / 4 := by
      simp only [w_in, Matrix.cons_val_one, Matrix.cons_val_zero, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      linarith [abs_add_le (Plan.s_star p) (t0 - (1 / 2 : ℝ) * Real.sin t0)]
    have hsq : ‖w_in‖ ^ 2 ≤ (13 / 16 : ℝ) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp only [Real.norm_eq_abs]
      nlinarith [pow_le_pow_left₀ (abs_nonneg _) hc0 2, pow_le_pow_left₀ (abs_nonneg _) hc1 2]
    nlinarith [norm_nonneg w_in]
  have hθ_out : ‖rotAngle2D (Plan.φ_star p) (-q.1.1.1)‖ = 1 := by
    rw [norm_rotAngle2D, norm_neg, hθ]
  have hcol := (Plan.hδcol_opp t y.2.1.isRight).2.2
    hθ_out (hwin_lt.trans (by norm_num)) hdlo hdhi
  rw [hPinch]
  let z := s2bCollarOutPt (!y.2.1.isRight) (rotAngle2D (Plan.φ_star p) (-q.1.1.1)) w_in d
  let w := (Plan.tr yopp).H_inv z
  have hwn2 : ‖euc4SndCLM w‖ < 7 / 8 := by
    have := norm_sub_norm_le (euc4SndCLM w) w_in; linarith [hcol.2.2.2.2, hwin_lt]
  let a : StandardHandle := (⟨euc4FstCLM w, mem_closedBall_zero_iff.mpr hcol.2.2.1.le⟩,
    ⟨euc4SndCLM w, mem_closedBall_zero_iff.mpr (hwn2.le.trans (by norm_num))⟩)
  have ha_eq : handleToEuc4 a = w := euc2ProdToEuc4_euc4ToEuc2Prod w
  have hya : yopp = s2bOppBranch y := by
    have hh := s2b_eq_branchOfTor_of_torusIdx (s2bParBranchTorusIdx_opp y)
    rw [s2bOppBranch_isRight] at hh; exact hh.symm
  have hm := cdx25p1_opp_generic_outer_sub (G := G) y a
    (by rw [← hya]; exact (le_max_left _ _).trans hcol.2.1.le)
  rw [← hya, ← (G.C yopp).disc.extMap_eq a, ha_eq, (Plan.tr yopp).hCHinv z hcol.1] at hm
  have ht : s2bParBranchTorusIdx yopp = t := s2bParBranchTorusIdx_branchOfTor _ _ _
  change (S1.t (s2bParBranchTorusIdx yopp).1).torusMap (s2bParBranchTorusIdx yopp).2.1 z ∈ _ at hm
  rwa [ht] at hm

/-- **No Simultaneous `ChildB` on `Body` and its `B`-Twisted Copy**:
Given `τ : OutCorTangentTriv W` covering `Q.torusMap j₀ '' modelPuncturedTorus4D`, NO two
`Extra05ESub25ChildBData` packages on `Body` and `outCor_twistBody Body x₀ Q hQ j₀ true` can both
have `core ⊆ W`! -/
theorem outCor_not_both_childB_of_twistB
    {W : Set M} (τ : OutCorTangentTriv W)
    {Body : Extra05ESub25BodyData G}
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) (hTW : Q.torusMap j₀ '' modelPuncturedTorus4D ⊆ W)
    (chB : Extra05ESub25ChildBData Body)
    (chB' : Extra05ESub25ChildBData (outCor_twistBody Body x₀ Q hQ j₀ true))
    (hCW : Set.range (chB.CB x₀ (j₀.cast (by rw [hQ]; rfl))).disc.core ⊆ W)
    (hC'W : Set.range (chB'.CB x₀ (j₀.cast (by rw [outCor_twistBody_branch_x0]; rfl))).disc.core ⊆ W) :
    False := by
  have h1 := outCor_twistBody_branch_x0 Body x₀ Q hQ j₀ true
  have hp0 := (outCor_branch_cast_proj hQ (j₀.cast (by rw [hQ]; rfl)) j₀ rfl).2.2
  have hp1 := (outCor_branch_cast_proj h1 (j₀.cast (by rw [h1]; rfl)) j₀ rfl).2.2
  exact outCor_no_both_smoothCap_of_torusTwist τ (Q.htor_open j₀) (Q.htor_dom j₀)
    (Q.htor_cd j₀) (Q.htor_bij j₀) hTW true
    (fun q => by rw [hp0]; exact Q.hbB_eq j₀ q)
    (fun q => by rw [hp1, outCor_twistPuncturedBranch_bB_j0_map]; simp only [↓reduceIte])
    (chB.CB x₀ (j₀.cast (by rw [hQ]; rfl))) hCW
    (chB'.CB x₀ (j₀.cast (by rw [h1]; rfl))) hC'W

/-- **No Simultaneous `ChildA` on `Body` and its `A`-Twisted Copy**:
Exact `ChildA` analogue for `outCor_twistBody Body x₀ Q hQ j₀ false`. -/
theorem outCor_not_both_childA_of_twistA
    {W : Set M} (τ : OutCorTangentTriv W)
    {Body : Extra05ESub25BodyData G}
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g) (hTW : Q.torusMap j₀ '' modelPuncturedTorus4D ⊆ W)
    (chA : Extra05ESub25ChildAData Body)
    (chA' : Extra05ESub25ChildAData (outCor_twistBody Body x₀ Q hQ j₀ false))
    (hCW : Set.range (chA.CA x₀ (j₀.cast (by rw [hQ]; rfl))).disc.core ⊆ W)
    (hC'W : Set.range (chA'.CA x₀ (j₀.cast (by rw [outCor_twistBody_branch_x0]; rfl))).disc.core ⊆ W) :
    False := by
  have h1 := outCor_twistBody_branch_x0 Body x₀ Q hQ j₀ false
  have hp0 := (outCor_branch_cast_proj hQ (j₀.cast (by rw [hQ]; rfl)) j₀ rfl).2.1
  have hp1 := (outCor_branch_cast_proj h1 (j₀.cast (by rw [h1]; rfl)) j₀ rfl).2.1
  exact outCor_no_both_smoothCap_of_torusTwist τ (Q.htor_open j₀) (Q.htor_dom j₀)
    (Q.htor_cd j₀) (Q.htor_bij j₀) hTW false
    (fun q => by rw [hp0]; exact Q.hbA_eq j₀ q)
    (fun q => by rw [hp1, outCor_twistPuncturedBranch_bA_j0_map]; simp only [Bool.false_eq_true, ↓reduceIte])
    (chA.CA x₀ (j₀.cast (by rw [hQ]; rfl))) hCW
    (chA'.CA x₀ (j₀.cast (by rw [h1]; rfl))) hC'W

end ObstructionTheorems

section FactoryRefutations

private lemma outCor_cap_core_sub_of_compl
    {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {K W : Set M} (hKW : Kᶜ ⊆ W) {b : FramedDiskBoundary M K} (C : SmoothCap4D b) :
    Set.range C.disc.core ⊆ W := by
  rintro _ ⟨u, rfl⟩
  apply hKW
  intro hmem
  exact Set.disjoint_left.mp C.disc.disjoint_K ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩ hmem

/-- **DECISIVE MSG 27 §3.2 REFUTATION (`ChildB`)**:
`Sub25SealConcreteChildBFactory sub25SealOutCorSpec` is **FALSE** as soon as there exists ANY
admissible Stage-4 input `(η_fill, M, ..., S1, hClear, sep, G, Sel)` whose obstacle complement
`(stage3WhitneyObstacle P Qv.Q.S.F')ᶜ` lies in an `OutCorTangentTriv W`-trivialized open set `W`
(automatic on `M = Euc4` with `W = univ`, and on `M = S⁴` whenever `stage3WhitneyObstacle` is
nonempty via a single stereographic chart!) admitting ANY `Sub25SealOutCorBodyCert`-certified
body with at least one punctured branch `Body.branch x₀ = .punctured Q`! -/
theorem outCor_not_concreteChildBFactory_outCorSpec_of_triv
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    {W : Set M} (τ : OutCorTangentTriv W)
    (hKW : (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ⊆ W)
    (Body : Extra05ESub25BodyData G) (cert : Sub25SealOutCorBodyCert Body)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q) :
    ¬ Sub25SealConcreteChildBFactory sub25SealOutCorSpec := by
  intro hFac
  let j₀ : Fin Q.g := ⟨0, lt_of_lt_of_le Nat.zero_lt_one Q.hg⟩
  have ⟨chB⟩ := hFac η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body cert
  have ⟨chB'⟩ := hFac η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
    (outCor_twistBody Body x₀ Q hQ j₀ true) (outCor_twistBodyB_cert cert x₀ Q hQ j₀)
  have hTW : Q.torusMap j₀ '' modelPuncturedTorus4D ⊆ W :=
    (Set.subset_compl_iff_disjoint_right.mpr (Q.htor_K j₀)).trans hKW
  exact outCor_not_both_childB_of_twistB τ x₀ Q hQ j₀ hTW chB chB'
    (outCor_cap_core_sub_of_compl hKW _) (outCor_cap_core_sub_of_compl hKW _)

/-- **DECISIVE MSG 27 §3.2 REFUTATION (`ChildA`)**:
`Sub25SealConcreteChildAFactory sub25SealOutCorSpec` is **FALSE** under the same trivialization
hypothesis + unit normal-tube containment `hTube` around `bA j₀` (satisfied on our actual wide
Case-A pinched shells by `outCor_widePinchedA_basisA_tube_sub_Mopp`)! -/
theorem outCor_not_concreteChildAFactory_outCorSpec_of_triv
    (η_fill : ControlRadius)
    {M : Type} [MetricSpace M] [SecondCountableTopology M]
    [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : V0Stage1ClearV3 ε
      (outCaps.toF3S2.clean.carrierUnion ∪ probe.Z_probe ∪ extra05E_crescentUnion Qv) S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (extra05E_sub25_parBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (extra05E_sub25_initCap sep) P.orient
      (extra05E_sub25_Zopen Qv S1) (extra05E_sub25_Zcore sep))
    (Sel : Extra05EPunctureSelection G)
    {W : Set M} (τ : OutCorTangentTriv W)
    (hKW : (stage3WhitneyObstacle P Qv.Q.S.F')ᶜ ⊆ W)
    (Body : Extra05ESub25BodyData G) (cert : Sub25SealOutCorBodyCert Body)
    (x₀ : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (Q : Extra05ESub25PuncturedBody G x₀) (hQ : Body.branch x₀ = .punctured Q)
    (j₀ : Fin Q.g)
    (hTube : ∀ (q : attachingRegion) (v : Euc 2), ‖v‖ = 1 →
      Q.torusMap j₀ (torusThickMap q.1.1.1 (rotAngle2D ((1 / 8 : ℝ) * (q.1.2 : Euc 2) 0) torusAntiE0) v) ∈
        Set.range (r2bChildAMOppCap sep (r2bChildATargetLabel sep (Q.target j₀)) (Q.target j₀).2.1.isRight).disc.framing) :
    ¬ Sub25SealConcreteChildAFactory sub25SealOutCorSpec := by
  intro hFac
  have ⟨chA⟩ := hFac η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel Body cert
  have ⟨chA'⟩ := hFac η_fill Qv hLift hFull outCaps probe hε hεA S1 hClear sep G Sel
    (outCor_twistBody Body x₀ Q hQ j₀ false) (outCor_twistBodyA_cert cert x₀ Q hQ j₀ hTube)
  have hTW : Q.torusMap j₀ '' modelPuncturedTorus4D ⊆ W :=
    (Set.subset_compl_iff_disjoint_right.mpr (Q.htor_K j₀)).trans hKW
  exact outCor_not_both_childA_of_twistA τ x₀ Q hQ j₀ hTW chA chA'
    (outCor_cap_core_sub_of_compl hKW _) (outCor_cap_core_sub_of_compl hKW _)

end FactoryRefutations

#print axioms outCor_widePinchedA_basisA_tube_sub_Mopp
#print axioms outCor_not_both_childB_of_twistB
#print axioms outCor_not_both_childA_of_twistA
#print axioms outCor_not_concreteChildBFactory_outCorSpec_of_triv
#print axioms outCor_not_concreteChildAFactory_outCorSpec_of_triv

end Poincare4DModern.Core
