import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_R2B_05B3B_ParTorusWallPush4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_S2B_04B2C2_GlobalBodyFamily4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
Relative open-cap clearance for complete B-boundary.
The radial-derivative argument is adapted from S2B_04B2C2 and the attempted
Sub32Asm module 06A open-cap lemma. It leaves the entire attaching region unchanged;
it is not a shell-detour construction.
-/

set_option autoImplicit false
noncomputable section
namespace Poincare4DModern.Core
open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff unitInterval Classical
private lemma cdxUltra25_norm_sq_euc2 (v : Euc 2) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- **4-Line Algebraic Miracle (`cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half`)**:
Every point `v : Euc 2` with `1 < ‖v‖` and `|v 1| ≤ 1 / 2` strictly avoids the `b_B` wall
`v 0 = r2bVWall (v 1)`! -/
lemma cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half {v : Euc 2}
    (hv1 : 1 < ‖v‖) (hy : |v 1| ≤ 1 / 2) :
    v 0 ≠ r2bVWall (v 1) := by
  intro hEq
  have hsq : ‖v‖ ^ 2 = (r2bVWall (v 1)) ^ 2 + (v 1) ^ 2 := by
    rw [cdxUltra25_norm_sq_euc2, hEq]
  rw [r2bVWall_sq_add_sq] at hsq
  have h4 : 4 * (v 1) ^ 2 - 1 ≤ 0 := by
    have : (v 1) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (v 1)]
    linarith
  rw [Real.smoothTransition.zero_of_nonpos h4, mul_zero, add_zero] at hsq
  nlinarith [norm_nonneg v]

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

theorem cdxUltra25_parTorus_off_v6KbB_of_wall
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {m : Qv.Q.S.κ} {sgnV1 : Bool} {α ρ : ℝ}
    (hα0 : 0 < α) (hα200 : α ≤ 1 / 200) (hρ0 : 0 < ρ) (hρ8 : ρ ≤ α / 8)
    (θ φ : BoundaryS1) {v : Euc 2} (hv0 : |v 0| < 5 / 4) (hv1 : |v 1| < 5 / 4)
    (hClear : v 0 ≠ r2bVWall (v 1)) :
    (Qv.Q.cornerChart m).chart.scaledEmbed
      (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∉ v6StepDKbB Qv := by
  have hα16 : |α| ≤ 1 / 16 := by rw [abs_of_pos hα0]; linarith
  have hρ32 : ρ ≤ 1 / 32 := by linarith
  have hball := (v0_cliffRhoSq_swarmParTorusMap sgnV1 hα16 hρ0 hρ32
    (mem_sphere_zero_iff_norm.mp θ.2) (mem_sphere_zero_iff_norm.mp φ.2) hv0 hv1).2
  have hz4 : swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hball)
  intro hmem
  rcases Set.mem_iUnion.mp hmem with ⟨l, p, hp⟩
  have hp_eq : (preparedCapBoundary (Qv.Q.transverseSurface l) (extra05_capBIdx Qv l)).map p =
      (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p.1) := by
    rw [hLift.basisB_map_eq l p]; exact congrArg _ (swarmModelMeridianB.agrees_boundary p).symm
  have hp4 : swarmModelMeridianB.framing p.1 ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
      (swarmModelMeridianB_framing_subset_ball2 ⟨p.1, rfl⟩))
  by_cases hlm : l = m
  · subst hlm
    have hEq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
      hz4 hp4 (hp.symm.trans hp_eq)
    obtain ⟨s, hsb, hθs, hv_wall⟩ :=
      (r2b_swarmParTorusMap_mem_meridianB_iff sgnV1 hα0 hα200 hρ0 hρ8 θ φ hv0 hv1).mp ⟨p, hEq⟩
    exact hClear hv_wall
  · have h1 := (Qv.Q.cornerChart m).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart m).scale_four.le ⟨_, hz4, rfl⟩
    have h2 : (Qv.Q.cornerChart m).chart.scaledEmbed (swarmParTorusMap sgnV1 α ρ (torusThickMap θ.1 φ.1 v)) ∈
        (Qv.Q.cornerChart l).chart.imgBall := by
      rw [← hp, hp_eq]
      exact (Qv.Q.cornerChart l).chart.scaledEmbed_subset_imgBall (Qv.Q.cornerChart l).scale_four.le ⟨_, hp4, rfl⟩
    exact Set.disjoint_left.mp (hCorner_pw (Ne.symm hlm)) h1 h2

set_option maxHeartbeats 1600000 in
/-- **Obstruction-16 Elimination on ALL Stage-2 Open Bases (`cdxUltra25_open_cap_disj_v6KbB`)**:
For ANY Stage-1 `.parallelTorus` puncture `(k, j)` (under `hKind`, `hExt`, `hCorner_pw`) and ANY
`SmoothCap4D b` `C` attached along `basisA` (`isB = false`) or `basisB` (`isB = true`) with collar
transition `tr : S2BCollarTransition ((S1.t k).torusMap j) V_inj C isB` whose open core avoids
FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`, thinning `C` makes its ENTIRE open framing `{p | p.1 ∈ OpenD2}`
**100% disjoint from FULL `‖w‖ ≤ 1` `v6StepDKbB Qv`** — even for `GB` (`isB = true`) whose attaching
boundary `basisB` intersects `v6StepDKbB Qv`! -/
theorem cdxUltra25_open_cap_disj_v6KbB
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hKind : SwarmV5.SwarmOblig2BStage1KindClear S1)
    (hExt : V0Stage1ExtClear S1)
    {k : Qv.Q.S.κ} {j : Fin (S1.C k).g}
    (hpar : S1.isParTorus k j)
    {V_inj : Set Euc4} {K_obs : Set M} {b : FramedDiskBoundary M K_obs}
    {C : SmoothCap4D b} {isB : Bool}
    (tr : S2BCollarTransition ((S1.t k).torusMap j) V_inj C isB)
    (hCore_disj : Disjoint (C.disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2}) (v6StepDKbB Qv)) :
    ∃ (r_bB ρ_bB : ℝ), 1 / 2 ≤ r_bB ∧ r_bB < 1 ∧ 0 < ρ_bB ∧ ρ_bB ≤ 1 ∧
      ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
        r_bB ≤ r₀ → ρ' ≤ ρ_bB →
        Disjoint ((C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
          {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2}) (v6StepDKbB Qv) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hKd := hKind k j
  have hEx := hExt k j
  cases hk : S1.kind k j with
  | localFill =>
    simp [SwarmV5.SwarmTorusStage1NeckHandoff.isParTorus, hk] at hpar
  | parallelTorus m sgnV1 α ρ hα hρ0 hρ hA hB =>
    rw [hk] at hKd hEx
    obtain ⟨hα0, hα200, hρ8, _, _⟩ := hKd
    obtain ⟨ε_ext, hεext0, hEq_ext⟩ := hEx
    let g : Euc4 → ℝ := fun z => ‖torusThickInvV (tr.H z)‖ ^ 2 - 1
    have hV_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvV (tr.H z)) tr.W_col :=
      ((contDiff_snd.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hTh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvTheta (tr.H z)) tr.W_col :=
      (contDiff_fst.comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hPh_cd : ContDiffOn ℝ ∞ (fun z => torusThickInvPhi (tr.H z)) tr.W_col :=
      ((contDiff_fst.comp contDiff_snd).comp_contDiffOn contDiffOn_torusThickInv).comp tr.hH_cd
        fun _ hz => tr.hV_sub_dom (tr.hH_mapsTo hz)
    have hg_cd : ContDiffOn ℝ ∞ g tr.W_col := by
      have hsq : ContDiff ℝ ∞ (fun v : Euc 2 => ‖v‖ ^ 2) := by
        have hEq : (fun v : Euc 2 => ‖v‖ ^ 2) = fun v => @inner ℝ (Euc 2) _ v v := by
          funext v; exact (real_inner_self_eq_norm_sq v).symm
        rw [hEq]; exact contDiff_id.inner ℝ contDiff_id
      exact (hsq.comp_contDiffOn hV_cd).sub contDiffOn_const
    let radVec : Euc4 → Euc4 := fun z => euc2ProdToEuc4 (euc4FstCLM z, 0)
    have hradVec_cont : Continuous radVec :=
      euc2ProdToEuc4CLM.continuous.comp (euc4FstCLM.continuous.prodMk continuous_const)
    let dg : Euc4 → ℝ := fun z => fderiv ℝ g z (radVec z)
    have hdg_cont : ContinuousOn dg tr.W_col :=
      (hg_cd.continuousOn_fderiv_of_isOpen tr.hW_open (by simp)).clm_apply hradVec_cont.continuousOn
    let ε_cap : ℝ := min ε_ext (1 / 8 : ℝ)
    have hεcap0 : 0 < ε_cap := lt_min hεext0 (by norm_num)
    let Q_fn : Euc4 → ℝ := fun z =>
      ‖torusThickInvTheta (tr.H z) - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi (tr.H z) - torusBaseE0‖ ^ 2
    have hQ_cont : ContinuousOn Q_fn tr.W_col :=
      ((hTh_cd.continuousOn.sub continuousOn_const).norm.pow 2).add
        ((hPh_cd.continuousOn.sub continuousOn_const).norm.pow 2)
    let U_good : Set Euc4 :=
      tr.W_col ∩ dg ⁻¹' Set.Iio 0 ∩
      (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap) ∩
      (fun z => |(torusThickInvV (tr.H z)) 1|) ⁻¹' Set.Iio (1 / 2 : ℝ) ∩
      Q_fn ⁻¹' Set.Ioi ((7 / 16 : ℝ) ^ 2)
    have hUgood_open : IsOpen U_good := by
      have h1 : IsOpen (tr.W_col ∩ dg ⁻¹' Set.Iio 0) :=
        hdg_cont.isOpen_inter_preimage tr.hW_open isOpen_Iio
      have h2 : IsOpen ((tr.W_col ∩ dg ⁻¹' Set.Iio 0) ∩
          (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap)) :=
        (hV_cd.continuousOn.norm.mono Set.inter_subset_left).isOpen_inter_preimage h1 isOpen_Iio
      have h3 : IsOpen (((tr.W_col ∩ dg ⁻¹' Set.Iio 0) ∩
          (fun z => ‖torusThickInvV (tr.H z)‖) ⁻¹' Set.Iio (1 + ε_cap)) ∩
          (fun z => |(torusThickInvV (tr.H z)) 1|) ⁻¹' Set.Iio (1 / 2 : ℝ)) :=
        (((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp_continuousOn hV_cd.continuousOn).abs.mono
          (Set.inter_subset_left.trans Set.inter_subset_left)).isOpen_inter_preimage h2 isOpen_Iio
      exact (hQ_cont.mono ((Set.inter_subset_left.trans Set.inter_subset_left).trans
        Set.inter_subset_left)).isOpen_inter_preimage h3 isOpen_Ioi
    have hAtt_Ugood : s2bAttachingCompact ⊆ U_good := by
      intro z hz
      have hW : z ∈ tr.W_col := tr.hAtt_sub hz
      let p_att : attachingRegion :=
        ⟨(⟨euc4FstCLM z, mem_closedBall_zero_iff.mpr hz.1.le⟩,
          ⟨euc4SndCLM z, mem_closedBall_zero_iff.mpr hz.2⟩),
         mem_sphere_zero_iff_norm.mpr hz.1⟩
      have hz_eq : handleToEuc4 p_att.1 = z := by ext i; fin_cases i <;> rfl
      have hH_eq : tr.H z = if isB then torusBasisBMap p_att else torusBasisAMap p_att := by
        rw [← hz_eq]; exact tr.hH_att p_att
      have hsin8 : ∀ t : ℝ, |t| ≤ 1 → |Real.sin ((1 / 8 : ℝ) * t)| < 1 / 2 := fun t ht => by
        have h1 : |Real.sin ((1 / 8 : ℝ) * t)| ≤ |(1 / 8 : ℝ) * t| := Real.abs_sin_le_abs
        rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 8)] at h1; linarith
      have hanti_dist : ∀ t : ℝ, |t| ≤ 1 →
          (1 : ℝ) ≤ ‖rotAngle2D ((1 / 8 : ℝ) * t) torusAntiE0 - torusBaseE0‖ ^ 2 := fun t ht => by
        rw [cdxUltra25_norm_sq_euc2]
        simp only [PiLp.sub_apply, rotAngle2D_torusAntiE0, torusBaseE0, Matrix.cons_val_zero, Matrix.cons_val_one]
        have hcos : 0 < Real.cos ((1 / 8 : ℝ) * t) := Real.cos_pos_of_mem_Ioo
          ⟨by linarith [(abs_le.mp ht).1, Real.two_le_pi], by linarith [(abs_le.mp ht).2, Real.two_le_pi]⟩
        nlinarith [Real.cos_sq_add_sin_sq ((1 / 8 : ℝ) * t)]
      have hw0 : |(p_att.1.2 : Euc 2) 0| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p_att.1.2 : Euc 2) (0 : Fin 2)).trans (mem_closedBall_zero_iff.mp p_att.1.2.2)
      have hw1 : |(p_att.1.2 : Euc 2) 1| ≤ 1 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (p_att.1.2 : Euc 2) (1 : Fin 2)).trans (mem_closedBall_zero_iff.mp p_att.1.2.2)
      refine ⟨⟨⟨⟨hW, tr.hRad_neg z hz⟩, ?_⟩, ?_⟩, ?_⟩
      all_goals
        first | change ‖torusThickInvV (tr.H z)‖ < 1 + ε_cap
              | change |(torusThickInvV (tr.H z)) 1| < 1 / 2
              | change (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta (tr.H z) - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi (tr.H z) - torusBaseE0‖ ^ 2
        rw [hH_eq]
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := p_att.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (v := v)
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          try (change ‖torusThickInvV _‖ < 1 + ε_cap; rw [hinv.2.2.1, hv]; linarith)
          try (change |(torusThickInvV _) 1| < 1 / 2; rw [hinv.2.2.1]; simpa [v, rotAngle2D_torusBaseE0] using hsin8 _ hw1)
          try (change (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta _ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi _ - torusBaseE0‖ ^ 2;
               rw [hinv.1, hinv.2.1]; nlinarith [hanti_dist _ hw0, sq_nonneg ‖p_att.1.1.1 - torusBaseE0‖])
        · simp only [↓reduceIte, torusBasisBMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (φ := p_att.1.1.1) (v := v)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p_att.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          try (change ‖torusThickInvV _‖ < 1 + ε_cap; rw [hinv.2.2.1, hv]; linarith)
          try (change |(torusThickInvV _) 1| < 1 / 2; rw [hinv.2.2.1];
               simpa [v, rotAngle2D_torusAntiE0, abs_neg] using hsin8 _ hw1)
          try (change (7 / 16 : ℝ) ^ 2 < ‖torusThickInvTheta _ - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi _ - torusBaseE0‖ ^ 2;
               rw [hinv.1, hinv.2.1]; nlinarith [hanti_dist _ hw0, sq_nonneg ‖p_att.1.1.1 - torusBaseE0‖])
    obtain ⟨δ_r, hδr0, hδr_sub⟩ := s2bAttachingCompact_isCompact.exists_thickening_subset_open hUgood_open hAtt_Ugood
    let r_rad : ℝ := max (1 / 2) (1 - δ_r / 2)
    have hrrad_ge : 1 / 2 ≤ r_rad := le_max_left _ _
    have hrrad_lt1 : r_rad < 1 := max_lt (by norm_num) (by linarith only [hδr0])
    have hOuter_disj : ∀ p : StandardHandle, r_rad ≤ ‖(p.1 : Euc 2)‖ → ‖(p.1 : Euc 2)‖ < 1 →
        C.disc.framing p ∉ v6StepDKbB Qv := by
      intro p hp_ge hp_lt
      have hrp_pos : 0 < ‖(p.1 : Euc 2)‖ := lt_of_lt_of_le (by norm_num) (hrrad_ge.trans hp_ge)
      set r_p : ℝ := ‖(p.1 : Euc 2)‖
      let θ : Euc 2 := r_p⁻¹ • (p.1 : Euc 2)
      have hθ_n : ‖θ‖ = 1 := by
        dsimp only [θ]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hrp_pos.le), inv_mul_cancel₀ hrp_pos.ne']
      let γ : ℝ → Euc4 := fun t => euc2ProdToEuc4 (t • θ, p.2.1)
      have hγ_rp : γ r_p = handleToEuc4 p := by
        dsimp only [γ, θ, handleToEuc4]; rw [smul_smul, mul_inv_cancel₀ hrp_pos.ne', one_smul]
      let p_att : attachingRegion :=
        ⟨(⟨θ, mem_closedBall_zero_iff.mpr hθ_n.le⟩, p.2), mem_sphere_zero_iff_norm.mpr hθ_n⟩
      have hγ_1 : γ 1 = handleToEuc4 p_att.1 := by dsimp only [γ, p_att, handleToEuc4]; rw [one_smul]
      have hγ1_att : γ 1 ∈ s2bAttachingCompact :=
        ⟨by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).1‖ = 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4, one_smul, hθ_n],
         by change ‖(euc4ToEuc2Prod (euc2ProdToEuc4 _)).2‖ ≤ 1; rw [euc4ToEuc2Prod_euc2ProdToEuc4]; exact mem_closedBall_zero_iff.mp p.2.2⟩
      have hγ_Ugood : ∀ t ∈ Set.Icc r_p 1, γ t ∈ U_good := fun t ht => by
        apply hδr_sub; refine Metric.mem_thickening_iff.mpr ⟨γ 1, hγ1_att, ?_⟩
        rw [dist_eq_norm]
        have hsub : γ t - γ 1 = euc2ProdToEuc4 ((t - 1) • θ, 0) := by
          dsimp only [γ]; rw [sub_smul, one_smul]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
        rw [hsub]
        have hsq : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ ^ 2 = (1 - t) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
          simp only [euc2ProdToEuc4, mkEuc4, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Real.norm_eq_abs, sq_abs]
          have h1 : θ 0 ^ 2 + θ 1 ^ 2 = 1 := by have := cdxUltra25_norm_sq_euc2 θ; rw [hθ_n] at this; linarith
          nlinarith only [h1]
        have hnm : ‖euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2))‖ = 1 - t := by
          nlinarith only [hsq, ht.2, norm_nonneg (euc2ProdToEuc4 ((t - 1) • θ, (0 : Euc 2)))]
        rw [hnm]; linarith only [ht.1, (le_max_right (1 / 2) (1 - δ_r / 2)).trans hp_ge, hδr0]
      have hγ_deriv (t : ℝ) : HasDerivAt γ (euc2ProdToEuc4 (θ, 0)) t := by
        have hγ_eq : γ = fun t : ℝ => t • euc2ProdToEuc4 (θ, 0) + euc2ProdToEuc4 (0, p.2.1) := by
          ext s i; fin_cases i <;> simp [γ, euc2ProdToEuc4, mkEuc4]
        rw [hγ_eq]
        have h1 := ((hasDerivAt_id t).smul_const (euc2ProdToEuc4 (θ, (0 : Euc 2)))).add_const
          (euc2ProdToEuc4 ((0 : Euc 2), p.2.1))
        rwa [one_smul] at h1
      have hcomp_deriv (t : ℝ) (ht : t ∈ Set.Icc r_p 1) :
          HasDerivAt (g ∘ γ) (fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) t :=
        ((hg_cd.contDiffAt (tr.hW_open.mem_nhds (hγ_Ugood t ht).1.1.1.1)).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt
          t (hγ_deriv t)
      obtain ⟨ξ, hξ, hslope⟩ := exists_hasDerivAt_eq_slope (g ∘ γ)
        (fun t => fderiv ℝ g (γ t) (euc2ProdToEuc4 (θ, 0))) hp_lt
        (fun t ht => (hcomp_deriv t ht).continuousAt.continuousWithinAt)
        (fun t ht => hcomp_deriv t ⟨ht.1.le, ht.2.le⟩)
      have hξ_pos : 0 < ξ := lt_trans hrp_pos hξ.1
      have hrad_eq : radVec (γ ξ) = ξ • euc2ProdToEuc4 (θ, 0) := by
        dsimp only [radVec, γ]
        have hf : euc4FstCLM (euc2ProdToEuc4 (ξ • θ, p.2.1)) = ξ • θ := by
          change (euc4ToEuc2Prod (euc2ProdToEuc4 _)).1 = _; rw [euc4ToEuc2Prod_euc2ProdToEuc4]
        rw [hf]; ext i; fin_cases i <;> simp [euc2ProdToEuc4, mkEuc4]
      have hdg_neg : fderiv ℝ g (γ ξ) (euc2ProdToEuc4 (θ, 0)) < 0 := by
        have h1 : dg (γ ξ) < 0 := (hγ_Ugood ξ ⟨hξ.1.le, hξ.2.le⟩).1.1.1.2
        change fderiv ℝ g (γ ξ) (radVec (γ ξ)) < 0 at h1
        rw [hrad_eq, map_smul, smul_eq_mul] at h1; nlinarith only [h1, hξ_pos]
      have hg1 : g (γ 1) = 0 := by
        dsimp only [g]; rw [hγ_1, tr.hH_att p_att]
        cases isB
        · simp only [Bool.false_eq_true, ↓reduceIte, torusBasisAMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusBaseE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusBaseE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := p_att.1.1.1) (φ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (v := v)
            (mem_sphere_zero_iff_norm.mp p_att.2) (by rw [norm_rotAngle2D, norm_torusAntiE0])
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          rw [hinv.2.2.1, hv]; norm_num
        · simp only [↓reduceIte, torusBasisBMap]
          set v := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 1) torusAntiE0
          have hv : ‖v‖ = 1 := by rw [norm_rotAngle2D, norm_torusAntiE0]
          have hinv := torusThickInv_leftInverse_open
            (θ := rotAngle2D ((1 / 8 : ℝ) * (p_att.1.2 : Euc 2) 0) torusAntiE0) (φ := p_att.1.1.1) (v := v)
            (by rw [norm_rotAngle2D, norm_torusAntiE0]) (mem_sphere_zero_iff_norm.mp p_att.2)
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (0 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
            (((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v (1 : Fin 2)).trans_eq hv).trans_lt (by norm_num))
          rw [hinv.2.2.1, hv]; norm_num
      have hmul := congrArg (· * (1 - r_p)) hslope
      rw [div_mul_cancel₀ _ (by linarith only [hp_lt] : (1 : ℝ) - r_p ≠ 0)] at hmul
      have hgrp_pos : 0 < g (γ r_p) := by
        dsimp only [Function.comp_apply] at hmul; rw [hg1] at hmul; nlinarith only [hmul, hdg_neg, hp_lt]
      have hUrp := hγ_Ugood r_p ⟨le_rfl, hp_lt.le⟩
      rw [hγ_rp] at hgrp_pos hUrp
      have hW_p : handleToEuc4 p ∈ tr.W_col := hUrp.1.1.1.1
      set yH : Euc4 := tr.H (handleToEuc4 p)
      have hyH_dom : yH ∈ torusThickOpenDom := tr.hV_sub_dom (tr.hH_mapsTo hW_p)
      obtain ⟨hθ1, hφ1⟩ := s2b_torusThickInv_unit hyH_dom
      have hv_gt1 : 1 < ‖torusThickInvV yH‖ := by
        change 0 < ‖torusThickInvV yH‖ ^ 2 - 1 at hgrp_pos
        nlinarith [norm_nonneg (torusThickInvV yH)]
      have hv_lt : ‖torusThickInvV yH‖ < 1 + ε_cap := hUrp.1.1.2
      have hv1_lt : |(torusThickInvV yH) 1| < 1 / 2 := hUrp.1.2
      have hQ_gt : (7 / 16 : ℝ) ^ 2 <
          ‖torusThickInvTheta yH - torusBaseE0‖ ^ 2 + ‖torusThickInvPhi yH - torusBaseE0‖ ^ 2 := hUrp.2
      have hv_lt_ext : ‖torusThickInvV yH‖ < 1 + ε_ext := lt_of_lt_of_le hv_lt (by linarith [min_le_left ε_ext (1 / 8 : ℝ)])
      have hv_lt_54 : ‖torusThickInvV yH‖ < 5 / 4 := lt_of_lt_of_le hv_lt (by linarith [min_le_right ε_ext (1 / 8 : ℝ)])
      have hv0_54 : |(torusThickInvV yH) 0| < 5 / 4 :=
        (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (torusThickInvV yH) (0 : Fin 2)).trans_lt hv_lt_54
      have hv1_54 : |(torusThickInvV yH) 1| < 5 / 4 := hv1_lt.trans (by norm_num)
      have hyH_eq : torusThickMap (torusThickInvTheta yH) (torusThickInvPhi yH) (torusThickInvV yH) = yH :=
        torusThickMap_torusThickInv hyH_dom
      have hC_eq : C.disc.framing p = (Qv.Q.cornerChart m).chart.scaledEmbed
          (swarmParTorusMap sgnV1 α ρ (torusThickMap (torusThickInvTheta yH) (torusThickInvPhi yH) (torusThickInvV yH))) := by
        rw [← C.disc.extMap_eq p, ← tr.hGH (handleToEuc4 p) hW_p]
        change (S1.t k).torusMap j yH = _
        conv_lhs => rw [← hyH_eq]
        rw [(hEq_ext ⟨torusThickInvTheta yH, mem_sphere_zero_iff_norm.mpr hθ1⟩
            ⟨torusThickInvPhi yH, mem_sphere_zero_iff_norm.mpr hφ1⟩ (torusThickInvV yH) hQ_gt hv_lt_ext).2,
          (SwarmV5.swarmLiftParTorus Qv hLift m sgnV1 hα hρ0 hρ).torusMap_eq]
      rw [hC_eq]
      exact cdxUltra25_parTorus_off_v6KbB_of_wall Qv hLift hCorner_pw hα0 hα200 hρ0 hρ8
        ⟨torusThickInvTheta yH, mem_sphere_zero_iff_norm.mpr hθ1⟩
        ⟨torusThickInvPhi yH, mem_sphere_zero_iff_norm.mpr hφ1⟩ hv0_54 hv1_54
        (cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half hv_gt1 hv1_lt.le)
    let K_in : Set Euc4 := (fun u : ClosedD2 => euc2ProdToEuc4 (u.1, 0)) '' {u : ClosedD2 | ‖(u : Euc 2)‖ ≤ r_rad}
    have hKin_cpt : IsCompact K_in :=
      ((isClosed_le continuous_subtype_val.norm continuous_const).isCompact).image
        (euc2ProdToEuc4CLM.continuous.comp (continuous_subtype_val.prodMk continuous_const))
    have hB_cl : IsClosed (v6StepDKbB Qv) := by
      have hAtt_cpt : CompactSpace attachingRegion :=
        isCompact_iff_compactSpace.mp
          (isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)).isCompact
      refine (Qv.Q.transverse_lf.subset fun m =>
        ((Qv.Q.transverseSurface m).body.basisB_subset _).trans
         (Set.subset_union_left.trans Set.subset_union_left)).isClosed_iUnion fun m =>
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface m) (extra05_capBIdx Qv m)).isEmbedding.continuous).isClosed
    have hU_open : IsOpen (C.disc.extMap ⁻¹' (v6StepDKbB Qv)ᶜ) :=
      hB_cl.isOpen_compl.preimage C.disc.contMDiff_extMap.continuous
    have hKin_sub : K_in ⊆ C.disc.extMap ⁻¹' (v6StepDKbB Qv)ᶜ := by
      rintro _ ⟨u, hu, rfl⟩
      change C.disc.extMap (handleToEuc4 (u, ⟨0, mem_closedBall_self zero_le_one⟩)) ∉ v6StepDKbB Qv
      rw [C.disc.extMap_eq]
      exact Set.disjoint_left.mp hCore_disj ⟨u, mem_ball_zero_iff.mpr (hu.trans_lt hrrad_lt1), rfl⟩
    obtain ⟨δ_in, hδin0, hδin_sub⟩ := hKin_cpt.exists_thickening_subset_open hU_open hKin_sub
    refine ⟨r_rad, min 1 (δ_in / 2), hrrad_ge, hrrad_lt1, lt_min zero_lt_one (half_pos hδin0), min_le_left _ _,
      fun {ρ' r₀} hρ'0 hρ'1 hr0 hr1 hr_le hρ_le => ?_⟩
    rw [Set.disjoint_left]
    rintro _ ⟨p, hpOpen, rfl⟩
    let s : ℝ := thinNormalScale ρ' r₀ ‖(p.1 : Euc 2)‖
    have hs0 : 0 ≤ s := le_trans hρ'0.le (thinNormalScale_bounds hρ'1 _).1
    have hs1 : s ≤ 1 := (thinNormalScale_bounds hρ'1 _).2
    let q : StandardHandle := (p.1, ⟨s • (p.2 : Euc 2), by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg hs0]
      nlinarith [mem_closedBall_zero_iff.mp p.2.2, norm_nonneg (p.2 : Euc 2)]⟩)
    have hthin_eq : (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing p = C.disc.framing q := by
      rw [← (C.thinNormal hρ'0 hρ'1 hr0 hr1).disc.extMap_eq p, ← C.disc.extMap_eq q]
      change C.disc.extMap (thinNormalMap4D ρ' r₀ (handleToEuc4 p)) = C.disc.extMap (handleToEuc4 q)
      congr 1; ext i; fin_cases i <;> simp [thinNormalMap4D, handleToEuc4, euc2ProdToEuc4, euc4ToEuc2Prod, mkEuc2, mkEuc4, q, s]
    rw [hthin_eq]
    by_cases hge : r_rad ≤ ‖(p.1 : Euc 2)‖
    · exact hOuter_disj q hge (mem_ball_zero_iff.mp hpOpen)
    · push Not at hge
      have hs_eq : s = ρ' := thinNormalScale_eq_rho hr1 (hge.le.trans hr_le)
      rw [← C.disc.extMap_eq q]
      apply hδin_sub
      refine Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (p.1.1, 0), ⟨p.1, hge.le, rfl⟩, ?_⟩
      rw [dist_eq_norm]
      have hsub : handleToEuc4 q - euc2ProdToEuc4 (p.1.1, 0) = euc2ProdToEuc4 (0, s • p.2.1) := by
        ext i; fin_cases i <;> simp [handleToEuc4, euc2ProdToEuc4, mkEuc4, q]
      rw [hsub]
      have hsq : ‖euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)‖ ^ 2 = ‖s • p.2.1‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Fin.sum_univ_two]
        simp [euc2ProdToEuc4, mkEuc4]
      have hnm : ‖euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)‖ = s * ‖(p.2 : Euc 2)‖ := by
        have h1 : ‖s • p.2.1‖ = s * ‖(p.2 : Euc 2)‖ := by rw [norm_smul, Real.norm_of_nonneg hs0]
        nlinarith [norm_nonneg (euc2ProdToEuc4 ((0 : Euc 2), s • p.2.1)), norm_nonneg (s • p.2.1)]
      rw [hnm, hs_eq]
      have hp2 : ‖(p.2 : Euc 2)‖ ≤ 1 := mem_closedBall_zero_iff.mp p.2.2
      have hρ_lt : ρ' < δ_in := (hρ_le.trans (min_le_right _ _)).trans_lt (half_lt_self hδin0)
      nlinarith [norm_nonneg (p.2 : Euc 2)]



/-- Global, branchwise simultaneous open-base thresholds from the generic caps,
without a shell plan. The bounds hold for every further thinning and, by
restriction, for every punctured subset of the open base. -/
theorem cdxUltra25_generic_open_base_thresholds
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hCorner_pw : Pairwise fun k₁ k₂ : Qv.Q.S.κ =>
      Disjoint (Qv.Q.cornerChart k₁).chart.imgBall (Qv.Q.cornerChart k₂).chart.imgBall)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (outCaps : Sub24OutwardCaps Qv hLift)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hExt : V0Stage1ExtClear S1)
    (sep : Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1)
    (G : Extra05EGenericCapFamily (s2bParBdry (S1 := S1) (hG_eq := sep.hG_eq))
      (s2bInitCap sep) P.orient (s2bZopen Qv S1) (s2bZcore sep)) :
    ∀ x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq,
      ∃ (r_open ρ_open : ℝ), 1 / 2 ≤ r_open ∧ r_open < 1 ∧
        0 < ρ_open ∧ ρ_open ≤ 1 ∧
        ∀ {ρ' r₀ : ℝ} (hρ'0 : 0 < ρ') (hρ'1 : ρ' ≤ 1) (hr0 : 0 < r₀) (hr1 : r₀ < 1),
          r_open ≤ r₀ → ρ' ≤ ρ_open →
          Disjoint (((G.C x).thinNormal hρ'0 hρ'1 hr0 hr1).disc.framing ''
            {p : StandardHandle | (p.1 : Euc 2) ∈ OpenD2})
            (v6StepDKbB Qv ∪ ((S1.t x.1).torusMap (s2bParBranchTorusIdx x).2.1 '' modelPuncturedTorus4D)) := by
  classical
  obtain ⟨V⟩ := s2b_exists_parTorusVoronoiData Qv hLift S1
  intro x
  obtain ⟨tr⟩ := s2b_exists_parBranch_collarTransition G V x
  let t := s2bParBranchTorusIdx x
  have hCoreB : Disjoint ((G.C x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      (v6StepDKbB Qv) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hB
    rcases mem_iUnion.mp hB with ⟨m, hm⟩
    exact G.open_disj x u hu (Or.inl (Or.inr (Or.inl (Or.inr (mem_iUnion.mpr ⟨m, Or.inr hm⟩)))))
  have hCoreT : Disjoint ((G.C x).disc.core '' {u : ClosedD2 | (u : Euc 2) ∈ OpenD2})
      ((S1.t x.1).torusMap t.2.1 '' modelPuncturedTorus4D) := by
    rw [Set.disjoint_left]
    rintro _ ⟨u, hu, rfl⟩ hT
    exact G.open_disj x u hu (Or.inl (Or.inl (mem_iUnion.mpr ⟨x.1,
      S1.stage1_thickening_eq x.1 ▸ Or.inr (mem_iUnion.mpr ⟨t.2.1, hT⟩)⟩)))
  obtain ⟨rb, ρb, hrb, hrb1, hρb, hρb1, hB⟩ := cdxUltra25_open_cap_disj_v6KbB
    Qv hLift hCorner_pw S1 hClear.2.2.1 hExt t.2.2 tr hCoreB
  obtain ⟨rt, ρt, hrt, hrt1, hρt, hρt1, hT⟩ := s2b_open_cap_disj_own_torus
    ((S1.t x.1).htor_cd t.2.1) ((S1.t x.1).htor_dom t.2.1)
    (V.hMod_Vinj t) (V.hVinj_inj t) tr hCoreT
  refine ⟨max rb rt, min ρb ρt, hrb.trans (le_max_left _ _), max_lt hrb1 hrt1,
    lt_min hρb hρt, (min_le_left _ _).trans hρb1, ?_⟩
  intro ρ' r₀ hρ'0 hρ'1 hr0 hr1 hrr hρr
  exact Disjoint.union_right
    (hB hρ'0 hρ'1 hr0 hr1 ((le_max_left _ _).trans hrr) (hρr.trans (min_le_left _ _)))
    (hT hρ'0 hρ'1 hr0 hr1 ((le_max_right _ _).trans hrr) (hρr.trans (min_le_right _ _)))

#print axioms cdxUltra25_generic_open_base_thresholds

#print axioms cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half
#print axioms cdxUltra25_parTorus_off_v6KbB_of_wall
#print axioms cdxUltra25_open_cap_disj_v6KbB
end Poincare4DModern.Core
