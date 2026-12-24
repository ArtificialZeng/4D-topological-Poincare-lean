import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_02_Step0CleanW4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5M2Push_02A_Stage1LocalSetup

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 03A: Stage 1 Local Setup (`SwarmV5FinalStage1LocalSetup`)

Direct adaptation of `#64`'s compiled `SwarmV5M2Push_02A_Stage1LocalSetup` onto `#66`'s non-vacuous
consolidated specification `(fb : SwarmV5FinalBase η_fill P A, pre : SwarmV5FinalM1Pre fb)` and
the Step-0 cleaned Whitney discs `st0 : SwarmV5FinalStep0W fb pre` (plus `hExt : SwarmV5FinalM1ExtraClear fb pre`).

Key adaptations from `#64`'s `02A`:
1. Operates on `st0.W₁` (using `st0.hM_tr`, `st0.hM_clean`, `st0.hbij`) instead of static `W₀`.
2. Replaces `closedBall 0 2` in `swarmV5M2CoreEnv` with `swarmW09CSymCoreUnivBox` so
   `pre.M_par_avoid_foreign_model` applies directly, and adds `swarmV5FinalM2_symCore0_mem_univBox`
   (by closedness of `swarmW09CSymCoreUnivBox` as `ε → 0⁺`).
3. Replaces `{pre.sym_q k}` in `AvoidExtra` with `swarmV5FinalM2AllChartWCore fb` (disjoint from
   `MA_par k ∪ MB_par k` by `pre.M_par_avoid_corner_W`, and containing `pre.sym_q k` and `pkg.q k`!),
   and adds an explicit margin `r_K l > 0` separating every hit `h.x` from the entire compact set
   `swarmV5FinalM2KChart fb l` (simultaneously protecting `x_q l`, `pre.x_sym l`, `BP l`, and
   `cornerChart l '' swarmV5SealBodyModelDisc` on an open neighborhood!).
4. Uses `hExt.M_int_avoid_neck0` + `pre.M_int_avoid_neck_rib k side (1 / 64)` in `AvoidInt`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section SymCore0Helper

/-- Closedness of `swarmW09CSymCoreUnivBox` yields `symCore 0 q.1 ∈ swarmW09CSymCoreUnivBox`
for every `q : SphereS2` outside the `1 / 128` cap cutouts, as the limit of `symModel ε 0 (q.1, 0)`
for `ε → 0⁺`. -/
lemma swarmV5FinalM2_symCore0_mem_univBox (q : SphereS2)
    (hB : 1 / 128 ≤ symRadSqB q.1) (hA : 1 / 128 ≤ symRadSqA q.1) :
    symCore 0 q.1 ∈ swarmW09CSymCoreUnivBox := by
  let ε : ℕ → ℝ := fun n => 1 / (64 * ((n : ℝ) + 1))
  have hε_pos : ∀ n, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_le : ∀ n, ε n ≤ 1 / 64 := fun n => by
    dsimp only [ε]
    have h1 : (64 : ℝ) ≤ 64 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    exact one_div_le_one_div_of_le (by norm_num) h1
  have hε_tend : Tendsto ε atTop (𝓝 (0 : ℝ)) := by
    have hinv : Tendsto (fun n : ℕ => ((n : ℝ) + 1)⁻¹) atTop (𝓝 (0 : ℝ)) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    have hmul : Tendsto (fun n : ℕ => (1 / 64 : ℝ) * ((n : ℝ) + 1)⁻¹) atTop (𝓝 ((1 / 64 : ℝ) * 0)) :=
      tendsto_const_nhds.mul hinv
    rw [mul_zero] at hmul
    refine hmul.congr fun n => ?_
    dsimp only [ε]; field_simp
  have hcont : Continuous (fun t : ℝ => symCore t q.1) := by
    have hcoord : ∀ i : Fin 4, Continuous (fun t : ℝ => symCore t q.1 i) := fun i => by
      fin_cases i <;> simp only [symCore, WithLp.ofLp_toLp] <;> fun_prop
    exact (PiLp.continuous_toLp 2 (fun _ : Fin 4 => ℝ)).comp (continuous_pi hcoord)
  have hmem : ∀ n : ℕ, symCore (ε n) q.1 ∈ swarmW09CSymCoreUnivBox := fun n => by
    rw [← symModel_zero (ε := ε n) (η := 0) q.1]
    exact swarmW09C_symModel_mem_symCoreUnivBox (hε_pos n) (hε_le n) le_rfl (by norm_num)
      q hB hA (by simp)
  exact swarmW09C_isCompact_symCoreUnivBox.isClosed.mem_of_tendsto
    ((hcont.tendsto 0).comp hε_tend) (Eventually.of_forall hmem)

lemma swarmV5FinalM2_symCore_mem_univBox_nonneg {ε : ℝ} (hε0 : 0 ≤ ε) (hε1 : ε ≤ 1 / 64)
    (q : SphereS2) (hB : 1 / 128 ≤ symRadSqB q.1) (hA : 1 / 128 ≤ symRadSqA q.1) :
    symCore ε q.1 ∈ swarmW09CSymCoreUnivBox := by
  rcases hε0.eq_or_lt with rfl | hpos
  · exact swarmV5FinalM2_symCore0_mem_univBox q hB hA
  · rw [← symModel_zero (ε := ε) (η := 0) q.1]
    exact swarmW09C_symModel_mem_symCoreUnivBox hpos hε1 le_rfl (by norm_num) q hB hA (by simp)

/-- Compact model region on `S²` outside the `1 / 64` cap cutouts. -/
def swarmV5FinalM2ModelSphereSet : Set SphereS2 :=
  {q : SphereS2 | 1 / 64 ≤ symRadSqB q.1 ∧ 1 / 64 ≤ symRadSqA q.1}

lemma swarmV5FinalM2_isCompact_modelSphereSet : IsCompact swarmV5FinalM2ModelSphereSet := by
  have : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  exact ((isClosed_le continuous_const (contDiff_symRadSqB.continuous.comp continuous_subtype_val)).inter
    (isClosed_le continuous_const (contDiff_symRadSqA.continuous.comp continuous_subtype_val))).isCompact

end SymCore0Helper

section FinalStage1Setup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

abbrev swarmV5FinalM2WeakenW1
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    (st0 : SwarmV5FinalStep0W fb pre) (l : fb.B.S3.S.κ) :
    CInfFramedDisc (swarmV5M2WeakenBdy (Set.subset_union_left.trans Set.subset_union_left :
      K ⊆ stage3WhitneyObstacle P fb.B.S3.S.F') (fb.B.S3.S.b_W l)) :=
  swarmV5M2WeakenDisc (Set.subset_union_left.trans Set.subset_union_left) (st0.W₁ l)

abbrev swarmV5FinalM2CoreEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).core ∪ Set.range (pre.MB_par k).core ∪
    (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox

abbrev swarmV5FinalM2Stage1Hits
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    {pre : SwarmV5FinalM1Pre fb}
    (st0 : SwarmV5FinalStep0W fb pre) (l : fb.B.S3.S.κ) :
    Set (fb.B.S3.S.κ × Bool × ClosedD2 × ClosedD2) :=
  {h | (st0.W₁ l).core h.2.2.1 = (swarmV5FinalM2ParDisc pre h.1 h.2.1).core h.2.2.2}

abbrev swarmV5FinalM2AvoidExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  Set.range (swarmV5FinalM2ParDisc pre k (!side)).core ∪
  (⋃ k' ∈ {k' : fb.B.S3.S.κ | k' ≠ k}, swarmV5FinalM2CoreEnv pre k') ∪
  stage3WhitneyObstacle P fb.B.S3.S.F' ∪
  (⋃ m : fb.B.S3.S.κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : fb.B.S3.S.κ, swarmV5FinalM2BodySet fb m) ∪
  (⋃ m : fb.B.S3.S.κ, ⋃ b : Bool,
    fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m : fb.B.S3.S.κ,
    (fb.B.S3.S.whitney m).framing '' {p : StandardHandle | fb.B.S3.bandStart m ≤ ‖(p.1 : Euc 2)‖}) ∪
  swarmV5FinalM2AllChartWCore fb

abbrev swarmV5FinalM2AvoidInt
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) ∪
    swarmV5FinalM2AvoidExtra fb pre k side

lemma swarmV5FinalM2_clifford_mem_closedBall2 :
    DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
  rw [mem_closedBall_zero_iff]
  have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
  nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]

lemma swarmV5FinalM2_symq_mem_allChartWCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) :
    pre.sym_q k ∈ swarmV5FinalM2AllChartWCore fb :=
  Set.mem_iUnion.mpr ⟨k, ⟨pre.x_sym k, pre.x_sym_hit k⟩,
    pre.C_par_ball2_sub_corner4 k ⟨DiffTop.cliffordParam 1 (0, 0),
      swarmV5FinalM2_clifford_mem_closedBall2, rfl⟩⟩

/-- Local Stage 0–1 setup across all transverse hits `(l, h)` of `st0.W₁ l` with `MA_par/MB_par`. -/
structure SwarmV5FinalStage1LocalSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (st0 : SwarmV5FinalStep0W fb pre) where
  hEnv_cpt : ∀ k, IsCompact (pre.closedEnvelope k)
  hsymq_mem_cl2 : ∀ k, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2
  hHits_fin : ∀ l, (swarmV5FinalM2Stage1Hits st0 l).Finite
  r_K : fb.B.S3.S.κ → ℝ
  r_sep : ∀ l, swarmV5FinalM2Stage1Hits st0 l → ℝ
  hr_K_pos : ∀ l, 0 < r_K l
  hr_sep_pos : ∀ l h, 0 < r_sep l h
  hr_sep_band : ∀ l h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h < fb.B.S3.bandStart l
  hr_sep_K : ∀ l h, ∀ y ∈ swarmV5FinalM2KChart fb l,
    r_sep l h + r_K l ≤ dist (h.1.2.2.1 : Euc 2) y
  hr_sep_pw : ∀ l (h₁ h₂ : swarmV5FinalM2Stage1Hits st0 l), h₁ ≠ h₂ →
    r_sep l h₁ + r_sep l h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)
  D_hit : ∀ l (h : swarmV5FinalM2Stage1Hits st0 l),
    SwarmW13SingleHitStage01 (swarmV5FinalM2WeakenW1 st0 l) (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1)
      h.1.2.2.1.1 h.1.2.2.2.1 (fb.B.S3.bandStart l)
  hD_rmax : ∀ l h, (D_hit l h).r_h ≤ r_sep l h / 3
  hD_avExtra : ∀ l h, Disjoint (D_hit l h).Supp01 (swarmV5FinalM2AvoidExtra fb pre h.1.1 h.1.2.1)
  hD_coreExtra : ∀ l h,
    Disjoint ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmV5FinalM2AvoidExtra fb pre h.1.1 h.1.2.1)
  hD_avInt : ∀ l h,
    Disjoint ((st0.W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
      (swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1)
  hD_mintInt : ∀ l h,
    Disjoint ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
        {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
          ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1)
  hD_annInt : ∀ l h (u v : Euc 2),
    (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h → ‖v‖ < 3 / 2 →
    (st0.W₁ l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉
      swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1

set_option maxHeartbeats 2400000 in
/-- **Stage 1 Local Setup Builder (`swarmV5FinalM2_exists_stage1LocalSetup`)**:
Adapts `SwarmV5M2Push_02A.swarmV5M2_exists_stage1LocalSetup` onto `(fb, pre, st0, hExt)`, reusing
`Part1E.swarmW13_exists_singleHit_stage01` and `#64`'s finiteness helpers verbatim. -/
theorem swarmV5FinalM2_exists_stage1LocalSetup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (st0 : SwarmV5FinalStep0W fb pre)
    (hM_neck0 : ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
      (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
        (pre.C_par k).scaledEmbed '' symNeckSet 0) :
    Nonempty (SwarmV5FinalStage1LocalSetup fb pre st0) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fb.B.S3.S.whitney
  let W₁ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := st0.W₁
  let bS : κ → ℝ := fb.B.S3.bandStart
  have hParCore_eq : ∀ k (s : Bool) (u : ClosedD2),
      (swarmV5FinalM2ParDisc pre k s).core u = (if s then (pre.MB_par k).core else (pre.MA_par k).core) u := by
    intro k s u; cases s <;> rfl
  -- 0. Compactness and closedness of ambient sets
  have hCpar_cl2_cpt : ∀ k : κ, IsCompact ((pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2) := fun k =>
    (isCompact_closedBall (0 : Euc4) 2).image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
        (Metric.closedBall_subset_ball (by norm_num)))
  have hCpar_univ_cpt : ∀ k : κ, IsCompact ((pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox) := fun k =>
    swarmW09C_isCompact_symCoreUnivBox.image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
        (swarmW09C_symCoreUnivBox_subset_ball2.trans (Metric.ball_subset_ball (by norm_num))))
  have hEnv_cpt : ∀ k : κ, IsCompact (pre.closedEnvelope k) := fun k =>
    ((isCompact_range (pre.MA_par k).framing.continuous).union
      (isCompact_range (pre.MB_par k).framing.continuous)).union (hCpar_cl2_cpt k)
  have hCoreEnv_sub : ∀ k, swarmV5FinalM2CoreEnv pre k ⊆ pre.closedEnvelope k := fun k =>
    Set.union_subset_union
      (Set.union_subset_union (pre.MA_par k).range_core_subset (pre.MB_par k).range_core_subset)
      (Set.image_mono (swarmW09C_symCoreUnivBox_subset_ball2.trans Metric.ball_subset_closedBall))
  have hCoreEnv_cl : ∀ k, IsClosed (swarmV5FinalM2CoreEnv pre k) := fun k =>
    (((isCompact_range (pre.MA_par k).core.continuous).union
      (isCompact_range (pre.MB_par k).core.continuous)).union (hCpar_univ_cpt k)).isClosed
  have hCoreEnv_lf : LocallyFinite (swarmV5FinalM2CoreEnv pre) := pre.env_lf.subset hCoreEnv_sub
  have hObs_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion
        fun i => (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have hColAll_cl : IsClosed (⋃ m : κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus :=
      isCompact_iff_compactSpace.mp
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    exact fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBodyPuncAll_cl : IsClosed (⋃ m : κ, swarmV5FinalM2BodySet fb m) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m =>
      fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion fun m =>
      ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have hOuterMerAll_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool,
        fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
      refine fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => ?_
      rintro _ ⟨p, hp, rfl⟩
      cases b
      · left; right; exact ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩
    exact hlf.isClosed_iUnion fun m => isClosed_iUnion_of_finite fun b => by
      have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
      cases b
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
      · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hWBandAll_cl : IsClosed (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    (fb.B.S3.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
        (W₀ m).framing.continuous).isClosed
  have hsymq_mem_cl2 : ∀ k : κ, pre.sym_q k ∈ (pre.C_par k).scaledEmbed '' Metric.closedBall (0 : Euc4) 2 :=
    fun k => ⟨DiffTop.cliffordParam 1 (0, 0), swarmV5FinalM2_clifford_mem_closedBall2, rfl⟩
  -- 1. Finite hit set `Hits l` and pairwise-separated radii `r_sep l h` + `r_K l`
  let Hits := swarmV5FinalM2Stage1Hits st0
  have hHit_x_inj : ∀ l h₁ h₂, h₁ ∈ Hits l → h₂ ∈ Hits l → h₁.2.2.1 = h₂.2.2.1 → h₁ = h₂ := by
    intro l ⟨k₁, s₁, x₁, u₁⟩ ⟨k₂, s₂, x₂, u₂⟩ h₁ h₂ hxEq
    dsimp only at hxEq; subst hxEq
    have hcl := (st0.hM_clean l k₁ s₁ x₁ u₁ h₁).2.2.2
    have h₁' : (W₁ l).core x₁ = (if s₁ then (pre.MB_par k₁).core else (pre.MA_par k₁).core) u₁ :=
      h₁.trans (hParCore_eq k₁ s₁ u₁)
    have h₂' : (W₁ l).core x₁ = (if s₂ then (pre.MB_par k₂).core else (pre.MA_par k₂).core) u₂ :=
      h₂.trans (hParCore_eq k₂ s₂ u₂)
    have hEqM := h₁'.symm.trans h₂'
    by_cases hks : (k₁, s₁) = (k₂, s₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact absurd (pre.M_self_dp_in_bad k₁ s₁ u₁ u₂ hu hEqM).1 hcl
    · exact absurd (pre.M_cross_in_bad k₁ k₂ s₁ s₂ u₁ u₂ hks hEqM) hcl
  have hHits_fin : ∀ l : κ, (Hits l).Finite := fun l => by
    let NearK : Set κ := {k : κ | (Set.range (W₁ l).core ∩ pre.closedEnvelope k).Nonempty}
    have hNearK_fin : NearK.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (isCompact_range (W₁ l).core.continuous)
    have hPair_fin : ∀ (k : κ) (s : Bool),
        {p : ClosedD2 × ClosedD2 | (W₁ l).core p.1 = (swarmV5FinalM2ParDisc pre k s).core p.2}.Finite := by
      intro k s
      have hint : ∀ x u : ClosedD2, (W₁ l).core x = (swarmV5FinalM2ParDisc pre k s).core u →
          ‖(x : Euc 2)‖ < 1 ∧ ‖(u : Euc 2)‖ < 1 := fun x u hEq =>
        let hb := st0.hM_clean l k s x u hEq
        ⟨hb.1.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num)), hb.2.2.1.trans (by norm_num)⟩
      exact swarmV5M2_finite_transverse_disc_hits P.orient (W₁ l) (swarmV5FinalM2ParDisc pre k s)
        (st0.hbij l) hint (st0.hM_tr l k s)
    refine (hNearK_fin.biUnion fun k _ => Set.finite_iUnion fun s => (hPair_fin k s).image
      (fun p : ClosedD2 × ClosedD2 => (k, s, p.1, p.2))).subset ?_
    rintro ⟨k, s, x, u⟩ hMem
    refine Set.mem_iUnion₂.mpr ⟨k, ⟨(W₁ l).core x, ⟨x, rfl⟩, ?_⟩,
      Set.mem_iUnion.mpr ⟨s, ⟨(x, u), hMem, rfl⟩⟩⟩
    rw [hMem]; cases s
    · exact Or.inl (Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩))
    · exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩))
  have hSep_ex : ∀ l : κ, ∃ (r_K_l : ℝ) (r_sep : Hits l → ℝ),
      0 < r_K_l ∧ (∀ h, 0 < r_sep h) ∧
      (∀ h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep h < bS l) ∧
      (∀ h, ∀ y ∈ swarmV5FinalM2KChart fb l, r_sep h + r_K_l ≤ dist (h.1.2.2.1 : Euc 2) y) ∧
      (∀ h₁ h₂ : Hits l, h₁ ≠ h₂ → r_sep h₁ + r_sep h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)) := by
    intro l
    have hρK_ex : ∀ h : Hits l, ∃ ρ : ℝ, 0 < ρ ∧
        ∀ y ∈ swarmV5FinalM2KChart fb l, ρ ≤ dist (h.1.2.2.1 : Euc 2) y := by
      intro h
      have hnotK : (h.1.2.2.1 : Euc 2) ∉ swarmV5FinalM2KChart fb l :=
        (st0.hM_clean l h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2).2.1
      obtain ⟨ρ, hρ_pos, hball⟩ :=
        Metric.isOpen_iff.mp (swarmV5FinalM2_KChart_closed fb l).isOpen_compl _ hnotK
      refine ⟨ρ, hρ_pos, fun y hy => ?_⟩
      by_contra hlt; push Not at hlt
      exact hball (by rwa [Metric.mem_ball, dist_comm]) hy
    choose ρK hρK_pos hρK_le using hρK_ex
    let _ : Fintype (Hits l) := (hHits_fin l).fintype
    let F : Finset (Hits l) := Finset.univ
    let Dists : Finset ℝ :=
      ((F ×ˢ F).filter fun p => p.1 ≠ p.2).image (fun p => dist (p.1.1.2.2.1 : Euc 2) (p.2.1.2.2.1 : Euc 2)) ∪
      F.image (fun h => bS l - ‖(h.1.2.2.1 : Euc 2)‖) ∪
      F.image ρK ∪ {1 / 2}
    have hDists_ne : Dists.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hDists_pos : ∀ d ∈ Dists, 0 < d := by
      intro d hd
      rcases Finset.mem_union.mp hd with hd123 | hd4
      · rcases Finset.mem_union.mp hd123 with hd12 | hd3
        · rcases Finset.mem_union.mp hd12 with hd1 | hd2
          · obtain ⟨⟨h₁, h₂⟩, hp, rfl⟩ := Finset.mem_image.mp hd1
            have hne := (Finset.mem_filter.mp hp).2
            exact dist_pos.mpr fun heq => hne (Subtype.ext (hHit_x_inj l h₁.1 h₂.1 h₁.2 h₂.2 (Subtype.ext heq)))
          · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hd2
            exact sub_pos.mpr (st0.hM_clean l h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2).1
        · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hd3
          exact hρK_pos h
      · rw [Finset.mem_singleton.mp hd4]; norm_num
    let δ : ℝ := (Dists.inf' hDists_ne id) / 4
    have hδ_pos : 0 < δ := by
      have : 0 < Dists.inf' hDists_ne id := (Finset.lt_inf'_iff hDists_ne).mpr hDists_pos
      dsimp only [δ]; linarith
    have hδ_le : ∀ d ∈ Dists, 4 * δ ≤ d := fun d hd => by
      have : Dists.inf' hDists_ne id ≤ d := Finset.inf'_le id hd
      dsimp only [δ]; linarith
    refine ⟨δ, fun _ => δ, hδ_pos, fun _ => hδ_pos, ?_, ?_, ?_⟩
    · intro h
      have hmem : bS l - ‖(h.1.2.2.1 : Euc 2)‖ ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩)))
      linarith [hδ_le _ hmem]
    · intro h y hy
      have hmem : ρK h ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨h, Finset.mem_univ _, rfl⟩))
      linarith [hδ_le _ hmem, hρK_le h y hy]
    · intro h₁ h₂ hne
      have hmem : dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2) ∈ Dists :=
        Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(h₁, h₂), Finset.mem_filter.mpr
            ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩, rfl⟩)))
      linarith [hδ_le _ hmem]
  choose r_K r_sep hr_K_pos hr_sep_pos hr_sep_band hr_sep_K hr_sep_pw using hSep_ex
  -- 2. Closed avoidance sets `AvoidExtra` and `AvoidInt`
  have hAvoidExtra_cl : ∀ k side, IsClosed (swarmV5FinalM2AvoidExtra fb pre k side) := fun k side => by
    have hOpp_cl : IsClosed (Set.range (swarmV5FinalM2ParDisc pre k (!side)).core) :=
      (isCompact_range (swarmV5FinalM2ParDisc pre k (!side)).core.continuous).isClosed
    have hFor_cl : IsClosed (⋃ k' ∈ {k' : κ | k' ≠ k}, swarmV5FinalM2CoreEnv pre k') := by
      have : (⋃ k' ∈ {k' : κ | k' ≠ k}, swarmV5FinalM2CoreEnv pre k') =
          ⋃ k' : {k' : κ // k' ≠ k}, swarmV5FinalM2CoreEnv pre k'.1 := by ext x; simp
      rw [this]; exact (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => hCoreEnv_cl k'.1
    exact ((((((hOpp_cl.union hFor_cl).union hObs_cl).union hColAll_cl).union
      hBodyPuncAll_cl).union hOuterMerAll_cl).union hWBandAll_cl).union
        (swarmV5FinalM2_allChartWCore_closed fb)
  have hAvoidExtra_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ < 15 / 16),
      u ∉ pre.M_bad k side →
      (swarmV5FinalM2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmV5FinalM2AvoidExtra fb pre k side := by
    intro k side u hu hnot hIn
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    have hMfr : (swarmV5FinalM2ParDisc pre k side).core uc ∈
        Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing := by
      cases side
      · exact Or.inl ((pre.MA_par k).range_core_subset ⟨uc, rfl⟩)
      · exact Or.inr ((pre.MB_par k).range_core_subset ⟨uc, rfl⟩)
    rcases hIn with ((((((hOpp | hFor) | hObs) | hCol) | hBP) | hMer) | hWB) | hChart
    · obtain ⟨a, ha⟩ := hOpp
      rw [hParCore_eq, hParCore_eq] at ha
      exact hnot (pre.M_cross_in_bad k k side (!side) uc a (by cases side <;> simp) ha.symm)
    · obtain ⟨k', hk', hk'm⟩ := Set.mem_iUnion₂.mp hFor
      rcases hk'm with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side false uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · rw [hParCore_eq] at ha
        exact hnot (pre.M_cross_in_bad k k' side true uc a (fun h => hk' (congrArg Prod.fst h).symm) ha.symm)
      · exact Set.disjoint_left.mp (pre.M_par_avoid_foreign_model k k' (Ne.symm hk')) hMfr hCh
    · exact Set.disjoint_left.mp (pre.M_par_avoid_obs k) hMfr hObs
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCol
      exact Set.disjoint_left.mp (pre.M_par_avoid_collar k m) hMfr hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hBP
      exact Set.disjoint_left.mp (pre.M_par_avoid_orig_body_punc k m) hMfr hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hMer; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (pre.M_par_avoid_outer_meridian k m b) hMfr hb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hWB
      exact Set.disjoint_left.mp (pre.M_par_avoid_whitney_band k m) hMfr hm
    · obtain ⟨m, hWm, hCm⟩ := Set.mem_iUnion.mp hChart
      have hMs : (swarmV5FinalM2ParDisc pre k side).core uc ∈
          Set.range (if side then (pre.MB_par k).framing else (pre.MA_par k).framing) := by
        cases side
        · exact (pre.MA_par k).range_core_subset ⟨uc, rfl⟩
        · exact (pre.MB_par k).range_core_subset ⟨uc, rfl⟩
      exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k m side) ⟨hMs, hWm⟩ hCm
  have hAvoidInt_cl : ∀ k side, IsClosed (swarmV5FinalM2AvoidInt fb pre k side) := fun k side => by
    have hcpt : IsCompact (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) :=
      (isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)
    have hsub : symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0 ⊆ Metric.ball (0 : Euc4) 4 :=
      Set.union_subset (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4)
        (by rintro _ ⟨q, _, rfl⟩
            exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q))
    exact (hcpt.image_of_continuousOn
      ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono hsub)).isClosed.union
        (hAvoidExtra_cl k side)
  have hAvoidInt_disj : ∀ (k : κ) (side : Bool) (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2),
      u ∉ pre.M_bad k side →
      (swarmV5FinalM2ParDisc pre k side).core ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmV5FinalM2AvoidInt fb pre k side := by
    intro k side u hu hnot hIn
    let uc : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rcases hIn with ⟨z, hz, hzEq⟩ | hEx
    · rw [hParCore_eq] at hzEq
      rcases hz with (hB | hA) | hN
      · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl uc hu
          ⟨z, Or.inl (Or.inr hB), hzEq⟩
      · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl uc hu
          ⟨z, Or.inr hA, hzEq⟩
      · exact hM_neck0 k side uc hu ⟨z, hN, hzEq⟩
    · exact hAvoidExtra_disj k side u (by linarith) hnot hEx
  -- 3. Construct Stage 0–1 for every `(l, h)` via `Part1E.swarmW13_exists_singleHit_stage01`
  have hStage01_ex : ∀ (l : κ) (h : Hits l),
      ∃ D : SwarmW13SingleHitStage01 (swarmV5FinalM2WeakenW1 st0 l) (swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1)
          h.1.2.2.1.1 h.1.2.2.2.1 (bS l),
        D.r_h ≤ r_sep l h / 3 ∧
        Disjoint D.Supp01 (swarmV5FinalM2AvoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmV5FinalM2AvoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint ((W₁ l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h})
          (swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1) ∧
        Disjoint
          ((swarmV5FinalM2ParDisc pre h.1.1 h.1.2.1).framing ''
            {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1) ∧
        (∀ u v : Euc 2, D.r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < D.r_h → ‖v‖ < 3 / 2 →
          (W₁ l).extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉ swarmV5FinalM2AvoidInt fb pre h.1.1 h.1.2.1) := by
    intro l ⟨⟨k, side, x, u⟩, hMem⟩
    have hcl := st0.hM_clean l k side x u hMem
    have hR_le1 : bS l ≤ 1 := (fb.B.S3.bandStart_lt_half l).le.trans (by norm_num)
    have hseg_notF : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) →
        (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ pre.M_bad k side := fun t htl hth hF => by
      have hlt := pre.M_bad_sub_half k side _ hF
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
    have hParBij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmV5FinalM2ParDisc pre k side).extMap (handleToEuc4 p)) ∘
          (swarmV5FinalM2ParDisc pre k side).extMap) (handleToEuc4 p)) := by
      cases side
      · exact pre.MA_par_bij k
      · exact pre.MB_par_bij k
    have hSelfBad : ∀ a b : ClosedD2, a ≠ b →
        (swarmV5FinalM2ParDisc pre k side).core a = (swarmV5FinalM2ParDisc pre k side).core b →
        a.1 ∈ pre.M_bad k side ∧ b.1 ∈ pre.M_bad k side := fun a b hab hEq => by
      rw [hParCore_eq, hParCore_eq] at hEq
      exact pre.M_self_dp_in_bad k side a b hab hEq
    obtain ⟨D, hrmax, hS, hCore, _, hWint, hMint, hAnn⟩ := swarmW13_exists_singleHit_stage01
      (swarmV5FinalM2WeakenW1 st0 l) (swarmV5FinalM2ParDisc pre k side) (st0.hbij l) hParBij
      hcl.1 hR_le1 (hcl.2.2.1.trans (by norm_num))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMem)
      (st0.hM_tr l k side x u) (pre.M_bad_fin k side) hcl.2.2.2 hseg_notF hSelfBad
      (hAvoidExtra_cl k side) (hAvoidExtra_disj k side)
      (hAvoidInt_cl k side) (hAvoidInt_disj k side)
      (hAvoidInt_disj k side u.1 hcl.2.2.1.le hcl.2.2.2)
      (div_pos (hr_sep_pos l ⟨(k, side, x, u), hMem⟩) (by norm_num : (0 : ℝ) < 3))
    exact ⟨D, hrmax, hS, hCore, hWint, hMint, hAnn⟩
  choose D_hit hD_rmax hD_avExtra hD_coreExtra hD_avInt hD_mintInt hD_annInt using hStage01_ex
  exact ⟨{
    hEnv_cpt := hEnv_cpt
    hsymq_mem_cl2 := hsymq_mem_cl2
    hHits_fin := hHits_fin
    r_K := r_K
    r_sep := r_sep
    hr_K_pos := hr_K_pos
    hr_sep_pos := hr_sep_pos
    hr_sep_band := hr_sep_band
    hr_sep_K := hr_sep_K
    hr_sep_pw := hr_sep_pw
    D_hit := D_hit
    hD_rmax := hD_rmax
    hD_avExtra := hD_avExtra
    hD_coreExtra := hD_coreExtra
    hD_avInt := hD_avInt
    hD_mintInt := hD_mintInt
    hD_annInt := hD_annInt
  }⟩

end FinalStage1Setup

#print axioms swarmV5FinalM2_symCore0_mem_univBox
#print axioms swarmV5FinalM2_exists_stage1LocalSetup

end Poincare4DModern.Core
