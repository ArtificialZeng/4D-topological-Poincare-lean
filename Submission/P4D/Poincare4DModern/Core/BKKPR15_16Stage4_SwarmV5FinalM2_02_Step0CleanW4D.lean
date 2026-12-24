import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5FinalM2_01_AdapterAudit4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# AGY #69 — Frontier #2 Final M2 Module 02: Step 0 Clean Whitney Discs (`W₀ → W₁`)

Applies `#64`'s compiled fixed-compact collar-shear engine `swarmV5M2_disc_make_transverse_fixCompact`
(`SwarmV5M2Push_03B`) independently to each `W₀ l` outside
`K_chart l := (W₀ l).core ⁻¹' (cornerChart l '' closedBall 0 4)` and `{bandStart l ≤ ‖p.1‖}`
(which `fb.hQNF_own_inj`, `fb.Q.hQNF_foreign`, `fb.U_avoid_whitney_in_chart`, and
`pre.M_par_avoid_corner_W` guarantee is 100% hit-free and self-dp-free!).

Produces `SwarmV5FinalStep0W fb pre` achieving:
- `W₁ l ⋔ MA_par k / MB_par k` everywhere;
- `hM_clean`: every hit lies in `‖x‖ < bandStart l`, `x.1 ∉ K_chart l`, `‖u‖ < 1/2`,
  `u.1 ∉ pre.M_bad k s`;
- Exact preservation on an open neighborhood `V_fix l ⊇ K_chart l` (fixing `x_q l`, `pre.x_sym l`,
  `BP l`, and `cornerChart l '' swarmV5SealBodyModelDisc`!) and `{bandStart l ≤ ‖p.1‖}`;
- Avoidance of `swarmV5FinalM2AllChartWCore fb`, all collars, `BP`, outer raw meridians, own band,
  foreign outer bands, `C_par k '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)`, and `M_par` collars
  `{1/2 ≤ ‖u‖}` outside `K_chart l`;
- `Set.range (W₁ l).framing ⊆ Set.range (W₀ l).framing` (preserving `W_small_doubleFine` and `lf`!).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Step0CleanW

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

abbrev swarmV5FinalM2BodySet
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (m : fb.B.S3.S.κ) : Set M :=
  (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing

abbrev swarmV5FinalM2ChartWCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (m : fb.B.S3.S.κ) : Set M :=
  Set.range (fb.B.S3.S.whitney m).core ∩
    (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4

abbrev swarmV5FinalM2AllChartWCore
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) : Set M :=
  ⋃ m : fb.B.S3.S.κ, swarmV5FinalM2ChartWCore fb m

abbrev swarmV5FinalM2KChart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) : Set (Euc 2) :=
  Subtype.val '' {x : ClosedD2 | (fb.B.S3.S.whitney l).core x ∈
    (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4}

abbrev swarmV5FinalM2ParBdy
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) : Bool → FramedDiskBoundary M K
  | false => pre.b_MA_par k
  | true => pre.b_MB_par k

abbrev swarmV5FinalM2ParDisc
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A}
    (pre : SwarmV5FinalM1Pre fb) (k : fb.B.S3.S.κ) :
    (side : Bool) → CInfFramedDisc (swarmV5FinalM2ParBdy pre k side)
  | false => pre.MA_par k
  | true => pre.MB_par k

lemma swarmV5FinalM2_bodySet_subset_chart4
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (m : fb.B.S3.S.κ) :
    swarmV5FinalM2BodySet fb m ⊆
      (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
  have h24 : Metric.ball (0 : Euc4) 2 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num))
  exact Set.union_subset ((fb.B.S3.pkg.lift m).body_in_ball2.trans (Set.image_mono h24))
    ((fb.B.S3.pkg.lift m).puncture_in_ball2.trans (Set.image_mono h24))

lemma swarmV5FinalM2_bodyDisc_subset_closedBall4 :
    swarmV5SealBodyModelDisc ⊆ Metric.closedBall (0 : Euc4) 4 := by
  rintro z ⟨⟨_, hz1, _, hz3⟩, hrad⟩
  rw [mem_closedBall_zero_iff]
  have hb0 : z 0 ^ 2 ≤ 2 * (z 0 - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (z 0 - 2)]
  have hb2 : z 2 ^ 2 ≤ 2 * (z 2 - 1) ^ 2 + 2 := by nlinarith [sq_nonneg (z 2 - 2)]
  have hsq : ‖z‖ ^ 2 ≤ 16 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [hz1, hz3, Real.norm_eq_abs, sq_abs, abs_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, add_zero]
    linarith
  nlinarith [norm_nonneg z]

lemma swarmV5FinalM2_chart4_compact
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (m : fb.B.S3.S.κ) :
    IsCompact ((fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) := by
  let C := (fb.B.S3.pkg.CC.chart m).chart
  have hsc : 4 * C.scale < C.radius := (fb.B.S3.pkg.CC.chart m).scale_four
  have hsub : (fun z : Euc4 => C.center + C.scale • z) '' Metric.closedBall (0 : Euc4) 4 ⊆
      Metric.closedBall C.center C.radius := by
    rintro _ ⟨z, hz, rfl⟩
    rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_smul,
      Real.norm_of_nonneg C.scale_pos.le]
    have hz4 : ‖z‖ ≤ 4 := mem_closedBall_zero_iff.mp hz
    have hmul : C.scale * ‖z‖ ≤ C.scale * 4 := mul_le_mul_of_nonneg_left hz4 C.scale_pos.le
    linarith
  have haff_cont : Continuous (fun z : Euc4 => C.center + C.scale • z) :=
    (continuous_id.const_smul C.scale).const_add C.center
  have hcb_cpt : IsCompact ((fun z : Euc4 => C.center + C.scale • z) '' Metric.closedBall (0 : Euc4) 4) :=
    (isCompact_closedBall (0 : Euc4) 4).image haff_cont
  have himg_eq : C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      C.e.symm '' ((fun z : Euc4 => C.center + C.scale • z) '' Metric.closedBall (0 : Euc4) 4) := by
    rw [← Set.image_comp]; rfl
  rw [himg_eq]
  exact hcb_cpt.image_of_continuousOn (C.e.continuousOn_symm.mono (hsub.trans C.closedBall_subset_target))

lemma swarmV5FinalM2_allChartWCore_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) :
    IsClosed (swarmV5FinalM2AllChartWCore fb) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  refine (fb.B.S3.S.whitney_lf.subset fun m =>
    Set.inter_subset_left.trans (fb.B.S3.S.whitney m).range_core_subset).isClosed_iUnion fun m => ?_
  exact (isCompact_range (fb.B.S3.S.whitney m).core.continuous).isClosed.inter
    (swarmV5FinalM2_chart4_compact fb m).isClosed

lemma swarmV5FinalM2_KChart_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) :
    IsClosed (swarmV5FinalM2KChart fb l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  exact (((swarmV5FinalM2_chart4_compact fb l).isClosed.preimage
    (fb.B.S3.S.whitney l).core.continuous).isCompact.image continuous_subtype_val).isClosed

lemma swarmV5FinalM2_xsym_mem_KChart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb) (l : fb.B.S3.S.κ) :
    (pre.x_sym l).1 ∈ swarmV5FinalM2KChart fb l := by
  refine ⟨pre.x_sym l, ?_, rfl⟩
  change (fb.B.S3.S.whitney l).core (pre.x_sym l) ∈
    (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  rw [pre.x_sym_hit l]
  refine pre.C_par_ball2_sub_corner4 l ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
  nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]

lemma swarmV5FinalM2_q_mem_KChart
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (l : fb.B.S3.S.κ) (x : ClosedD2)
    (hx : (fb.B.S3.S.whitney l).core x = fb.B.S3.pkg.q l) :
    x.1 ∈ swarmV5FinalM2KChart fb l := by
  refine ⟨x, ?_, rfl⟩
  change (fb.B.S3.S.whitney l).core x ∈
    (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  rw [hx, fb.B.S3.pkg.q_eq l]
  refine ⟨DiffTop.cliffordParam 1 (0, 0), ?_, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
  nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]

lemma swarmV5FinalM2_symNeck0_subset_cl2 :
    symNeckSet 0 ⊆ Metric.closedBall (0 : Euc4) 2 := by
  rintro _ ⟨q, _, rfl⟩
  rw [mem_closedBall_zero_iff]
  have hsqS := sphereS2_coord_sq_sum q
  have hq0 : |q.1 0| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q.1 1), sq_nonneg (q.1 2)]
  have hq1 : |q.1 1| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 2)]
  have hq2 : |q.1 2| ≤ 1 := by
    rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (q.1 0), sq_nonneg (q.1 1)]
  have hconv : ∀ a b : ℝ, |a| ≤ 1 → 0 ≤ b → b ≤ 1 → ((1 - b) * a - b) ^ 2 ≤ 1 := fun a b ha hb0 hb1 => by
    have ⟨hlo, hhi⟩ := abs_le.mp ha
    have h1 : -1 ≤ (1 - b) * a - b := by nlinarith
    have h2 : (1 - b) * a - b ≤ 1 := by nlinarith
    nlinarith
  have hmul : ∀ a b : ℝ, |a| ≤ 1 → 0 ≤ b → b ≤ 1 → ((1 - b) * a) ^ 2 ≤ 1 := fun a b ha hb0 hb1 => by
    have ⟨hlo, hhi⟩ := abs_le.mp ha
    have h1 : -1 ≤ (1 - b) * a := by nlinarith
    have h2 : (1 - b) * a ≤ 1 := by nlinarith
    nlinarith
  have hnsq : ‖symCore 0 q.1‖ ^ 2 ≤ 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
    simp only [symCore, zero_mul, add_zero, Real.norm_eq_abs, sq_abs, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val]
    have hb1z := symB1_bounds (q.1 2); have hb2z := symB2_bounds (q.1 2)
    have hb1y := symB1_bounds (q.1 1); have hb2y := symB2_bounds (q.1 1)
    linarith [hconv _ _ hq0 hb1z.1 hb1z.2, hmul _ _ hq2 hb2z.1 hb2z.2,
      hconv _ _ hq0 hb1y.1 hb1y.2, hmul _ _ hq1 hb2y.1 hb2y.2]
  nlinarith [norm_nonneg (symCore 0 q.1)]

/-- Static closed avoidance set used in Step 0 (`W₀ l ↦ W₁ l`). -/
abbrev swarmV5FinalM2Step0ClosedAvoid
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (l : fb.B.S3.S.κ) : Set M :=
  ((fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) ∪
  (⋃ m ∈ {m : fb.B.S3.S.κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : fb.B.S3.S.κ, swarmV5FinalM2BodySet fb m) ∪
  (⋃ m : fb.B.S3.S.κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m ∈ {m : fb.B.S3.S.κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
    {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) ∪
  swarmV5FinalM2AllChartWCore fb ∪
  (⋃ k : fb.B.S3.S.κ, (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)) ∪
  (⋃ k : fb.B.S3.S.κ, ⋃ s : Bool, (swarmV5FinalM2ParDisc pre k s).core ''
    {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖})

lemma swarmV5FinalM2_step0_closedAvoid_closed
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) (l : fb.B.S3.S.κ) :
    IsClosed (swarmV5FinalM2Step0ClosedAvoid fb pre l) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  have h1 : IsClosed ((fb.B.S3.S.outerCollar l).collarMap '' outerCollarClosedHalf) :=
    (isCompact_outerCollarClosedHalf.image (fb.B.S3.S.outerCollar l).isEmbedding.continuous).isClosed
  have h2 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    have : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
    rw [show (⋃ m ∈ {m : κ | m ≠ l}, Set.range (fb.B.S3.S.outerCollar m).collarMap) =
        ⋃ m : {m : κ // m ≠ l}, Set.range (fb.B.S3.S.outerCollar m.1).collarMap by ext x; simp]
    exact (fb.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m.1).isEmbedding.continuous).isClosed
  have h3 : IsClosed (⋃ m : κ, swarmV5FinalM2BodySet fb m) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have h4 : IsClosed (⋃ m : κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun m : κ => ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
        {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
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
  have h5 : IsClosed ((fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}) :=
    ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact.image
      (fb.B.S3.S.whitney l).framing.continuous).isClosed
  have h6 : IsClosed (⋃ m ∈ {m : κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
      {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) := by
    rw [show (⋃ m ∈ {m : κ | m ≠ l}, (fb.B.S3.S.whitney m).core ''
        {x : ClosedD2 | fb.B.S3.bandStart m ≤ ‖(x : Euc 2)‖}) =
        ⋃ m : {m : κ // m ≠ l}, (fb.B.S3.S.whitney m.1).core ''
          {x : ClosedD2 | fb.B.S3.bandStart m.1 ≤ ‖(x : Euc 2)‖} by ext x; simp]
    have hlf : LocallyFinite (fun m : {m : κ // m ≠ l} =>
        (fb.B.S3.S.whitney m.1).core '' {x : ClosedD2 | fb.B.S3.bandStart m.1 ≤ ‖(x : Euc 2)‖}) :=
      (fb.B.S3.S.whitney_lf.comp_injective Subtype.val_injective).subset fun m => by
        rintro _ ⟨x, _, rfl⟩; exact (fb.B.S3.S.whitney m.1).range_core_subset ⟨x, rfl⟩
    exact hlf.isClosed_iUnion fun m =>
      ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (fb.B.S3.S.whitney m.1).core.continuous).isClosed
  have h7 := swarmV5FinalM2_allChartWCore_closed fb
  have h8 : IsClosed (⋃ k : κ, (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)) := by
    have hsub2 : symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0 ⊆ Metric.closedBall (0 : Euc4) 2 :=
      Set.union_subset (Set.union_subset (fun _ hz => mem_closedBall_zero_iff.mpr hz.1)
        (fun _ hz => mem_closedBall_zero_iff.mpr hz.1)) swarmV5FinalM2_symNeck0_subset_cl2
    have hlf : LocallyFinite (fun k : κ =>
        (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)) :=
      pre.env_lf.subset fun k => (Set.image_mono hsub2).trans Set.subset_union_right
    have hcpt_dom : IsCompact (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) :=
      (isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)
    exact hlf.isClosed_iUnion fun k =>
      (hcpt_dom.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (hsub2.trans (Metric.closedBall_subset_ball (by norm_num))))).isClosed
  have h9 : IsClosed (⋃ k : κ, ⋃ s : Bool, (swarmV5FinalM2ParDisc pre k s).core ''
      {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}) := by
    have hlf : LocallyFinite (fun k : κ => ⋃ s : Bool, (swarmV5FinalM2ParDisc pre k s).core ''
        {u : ClosedD2 | (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖}) :=
      pre.env_lf.subset fun k => Set.iUnion_subset fun s => by
        rintro _ ⟨u, _, rfl⟩; cases s
        · exact Or.inl (Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩))
        · exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩))
    exact hlf.isClosed_iUnion fun k => isClosed_iUnion_of_finite fun s =>
      ((isClosed_le continuous_const continuous_subtype_val.norm).isCompact.image
        (swarmV5FinalM2ParDisc pre k s).core.continuous).isClosed
  exact (((((((h1.union h2).union h3).union h4).union h5).union h6).union h7).union h8).union h9

/-- Output of Step 0 cleaning (`W₀ l ↦ W₁ l`). -/
structure SwarmV5FinalStep0W
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb) where
  W₁ : ∀ l : fb.B.S3.S.κ, CInfFramedDisc (fb.B.S3.S.b_W l)
  V_fix : fb.B.S3.S.κ → Set (Euc 2)
  hVf_open : ∀ l, IsOpen (V_fix l)
  hKc_sub : ∀ l, swarmV5FinalM2KChart fb l ⊆ V_fix l
  hVf_map : ∀ l, ∀ u ∈ V_fix l, discCoreMap4D (W₁ l) u = discCoreMap4D (fb.B.S3.S.whitney l) u
  hVf_core : ∀ l (x : ClosedD2), x.1 ∈ V_fix l → (W₁ l).core x = (fb.B.S3.S.whitney l).core x
  hsub : ∀ l, Set.range (W₁ l).framing ⊆ Set.range (fb.B.S3.S.whitney l).framing
  hband_eq : ∀ l (p : StandardHandle), fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖ →
    (W₁ l).framing p = (fb.B.S3.S.whitney l).framing p
  hbij : ∀ l (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W₁ l).extMap (handleToEuc4 p)) ∘ (W₁ l).extMap) (handleToEuc4 p))
  hself_central : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart l ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart l ∧
      x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l
  hself_tr : ∀ l (x y : ClosedD2), x ≠ y → (W₁ l).core x = (W₁ l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (W₁ l)) (discCoreMap4D (W₁ l)) x.1 y.1 ≠ 0
  hcl_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    x.1 ∉ swarmV5FinalM2KChart fb l → (W₁ l).core x ∉ swarmV5FinalM2Step0ClosedAvoid fb pre l
  hM_tr : ∀ l k (s : Bool) (x u : ClosedD2),
    IsManifoldTransverseAt 4 (discCoreMap4D (W₁ l))
      (discCoreMap4D (swarmV5FinalM2ParDisc pre k s)) x.1 u.1
  hM_clean : ∀ l k (s : Bool) (x u : ClosedD2),
    (W₁ l).core x = (swarmV5FinalM2ParDisc pre k s).core u →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart l ∧ x.1 ∉ swarmV5FinalM2KChart fb l ∧
      ‖(u : Euc 2)‖ < 1 / 2 ∧ u.1 ∉ pre.M_bad k s

set_option maxHeartbeats 2400000 in
/-- **Main Step 0 Theorem (`swarmV5FinalM2_exists_step0CleanW`)**:
Reuses `#64`'s compiled `swarmV5M2_disc_make_transverse_fixCompact` (`SwarmV5M2Push_03B`)
independently on each `W₀ l` to construct `SwarmV5FinalStep0W fb pre`. -/
theorem swarmV5FinalM2_exists_step0CleanW
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A)
    (pre : SwarmV5FinalM1Pre fb)
    (hW_neck0 : ∀ k l (x : ClosedD2) (q : SphereS2),
      1 / 64 ≤ symRadSqB q.1 → 1 / 64 ≤ symRadSqA q.1 →
      (fb.B.S3.S.whitney l).core x = (pre.C_par k).scaledEmbed (symCore 0 q.1) →
      l = k ∧ x = pre.x_sym k ∧ q = symHitPole) :
    Nonempty (SwarmV5FinalStep0W fb pre) := by
  classical
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := instCompactSpaceProd
  let κ := fb.B.S3.S.κ
  let W₀ : ∀ l : κ, CInfFramedDisc (fb.B.S3.S.b_W l) := fb.B.S3.S.whitney
  let bS : κ → ℝ := fb.B.S3.bandStart
  have hPar_sub_env : ∀ (k : κ) (s : Bool),
      Set.range (swarmV5FinalM2ParDisc pre k s).core ⊆ pre.closedEnvelope k := fun k s => by
    cases s
    · exact (pre.MA_par k).range_core_subset.trans (Set.subset_union_left.trans Set.subset_union_left)
    · exact (pre.MB_par k).range_core_subset.trans (Set.subset_union_right.trans Set.subset_union_left)
  have hPerL : ∀ l : κ,
      ∃ (D' : CInfFramedDisc (fb.B.S3.S.b_W l)) (V_fix : Set (Euc 2)),
        IsOpen V_fix ∧ swarmV5FinalM2KChart fb l ⊆ V_fix ∧
        (∀ u ∈ V_fix, discCoreMap4D D' u = discCoreMap4D (W₀ l) u) ∧
        (∀ x : ClosedD2, x.1 ∈ V_fix → D'.core x = (W₀ l).core x) ∧
        Set.range D'.framing ⊆ Set.range (W₀ l).framing ∧
        (∀ p : StandardHandle, bS l ≤ ‖(p.1 : Euc 2)‖ → D'.framing p = (W₀ l).framing p) ∧
        (∀ p : StandardHandle, Function.Bijective
          (fderiv ℝ (chartAt Euc4 (D'.extMap (handleToEuc4 p)) ∘ D'.extMap) (handleToEuc4 p))) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
          ‖x.1‖ < bS l ∧ ‖y.1‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l) ∧
        (∀ x y : ClosedD2, x ≠ y → D'.core x = D'.core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D') (discCoreMap4D D') x.1 y.1 ≠ 0) ∧
        (∀ x : ClosedD2, ‖x.1‖ < bS l → x.1 ∉ swarmV5FinalM2KChart fb l →
          D'.core x ∉ swarmV5FinalM2Step0ClosedAvoid fb pre l) ∧
        (∀ k (s : Bool) (x u : ClosedD2),
          IsManifoldTransverseAt 4 (discCoreMap4D D') (discCoreMap4D (swarmV5FinalM2ParDisc pre k s)) x.1 u.1) ∧
        (∀ k (s : Bool) (x u : ClosedD2), D'.core x = (swarmV5FinalM2ParDisc pre k s).core u →
          ‖x.1‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l ∧ ‖u.1‖ < 1 / 2 ∧ u.1 ∉ pre.M_bad k s) := by
    intro l
    let NearM : Set κ := {k : κ | (Set.range (W₀ l).framing ∩ pre.closedEnvelope k).Nonempty}
    have hNearM_fin : NearM.Finite :=
      swarmV5M2_locallyFinite_finite_inter_compact pre.env_lf (isCompact_range (W₀ l).framing.continuous)
    let _ : Fintype NearM := hNearM_fin.fintype
    let Nm : ℕ := Fintype.card NearM
    let eM : Fin Nm ≃ NearM := (Fintype.equivFin NearM).symm
    let bA : Fin Nm → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (pre.MA_par (eM i).1)
    let EA : ∀ i : Fin Nm, CInfFramedDisc (bA i) := fun i => swarmV5M2EraseDisc (pre.MA_par (eM i).1)
    let bB : Fin Nm → FramedDiskBoundary M (∅ : Set M) := fun i => swarmV5M2EraseBdy (pre.MB_par (eM i).1)
    let EB : ∀ i : Fin Nm, CInfFramedDisc (bB i) := fun i => swarmV5M2EraseDisc (pre.MB_par (eM i).1)
    let bAll := swarmV5M2AppendBdy bA bB
    let EAll := swarmV5M2AppendDisc EA EB
    let Z_bad : Set M := ⋃ k ∈ NearM, ⋃ s : Bool,
      (swarmV5FinalM2ParDisc pre k s).core '' {u : ClosedD2 | u.1 ∈ pre.M_bad k s}
    have hZ_fin : Z_bad.Finite := hNearM_fin.biUnion fun k _ => Set.finite_iUnion fun s =>
      ((pre.M_bad_fin k s).preimage Subtype.val_injective.injOn).image _
    have hR_le : bS l ≤ 1 := (fb.B.S3.bandStart_lt_half l).le.trans (by norm_num)
    have hW0_self_c : ∀ x y : ClosedD2, x ≠ y → (W₀ l).core x = (W₀ l).core y →
        ‖x.1‖ < bS l ∧ ‖y.1‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l ∧ y.1 ∉ swarmV5FinalM2KChart fb l := by
      intro x y hne hEq
      have hsb := fb.W_self_band_clear l x y hne hEq
      refine ⟨hsb.1, hsb.2, ?_, ?_⟩
      · rintro ⟨x', ⟨z, hz, hzx⟩, hxx⟩
        have hx' : x' = x := Subtype.ext hxx; rw [hx'] at hzx
        exact hne (fb.hQNF_own_inj l x y z hz hzx.symm (hEq.symm.trans hzx.symm))
      · rintro ⟨y', ⟨z, hz, hzy⟩, hyy⟩
        have hy' : y' = y := Subtype.ext hyy; rw [hy'] at hzy
        exact hne (fb.hQNF_own_inj l x y z hz (hEq.trans hzy.symm) hzy.symm)
    have hW0_M_c : ∀ k (s : Bool) (x u : ClosedD2), (W₀ l).core x = (swarmV5FinalM2ParDisc pre k s).core u →
        ‖x.1‖ < bS l ∧ ‖u.1‖ < 1 ∧ x.1 ∉ swarmV5FinalM2KChart fb l := by
      intro k s x u hEq
      refine ⟨?_, ?_, ?_⟩
      · by_contra hge; push Not at hge
        have hM : (swarmV5FinalM2ParDisc pre k s).core u ∈
            Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing := by
          cases s
          · exact Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩)
          · exact Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩)
        exact Set.disjoint_left.mp (pre.M_par_avoid_whitney_band k l) hM
          ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, hEq⟩
      · by_contra hge; push Not at hge
        exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 s u (by linarith) (by cases s <;> exact hEq)
      · rintro ⟨x', hx', hxx⟩
        have hx'eq : x' = x := Subtype.ext hxx; rw [hx'eq] at hx'
        have hMf : (W₀ l).core x ∈ Set.range (if s then (pre.MB_par k).framing else (pre.MA_par k).framing) := by
          rw [hEq]; cases s
          · exact (pre.MA_par k).range_core_subset ⟨u, rfl⟩
          · exact (pre.MB_par k).range_core_subset ⟨u, rfl⟩
        exact Set.disjoint_left.mp (pre.M_par_avoid_corner_W k l s) ⟨hMf, ⟨x, rfl⟩⟩ hx'
    have hW0_E_c : ∀ (j : Fin (Nm + Nm)) (x y : ClosedD2), (W₀ l).core x = (EAll j).core y →
        ‖x.1‖ < bS l ∧ ‖y.1‖ < 1 ∧ x.1 ∉ swarmV5FinalM2KChart fb l := fun j x y hEq => by
      rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [swarmV5M2AppendDisc_core_left] at hEq; exact hW0_M_c (eM i).1 false x y hEq
      · rw [swarmV5M2AppendDisc_core_right] at hEq; exact hW0_M_c (eM i).1 true x y hEq
    have hW0_Z_c : ∀ x : ClosedD2, (W₀ l).core x ∈ Z_bad → ‖x.1‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l := by
      intro x hx
      obtain ⟨k, _, hk⟩ := Set.mem_iUnion₂.mp hx
      obtain ⟨s, u, _, huEq⟩ := Set.mem_iUnion.mp hk
      have h := hW0_M_c k s x u huEq.symm; exact ⟨h.1, h.2.2⟩
    have hW0_cl : ∀ x : ClosedD2, ‖x.1‖ < bS l → x.1 ∉ swarmV5FinalM2KChart fb l →
        (W₀ l).core x ∉ swarmV5FinalM2Step0ClosedAvoid fb pre l := by
      intro x hx_lt hx_notK hMem
      rcases hMem with (((((((h1 | h2) | h3) | h4) | h5) | h6) | h7) | h8) | h9
      · exact fb.B.S3.central_core_clear l x (hx_lt.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num))) h1
      · obtain ⟨m, hmne, hm⟩ := Set.mem_iUnion₂.mp h2
        exact Set.disjoint_left.mp (fb.B.S3.foreign_core_clear l m (Ne.symm hmne)) ⟨x, rfl⟩ hm
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h3
        have hm4 := swarmV5FinalM2_bodySet_subset_chart4 fb m hm
        by_cases hml : m = l
        · subst hml; exact hx_notK ⟨x, hm4, rfl⟩
        · exact Set.disjoint_left.mp (fb.Q.hQNF_foreign m l hml) hm4 ⟨x, rfl⟩
      · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp h4; obtain ⟨b, p, _, hpEq⟩ := Set.mem_iUnion.mp hm
        cases b
        · exact Set.disjoint_left.mp (fb.B.hmerA_raw_disj_whitney m l) ⟨p, hpEq⟩ ⟨x, rfl⟩
        · exact Set.disjoint_left.mp (fb.B.hmerB_raw_disj_whitney m l) ⟨p, hpEq⟩ ⟨x, rfl⟩
      · obtain ⟨q, hq, hqEq⟩ := h5
        by_cases hq2 : (q.2 : Euc 2) = 0
        · have hxne : x ≠ q.1 := fun he => not_le.mpr hx_lt (he ▸ hq)
          have hqeq : q = (q.1, ⟨0, mem_closedBall_self zero_le_one⟩) := Prod.ext rfl (Subtype.ext hq2)
          have hcore : (W₀ l).core x = (W₀ l).core q.1 := by rw [← hqEq, hqeq]; rfl
          exact not_le.mpr (fb.W_self_band_clear l x q.1 hxne hcore).2 hq
        · have hpeq := fb.B.S3.band_regular_injective l (x, ⟨0, mem_closedBall_self zero_le_one⟩) q
            (Or.inl rfl) (Or.inr hq) (Or.inr hq2) hqEq.symm
          exact hq2 (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hpeq.symm)
      · obtain ⟨m, hmne, y, hy, hyEq⟩ := Set.mem_iUnion₂.mp h6
        exact Set.disjoint_left.mp (fb.W_outer_clear m l hmne) ⟨y, hy, hyEq⟩
          ((W₀ l).range_core_subset ⟨x, rfl⟩)
      · obtain ⟨m, _, hm4⟩ := Set.mem_iUnion.mp h7
        by_cases hml : m = l
        · subst hml; exact hx_notK ⟨x, hm4, rfl⟩
        · exact Set.disjoint_left.mp (fb.Q.hQNF_foreign m l hml) hm4 ⟨x, rfl⟩
      · obtain ⟨k, z, hz, hzEq⟩ := Set.mem_iUnion.mp h8
        rcases hz with hrib | ⟨q, ⟨hB, hA⟩, rfl⟩
        · exact (pre.W_avoid_chart_rib_and_Mcollar k l x).1 ⟨z, hrib, hzEq⟩
        · obtain ⟨rfl, rfl, _⟩ := hW_neck0 k l x q hB hA hzEq.symm
          exact hx_notK (swarmV5FinalM2_xsym_mem_KChart pre l)
      · obtain ⟨k, hk⟩ := Set.mem_iUnion.mp h9
        obtain ⟨s, u, hu, huEq⟩ := Set.mem_iUnion.mp hk
        exact (pre.W_avoid_chart_rib_and_Mcollar k l x).2 s u hu (by cases s <;> exact huEq.symm)
    have hEbdy : ∀ (j : Fin (Nm + Nm)) (y : ClosedD2), ‖(y : Euc 2)‖ = 1 →
        (EAll j).core y ∈ swarmV5FinalM2Step0ClosedAvoid fb pre l := fun j y hy => by
      right
      rcases swarmV5M2_fin_add_cases j with ⟨i, rfl⟩ | ⟨i, rfl⟩
      · rw [swarmV5M2AppendDisc_core_left]
        exact Set.mem_iUnion.mpr ⟨(eM i).1, Set.mem_iUnion.mpr ⟨false, y, show (1 / 2 : ℝ) ≤ ‖(y : Euc 2)‖ by linarith, rfl⟩⟩
      · rw [swarmV5M2AppendDisc_core_right]
        exact Set.mem_iUnion.mpr ⟨(eM i).1, Set.mem_iUnion.mpr ⟨true, y, show (1 / 2 : ℝ) ≤ ‖(y : Euc 2)‖ by linarith, rfl⟩⟩
    obtain ⟨r₀, hr₀_pos, hr₀_lt, V_fix, hVf_open, hKc_sub, φ, hφ_cd, hφ_supp, hφ_bd, hφ_Vf, _,
        hD'_self_c, hD'_E_c, hD'_cl, hD'_Z, ⟨e_self, he_self⟩, _, hD'_E_tr⟩ :=
      swarmV5M2_disc_make_transverse_fixCompact P.orient (K_S := (∅ : Set M)) (mS := 0) Fin.elim0 EAll hZ_fin (W₀ l)
        (fb.B.S3.bandStart_pos l) hR_le (swarmV5FinalM2_KChart_closed fb l) (fun i => i.elim0)
        (fb.B.S3.S.whitney_bij_fderiv l) hW0_self_c hW0_E_c hW0_Z_c
        (swarmV5FinalM2_step0_closedAvoid_closed fb pre l) hW0_cl hEbdy
        (fun x y hne hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr
          (fb.B.S3.whitney_transverse l l x y (fun h => hne (by cases h; rfl))))
        (fun i => i.elim0) zero_lt_one
    let D' := collarShearDisc (W₀ l) hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
      (fb.B.S3.S.whitney_bij_fderiv l)
    have hD'_sub : Set.range D'.framing ⊆ Set.range (W₀ l).framing :=
      collarShearDisc_range_subset _ _ _ _ _ _ _ _ _
    have hMem_near : ∀ k (s : Bool) (x u : ClosedD2),
        D'.core x = (swarmV5FinalM2ParDisc pre k s).core u → k ∈ NearM := fun k s x u hEq =>
      ⟨D'.core x, hD'_sub (D'.range_core_subset ⟨x, rfl⟩), hEq ▸ hPar_sub_env k s ⟨u, rfl⟩⟩
    have hM_tr : ∀ k (s : Bool) (x u : ClosedD2),
        IsManifoldTransverseAt 4 (discCoreMap4D D') (discCoreMap4D (swarmV5FinalM2ParDisc pre k s)) x.1 u.1 := by
      intro k s x u
      by_cases hEq_map : discCoreMap4D D' x.1 = discCoreMap4D (swarmV5FinalM2ParDisc pre k s) u.1
      · have hEq : D'.core x = (swarmV5FinalM2ParDisc pre k s).core u := by
          simpa only [discCoreMap4D_eq_core] using hEq_map
        have hk : k ∈ NearM := hMem_near k s x u hEq
        let i : Fin Nm := eM.symm ⟨k, hk⟩
        have hi : (eM i).1 = k := congrArg Subtype.val (eM.apply_symm_apply ⟨k, hk⟩)
        refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq_map).mp ?_
        cases s
        · have h := hD'_E_tr (Fin.castAdd Nm i) x u (by
            rw [swarmV5M2AppendDisc_core_left]; change D'.core x = (pre.MA_par (eM i).1).core u
            rw [hi]; exact hEq)
          rw [swarmV5M2AppendDisc_map_left] at h
          change manifoldTransverseSign4D P.orient (discCoreMap4D D')
            (discCoreMap4D (pre.MA_par (eM i).1)) x.1 u.1 ≠ 0 at h
          rwa [hi] at h
        · have h := hD'_E_tr (Fin.natAdd Nm i) x u (by
            rw [swarmV5M2AppendDisc_core_right]; change D'.core x = (pre.MB_par (eM i).1).core u
            rw [hi]; exact hEq)
          rw [swarmV5M2AppendDisc_map_right] at h
          change manifoldTransverseSign4D P.orient (discCoreMap4D D')
            (discCoreMap4D (pre.MB_par (eM i).1)) x.1 u.1 ≠ 0 at h
          rwa [hi] at h
      · exact fun h => (hEq_map h).elim
    have hM_clean : ∀ k (s : Bool) (x u : ClosedD2), D'.core x = (swarmV5FinalM2ParDisc pre k s).core u →
        ‖x.1‖ < bS l ∧ x.1 ∉ swarmV5FinalM2KChart fb l ∧ ‖u.1‖ < 1 / 2 ∧ u.1 ∉ pre.M_bad k s := by
      intro k s x u hEq
      have hk : k ∈ NearM := hMem_near k s x u hEq
      let i : Fin Nm := eM.symm ⟨k, hk⟩
      have hi : (eM i).1 = k := congrArg Subtype.val (eM.apply_symm_apply ⟨k, hk⟩)
      have hxc : ‖x.1‖ < bS l ∧ ‖u.1‖ < 1 ∧ x.1 ∉ swarmV5FinalM2KChart fb l := by
        cases s
        · exact hD'_E_c (Fin.castAdd Nm i) x u (by
            rw [swarmV5M2AppendDisc_core_left]; change D'.core x = (pre.MA_par (eM i).1).core u
            rw [hi]; exact hEq)
        · exact hD'_E_c (Fin.natAdd Nm i) x u (by
            rw [swarmV5M2AppendDisc_core_right]; change D'.core x = (pre.MB_par (eM i).1).core u
            rw [hi]; exact hEq)
      refine ⟨hxc.1, hxc.2.2, ?_, ?_⟩
      · by_contra hge; push Not at hge
        exact hD'_cl x hxc.1 hxc.2.2 (Or.inr (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨s, u, hge, hEq.symm⟩⟩))
      · intro hbad
        exact Set.disjoint_left.mp hD'_Z ⟨x, rfl⟩
          (Set.mem_biUnion hk (Set.mem_iUnion.mpr ⟨s, u, hbad, hEq.symm⟩))
    refine ⟨D', V_fix, hVf_open, hKc_sub,
      fun u hu => by rw [collarShearDisc_discCoreMap4D_eq]; dsimp only; rw [hφ_Vf u hu]; rfl,
      fun x hx => by rw [collarShearDisc_core_eq, hφ_Vf x.1 hx, swarmV5M2_disc_extMap_core_eq],
      hD'_sub,
      fun p hp => collarShearDisc_framing_eq_of_norm_ge _ _ _ _ _ _ _ _ _ hp,
      collarShearDisc_bijective_fderiv (W₀ l) hr₀_pos hr₀_lt hR_le φ hφ_cd hφ_supp hφ_bd
        (fb.B.S3.S.whitney_bij_fderiv l),
      hD'_self_c,
      fun x y hne hEq => by
        let q : {p : ClosedD2 × ClosedD2 | p.1 ≠ p.2 ∧ D'.core p.1 = D'.core p.2} := ⟨(x, y), hne, hEq⟩
        have h := he_self (e_self.symm q)
        have happ : e_self (e_self.symm q) = q := e_self.apply_symm_apply q
        change manifoldTransverseSign4D P.orient (discCoreMap4D D') (discCoreMap4D D') q.1.1.1 q.1.2.1 ≠ 0
        rw [← happ, h]
        exact (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
          (by simpa only [discCoreMap4D_eq_core] using (e_self.symm q).2.2)).mpr
          (fb.B.S3.whitney_transverse l l _ _ (fun he => (e_self.symm q).2.1 (Prod.mk.inj he).2)),
      hD'_cl, hM_tr, hM_clean⟩
  choose W₁ V_fix hVf_open hKc_sub hVf_map hVf_core hsub hband_eq hbij hself_c hself_tr hcl_av hM_tr hM_cl using hPerL
  exact ⟨SwarmV5FinalStep0W.mk W₁ V_fix hVf_open hKc_sub hVf_map hVf_core hsub hband_eq hbij
    hself_c hself_tr hcl_av hM_tr hM_cl⟩

end Step0CleanW

#print axioms swarmV5FinalM2_exists_step0CleanW

end Poincare4DModern.Core
