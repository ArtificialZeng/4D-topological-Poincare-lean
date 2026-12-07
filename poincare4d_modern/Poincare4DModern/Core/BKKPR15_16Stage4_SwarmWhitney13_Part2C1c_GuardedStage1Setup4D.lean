import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1a_Step0TransverseToMPar4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1b3_TightFinishA4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_04HToFinalSeal_Part2B1_MultiSphereRibbonPush4D

/-!
# Swarm Whitney 13 (Part 2C1c) — Guarded Stage-1 Per-Hit Setup (`SwarmV5FinalM1Pre`)

Constructs the per-hit Stage 0–1 guide-tube packages (`SwarmW13SingleHitStage01`) for all finitely
many transverse intersections of Step-0 Whitney discs `st0.W_s0 l` with `pre.MA_par k, pre.MB_par k`,
using ONLY `SwarmV5FinalM1Pre`'s obstruction-free clearances (`M_par_avoid_*`,
`M_par_avoid_foreign_model` with compact `swarmW09CSymCoreUnivBox`) plus the 1-line `ε = 0` neck
clearance `SwarmW13Part2CNeck0Clear fb pre` (matching `Part1F.symNeckSet 0`).

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section GuardedStage1Setup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- 1-line `ε = 0` strengthening of `SwarmV5FinalM1Pre.M_int_avoid_neck_rib` (`02A:515`), already
satisfied unconditionally by `#66`'s `SwarmV5BaseR3_02_UnifiedBaseAndM14D` construction. -/
def SwarmW13Part2CNeck0Clear
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb) : Prop :=
  ∀ k (side : Bool) (u : ClosedD2), ‖(u : Euc 2)‖ ≤ 1 / 2 →
    (if side then (pre.MB_par k).core else (pre.MA_par k).core) u ∉
      (pre.C_par k).scaledEmbed '' symNeckSet 0

/-- Compact core envelope of `k` using `swarmW09CSymCoreUnivBox` (`⊆ ball 0 2`), matching
`SwarmV5FinalM1Pre.M_par_avoid_foreign_model` directly! -/
def swarmW13_part2C_coreEnv
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) : Set M :=
  Set.range (pre.MA_par k).core ∪ Set.range (pre.MB_par k).core ∪
    (pre.C_par k).scaledEmbed '' swarmW09CSymCoreUnivBox

/-- Weakened-boundary wrapper around `st0.W_s0 l` matching `SwarmW13SingleHitStage01`. -/
def swarmW13_part2C_ws0K
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st0 : SwarmW13Part2CStep0Data fb pre) (l : fb.B.S3.S.κ) :
    CInfFramedDisc (preparedWeakenBoundary (fb.B.S3.S.b_W l)
      (swarmW05_K_subset_obstacle fb.B.S3.S)) where
  framing := (st0.W_s0 l).framing
  agrees_boundary := (st0.W_s0 l).agrees_boundary
  disjoint_K := (st0.W_s0 l).disjoint_K.mono_right (swarmW05_K_subset_obstacle fb.B.S3.S)
  locally_injective := (st0.W_s0 l).locally_injective
  extMap := (st0.W_s0 l).extMap
  contMDiff_extMap := (st0.W_s0 l).contMDiff_extMap
  extMap_eq := (st0.W_s0 l).extMap_eq

/-- Closed `AvoidExtra k side` set used by `swarmW13_exists_singleHit_stage01`. -/
def swarmW13_part2C_avoidExtra
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  (⋃ k' : {k' : fb.B.S3.S.κ // k' ≠ k}, swarmW13_part2C_coreEnv pre k'.1) ∪
  Set.range (swarmW13_part2C_Mdisc pre k (!side)).core ∪
  (pre.C_par k).scaledEmbed '' (symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB)) ∪
  stage3WhitneyObstacle P fb.B.S3.S.F' ∪
  (⋃ m : fb.B.S3.S.κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) ∪
  (⋃ m : fb.B.S3.S.κ, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
    Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) ∪
  (⋃ m : fb.B.S3.S.κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
    {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
  (⋃ m : fb.B.S3.S.κ, (fb.B.S3.S.whitney m).framing ''
    {p : StandardHandle | fb.B.S3.bandStart m ≤ ‖(p.1 : Euc 2)‖})

/-- Closed `AvoidInt k side` set used by `swarmW13_exists_singleHit_stage01`. -/
def swarmW13_part2C_avoidInt
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} (pre : SwarmV5FinalM1Pre fb)
    (k : fb.B.S3.S.κ) (side : Bool) : Set M :=
  (pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0) ∪
  Set.range (swarmW13_part2C_Mdisc pre k (!side)).core ∪
  (⋃ k' : {k' : fb.B.S3.S.κ // k' ≠ k}, swarmW13_part2C_coreEnv pre k'.1)

/-- Set of all `(k, side, x, u)` hits between `st0.W_s0 l` and `M_par`. -/
def swarmW13_part2C_hits
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st0 : SwarmW13Part2CStep0Data fb pre) (l : fb.B.S3.S.κ) :
    Set (fb.B.S3.S.κ × Bool × ClosedD2 × ClosedD2) :=
  {h | (st0.W_s0 l).core h.2.2.1 = (swarmW13_part2C_Mdisc pre h.1 h.2.1).core h.2.2.2}

/-- Complete Stage 0–1 setup package passed into `Part2C1` to choose `ε_sym`, build `symFam`,
finish each hit with `tight` `‖z‖ ≤ 15/8` ribbon diffeos, and glue `W₁`. -/
structure SwarmW13Part2CStage1Setup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (st0 : SwarmW13Part2CStep0Data fb pre) where
  x_q : fb.B.S3.S.κ → ClosedD2
  hx_q_hit : ∀ l, (fb.B.S3.S.whitney l).core (x_q l) = fb.B.S3.pkg.q l
  hx_q_pos : ∀ l, 0 < ‖(x_q l : Euc 2)‖
  hx_q_lt_band : ∀ l, ‖(x_q l : Euc 2)‖ < fb.B.S3.bandStart l
  hx_q_uniq : ∀ l y, (fb.B.S3.S.whitney l).core y = fb.B.S3.pkg.q l → y = x_q l
  hHits_fin : ∀ l, (swarmW13_part2C_hits st0 l).Finite
  hHit_bounds : ∀ l h, h ∈ swarmW13_part2C_hits st0 l →
    ‖(h.2.2.1 : Euc 2)‖ < fb.B.S3.bandStart l ∧ ‖(h.2.2.2 : Euc 2)‖ < 1 / 2 ∧
    h.2.2.1 ≠ x_q l ∧ h.2.2.1 ≠ pre.x_sym l
  r_q : fb.B.S3.S.κ → ℝ
  r_s : fb.B.S3.S.κ → ℝ
  r_sep : ∀ l, swarmW13_part2C_hits st0 l → ℝ
  hr_q_pos : ∀ l, 0 < r_q l
  hr_s_pos : ∀ l, 0 < r_s l
  hr_sep_pos : ∀ l h, 0 < r_sep l h
  hr_sep_lt1 : ∀ l h, r_sep l h < 1
  hr_sep_band : ∀ l h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep l h < fb.B.S3.bandStart l
  hr_sep_q : ∀ l h, r_sep l h + r_q l ≤ dist (h.1.2.2.1 : Euc 2) (x_q l).1
  hr_sep_s : ∀ l h, r_sep l h + r_s l ≤ dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1
  hr_sep_pw : ∀ l (h₁ h₂ : swarmW13_part2C_hits st0 l), h₁ ≠ h₂ →
    r_sep l h₁ + r_sep l h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)
  hr_sep_corner : ∀ l (h : swarmW13_part2C_hits st0 l) (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
    r_sep l h ≤ dist (h.1.2.2.1 : Euc 2) x.1
  D_hit : ∀ l (h : swarmW13_part2C_hits st0 l),
    SwarmW13SingleHitStage01 (swarmW13_part2C_ws0K st0 l)
      (swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1) h.1.2.2.1.1 h.1.2.2.2.1 (fb.B.S3.bandStart l)
  hD_rh : ∀ l h, (D_hit l h).r_h ≤ r_sep l h / 3
  hD_avExtra : ∀ l h, Disjoint (D_hit l h).Supp01 (swarmW13_part2C_avoidExtra fb pre h.1.1 h.1.2.1)
  hD_McoreAvExtra : ∀ l h,
    Disjoint ((swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1).framing ''
      {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmW13_part2C_avoidExtra fb pre h.1.1 h.1.2.1)
  hD_avInt : ∀ l h,
    Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ (D_hit l h).r_h})
      (swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1)
  hD_MintAvInt : ∀ l h,
    Disjoint ((swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1).framing ''
      {p : StandardHandle | p.1.1 ∈ (D_hit l h).K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
        ‖(p.2 : Euc 2)‖ ≤ (D_hit l h).ρ_tube})
      (swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1)
  hD_annInt : ∀ l h (u v : Euc 2),
    (D_hit l h).r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < (D_hit l h).r_h →
    ‖v‖ < 3 / 2 →
    (st0.W_s0 l).extMap (euc2ProdToEuc4 (u, (D_hit l h).s_thin • v)) ∉
      swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1

/-- Build `SwarmW13Part2CStage1Setup` on any Step-0 Whitney family under `SwarmW13Part2CNeck0Clear`. -/
theorem swarmW13_part2C_build_stage1_setup
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    (fb : SwarmV5FinalBase η_fill P A) (pre : SwarmV5FinalM1Pre fb)
    (hNeck0 : SwarmW13Part2CNeck0Clear fb pre)
    (st0 : SwarmW13Part2CStep0Data fb pre) :
    Nonempty (SwarmW13Part2CStage1Setup fb pre st0) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let κ := fb.B.S3.S.κ
  let W₀ := fb.B.S3.S.whitney
  let bS := fb.B.S3.bandStart
  let Mcore : κ → Bool → ClosedD2 → M := fun k s u => (swarmW13_part2C_Mdisc pre k s).core u
  have hMcore_eq : ∀ k s u, Mcore k s u = (if s then (pre.MB_par k).core else (pre.MA_par k).core) u :=
    fun k s u => by cases s <;> rfl
  have hCoreEnv_cpt : ∀ k : κ, IsCompact (swarmW13_part2C_coreEnv pre k) := fun k =>
    ((isCompact_range (pre.MA_par k).core.continuous).union
      (isCompact_range (pre.MB_par k).core.continuous)).union
      (swarmW09C_isCompact_symCoreUnivBox.image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (swarmW09C_symCoreUnivBox_subset_ball2.trans (Metric.ball_subset_ball (by norm_num)))))
  have hCoreEnv_lf : LocallyFinite (swarmW13_part2C_coreEnv pre) :=
    pre.env_lf.subset fun k => by
      rintro _ ((hA | hB) | ⟨z, hz, rfl⟩)
      · exact Or.inl (Or.inl ((pre.MA_par k).range_core_subset hA))
      · exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset hB))
      · exact Or.inr ⟨z, Metric.ball_subset_closedBall (swarmW09C_symCoreUnivBox_subset_ball2 hz), rfl⟩
  have hForCore_cl : ∀ k : κ, IsClosed
      (⋃ k' : {k' : κ // k' ≠ k}, swarmW13_part2C_coreEnv pre k'.1) := fun k =>
    (hCoreEnv_lf.comp_injective Subtype.val_injective).isClosed_iUnion fun k' => (hCoreEnv_cpt k'.1).isClosed
  have hObs_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion fun i =>
        (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have hColAll_cl : IsClosed (⋃ m : κ, Set.range (fb.B.S3.S.outerCollar m).collarMap) := by
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _))
    exact fb.B.S3.S.outerCollar_lf.isClosed_iUnion fun m =>
      (isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous).isClosed
  have hBPAll_cl : IsClosed (⋃ m : κ, (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing) :=
    (fb.B.S3.pkg.CC.locally_finite.subset fun m => fb.B.S3.pkg.body_and_puncture_subset_imgBall m).isClosed_iUnion
      fun m => ((fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
        (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)).isClosed
  have hOMAll_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _)
    exact (fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => by
      rintro _ ⟨p, hp, rfl⟩; cases b
      · left; right; exact ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩
      · right; exact ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun b => by
        cases b
        · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
        · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hWBandAll_cl : IsClosed (⋃ m : κ, (W₀ m).framing '' {p : StandardHandle | bS m ≤ ‖(p.1 : Euc 2)‖}) :=
    (fb.B.S3.S.whitney_lf.subset fun m => Set.image_subset_range _ _).isClosed_iUnion fun m =>
      (((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm)
        (Set.subset_univ _)).image (W₀ m).framing.continuous).isClosed
  choose x_q hx_q_hit hx_q_pos hx_q_lt_band hx_q_uniq using fb.B.S3.private_hit_room
  have hcp_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have hsq : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  have hcp_b4 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 4 :=
    Metric.closedBall_subset_closedBall (by norm_num) hcp_b2
  have hsym_in_c4 : ∀ l, (W₀ l).core (pre.x_sym l) ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := fun l => by
    rw [pre.x_sym_hit l]; exact pre.C_par_ball2_sub_corner4 l ⟨_, hcp_b2, rfl⟩
  have hq_in_c4 : ∀ l, (W₀ l).core (x_q l) ∈
      (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := fun l => by
    rw [hx_q_hit l, fb.B.S3.pkg.q_eq l]; exact ⟨_, hcp_b4, rfl⟩
  have hHit_not_c4 : ∀ l k side x u, (st0.W_s0 l).core x = Mcore k side u →
      (W₀ l).core x ∉ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 := by
    intro l k side x u hEq hx4
    have h0 : (st0.W_s0 l).core x = (W₀ l).core x := st0.corner_fwd l x hx4
    refine Set.disjoint_left.mp (pre.M_par_avoid_corner_W k l side) ⟨?_, ⟨x, rfl⟩⟩ hx4
    rw [← h0, hEq]; cases side
    · exact (pre.MA_par k).range_core_subset ⟨u, rfl⟩
    · exact (pre.MB_par k).range_core_subset ⟨u, rfl⟩
  have hHit_bounds : ∀ l h, h ∈ swarmW13_part2C_hits st0 l →
      ‖(h.2.2.1 : Euc 2)‖ < bS l ∧ ‖(h.2.2.2 : Euc 2)‖ < 1 / 2 ∧
      h.2.2.1 ≠ x_q l ∧ h.2.2.1 ≠ pre.x_sym l := by
    intro l ⟨k, side, x, u⟩ hMem
    refine ⟨?_, ?_,
      fun hx => hHit_not_c4 l k side x u hMem (by change x = x_q l at hx; rw [hx]; exact hq_in_c4 l),
      fun hx => hHit_not_c4 l k side x u hMem (by change x = pre.x_sym l at hx; rw [hx]; exact hsym_in_c4 l)⟩
    · by_contra hge; push Not at hge
      have h0 : (st0.W_s0 l).core x = (W₀ l).framing (x, ⟨0, mem_closedBall_self zero_le_one⟩) :=
        st0.band_eq l (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge
      refine Set.disjoint_left.mp (pre.M_par_avoid_whitney_band k l) ?_
        ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), hge, h0.symm⟩
      rw [hMem]; cases side
      · exact Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩)
      · exact Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩)
    · by_contra hge; push Not at hge
      exact (st0.avoid_rib_and_Mcollar k l x).2 side u hge hMem
  have hHit_x_inj : ∀ l h₁ h₂, h₁ ∈ swarmW13_part2C_hits st0 l → h₂ ∈ swarmW13_part2C_hits st0 l →
      h₁.2.2.1 = h₂.2.2.1 → h₁ = h₂ := by
    intro l ⟨k₁, s₁, x₁, u₁⟩ ⟨k₂, s₂, x₂, u₂⟩ h₁ h₂ hxEq
    dsimp only at hxEq; subst hxEq
    have hcl := st0.hit_not_bad l k₁ s₁ x₁ u₁ h₁
    have hEqM : Mcore k₁ s₁ u₁ = Mcore k₂ s₂ u₂ := h₁.symm.trans h₂
    rw [hMcore_eq, hMcore_eq] at hEqM
    by_cases hks : (k₁, s₁) = (k₂, s₂)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hks
      by_cases hu : u₁ = u₂
      · subst hu; rfl
      · exact absurd (pre.M_self_dp_in_bad k₁ s₁ u₁ u₂ hu hEqM).1 hcl
    · exact absurd (pre.M_cross_in_bad k₁ k₂ s₁ s₂ u₁ u₂ hks hEqM) hcl
  have hHits_fin : ∀ l : κ, (swarmW13_part2C_hits st0 l).Finite := fun l => by
    let NearK : Set κ := {k | (Set.range (st0.W_s0 l).core ∩ pre.closedEnvelope k).Nonempty}
    have hNearK_fin : NearK.Finite :=
      swarmW13_locallyFinite_finite_inter_compact pre.env_lf
        (isCompact_range (st0.W_s0 l).core.continuous)
    have hPair_fin : ∀ k s, {p : ClosedD2 × ClosedD2 | (st0.W_s0 l).core p.1 = Mcore k s p.2}.Finite :=
      fun k s => swarmW13_finite_transverse_disc_hits P.orient (st0.W_s0 l)
        (swarmW13_part2C_Mdisc pre k s) (st0.bij l)
        (fun x u hEq => by
          have hb := hHit_bounds l (k, s, x, u) hEq
          exact ⟨hb.1.trans ((fb.B.S3.bandStart_lt_half l).trans (by norm_num)), hb.2.1.trans (by norm_num)⟩)
        (st0.transverse_M l k s)
    refine (hNearK_fin.biUnion fun k _ => Set.finite_iUnion fun s => (hPair_fin k s).image
      (fun p : ClosedD2 × ClosedD2 => (k, s, p.1, p.2))).subset ?_
    rintro ⟨k, s, x, u⟩ hMem
    refine Set.mem_iUnion₂.mpr ⟨k, ⟨_, ⟨x, rfl⟩, ?_⟩, Set.mem_iUnion.mpr ⟨s, ⟨(x, u), hMem, rfl⟩⟩⟩
    rw [hMem]; cases s
    · exact Or.inl (Or.inl ((pre.MA_par k).range_core_subset ⟨u, rfl⟩))
    · exact Or.inl (Or.inr ((pre.MB_par k).range_core_subset ⟨u, rfl⟩))
  -- Separation radii (including clearance from `K_corner l` so `W₁ l` freezes `Corner4 l`!):
  have hC4_cl : ∀ l : κ, IsClosed ((fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4) :=
    fun l => ((isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((fb.B.S3.pkg.CC.chart l).chart.scaledEmbed_continuousOn
        (fb.B.S3.pkg.CC.chart l).scale_four.le)).isClosed
  have hSep_ex : ∀ l : κ, ∃ (r_q_l r_s_l : ℝ) (r_sep : swarmW13_part2C_hits st0 l → ℝ),
      0 < r_q_l ∧ 0 < r_s_l ∧ (∀ h, 0 < r_sep h) ∧ (∀ h, r_sep h < 1) ∧
      (∀ h, ‖(h.1.2.2.1 : Euc 2)‖ + r_sep h < bS l) ∧
      (∀ h, r_sep h + r_q_l ≤ dist (h.1.2.2.1 : Euc 2) (x_q l).1) ∧
      (∀ h, r_sep h + r_s_l ≤ dist (h.1.2.2.1 : Euc 2) (pre.x_sym l).1) ∧
      (∀ h₁ h₂ : swarmW13_part2C_hits st0 l, h₁ ≠ h₂ →
        r_sep h₁ + r_sep h₂ ≤ dist (h₁.1.2.2.1 : Euc 2) (h₂.1.2.2.1 : Euc 2)) ∧
      (∀ (h : swarmW13_part2C_hits st0 l) (x : ClosedD2),
        (W₀ l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
        r_sep h ≤ dist (h.1.2.2.1 : Euc 2) x.1) := by
    intro l
    let Kc : Set (Euc 2) := (fun x : ClosedD2 => x.1) ''
      ((W₀ l).core ⁻¹' ((fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4))
    have hKc_cl : IsClosed Kc :=
      (((hC4_cl l).preimage (W₀ l).core.continuous).isCompact.image continuous_subtype_val).isClosed
    have hdC : ∀ h : swarmW13_part2C_hits st0 l, ∃ d > 0, ∀ x : ClosedD2,
        (W₀ l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 →
        d ≤ dist h.1.2.2.1.1 x.1 := fun h => by
      have hnot : h.1.2.2.1.1 ∉ Kc := fun ⟨x, hx4, hxe⟩ =>
        hHit_not_c4 l h.1.1 h.1.2.1 h.1.2.2.1 h.1.2.2.2 h.2 (Subtype.ext hxe ▸ hx4)
      obtain ⟨ρ, hρ, hB⟩ := Metric.isOpen_iff.mp hKc_cl.isOpen_compl _ hnot
      exact ⟨ρ, hρ, fun x hx4 => by
        by_contra hlt; push Not at hlt
        exact hB (Metric.mem_ball.mpr (by rwa [dist_comm])) ⟨x, hx4, rfl⟩⟩
    choose dC hdC_pos hdC_le using hdC
    let F := (hHits_fin l).toFinset
    let FH : Finset (swarmW13_part2C_hits st0 l) :=
      F.attach.image fun h => ⟨h.1, (hHits_fin l).mem_toFinset.mp h.2⟩
    have hFH_all : ∀ h : swarmW13_part2C_hits st0 l, h ∈ FH := fun h =>
      Finset.mem_image.mpr ⟨⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2⟩, Finset.mem_attach F _, Subtype.ext rfl⟩
    let Pts : Finset (Euc 2) := F.image (fun h => h.2.2.1.1) ∪ {(x_q l).1, (pre.x_sym l).1}
    let Dists : Finset ℝ :=
      ((Pts ×ˢ Pts).filter fun p => p.1 ≠ p.2).image (fun p => dist p.1 p.2) ∪
      F.image (fun h => bS l - ‖(h.2.2.1 : Euc 2)‖) ∪ FH.image dC ∪ {1 / 2}
    have hD_ne : Dists.Nonempty := ⟨1 / 2, Finset.mem_union_right _ (Finset.mem_singleton_self _)⟩
    have hD_pos : ∀ d ∈ Dists, 0 < d := fun d hd => by
      rcases Finset.mem_union.mp hd with hd123 | hd4
      · rcases Finset.mem_union.mp hd123 with hd12 | hd3
        · rcases Finset.mem_union.mp hd12 with hd1 | hd2
          · obtain ⟨⟨a, b⟩, hab, rfl⟩ := Finset.mem_image.mp hd1
            exact dist_pos.mpr (Finset.mem_filter.mp hab).2
          · obtain ⟨h, hhF, rfl⟩ := Finset.mem_image.mp hd2
            exact sub_pos.mpr (hHit_bounds l h ((hHits_fin l).mem_toFinset.mp hhF)).1
        · obtain ⟨h, _, rfl⟩ := Finset.mem_image.mp hd3; exact hdC_pos h
      · rw [Finset.mem_singleton.mp hd4]; norm_num
    let δ : ℝ := (Dists.inf' hD_ne id) / 4
    have hδ_pos : 0 < δ := by
      have hinf : 0 < Dists.inf' hD_ne id := (Finset.lt_inf'_iff hD_ne).mpr hD_pos
      exact div_pos hinf (by norm_num)
    have hδ_le : ∀ d ∈ Dists, 4 * δ ≤ d := fun d hd => by
      have hinf : Dists.inf' hD_ne id ≤ d := Finset.inf'_le id hd
      dsimp only [δ]; linarith
    refine ⟨δ, δ, fun _ => δ, hδ_pos, hδ_pos, fun _ => hδ_pos,
      by have := hδ_le (1 / 2) (Finset.mem_union_right _ (Finset.mem_singleton_self _)); intro _; linarith,
      fun h => by
        have := hδ_le _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩)))); linarith,
      fun h => by
        have hne : h.1.2.2.1.1 ≠ (x_q l).1 := fun he => (hHit_bounds l h.1 h.2).2.2.1 (Subtype.ext he)
        have := hδ_le _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(h.1.2.2.1.1, (x_q l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩),
             Finset.mem_union_right _ (Finset.mem_insert_self _ _)⟩, hne⟩, rfl⟩)))); linarith,
      fun h => by
        have hne : h.1.2.2.1.1 ≠ (pre.x_sym l).1 := fun he => (hHit_bounds l h.1 h.2).2.2.2 (Subtype.ext he)
        have := hδ_le _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(h.1.2.2.1.1, (pre.x_sym l).1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h.1, (hHits_fin l).mem_toFinset.mpr h.2, rfl⟩),
             Finset.mem_union_right _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _))⟩, hne⟩, rfl⟩)))); linarith,
      fun h₁ h₂ hne => by
        have hxne : h₁.1.2.2.1.1 ≠ h₂.1.2.2.1.1 := fun he =>
          hne (Subtype.ext (hHit_x_inj l h₁.1 h₂.1 h₁.2 h₂.2 (Subtype.ext he)))
        have := hδ_le _ (Finset.mem_union_left _ (Finset.mem_union_left _ (Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨(h₁.1.2.2.1.1, h₂.1.2.2.1.1), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr
            ⟨Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₁.1, (hHits_fin l).mem_toFinset.mpr h₁.2, rfl⟩),
             Finset.mem_union_left _ (Finset.mem_image.mpr ⟨h₂.1, (hHits_fin l).mem_toFinset.mpr h₂.2, rfl⟩)⟩, hxne⟩, rfl⟩)))); linarith,
      fun h x hx4 => by
        have := hδ_le _ (Finset.mem_union_left _ (Finset.mem_union_right _
          (Finset.mem_image.mpr ⟨h, hFH_all h, rfl⟩)))
        linarith [hdC_le h x hx4]⟩
  choose r_q r_s r_sep hr_q_pos hr_s_pos hr_sep_pos hr_sep_lt1 hr_sep_band hr_sep_q hr_sep_s
    hr_sep_pw hr_sep_corner using hSep_ex
  have hMod_disj_half : ∀ k side (uD : ClosedD2), ‖(uD : Euc 2)‖ ≤ 1 / 2 →
      Mcore k side uD ∉ (pre.C_par k).scaledEmbed '' (symNeckSet 0 ∪ symRibBoxB ∪ symRibBoxA) := by
    rintro k side uD hu ⟨z, (hN | hRB) | hRA, hzeq⟩
    · exact hNeck0 k side uD hu ⟨z, hN, hzeq.trans (hMcore_eq k side uD)⟩
    · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl uD hu
        ⟨z, Or.inl (Or.inr hRB), hzeq.trans (hMcore_eq k side uD)⟩
    · exact pre.M_int_avoid_neck_rib k side (1 / 64) (by norm_num) le_rfl uD hu
        ⟨z, Or.inr hRA, hzeq.trans (hMcore_eq k side uD)⟩
  have hFor_disj : ∀ k side (uD : ClosedD2), uD.1 ∉ pre.M_bad k side →
      Mcore k side uD ∉ ⋃ k' : {k' : κ // k' ≠ k}, swarmW13_part2C_coreEnv pre k'.1 := by
    intro k side uD hnotB hmem
    obtain ⟨⟨k', hk'ne⟩, hk'mem⟩ := Set.mem_iUnion.mp hmem
    rcases hk'mem with (⟨a, ha⟩ | ⟨a, ha⟩) | hCh
    · exact hnotB (pre.M_cross_in_bad k k' side false uD a
        (fun h => hk'ne (congrArg Prod.fst h).symm) ((hMcore_eq k side uD).symm.trans ha.symm))
    · exact hnotB (pre.M_cross_in_bad k k' side true uD a
        (fun h => hk'ne (congrArg Prod.fst h).symm) ((hMcore_eq k side uD).symm.trans ha.symm))
    · refine Set.disjoint_left.mp (pre.M_par_avoid_foreign_model k k' hk'ne.symm) ?_ hCh
      cases side
      · exact Or.inl ((pre.MA_par k).range_core_subset ⟨uD, rfl⟩)
      · exact Or.inr ((pre.MB_par k).range_core_subset ⟨uD, rfl⟩)
  have hOpp_disj : ∀ k side (uD : ClosedD2), uD.1 ∉ pre.M_bad k side →
      Mcore k side uD ∉ Set.range (Mcore k (!side)) := by
    rintro k side uD hnotB ⟨a, ha⟩
    exact hnotB (pre.M_cross_in_bad k k side (!side) uD a (by cases side <;> simp)
      ((hMcore_eq k side uD).symm.trans (ha.symm.trans (hMcore_eq k (!side) a))))
  have hNeck0_b4 : symNeckSet 0 ⊆ Metric.ball (0 : Euc4) 4 := by
    rintro _ ⟨q, _, rfl⟩
    exact Metric.ball_subset_ball (by norm_num : (3 : ℝ) ≤ 4) (symCore_mem_ball3 le_rfl (by norm_num) q)
  have hAvEx_cl : ∀ k side, IsClosed (swarmW13_part2C_avoidExtra fb pre k side) := fun k side => by
    have h3 : IsClosed ((pre.C_par k).scaledEmbed ''
        (symNeckSet 0 ∪ (if side then symRibBoxA else symRibBoxB))) :=
      (((isCompact_symNeckSet 0).union (by cases side; exact isCompact_symRibBoxB; exact isCompact_symRibBoxA)).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Set.union_subset hNeck0_b4
            (by cases side; exact symRibBoxB_subset_ball4; exact symRibBoxA_subset_ball4)))).isClosed
    exact (((((((hForCore_cl k).union (isCompact_range (swarmW13_part2C_Mdisc pre k (!side)).core.continuous).isClosed).union
      h3).union hObs_cl).union hColAll_cl).union hBPAll_cl).union hOMAll_cl).union hWBandAll_cl
  have hAvInt_cl : ∀ k side, IsClosed (swarmW13_part2C_avoidInt pre k side) := fun k side => by
    have h1 : IsClosed ((pre.C_par k).scaledEmbed '' (symRibBoxB ∪ symRibBoxA ∪ symNeckSet 0)) :=
      (((isCompact_symRibBoxB.union isCompact_symRibBoxA).union (isCompact_symNeckSet 0)).image_of_continuousOn
        ((OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).smooth_on.continuousOn.mono
          (Set.union_subset (Set.union_subset symRibBoxB_subset_ball4 symRibBoxA_subset_ball4)
            hNeck0_b4))).isClosed
    exact (h1.union (isCompact_range (swarmW13_part2C_Mdisc pre k (!side)).core.continuous).isClosed).union (hForCore_cl k)
  have hM_in_fr : ∀ k side (uD : ClosedD2), Mcore k side uD ∈
      Set.range (pre.MA_par k).framing ∪ Set.range (pre.MB_par k).framing := fun k side uD => by
    cases side
    · exact Or.inl ((pre.MA_par k).range_core_subset ⟨uD, rfl⟩)
    · exact Or.inr ((pre.MB_par k).range_core_subset ⟨uD, rfl⟩)
  have hAvEx_disj : ∀ k side (u : Euc 2) (hu : ‖u‖ < 15 / 16), u ∉ pre.M_bad k side →
      Mcore k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmW13_part2C_avoidExtra fb pre k side := fun k side u hu hnotB hmem => by
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rcases hmem with (((((((hF | hO) | hM) | hOb) | hC) | hB) | hOM) | hWB)
    · exact hFor_disj k side uD hnotB hF
    · exact hOpp_disj k side uD hnotB hO
    · by_cases hh : ‖u‖ ≤ 1 / 2
      · obtain ⟨z, hz, hzEq⟩ := hM
        exact hMod_disj_half k side uD hh ⟨z, hz.elim (fun h => Or.inl (Or.inl h))
          (fun h => by cases side; exact Or.inl (Or.inr h); exact Or.inr h), hzEq⟩
      · push Not at hh; obtain ⟨z, hz, hzEq⟩ := hM
        let p0 : StandardHandle := (uD, ⟨0, mem_closedBall_self zero_le_one⟩)
        have hcol : Mcore k side uD = (pre.C_par k).scaledEmbed
            (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) := by
          cases side
          · exact pre.hMA_col k p0 (by change (3 / 16 : ℝ) ≤ ‖u‖; linarith)
          · exact pre.hMB_col k p0 (by change (3 / 16 : ℝ) ≤ ‖u‖; linarith)
        rw [hcol] at hzEq
        have hz_b4 : z ∈ Metric.ball (0 : Euc4) 4 := hz.elim (fun hn => hNeck0_b4 hn)
          (fun hr => by cases side; exact symRibBoxB_subset_ball4 hr; exact symRibBoxA_subset_ball4 hr)
        have hfl_b4 : (if side then symFlatMeridianB (pre.ηM_sym k) p0 else symFlatMeridianA (pre.ηM_sym k) p0) ∈
            Metric.ball (0 : Euc4) 4 := by
          cases side; exact (swarmW13_symFlat_core_mem_ball4 _ uD).2; exact (swarmW13_symFlat_core_mem_ball4 _ uD).1
        rw [(OpenChart4D_A4.ofSmoothChart4D (pre.C_par k) (pre.hR_par k)).injective hz_b4 hfl_b4 hzEq] at hz
        cases side
        · have hav := swarmW13_symFlatA_core_avoid_neck0_ribB_pole (η_M := pre.ηM_sym k) (u := uD) hu
          exact hz.elim hav.1 hav.2.1
        · have hav := swarmW13_symFlatB_core_avoid_neck0_ribA_pole (η_M := pre.ηM_sym k) (u := uD) hu
          exact hz.elim hav.1 hav.2.1
    · exact Set.disjoint_left.mp (pre.M_par_avoid_obs k) (hM_in_fr k side uD) hOb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hC
      exact Set.disjoint_left.mp (pre.M_par_avoid_collar k m) (hM_in_fr k side uD) hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
      exact Set.disjoint_left.mp (pre.M_par_avoid_orig_body_punc k m) (hM_in_fr k side uD) hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hOM; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (pre.M_par_avoid_outer_meridian k m b) (hM_in_fr k side uD) hb
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hWB
      exact Set.disjoint_left.mp (pre.M_par_avoid_whitney_band k m) (hM_in_fr k side uD) hm
  have hAvInt_disj : ∀ k side (u : Euc 2) (hu : ‖u‖ ≤ 1 / 2), u ∉ pre.M_bad k side →
      Mcore k side ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩ ∉
        swarmW13_part2C_avoidInt pre k side := fun k side u hu hnotB hmem => by
    let uD : ClosedD2 := ⟨u, mem_closedBall_zero_iff.mpr (by linarith)⟩
    rcases hmem with (⟨z, (hB | hA) | hN, hzeq⟩ | hO) | hF
    · exact hMod_disj_half k side uD hu ⟨z, Or.inl (Or.inr hB), hzeq⟩
    · exact hMod_disj_half k side uD hu ⟨z, Or.inr hA, hzeq⟩
    · exact hMod_disj_half k side uD hu ⟨z, Or.inl (Or.inl hN), hzeq⟩
    · exact hOpp_disj k side uD hnotB hO
    · exact hFor_disj k side uD hnotB hF
  have hStage01_ex : ∀ (l : κ) (h : swarmW13_part2C_hits st0 l),
      ∃ D : SwarmW13SingleHitStage01 (swarmW13_part2C_ws0K st0 l)
          (swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1) h.1.2.2.1.1 h.1.2.2.2.1 (bS l),
        D.r_h ≤ r_sep l h / 3 ∧
        Disjoint D.Supp01 (swarmW13_part2C_avoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint ((swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1).framing ''
          {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmW13_part2C_avoidExtra fb pre h.1.1 h.1.2.1) ∧
        Disjoint D.K_u_big (pre.M_bad h.1.1 h.1.2.1) ∧
        Disjoint ((st0.W_s0 l).core '' {x : ClosedD2 | ‖(x : Euc 2) - h.1.2.2.1.1‖ ≤ D.r_h})
          (swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1) ∧
        Disjoint ((swarmW13_part2C_Mdisc pre h.1.1 h.1.2.1).framing ''
          {p : StandardHandle | p.1.1 ∈ D.K_u_core ∧ ‖(p.1 : Euc 2)‖ ≤ 1 / 2 ∧
            ‖(p.2 : Euc 2)‖ ≤ D.ρ_tube})
          (swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1) ∧
        (∀ u v : Euc 2, D.r_h / 2 < ‖u - h.1.2.2.1.1‖ → ‖u - h.1.2.2.1.1‖ < D.r_h → ‖v‖ < 3 / 2 →
          (st0.W_s0 l).extMap (euc2ProdToEuc4 (u, D.s_thin • v)) ∉
            swarmW13_part2C_avoidInt pre h.1.1 h.1.2.1) := by
    intro l ⟨⟨k, side, x, u⟩, hMem⟩
    have hb := hHit_bounds l (k, side, x, u) hMem
    have hcl := st0.hit_not_bad l k side x u hMem
    have hseg : ∀ t : ℝ, -(7 / 8 : ℝ) ≤ t → t ≤ -(1 / 2 : ℝ) →
        (WithLp.toLp 2 ![t, 0] : Euc 2) ∉ pre.M_bad k side := fun t htl hth hF => by
      have hlt := pre.M_bad_sub_half k side _ hF
      have hsq : ‖(WithLp.toLp 2 ![t, 0] : Euc 2)‖ ^ 2 = t ^ 2 := by rw [norm_sq_toLp2]; ring
      nlinarith [norm_nonneg (WithLp.toLp 2 ![t, 0] : Euc 2)]
    have hMbij : ∀ p : StandardHandle, Function.Bijective
        (fderiv ℝ (chartAt Euc4 ((swarmW13_part2C_Mdisc pre k side).extMap (handleToEuc4 p)) ∘
          (swarmW13_part2C_Mdisc pre k side).extMap) (handleToEuc4 p)) := fun p => by
      cases side; exact pre.MA_par_bij k p; exact pre.MB_par_bij k p
    exact swarmW13_exists_singleHit_stage01 (swarmW13_part2C_ws0K st0 l)
      (swarmW13_part2C_Mdisc pre k side) (st0.bij l) hMbij
      hb.1 ((fb.B.S3.bandStart_lt_half l).le.trans (by norm_num)) (hb.2.1.trans (by norm_num))
      (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hMem)
      (st0.transverse_M l k side x u) (pre.M_bad_fin k side) hcl hseg
      (fun a b hab hEq => pre.M_self_dp_in_bad k side a b hab
        ((hMcore_eq k side a).symm.trans (hEq.trans (hMcore_eq k side b))))
      (hAvEx_cl k side) (hAvEx_disj k side) (hAvInt_cl k side) (hAvInt_disj k side)
      (hAvInt_disj k side u.1 hb.2.1.le hcl)
      (div_pos (hr_sep_pos l ⟨(k, side, x, u), hMem⟩) (by norm_num))
  choose D_hit hD_rh hD_avExtra hD_McoreAvExtra _ hD_avInt hD_MintAvInt hD_annInt using hStage01_ex
  exact ⟨⟨x_q, hx_q_hit, hx_q_pos, hx_q_lt_band,
    fun l y hy => congrArg Prod.snd (hx_q_uniq l l y hy), hHits_fin, hHit_bounds,
    r_q, r_s, r_sep, hr_q_pos, hr_s_pos, hr_sep_pos, hr_sep_lt1, hr_sep_band, hr_sep_q,
    hr_sep_s, hr_sep_pw, hr_sep_corner, D_hit, hD_rh, hD_avExtra, hD_McoreAvExtra,
    hD_avInt, hD_MintAvInt, hD_annInt⟩⟩

end GuardedStage1Setup

end Poincare4DModern.Core
