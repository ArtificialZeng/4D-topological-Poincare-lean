import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C1_GuardedStage1AndEpsStability4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney13_Part2C2a_CurveAvoidanceStep4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmV5Seal_03A_M3Skeleton4D

/-!
# Swarm Whitney 13 — Part 2C2b: Stage-2 Inductive `CrossGeneric_v4` + 1D Segment Sweep

Runs the countable stabilization sweep on `st1.W₁` (`Part2C1`), combining
`swarmW13_cutoff_singleDisc_step` (`Part2B2a`) with `swarmW13_part2C_cutoff_avoid_finite_1D_segs`
(`Part2C2a`) to deliver EVERY `W'` field of `SwarmV5FinalM2 fb pre`, including all 6 Whitney-side
linear M2→M3 fields (`hW'_env_small_fine`, `hW'_band_self_avoid`, `hW'_bodyDisc_eq`,
`cap_avoid_W'_dp`, `W'_avoid_U_segs`, `W'_avoid_U_M_par_hits`).

All results depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff BigOperators

section Stage2Sweep

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Output of the Stage-2 inductive sweep (prior to fiberwise thinning of `st1.symFam.sph`). -/
structure SwarmW13Part2CStage2Output
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st1 : SwarmW13Part2CStage1Data fb pre) where
  W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  hW'_bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((W' k).extMap (handleToEuc4 p)) ∘ (W' k).extMap) (handleToEuc4 p))
  hW'_band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (W' k).framing p = (fb.B.S3.S.whitney k).framing p
  hW'_band_self_avoid : ∀ l (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart l →
    (W' l).core x ∉
      (fb.B.S3.S.whitney l).framing '' {p : StandardHandle | fb.B.S3.bandStart l ≤ ‖(p.1 : Euc 2)‖}
  hW'_self_central : ∀ k (x y : ClosedD2), x ≠ y → (W' k).core x = (W' k).core y →
    ‖(x : Euc 2)‖ < fb.B.S3.bandStart k ∧ ‖(y : Euc 2)‖ < fb.B.S3.bandStart k
  hW'_sub : ∀ k, Set.range (W' k).framing ⊆ Set.range (st1.W₁ k).framing
  hW'_small : ∀ k, HasControlDiameter r (stage4PieceRadius_A3 η_fill) (Set.range (W' k).framing)
  hW'_lf : LocallyFinite fun k => Set.range (W' k).framing
  hW'_env_small_fine : ∀ l, HasControlDiameter r
    (chainControlRadius (stage4PieceRadius_A3 η_fill) 3 (by omega))
    (Set.range (W' l).framing ∪ pre.closedEnvelope l)
  hW'_central_collar : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < 1 →
    (W' k).core x ∉ (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  hW'_foreign_collar : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' k).core) (Set.range (fb.B.S3.S.outerCollar l).collarMap)
  hW'_q_ev : ∀ k (x : ClosedD2), (fb.B.S3.S.whitney k).core x = fb.B.S3.pkg.q k →
    discCoreMap4D (W' k) =ᶠ[𝓝 x.1] discCoreMap4D (fb.B.S3.S.whitney k)
  hW'_own_bodyPunc : ∀ k (x : ClosedD2),
    (W' k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (W' k).core x = (fb.B.S3.S.whitney k).core x
  hW'_foreign_bodyPunc : ∀ k l, k ≠ l →
    Disjoint (Set.range (W' l).core)
      ((fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
        Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing)
  hW'_bodyDisc_eq : ∀ l (x : ClosedD2),
    (fb.B.S3.S.whitney l).core x ∈ (fb.B.S3.pkg.CC.chart l).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (W' l).core x = (fb.B.S3.S.whitney l).core x
  hW'_transverse : ∀ (k l : fb.B.S3.S.κ) (x y : ClosedD2), (k, x) ≠ (l, y) →
    IsManifoldTransverseAt 4 (discCoreMap4D (W' k)) (discCoreMap4D (W' l)) x.1 y.1
  hW'_no_triple : ∀ (k l m : fb.B.S3.S.κ) (x y z : ClosedD2),
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (W' k).core x = (W' l).core y → (W' k).core x ≠ (W' m).core z
  hW'_outer_meridian_disj : ∀ k l (b : Bool),
    Disjoint (Set.range (W' l).core)
      (fb.B.S3.pkg.rawMeridianFraming k b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖})
  hW'_sym_hit : ∀ k, (W' k).core (pre.x_sym k) = pre.sym_q k
  hW'_sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (W' k))
    (swarmV5SphereCoreAt (st1.symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  hW'_sym_uniq_own : ∀ k (u : SphereS2) (y : ClosedD2),
    (st1.symFam.sph k).sphere.core u = (W' k).core y → u = symHitPole ∧ y = pre.x_sym k
  hW'_sym_core_off_diag : ∀ k l, k ≠ l →
    Disjoint (Set.range (st1.symFam.sph k).sphere.core) (Set.range (W' l).core)
  cap_whitney_transverse : ∀ k l (b : Bool) (x y : ClosedD2),
    IsManifoldTransverseAt 4
      (if b then discCoreMap4D (fb.U.meridianB_tubed k) else discCoreMap4D (fb.U.meridianA_tubed k))
      (discCoreMap4D (W' l)) x.1 y.1
  cap_avoid_W'_dp : ∀ k b (x : ClosedD2) (l₁ l₂ : fb.B.S3.S.κ) (y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (W' l₁).core y₁ = (W' l₂).core y₂ →
    swarmV5FinalUCore fb k b x ≠ (W' l₁).core y₁
  W'_avoid_U_segs : ∀ k l (b : Bool) (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb k b → swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core
  W'_avoid_U_M_par_hits : ∀ k l m (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb k b x = (if s then (pre.MB_par m).core else (pre.MA_par m).core) u →
    swarmV5FinalUCore fb k b x ∉ Set.range (W' l).core

private structure SweepState
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st1 : SwarmW13Part2CStage1Data fb pre)
    (ClAll ClInt : fb.B.S3.S.κ → Set M) (enum : fb.B.S3.S.κ → ℕ) (n : ℕ) where
  D : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k)
  sub : ∀ k, Set.range (D k).framing ⊆ Set.range (st1.W₁ k).framing
  band_eq : ∀ k (p : StandardHandle), fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖ →
    (D k).framing p = (fb.B.S3.S.whitney k).framing p
  band_avoid : ∀ k (x : ClosedD2), ‖(x : Euc 2)‖ < fb.B.S3.bandStart k →
    (D k).core x ∉ (fb.B.S3.S.whitney k).framing ''
      {q : StandardHandle | fb.B.S3.bandStart k ≤ ‖(q.1 : Euc 2)‖}
  bij : ∀ k (p : StandardHandle), Function.Bijective
    (fderiv ℝ (chartAt Euc4 ((D k).extMap (handleToEuc4 p)) ∘ (D k).extMap) (handleToEuc4 p))
  self_central : ∀ k (x y : ClosedD2), x ≠ y → (D k).core x = (D k).core y →
    ‖x.1‖ < fb.B.S3.bandStart k ∧ ‖y.1‖ < fb.B.S3.bandStart k
  clAll_av : ∀ k (x : ClosedD2), (D k).core x ∉ ClAll k
  clInt_av : ∀ k (x : ClosedD2), ‖x.1‖ < fb.B.S3.bandStart k → (D k).core x ∉ ClInt k
  own_bp : ∀ k (x : ClosedD2),
    (D k).core x ∈ (fb.B.S3.pkg.lift k).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift k).punctureCap.disc.framing →
    (D k).core x = (fb.B.S3.S.whitney k).core x
  bodyDisc_eq : ∀ k (x : ClosedD2),
    (fb.B.S3.S.whitney k).core x ∈ (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' swarmV5SealBodyModelDisc →
    (D k).core x = (fb.B.S3.S.whitney k).core x
  q_ev : ∀ k, discCoreMap4D (D k) =ᶠ[𝓝 (st1.x_q k).1] discCoreMap4D (fb.B.S3.S.whitney k)
  sym_hit : ∀ k, (D k).core (pre.x_sym k) = pre.sym_q k
  sym_tr : ∀ k, IsManifoldTransverseAt 4 (discCoreMap4D (D k))
    (swarmV5SphereCoreAt (st1.symFam.sph k).sphere symHitPole) (pre.x_sym k).1 0
  sym_uniq_own : ∀ k (u : SphereS2) (x : ClosedD2),
    (st1.symFam.sph k).sphere.core u = (D k).core x → u = symHitPole ∧ x = pre.x_sym k
  self_tr : ∀ k, enum k < n → ∀ x y : ClosedD2, x ≠ y → (D k).core x = (D k).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D k)) x.1 y.1 ≠ 0
  pair_tr : ∀ k l, enum k < n → enum l < n → k ≠ l → ∀ x y : ClosedD2,
    (D k).core x = (D l).core y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k)) (discCoreMap4D (D l)) x.1 y.1 ≠ 0
  cap_tr : ∀ k, enum k < n → ∀ m (b : Bool) (x y : ClosedD2),
    (D k).core x = swarmV5FinalUCore fb m b y →
    manifoldTransverseSign4D P.orient (discCoreMap4D (D k))
      (discCoreMap4D (swarmW13_part2C_Udisc fb m b)) x.1 y.1 ≠ 0
  no_triple : ∀ k l m, enum k < n → enum l < n → enum m < n → ∀ x y z : ClosedD2,
    (k, x) ≠ (l, y) → (k, x) ≠ (m, z) → (l, y) ≠ (m, z) →
    (D k).core x = (D l).core y → (D k).core x ≠ (D m).core z
  cap_avoid_dp : ∀ l₁ l₂, enum l₁ < n → enum l₂ < n → ∀ m b (x y₁ y₂ : ClosedD2),
    (l₁, y₁) ≠ (l₂, y₂) → (D l₁).core y₁ = (D l₂).core y₂ →
    swarmV5FinalUCore fb m b x ≠ (D l₁).core y₁
  avoid_Useg : ∀ l, enum l < n → ∀ m b (x : ClosedD2),
    x ∈ swarmV5FinalUSegSet fb m b → swarmV5FinalUCore fb m b x ∉ Set.range (D l).core
  avoid_UM : ∀ l, enum l < n → ∀ m j (b s : Bool) (x u : ClosedD2),
    swarmV5FinalUCore fb m b x = (swarmW13_part2C_Mdisc pre j s).core u →
    swarmV5FinalUCore fb m b x ∉ Set.range (D l).core
  init_ge : ∀ k, n ≤ enum k → D k = st1.W₁ k

set_option maxHeartbeats 2400000 in
/-- **Stage-2 Inductive `CrossGeneric_v4` + 1D Segment Avoidance Sweep**. -/
theorem swarmW13_part2C_stage2_sweep
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η_fill) K ι}
    {A : Stage3CassonGeometricData P (p1aPreparedCassonRadius (stage4PieceRadius_A3 η_fill))}
    {fb : SwarmV5FinalBase η_fill P A} {pre : SwarmV5FinalM1Pre fb}
    (st1 : SwarmW13Part2CStage1Data fb pre) :
    Nonempty (SwarmW13Part2CStage2Output st1) := by
  classical
  let : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let : CompactSpace SphereS2 := isCompact_iff_compactSpace.mp (isCompact_sphere (0 : Euc 3) 1)
  let : CompactSpace attachingRegion := swarmW13_compactSpace_attachingRegion
  let κ := fb.B.S3.S.κ
  let W₀ := fb.B.S3.S.whitney
  let bS := fb.B.S3.bandStart
  let Corner4 : κ → Set M := fun m =>
    (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed '' Metric.closedBall (0 : Euc4) 4
  let BP : κ → Set M := fun m =>
    (fb.B.S3.pkg.lift m).model.toThickened.thickening ∪
      Set.range (fb.B.S3.pkg.lift m).punctureCap.disc.framing
  let Udisc := swarmW13_part2C_Udisc fb
  let Mdisc := swarmW13_part2C_Mdisc pre
  have hUc : ∀ m b, (Udisc m b).core = swarmV5FinalUCore fb m b := fun m b => by cases b <;> rfl
  have hUm : ∀ m b, discCoreMap4D (Udisc m b) =
      if b then discCoreMap4D (fb.U.meridianB_tubed m) else discCoreMap4D (fb.U.meridianA_tubed m) :=
    fun m b => by cases b <;> rfl
  have hU_bij : ∀ m b p, Function.Bijective
      (fderiv ℝ (chartAt Euc4 ((Udisc m b).extMap (handleToEuc4 p)) ∘ (Udisc m b).extMap) (handleToEuc4 p)) :=
    fun m b p => by cases b; exact fb.U.meridianA_tubed_bij m p; exact fb.U.meridianB_tubed_bij m p
  have hBP_sub_c4 : ∀ m, BP m ⊆ Corner4 m := fun m =>
    Set.union_subset
      ((fb.B.S3.pkg.lift m).body_in_ball2.trans
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))))
      ((fb.B.S3.pkg.lift m).puncture_in_ball2.trans
        (Set.image_mono (Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num)))))
  have hcp_b2 : DiffTop.cliffordParam 1 (0, 0) ∈ Metric.closedBall (0 : Euc4) 2 := by
    rw [mem_closedBall_zero_iff]
    have : ‖DiffTop.cliffordParam 1 (0, 0)‖ ^ 2 = 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four]
      simp [DiffTop.cliffordParam, Real.cos_zero, Real.sin_zero]; norm_num
    nlinarith [norm_nonneg (DiffTop.cliffordParam 1 (0, 0))]
  -- 1. Countable enumeration of `κ`:
  let : Countable κ := swarmW09B_countable_of_locallyFinite_nonempty st1.hW₁_lf fun k =>
    ⟨(st1.W₁ k).core ⟨0, mem_closedBall_self zero_le_one⟩, (st1.W₁ k).range_core_subset ⟨_, rfl⟩⟩
  obtain ⟨enum, henum_inj⟩ := exists_injective_nat κ
  -- 2. Closed obstacle families:
  have hC4_cpt : ∀ m, IsCompact (Corner4 m) := fun m =>
    (isCompact_closedBall (0 : Euc4) 4).image_of_continuousOn
      ((fb.B.S3.pkg.CC.chart m).chart.scaledEmbed_continuousOn (fb.B.S3.pkg.CC.chart m).scale_four.le)
  have hC4_lf : LocallyFinite Corner4 := fb.B.S3.pkg.CC.locally_finite.subset fun m =>
    (fb.B.S3.pkg.CC.chart m).chart.scaledEmbed_subset_imgBall (fb.B.S3.pkg.CC.chart m).scale_four.le
  have hBP_cpt : ∀ m, IsCompact (BP m) := fun m =>
    (fb.B.S3.pkg.lift m).model.toThickened.isCompact_thickening.union
      (isCompact_range (fb.B.S3.pkg.lift m).punctureCap.disc.framing.continuous)
  have hCol_cpt : ∀ m, IsCompact (Set.range (fb.B.S3.S.outerCollar m).collarMap) := fun m => by
    let : CompactSpace outerCollarAnnulus := isCompact_iff_compactSpace.mp
      ((isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _))
    exact isCompact_range (fb.B.S3.S.outerCollar m).isEmbedding.continuous
  have hObs_cl : IsClosed (stage3WhitneyObstacle P fb.B.S3.S.F') :=
    P.isClosed_K_union_bdy.union
      ((fb.B.hF_lf.subset fun i => (fb.B.S3.S.F' i).range_core_subset).isClosed_iUnion fun i =>
        (isCompact_range (fb.B.S3.S.F' i).core.continuous).isClosed)
  have hOM_cl : IsClosed (⋃ m : κ, ⋃ b : Bool,
      fb.B.S3.pkg.rawMeridianFraming m b '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) := by
    have hdom : IsCompact {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      (isCompact_univ : IsCompact (Set.univ : Set StandardHandle)).of_isClosed_subset
        (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm) (Set.subset_univ _)
    exact (fb.U.transverse_lf.subset fun m => Set.iUnion_subset fun b => by
      rintro _ ⟨p, hp, rfl⟩; cases b
      · exact Or.inl (Or.inr ⟨p, fb.U.meridianA_tubed_outer_eq m p hp⟩)
      · exact Or.inr ⟨p, fb.U.meridianB_tubed_outer_eq m p hp⟩).isClosed_iUnion fun m =>
      isClosed_iUnion_of_finite fun b => by
        cases b
        · exact (hdom.image (fb.B.S3.pkg.lift m).meridianA.framing.continuous).isClosed
        · exact (hdom.image (fb.B.S3.pkg.lift m).meridianB.framing.continuous).isClosed
  have hSym_lf : LocallyFinite fun m : κ => Set.range (st1.symFam.sph m).sphere.core :=
    pre.env_lf.subset fun m => by
      rintro _ ⟨u, rfl⟩; exact st1.symFam.framing_sub_env m ⟨(u, ⟨0, mem_closedBall_self zero_le_one⟩), rfl⟩
  let ClAll : κ → Set M := fun k =>
    stage3WhitneyObstacle P fb.B.S3.S.F' ∪
    (⋃ m : {m : κ // m ≠ k}, Set.range (fb.B.S3.S.outerCollar m.1).collarMap) ∪
    (⋃ m : {m : κ // m ≠ k}, BP m.1) ∪
    (⋃ m : κ, ⋃ b : Bool, fb.B.S3.pkg.rawMeridianFraming m b ''
      {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}) ∪
    (⋃ m : {m : κ // m ≠ k}, Set.range (st1.symFam.sph m.1).sphere.core) ∪
    (⋃ m : {m : κ // m ≠ k}, Set.range (W₀ m.1).core ∩ Corner4 m.1)
  let ClInt : κ → Set M := fun k => (fb.B.S3.S.outerCollar k).collarMap '' outerCollarClosedHalf
  let ClOut : κ → Set M := fun k => BP k ∪ Set.range (st1.symFam.sph k).sphere.core
  have hClAll_cl : ∀ k, IsClosed (ClAll k) := fun k =>
    ((((hObs_cl.union ((fb.B.S3.S.outerCollar_lf.comp_injective Subtype.val_injective).isClosed_iUnion
          fun m => (hCol_cpt m.1).isClosed)).union
        (((hC4_lf.subset hBP_sub_c4).comp_injective Subtype.val_injective).isClosed_iUnion
          fun m => (hBP_cpt m.1).isClosed)).union hOM_cl).union
      ((hSym_lf.comp_injective Subtype.val_injective).isClosed_iUnion
        fun m => (isCompact_range (st1.symFam.sph m.1).sphere.core.continuous).isClosed)).union
    (((hC4_lf.subset (fun m => (Set.inter_subset_right : Set.range (W₀ m).core ∩ Corner4 m ⊆ Corner4 m))).comp_injective
      Subtype.val_injective).isClosed_iUnion
      fun m => ((isCompact_range (W₀ m.1).core.continuous).isClosed.inter (hC4_cpt m.1).isClosed))
  have hClInt_cl : ∀ k, IsClosed (ClInt k) := fun k =>
    (isCompact_outerCollarClosedHalf.image (fb.B.S3.S.outerCollar k).isEmbedding.continuous).isClosed
  have hClOut_cl : ∀ k, IsClosed (ClOut k) := fun k =>
    (hBP_cpt k).isClosed.union (isCompact_range (st1.symFam.sph k).sphere.core.continuous).isClosed
  have hW1_clAll : ∀ k (x : ClosedD2), (st1.W₁ k).core x ∉ ClAll k := fun k x hm => by
    rcases hm with ((((hO | hC) | hB) | hM) | hS) | hCW
    · exact Set.disjoint_left.mp (st1.W₁ k).disjoint_K ((st1.W₁ k).range_core_subset ⟨x, rfl⟩) hO
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hC
      exact Set.disjoint_left.mp (st1.hW₁_foreign_collar k m.1 m.2.symm) ⟨x, rfl⟩ hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hB
      exact Set.disjoint_left.mp (st1.hW₁_foreign_bodyPunc m.1 k m.2) ⟨x, rfl⟩ hm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hM; obtain ⟨b, hb⟩ := Set.mem_iUnion.mp hm
      exact Set.disjoint_left.mp (st1.hW₁_outer_meridian_disj m k b) ⟨x, rfl⟩ hb
    · obtain ⟨m, u, hu⟩ := Set.mem_iUnion.mp hS
      exact m.2 (st1.hW₁_sym_clear m.1 k x u hu).1.symm
    · obtain ⟨m, hm⟩ := Set.mem_iUnion.mp hCW
      exact Set.disjoint_left.mp (st1.hW₁_foreign_corner_W m.1 k m.2) ⟨x, rfl⟩ hm
  -- 3. Initial state at `n = 0`:
  let stInit : SweepState st1 ClAll ClInt enum 0 := {
    D := st1.W₁, sub := fun _ => subset_rfl, band_eq := st1.hW₁_band_eq
    band_avoid := st1.hW₁_band_self_avoid, bij := st1.hW₁_bij, self_central := st1.hW₁_self_central
    clAll_av := hW1_clAll
    clInt_av := fun k x hx => st1.hW₁_central_collar k x (hx.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))
    own_bp := st1.hW₁_own_bodyPunc, bodyDisc_eq := st1.hW₁_bodyDisc_eq, q_ev := st1.hW₁_q_ev
    sym_hit := st1.hW₁_sym_hit, sym_tr := st1.hW₁_sym_tr
    sym_uniq_own := fun k u x hEq => ⟨(st1.hW₁_sym_clear k k x u hEq).2.2, (st1.hW₁_sym_clear k k x u hEq).2.1⟩
    self_tr := fun _ h => absurd h (Nat.not_lt_zero _)
    pair_tr := fun _ _ h => absurd h (Nat.not_lt_zero _)
    cap_tr := fun _ h => absurd h (Nat.not_lt_zero _)
    no_triple := fun _ _ _ h => absurd h (Nat.not_lt_zero _)
    cap_avoid_dp := fun _ _ h => absurd h (Nat.not_lt_zero _)
    avoid_Useg := fun _ h => absurd h (Nat.not_lt_zero _)
    avoid_UM := fun _ h => absurd h (Nat.not_lt_zero _)
    init_ge := fun _ _ => rfl }
  -- 4. Inductive step `n → n + 1`:
  have hstep_ex : ∀ (n : ℕ) (st : SweepState st1 ClAll ClInt enum n),
      ∃ st' : SweepState st1 ClAll ClInt enum (n + 1),
        ∀ l : κ, enum l < n → st'.D l = st.D l := by
    intro n st
    by_cases hex : ∃ k : κ, enum k = n
    · obtain ⟨k, hk_eq⟩ := hex
      have hWk_cpt : IsCompact (Set.range (st1.W₁ k).framing) :=
        isCompact_range (st1.W₁ k).framing.continuous
      let NearW : Set κ := {l | enum l < n ∧ (Set.range (st1.W₁ k).framing ∩ Set.range (st1.W₁ l).framing).Nonempty}
      have hNearW_fin : NearW.Finite :=
        (swarmW13_locallyFinite_finite_inter_compact st1.hW₁_lf hWk_cpt).subset fun _ h => h.2
      let NearU : Set (κ × Bool) := {mb | (Set.range (st1.W₁ k).framing ∩ Set.range (Udisc mb.1 mb.2).framing).Nonempty}
      have hNearU_fin : NearU.Finite :=
        ((swarmW13_locallyFinite_finite_inter_compact fb.U.transverse_lf hWk_cpt).prod Set.finite_univ).subset
          fun ⟨m, b⟩ ⟨y, hyW, hyU⟩ => ⟨⟨y, hyW, by cases b; exact Or.inl (Or.inr hyU); exact Or.inr hyU⟩, trivial⟩
      let NearM : Set κ := {j | (Set.range (st1.W₁ k).framing ∩ pre.closedEnvelope j).Nonempty}
      have hNearM_fin : NearM.Finite :=
        swarmW13_locallyFinite_finite_inter_compact pre.env_lf hWk_cpt
      let : Fintype NearW := hNearW_fin.fintype
      let : Fintype NearU := hNearU_fin.fintype
      let : Fintype NearM := hNearM_fin.fintype
      let Idx := NearW ⊕ NearU
      let mE : ℕ := Fintype.card Idx
      let eE : Fin mE ≃ Idx := (Fintype.equivFin Idx).symm
      let KE_idx : Idx → Set M
        | Sum.inl _ => stage3WhitneyObstacle P fb.B.S3.S.F'
        | Sum.inr _ => K
      let bE_idx : ∀ x : Idx, FramedDiskBoundary M (KE_idx x)
        | Sum.inl l => fb.B.S3.S.b_W l.1
        | Sum.inr mb => preparedWeakenBoundary
            (if mb.1.2 then (fb.B.S3.pkg.lift mb.1.1).model.toThickened.basisB
                ((0 : Fin 1).cast (fb.B.S3.pkg.lift mb.1.1).genus_one.symm)
             else (fb.B.S3.pkg.lift mb.1.1).model.toThickened.basisA
                ((0 : Fin 1).cast (fb.B.S3.pkg.lift mb.1.1).genus_one.symm))
            (swarmW05_K_subset_obstacle fb.B.S3.S)
      let E_idx : ∀ x : Idx, CInfFramedDisc (bE_idx x)
        | Sum.inl l => st.D l.1
        | Sum.inr mb => Udisc mb.1.1 mb.1.2
      let KE : Fin mE → Set M := fun j => KE_idx (eE j)
      let bE : ∀ j : Fin mE, FramedDiskBoundary M (KE j) := fun j => bE_idx (eE j)
      let E : ∀ j : Fin mE, CInfFramedDisc (bE j) := fun j => E_idx (eE j)
      have hE_inl : ∀ j l, eE j = Sum.inl l →
          (E j).core = (st.D l.1).core ∧ discCoreMap4D (E j) = discCoreMap4D (st.D l.1) ∧
          Set.range (bE j).map = Set.range (fb.B.S3.S.b_W l.1).map := by
        intro j l hj; dsimp only [E, bE, KE]; generalize eE j = x at hj ⊢; subst hj; exact ⟨rfl, rfl, rfl⟩
      have hE_inr : ∀ j mb, eE j = Sum.inr mb →
          (E j).core = swarmV5FinalUCore fb mb.1.1 mb.1.2 ∧
          discCoreMap4D (E j) = discCoreMap4D (Udisc mb.1.1 mb.1.2) ∧
          Set.range (bE j).map = Set.range (bE_idx (Sum.inr mb)).map := by
        intro j mb hj; dsimp only [E, bE, KE]; generalize eE j = x at hj ⊢; subst hj
        exact ⟨hUc mb.1.1 mb.1.2, rfl, rfl⟩
      -- Any disc avoiding `ClAll k` avoids every `(bE j).map`:
      have hBdy_of_clAll : ∀ (Dc : CInfFramedDisc (fb.B.S3.S.b_W k)),
          (∀ x : ClosedD2, Dc.core x ∉ ClAll k) →
          ∀ j : Fin mE, Disjoint (Set.range Dc.core) (Set.range (bE j).map) := by
        intro Dc hDc j; cases hj : eE j with
        | inl l =>
          rw [(hE_inl j l hj).2.2, Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
          have hlk : l.1 ≠ k := fun h => by have := l.2.1; rw [h, hk_eq] at this; omega
          exact hDc x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨⟨l.1, hlk⟩, _, ((fb.B.S3.S.outerCollar l.1).seam_eq p).trans hp⟩))))))
        | inr mb =>
          rw [(hE_inr j mb hj).2.2, Set.disjoint_left]; rintro _ ⟨x, rfl⟩ ⟨p, hp⟩
          have h12 : (1 / 2 : ℝ) ≤ ‖(p.1.1 : Euc 2)‖ := by rw [mem_sphere_zero_iff_norm.mp p.2]; norm_num
          have hraw : (Udisc mb.1.1 mb.1.2).framing p.1 = fb.B.S3.pkg.rawMeridianFraming mb.1.1 mb.1.2 p.1 := by
            cases mb.1.2
            · exact fb.U.meridianA_tubed_outer_eq mb.1.1 p.1 h12
            · exact fb.U.meridianB_tubed_outer_eq mb.1.1 p.1 h12
          have hEq : Dc.core x = fb.B.S3.pkg.rawMeridianFraming mb.1.1 mb.1.2 p.1 :=
            (((Udisc mb.1.1 mb.1.2).agrees_boundary p).trans hp).symm.trans hraw
          exact hDc x (Or.inl (Or.inl (Or.inr
            (Set.mem_iUnion.mpr ⟨mb.1.1, Set.mem_iUnion.mpr ⟨mb.1.2, p.1, h12, hEq.symm⟩⟩))))
      -- Finite `Z_avoid := Z_self ∪ Z_pair ∪ Z_WU ∪ Z_UM`:
      let Z_self : Set M := ⋃ l : NearW, (fun p : ClosedD2 × ClosedD2 => (st.D l.1).core p.1) ''
        {p | p.1 ≠ p.2 ∧ (st.D l.1).core p.1 = (st.D l.1).core p.2}
      let Z_pair : Set M := ⋃ l₁ : NearW, ⋃ l₂ : NearW,
        if l₁.1 ≠ l₂.1 then (fun p : ClosedD2 × ClosedD2 => (st.D l₁.1).core p.1) ''
          {p | (st.D l₁.1).core p.1 = (st.D l₂.1).core p.2}
        else ∅
      let Z_WU : Set M := ⋃ l : NearW, ⋃ mb : NearU,
        (fun p : ClosedD2 × ClosedD2 => swarmV5FinalUCore fb mb.1.1 mb.1.2 p.2) ''
          {p | (st.D l.1).core p.1 = swarmV5FinalUCore fb mb.1.1 mb.1.2 p.2}
      let Z_UM : Set M := ⋃ mb : NearU, ⋃ j : NearM, ⋃ s : Bool,
        (fun p : ClosedD2 × ClosedD2 => swarmV5FinalUCore fb mb.1.1 mb.1.2 p.1) ''
          {p | swarmV5FinalUCore fb mb.1.1 mb.1.2 p.1 = (Mdisc j.1 s).core p.2}
      let Z_avoid : Set M := Z_self ∪ Z_pair ∪ Z_WU ∪ Z_UM
      have hZ_fin : Z_avoid.Finite := by
        have h1 : Z_self.Finite := Set.finite_iUnion fun l =>
          ((disc_pert_transverse_stability_self P.orient P.orient.chartSign_locallyConstant
            (st.D l.1) (st.bij l.1)
            (fun x y hne hEq => ⟨(st.self_central l.1 x y hne hEq).1.trans ((fb.B.S3.bandStart_lt_half l.1).trans (by norm_num)),
              (st.self_central l.1 x y hne hEq).2.trans ((fb.B.S3.bandStart_lt_half l.1).trans (by norm_num))⟩)
            (st.self_tr l.1 l.2.1)).1).image _
        have h2 : Z_pair.Finite := Set.finite_iUnion fun l₁ => Set.finite_iUnion fun l₂ => by
          split_ifs with hne
          · have hint : ∀ x y : ClosedD2, (st.D l₁.1).core x = (st.D l₂.1).core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
              intro x y hEq; refine ⟨lt_of_le_of_ne (mem_closedBall_zero_iff.mp x.2) fun hx1 => ?_,
                lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_⟩
              · let p : attachingRegion := ⟨(x, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hx1⟩
                exact st.clAll_av l₂.1 y (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
                  ⟨⟨l₁.1, hne⟩, _, ((fb.B.S3.S.outerCollar l₁.1).seam_eq p).trans (((st.D l₁.1).agrees_boundary p).symm.trans hEq)⟩))))))
              · let p : attachingRegion := ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩
                exact st.clAll_av l₁.1 x (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
                  ⟨⟨l₂.1, Ne.symm hne⟩, _, ((fb.B.S3.S.outerCollar l₂.1).seam_eq p).trans (((st.D l₂.1).agrees_boundary p).symm.trans hEq.symm)⟩))))))
            exact (swarmW13_finite_transverse_disc_hits P.orient (st.D l₁.1) (st.D l₂.1) (st.bij l₁.1) hint
              (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
                (st.pair_tr l₁.1 l₂.1 l₁.2.1 l₂.2.1 hne x y (by simpa only [discCoreMap4D_eq_core] using hEq)) hEq)).image _
          · exact Set.finite_empty
        have h3 : Z_WU.Finite := Set.finite_iUnion fun l => Set.finite_iUnion fun mb => by
          have hint : ∀ x y : ClosedD2, (st.D l.1).core x = (Udisc mb.1.1 mb.1.2).core y → ‖x.1‖ < 1 ∧ ‖y.1‖ < 1 := by
            intro x y hEq; rw [hUc] at hEq
            refine ⟨?_, ?_⟩
            · by_contra hge; push Not at hge
              have hxb : fb.B.S3.bandStart l.1 ≤ ‖(x : Euc 2)‖ :=
                ((fb.B.S3.bandStart_lt_half l.1).le.trans (by norm_num)).trans hge
              let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
              have hb : (st.D l.1).core x = (fb.B.S3.S.whitney l.1).framing px := st.band_eq l.1 px hxb
              have hmW : (st.D l.1).core x ∈ (fb.B.S3.S.whitney l.1).framing ''
                  {p : StandardHandle | fb.B.S3.bandStart l.1 ≤ ‖(p.1 : Euc 2)‖} := ⟨px, hxb, hb.symm⟩
              have hmU : (st.D l.1).core x ∈ Set.range (if mb.1.2 then (fb.U.meridianB_tubed mb.1.1).framing
                  else (fb.U.meridianA_tubed mb.1.1).framing) := by
                rcases mb with ⟨⟨m, b⟩, _⟩; cases b <;> exact ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
              exact Set.disjoint_left.mp (fb.U_cap_avoid_whitney_band mb.1.1 l.1 mb.1.2) hmU hmW
            · by_contra hge; push Not at hge
              let p0 : StandardHandle := (y, ⟨0, mem_closedBall_self zero_le_one⟩)
              have hraw : swarmV5FinalUCore fb mb.1.1 mb.1.2 y = fb.B.S3.pkg.rawMeridianFraming mb.1.1 mb.1.2 p0 := by
                cases mb.1.2
                · exact fb.U.meridianA_tubed_outer_eq mb.1.1 p0 (by linarith)
                · exact fb.U.meridianB_tubed_outer_eq mb.1.1 p0 (by linarith)
              exact st.clAll_av l.1 x (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
                ⟨mb.1.1, Set.mem_iUnion.mpr ⟨mb.1.2, p0, by change (1 / 2 : ℝ) ≤ ‖y.1‖; linarith, (hEq.trans hraw).symm⟩⟩))))
          have hf := swarmW13_finite_transverse_disc_hits P.orient (st.D l.1) (Udisc mb.1.1 mb.1.2)
            (st.bij l.1) hint (fun x y hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp
              (st.cap_tr l.1 l.2.1 mb.1.1 mb.1.2 x y (by rw [← hUc]; simpa only [discCoreMap4D_eq_core] using hEq)) hEq)
          rw [hUc] at hf; exact hf.image _
        have h4 : Z_UM.Finite := Set.finite_iUnion fun mb => Set.finite_iUnion fun j => Set.finite_iUnion fun s => by
          have hf := disc_pert_transverse_stability_disc P.orient P.orient.chartSign_locallyConstant
            (Udisc mb.1.1 mb.1.2) (hU_bij mb.1.1 mb.1.2) (Mdisc j.1 s)
            (fun x u hEq => by
              rw [hUc] at hEq
              have hi := pre.U_M_par_hit_interior mb.1.1 j.1 mb.1.2 s x u (by cases s <;> exact hEq)
              exact ⟨by linarith [hi.1], by nlinarith [hi.2, norm_nonneg u.1]⟩)
            (fun x u hEq => (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient
              (by simpa only [discCoreMap4D_eq_core] using hEq)).mpr (by
                rw [hUm]; have ht := pre.U_transverse_M_par mb.1.1 j.1 mb.1.2 s x u
                cases s <;> exact ht))
          have hf1 := hf.1; rw [hUc] at hf1; exact hf1.image _
        exact ((h1.union h2).union h3).union h4
      have hZ_sub_E : ∀ z ∈ Z_avoid, ∃ j : Fin mE, z ∈ Set.range (E j).core := fun z hz => by
        rcases hz with ((h1 | h2) | h3) | h4
        · obtain ⟨l, p, _, rfl⟩ := Set.mem_iUnion.mp h1
          exact ⟨eE.symm (Sum.inl l), p.1, by rw [(hE_inl _ l (Equiv.apply_symm_apply _ _)).1]⟩
        · obtain ⟨l₁, hl₁⟩ := Set.mem_iUnion.mp h2; obtain ⟨l₂, hl₂⟩ := Set.mem_iUnion.mp hl₁
          split_ifs at hl₂ with hne
          · obtain ⟨p, _, rfl⟩ := hl₂
            exact ⟨eE.symm (Sum.inl l₁), p.1, by rw [(hE_inl _ l₁ (Equiv.apply_symm_apply _ _)).1]⟩
          · exact absurd hl₂ (Set.notMem_empty _)
        · obtain ⟨_, hl⟩ := Set.mem_iUnion.mp h3; obtain ⟨mb, p, _, rfl⟩ := Set.mem_iUnion.mp hl
          exact ⟨eE.symm (Sum.inr mb), p.2, by rw [(hE_inr _ mb (Equiv.apply_symm_apply _ _)).1]⟩
        · obtain ⟨mb, hm⟩ := Set.mem_iUnion.mp h4; obtain ⟨_, hj⟩ := Set.mem_iUnion.mp hm
          obtain ⟨_, p, _, rfl⟩ := Set.mem_iUnion.mp hj
          exact ⟨eE.symm (Sum.inr mb), p.1, by rw [(hE_inr _ mb (Equiv.apply_symm_apply _ _)).1]⟩
      -- Protected compact `K_prot` (all points satisfy `(st1.W₁ k).core x = (W₀ k).core x ∈ Corner4 k`!):
      let BodyD : Set M := (fb.B.S3.pkg.CC.chart k).chart.scaledEmbed '' swarmV5SealBodyModelDisc
      have hBodyD_cl : IsClosed BodyD :=
        (swarmW13_part2C_bodyModelDisc_compact_sub_cl4.1.image_of_continuousOn
          (((fb.B.S3.pkg.CC.chart k).chart.scaledEmbed_continuousOn (fb.B.S3.pkg.CC.chart k).scale_four.le).mono
            swarmW13_part2C_bodyModelDisc_compact_sub_cl4.2)).isClosed
      let K_prot : Set (Euc 2) :=
        ((fun x : ClosedD2 => x.1) '' {x | (st1.W₁ k).core x ∈ BP k}) ∪
        ((fun x : ClosedD2 => x.1) '' {x | ‖x.1‖ ≤ bS k ∧ (W₀ k).core x ∈ BodyD}) ∪
        {(pre.x_sym k).1}
      have hKprot_cpt : IsCompact K_prot :=
        ((((hBP_cpt k).isClosed.preimage (st1.W₁ k).core.continuous).isCompact.image continuous_subtype_val).union
          (((isClosed_le continuous_subtype_val.norm continuous_const).inter
            (hBodyD_cl.preimage (W₀ k).core.continuous)).isCompact.image continuous_subtype_val)).union
          isCompact_singleton
      have hKprot_c4 : ∀ x : ClosedD2, x.1 ∈ K_prot →
          (st1.W₁ k).core x = (W₀ k).core x ∧ (W₀ k).core x ∈ Corner4 k := fun x hx => by
        rcases hx with (⟨a, ha, hae⟩ | ⟨a, ha, hae⟩) | hxe
        · have hbp : (st1.W₁ k).core x ∈ BP k := Subtype.ext hae ▸ ha
          have h0 := st1.hW₁_own_bodyPunc k x hbp
          exact ⟨h0, hBP_sub_c4 k (h0 ▸ hbp)⟩
        · have hbd : (W₀ k).core x ∈ BodyD := (Subtype.ext hae ▸ ha).2
          have hc4 : (W₀ k).core x ∈ Corner4 k :=
            Set.image_mono swarmW13_part2C_bodyModelDisc_compact_sub_cl4.2 hbd
          exact ⟨st1.hW₁_own_corner_fwd k x hc4, hc4⟩
        · have rfx : x = pre.x_sym k := Subtype.ext hxe; subst rfx
          exact ⟨(st1.hW₁_sym_hit k).trans (pre.x_sym_hit k).symm,
            pre.x_sym_hit k ▸ pre.C_par_ball2_sub_corner4 k ⟨_, hcp_b2, rfl⟩⟩
      have hCore_bdyE := hBdy_of_clAll (st1.W₁ k) (hW1_clAll k)
      have hEC_k : ∀ j (x y : ClosedD2), (st1.W₁ k).core x = (E j).core y → ‖x.1‖ < bS k ∧ ‖y.1‖ < 1 := by
        intro j x y hEq
        refine ⟨?_, lt_of_le_of_ne (mem_closedBall_zero_iff.mp y.2) fun hy1 => ?_⟩
        · cases hj : eE j with
          | inl l =>
            rw [(hE_inl j l hj).1] at hEq
            have hlk : l.1 ≠ k := fun h => by have := l.2.1; rw [h, hk_eq] at this; omega
            by_contra hge; push Not at hge
            exact Set.disjoint_left.mp (st1.hW₁_outer_clear k l.1 hlk.symm) ⟨x, hge, rfl⟩
              (st.sub l.1 ((st.D l.1).range_core_subset ⟨y, hEq.symm⟩))
          | inr mb =>
            rw [(hE_inr j mb hj).1] at hEq
            by_contra hge; push Not at hge
            have hxb : fb.B.S3.bandStart k ≤ ‖(x : Euc 2)‖ := hge
            let px : StandardHandle := (x, ⟨0, mem_closedBall_self zero_le_one⟩)
            have h0 : (st1.W₁ k).core x = (fb.B.S3.S.whitney k).framing px := st1.hW₁_band_eq k px hxb
            have hmW : (st1.W₁ k).core x ∈ (fb.B.S3.S.whitney k).framing ''
                {p : StandardHandle | fb.B.S3.bandStart k ≤ ‖(p.1 : Euc 2)‖} := ⟨px, hxb, h0.symm⟩
            have hmU : (st1.W₁ k).core x ∈ Set.range (if mb.1.2 then (fb.U.meridianB_tubed mb.1.1).framing
                else (fb.U.meridianA_tubed mb.1.1).framing) := by
              rcases mb with ⟨⟨m, b⟩, _⟩; cases b <;> exact ⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), hEq.symm⟩
            exact Set.disjoint_left.mp (fb.U_cap_avoid_whitney_band mb.1.1 k mb.1.2) hmU hmW
        · exact Set.disjoint_left.mp (hCore_bdyE j) ⟨x, hEq⟩
            ⟨⟨(y, ⟨0, mem_closedBall_self zero_le_one⟩), mem_sphere_zero_iff_norm.mpr hy1⟩,
              ((E j).agrees_boundary _).symm⟩
      have hKprot_no_self : ∀ x y : ClosedD2, x.1 ∈ K_prot → x ≠ y → (st1.W₁ k).core x ≠ (st1.W₁ k).core y := by
        intro x y hxK hxy hEq
        obtain ⟨hx0, ⟨z, hz, hzx⟩⟩ := hKprot_c4 x hxK
        have hy0 : (st1.W₁ k).core y = (W₀ k).core y :=
          st1.hW₁_own_corner_bwd_W k y (by rw [← hEq, hx0]; exact ⟨⟨x, rfl⟩, z, hz, hzx⟩)
        exact hxy (fb.hQNF_own_inj k x y z hz hzx.symm (hy0.symm.trans (hEq.symm.trans (hx0.trans hzx.symm))))
      have hKprot_av_E : ∀ j (x y : ClosedD2), x.1 ∈ K_prot → (st1.W₁ k).core x ≠ (E j).core y := by
        intro j x y hxK hEq; obtain ⟨hx0, hxc4⟩ := hKprot_c4 x hxK
        cases hj : eE j with
        | inl l =>
          rw [(hE_inl j l hj).1] at hEq
          have hlk : l.1 ≠ k := fun h => by have := l.2.1; rw [h, hk_eq] at this; omega
          exact st.clAll_av l.1 y (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hlk.symm⟩, ⟨x, hx0.symm.trans hEq⟩,
            hEq ▸ hx0.symm ▸ hxc4⟩))
        | inr mb =>
          rw [(hE_inr j mb hj).1] at hEq
          refine Set.disjoint_left.mp (fb.U_avoid_whitney_in_chart mb.1.1 k mb.1.2) ?_ ⟨⟨x, rfl⟩, hxc4⟩
          rw [← hx0, hEq]; cases mb.1.2
          · exact (fb.U.meridianA_tubed mb.1.1).range_core_subset ⟨y, rfl⟩
          · exact (fb.U.meridianB_tubed mb.1.1).range_core_subset ⟨y, rfl⟩
      have hClOut_prot : ∀ x : ClosedD2, (st1.W₁ k).core x ∈ ClOut k → x.1 ∈ K_prot := fun x hx =>
        hx.elim (fun hbp => Or.inl (Or.inl ⟨x, hbp, rfl⟩))
          (fun ⟨u, hu⟩ => Or.inr (congrArg Subtype.val (st1.hW₁_sym_clear k k x u hu).2.1))
      -- 5a. Run `swarmW13_cutoff_singleDisc_step`:
      obtain ⟨U_fix, D_new, hUfix_o, hKU, hDnew_sub, hDnew_col, hDnew_bAv, hDnew_U, hDnew_clO, _,
          hDnew_bij, hDnew_sC, hDnew_EC, hDnew_sTr, hDnew_ETr, hDnew_Z, hDnew_all, hDnew_int,
          hDnew_nt1, hDnew_nt2⟩ :=
        swarmW13_cutoff_singleDisc_step P.orient E hZ_fin (W₀ k) (st1.W₁ k)
          (fb.B.S3.bandStart_pos k) ((fb.B.S3.bandStart_lt_half k).le.trans (by norm_num))
          (st1.hW₁_bij k) (st1.hW₁_br k) (st1.hW₁_band_eq k) (st1.hW₁_band_self_avoid k)
          (fb.B.S3.band_regular_injective k) (fb.W_self_band_clear k)
          (st1.hW₁_self_central k) hEC_k hCore_bdyE
          (fun x hxZ => by obtain ⟨j, y, hy⟩ := hZ_sub_E _ hxZ; exact (hEC_k j x y hy.symm).1)
          (hClAll_cl k) (hW1_clAll k) (hClInt_cl k)
          (fun x hx => st1.hW₁_central_collar k x (hx.trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))))
          (hClOut_cl k) hKprot_cpt hClOut_prot hKprot_no_self hKprot_av_E
          (fun x hxK hxZ => by obtain ⟨j, y, hy⟩ := hZ_sub_E _ hxZ; exact hKprot_av_E j x y hxK hy.symm)
          (fun x hxK hI => by
            rcases hxK with (⟨a, ha, hae⟩ | ⟨a, ha, hae⟩) | hxe
            · rcases (Subtype.ext hae ▸ ha : (st1.W₁ k).core x ∈ BP k) with hB | hP
              · exact Set.disjoint_left.mp (fb.B.S3.pkg.body_collar_clear k k) hB (Set.image_subset_range _ _ hI)
              · exact Set.disjoint_left.mp (fb.B.S3.pkg.puncture_collar_clear k k) hP (Set.image_subset_range _ _ hI)
            · exact st1.hW₁_central_collar k x
                ((Subtype.ext hae ▸ ha).1.trans_lt ((fb.B.S3.bandStart_lt_half k).trans (by norm_num))) hI
            · exact st1.hW₁_central_collar k x
                ((show x = pre.x_sym k from Subtype.ext hxe) ▸
                  ((pre.x_sym_lt_band k).trans ((fb.B.S3.bandStart_lt_half k).trans (by norm_num)))) hI)
          zero_lt_one
      -- 5b. Post-process with `swarmW13_part2C_cutoff_avoid_finite_1D_segs` for `W'_avoid_U_segs`:
      choose mSeg aSeg bSeg hSegEq using fun mb : NearU =>
        swarmW13_part2C_finite_USegList fb mb.1.1 mb.1.2
      let IdxS := Σ mb : NearU, Fin (mSeg mb)
      let mS : ℕ := Fintype.card IdxS
      let eqS : Fin mS ≃ IdxS := (Fintype.equivFin IdxS).symm
      obtain ⟨U_fin, D_fin, hUfin_o, hKUf, hUf_sub, hDf_sub, hDf_col, hDf_bAv, hDf_U, hDf_clO, _,
          hDf_bij, hDf_sC, _, hDf_sTr, hDf_ETr, hDf_Z, hDf_all, hDf_int, hDf_nt1, hDf_nt2, hDf_seg⟩ :=
        swarmW13_part2C_cutoff_avoid_finite_1D_segs P.orient E
          (fun i => eE.symm (Sum.inr (eqS i).1)) (fun i => aSeg (eqS i).1 (eqS i).2)
          (fun i => bSeg (eqS i).1 (eqS i).2) hZ_fin (W₀ k) D_new
          (fb.B.S3.bandStart_pos k) ((fb.B.S3.bandStart_lt_half k).le.trans (by norm_num))
          (hClAll_cl k) (hClInt_cl k) (hClOut_cl k) hKprot_cpt hUfix_o hKU
          hDnew_bij hDnew_bAv hDnew_sC hDnew_EC (hBdy_of_clAll D_new hDnew_all)
          hDnew_sTr hDnew_ETr hDnew_Z hDnew_all hDnew_int
          (fun x hx => hClOut_prot x ((hDnew_clO x hx).2 ▸ hx))
          hDnew_nt1 hDnew_nt2
          (fun j x y hxK => by
            have h1 := hDnew_U x.1 (hKU hxK); rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h1
            rw [h1]; exact hKprot_av_E j x y hxK)
          zero_lt_one
      have hSub1 : Set.range D_fin.framing ⊆ Set.range (st1.W₁ k).framing := hDf_sub.trans hDnew_sub
      have hUf_eq : ∀ u ∈ U_fin, discCoreMap4D D_fin u = discCoreMap4D (st1.W₁ k) u := fun u hu =>
        (hDf_U u hu).trans (hDnew_U u (hUf_sub hu))
      have hClO_eq : ∀ x : ClosedD2, D_fin.core x ∈ ClOut k → D_fin.core x = (st1.W₁ k).core x := fun x hx =>
        let h1 := (hDf_clO x hx).2; h1.trans (hDnew_clO x (h1 ▸ hx)).2
      -- 6. Update disc `k` → `D_fin`:
      let D_next : ∀ l, CInfFramedDisc (fb.B.S3.S.b_W l) := fun l =>
        if h : l = k then h ▸ D_fin else st.D l
      have hDk : D_next k = D_fin := by dsimp only [D_next]; simp only [↓reduceDIte]
      have hDne : ∀ {l}, l ≠ k → D_next l = st.D l := fun h => by dsimp only [D_next]; simp only [h, ↓reduceDIte]
      have hlt_ne : ∀ {a : κ}, enum a < n + 1 → a ≠ k → enum a < n := fun ha hne =>
        lt_of_le_of_ne (Nat.lt_succ_iff.mp ha) fun he => hne (henum_inj (he.trans hk_eq.symm))
      have hpair_lt : ∀ {l}, enum l < n → ∀ x y, D_fin.core x = (st.D l).core y →
          manifoldTransverseSign4D P.orient (discCoreMap4D D_fin) (discCoreMap4D (st.D l)) x.1 y.1 ≠ 0 := by
        intro l hln x y hEq
        have hlN : l ∈ NearW := ⟨hln, D_fin.core x, hSub1 (D_fin.range_core_subset ⟨x, rfl⟩),
          st.sub l ((st.D l).range_core_subset ⟨y, hEq.symm⟩)⟩
        have hj := hE_inl (eE.symm (Sum.inl ⟨l, hlN⟩)) ⟨l, hlN⟩ (Equiv.apply_symm_apply _ _)
        rw [← hj.2.1]; exact hDf_ETr _ x y (hj.1 ▸ hEq)
      have hno3_two : ∀ {a}, enum a < n → ∀ x y z : ClosedD2, x ≠ y →
          D_fin.core x = D_fin.core y → D_fin.core x = (st.D a).core z → False := by
        intro a han x y z hxy h12 h13
        have haN : a ∈ NearW := ⟨han, D_fin.core x, hSub1 (D_fin.range_core_subset ⟨x, rfl⟩),
          st.sub a ((st.D a).range_core_subset ⟨z, h13.symm⟩)⟩
        have hj := hE_inl (eE.symm (Sum.inl ⟨a, haN⟩)) ⟨a, haN⟩ (Equiv.apply_symm_apply _ _)
        exact hDf_nt2 _ x y z hxy h12 (hj.1.symm ▸ h13)
      have hno3_one : ∀ {a b}, enum a < n → enum b < n → ∀ x y z : ClosedD2, (a, y) ≠ (b, z) →
          D_fin.core x = (st.D a).core y → D_fin.core x = (st.D b).core z → False := by
        intro a b han hbn x y z hab h12 h13
        have haN : a ∈ NearW := ⟨han, D_fin.core x, hSub1 (D_fin.range_core_subset ⟨x, rfl⟩),
          st.sub a ((st.D a).range_core_subset ⟨y, h12.symm⟩)⟩
        have hbN : b ∈ NearW := ⟨hbn, D_fin.core x, hSub1 (D_fin.range_core_subset ⟨x, rfl⟩),
          st.sub b ((st.D b).range_core_subset ⟨z, h13.symm⟩)⟩
        refine Set.disjoint_left.mp hDf_Z ⟨x, rfl⟩ ?_
        by_cases he : a = b
        · subst he; exact Or.inl (Or.inl (Or.inl (Set.mem_iUnion.mpr ⟨⟨a, haN⟩, (y, z),
            ⟨fun h => hab (Prod.ext rfl h), h12.symm.trans h13⟩, h12.symm⟩)))
        · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨a, haN⟩, Set.mem_iUnion.mpr ⟨⟨b, hbN⟩, by
            split_ifs with h'; exact ⟨(y, z), h12.symm.trans h13, h12.symm⟩; exact absurd he h'⟩⟩)))
      have hcap_lt : ∀ {a}, enum a < n → ∀ m b x y₁ y₂,
          D_fin.core y₁ = (st.D a).core y₂ → swarmV5FinalUCore fb m b x = D_fin.core y₁ → False := by
        intro a han m b x y₁ y₂ h12 hU
        have haN : a ∈ NearW := ⟨han, D_fin.core y₁, hSub1 (D_fin.range_core_subset ⟨y₁, rfl⟩),
          st.sub a ((st.D a).range_core_subset ⟨y₂, h12.symm⟩)⟩
        have hmb : (m, b) ∈ NearU := ⟨D_fin.core y₁, hSub1 (D_fin.range_core_subset ⟨y₁, rfl⟩),
          (Udisc m b).range_core_subset ⟨x, by rw [hUc]; exact hU⟩⟩
        exact Set.disjoint_left.mp hDf_Z ⟨y₁, rfl⟩ (Or.inl (Or.inr (Set.mem_iUnion.mpr
          ⟨⟨a, haN⟩, Set.mem_iUnion.mpr ⟨⟨(m, b), hmb⟩, (y₂, x), h12.symm.trans hU.symm, hU⟩⟩)))
      have hq_in : (st1.x_q k).1 ∈ U_fin := hKUf (Or.inl (Or.inl ⟨st1.x_q k, by
        have h1 : fb.B.S3.pkg.q k ∈ ({fb.B.S3.pkg.q k} : Set M) := rfl
        rw [← fb.B.S3.pkg.body_hit k] at h1
        have hbp : (W₀ k).core (st1.x_q k) ∈ BP k := by
          rw [st1.hx_q_hit k]; exact Or.inl ((fb.B.S3.pkg.lift k).model.toThickened.coreSurface_subset h1.1)
        change (st1.W₁ k).core (st1.x_q k) ∈ BP k
        rwa [st1.hW₁_own_corner_fwd k (st1.x_q k) (hBP_sub_c4 k hbp)], rfl⟩))
      have hxs_in : (pre.x_sym k).1 ∈ U_fin := hKUf (Or.inr rfl)
      exact ⟨{
        D := D_next
        sub := fun l => by by_cases h : l = k; subst h; rw [hDk]; exact hSub1; rw [hDne h]; exact st.sub l
        band_eq := fun l p hp => by
          by_cases h : l = k
          · subst h; rw [hDk]; exact ((hDf_col p hp).trans (hDnew_col p hp)).trans (st1.hW₁_band_eq l p hp)
          · rw [hDne h]; exact st.band_eq l p hp
        band_avoid := fun l x hx => by
          by_cases h : l = k; subst h; rw [hDk]; exact hDf_bAv x hx; rw [hDne h]; exact st.band_avoid l x hx
        bij := fun l p => by
          by_cases h : l = k; subst h; rw [hDk]; exact hDf_bij p; rw [hDne h]; exact st.bij l p
        self_central := fun l x y hxy hEq => by
          by_cases h : l = k; subst h; rw [hDk] at hEq; exact hDf_sC x y hxy hEq
          rw [hDne h] at hEq; exact st.self_central l x y hxy hEq
        clAll_av := fun l x => by
          by_cases h : l = k; subst h; rw [hDk]; exact hDf_all x; rw [hDne h]; exact st.clAll_av l x
        clInt_av := fun l x hx => by
          by_cases h : l = k; subst h; rw [hDk]; exact hDf_int x hx; rw [hDne h]; exact st.clInt_av l x hx
        own_bp := fun l x hx => by
          by_cases h : l = k
          · subst h; rw [hDk] at hx ⊢
            have h1 := hClO_eq x (Or.inl hx); exact h1.trans (st1.hW₁_own_bodyPunc l x (h1 ▸ hx))
          · rw [hDne h] at hx ⊢; exact st.own_bp l x hx
        bodyDisc_eq := fun l x hx => by
          by_cases h : l = k
          · subst h; rw [hDk]
            by_cases hxb : ‖x.1‖ ≤ bS l
            · have h1 := hUf_eq x.1 (hKUf (Or.inl (Or.inr ⟨x, ⟨hxb, hx⟩, rfl⟩)))
              rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core] at h1
              exact h1.trans (st1.hW₁_bodyDisc_eq l x hx)
            · have hge : bS l ≤ ‖x.1‖ := le_of_not_ge hxb
              exact ((hDf_col (x, ⟨0, mem_closedBall_self zero_le_one⟩) hge).trans
                (hDnew_col _ hge)).trans (st1.hW₁_band_eq l _ hge)
          · rw [hDne h]; exact st.bodyDisc_eq l x hx
        q_ev := fun l => by
          by_cases h : l = k
          · subst h; rw [hDk]
            exact Filter.EventuallyEq.trans (Filter.Eventually.mono (hUfin_o.mem_nhds hq_in) hUf_eq) (st1.hW₁_q_ev l)
          · rw [hDne h]; exact st.q_ev l
        sym_hit := fun l => by
          by_cases h : l = k
          · subst h; rw [hDk]
            have h1 : D_fin.core (pre.x_sym l) = (st1.W₁ l).core (pre.x_sym l) := by
              simpa only [discCoreMap4D_eq_core] using hUf_eq (pre.x_sym l).1 hxs_in
            exact h1.trans (st1.hW₁_sym_hit l)
          · rw [hDne h]; exact st.sym_hit l
        sym_tr := fun l => by
          by_cases h : l = k
          · subst h; rw [hDk]
            have hev : discCoreMap4D D_fin =ᶠ[𝓝 (pre.x_sym l).1] discCoreMap4D (st1.W₁ l) :=
              Filter.Eventually.mono (hUfin_o.mem_nhds hxs_in) hUf_eq
            intro hEq; have ht0 := st1.hW₁_sym_tr l (hev.self_of_nhds.symm.trans hEq)
            have he : chartAt Euc4 (discCoreMap4D D_fin (pre.x_sym l).1) =
                chartAt Euc4 (discCoreMap4D (st1.W₁ l) (pre.x_sym l).1) := by rw [hev.self_of_nhds]
            dsimp only at ht0 ⊢; rw [he, (hev.fun_comp _).fderiv_eq]; exact ht0
          · rw [hDne h]; exact st.sym_tr l
        sym_uniq_own := fun l u x hEq => by
          by_cases h : l = k
          · subst h; rw [hDk] at hEq
            have h2 := st1.hW₁_sym_clear l l x u (hEq.trans (hClO_eq x (Or.inr ⟨u, hEq⟩)))
            exact ⟨h2.2.2, h2.2.1⟩
          · rw [hDne h] at hEq; exact st.sym_uniq_own l u x hEq
        self_tr := fun l hl x y hxy hEq => by
          by_cases h : l = k; subst h; rw [hDk] at hEq ⊢; exact hDf_sTr x y hxy hEq
          rw [hDne h] at hEq ⊢; exact st.self_tr l (hlt_ne hl h) x y hxy hEq
        pair_tr := fun l₁ l₂ hl₁ hl₂ hne x y hEq => by
          by_cases h1 : l₁ = k
          · subst h1; rw [hDk, hDne hne.symm] at hEq ⊢; exact hpair_lt (hlt_ne hl₂ hne.symm) x y hEq
          · by_cases h2 : l₂ = k
            · subst h2; rw [hDne h1, hDk] at hEq ⊢
              rw [swarmW13_part2C_sign_swap P.orient (by rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]; exact hEq.symm)]
              exact hpair_lt (hlt_ne hl₁ h1) y x hEq.symm
            · rw [hDne h1, hDne h2] at hEq ⊢; exact st.pair_tr l₁ l₂ (hlt_ne hl₁ h1) (hlt_ne hl₂ h2) hne x y hEq
        cap_tr := fun l hl m b x y hEq => by
          by_cases h : l = k
          · subst h; rw [hDk] at hEq ⊢
            have hmb : (m, b) ∈ NearU := ⟨D_fin.core x, hSub1 (D_fin.range_core_subset ⟨x, rfl⟩),
              (Udisc m b).range_core_subset ⟨y, by rw [hUc]; exact hEq.symm⟩⟩
            have hj := hE_inr (eE.symm (Sum.inr ⟨(m, b), hmb⟩)) ⟨(m, b), hmb⟩ (Equiv.apply_symm_apply _ _)
            rw [← hj.2.1]; exact hDf_ETr _ x y (hj.1 ▸ hEq)
          · rw [hDne h] at hEq ⊢; exact st.cap_tr l (hlt_ne hl h) m b x y hEq
        no_triple := fun l₁ l₂ l₃ hl₁ hl₂ hl₃ x y z h12 h13 h23 hEq12 hEq13 => by
          by_cases h1 : l₁ = k
          · subst h1; by_cases h2 : l₂ = l₁
            · subst h2; by_cases h3 : l₃ = l₂
              · subst h3; rw [hDk] at hEq12 hEq13
                exact hDf_nt1 x y z (fun h => h12 (by rw [h])) (fun h => h13 (by rw [h]))
                  (fun h => h23 (by rw [h])) hEq12 hEq13
              · rw [hDk] at hEq12 hEq13; rw [hDne h3] at hEq13
                exact hno3_two (hlt_ne hl₃ h3) x y z (fun h => h12 (by rw [h])) hEq12 hEq13
            · by_cases h3 : l₃ = l₁
              · subst h3; rw [hDk] at hEq12 hEq13; rw [hDne h2] at hEq12
                exact hno3_two (hlt_ne hl₂ h2) x z y (fun h => h13 (by rw [h])) hEq13 hEq12
              · rw [hDk] at hEq12 hEq13; rw [hDne h2] at hEq12; rw [hDne h3] at hEq13
                exact hno3_one (hlt_ne hl₂ h2) (hlt_ne hl₃ h3) x y z h23 hEq12 hEq13
          · by_cases h2 : l₂ = k
            · subst h2; by_cases h3 : l₃ = l₂
              · subst h3; rw [hDne h1, hDk] at hEq12 hEq13
                exact hno3_two (hlt_ne hl₁ h1) y z x (fun h => h23 (by rw [h])) (hEq12.symm.trans hEq13) hEq12.symm
              · rw [hDne h1] at hEq12 hEq13; rw [hDk] at hEq12; rw [hDne h3] at hEq13
                exact hno3_one (hlt_ne hl₁ h1) (hlt_ne hl₃ h3) y x z h13 hEq12.symm (hEq12.symm.trans hEq13)
            · by_cases h3 : l₃ = k
              · subst h3; rw [hDne h1] at hEq12 hEq13; rw [hDne h2] at hEq12; rw [hDk] at hEq13
                exact hno3_one (hlt_ne hl₁ h1) (hlt_ne hl₂ h2) z x y h12 hEq13.symm (hEq13.symm.trans hEq12)
              · rw [hDne h1] at hEq12 hEq13; rw [hDne h2] at hEq12; rw [hDne h3] at hEq13
                exact st.no_triple l₁ l₂ l₃ (hlt_ne hl₁ h1) (hlt_ne hl₂ h2) (hlt_ne hl₃ h3) x y z h12 h13 h23 hEq12 hEq13
        cap_avoid_dp := fun l₁ l₂ hl₁ hl₂ m b x y₁ y₂ hne hEq hU => by
          by_cases h1 : l₁ = k
          · subst h1; by_cases h2 : l₂ = l₁
            · subst h2; rw [hDk] at hEq hU
              have hmb : (m, b) ∈ NearU := ⟨D_fin.core y₁, hSub1 (D_fin.range_core_subset ⟨y₁, rfl⟩),
                (Udisc m b).range_core_subset ⟨x, by rw [hUc]; exact hU⟩⟩
              have hj := hE_inr (eE.symm (Sum.inr ⟨(m, b), hmb⟩)) ⟨(m, b), hmb⟩ (Equiv.apply_symm_apply _ _)
              exact hDf_nt2 _ y₁ y₂ x (fun h => hne (by rw [h])) hEq (by rw [hj.1]; exact hU.symm)
            · rw [hDk] at hEq hU; rw [hDne h2] at hEq; exact hcap_lt (hlt_ne hl₂ h2) m b x y₁ y₂ hEq hU
          · by_cases h2 : l₂ = k
            · subst h2; rw [hDne h1] at hEq hU; rw [hDk] at hEq
              exact hcap_lt (hlt_ne hl₁ h1) m b x y₂ y₁ hEq.symm (hU.trans hEq)
            · rw [hDne h1] at hEq hU; rw [hDne h2] at hEq
              exact st.cap_avoid_dp l₁ l₂ (hlt_ne hl₁ h1) (hlt_ne hl₂ h2) m b x y₁ y₂ hne hEq hU
        avoid_Useg := fun l hl m b x hx ⟨y, hy⟩ => by
          by_cases h : l = k
          · subst h; rw [hDk] at hy
            have hmb : (m, b) ∈ NearU := ⟨D_fin.core y, hSub1 (D_fin.range_core_subset ⟨y, rfl⟩),
              (Udisc m b).range_core_subset ⟨x, by rw [hUc]; exact hy.symm⟩⟩
            rw [hSegEq ⟨(m, b), hmb⟩] at hx
            obtain ⟨r, t, hxt⟩ := by simpa only [Set.mem_iUnion, Set.mem_range] using hx
            let i : Fin mS := eqS.symm ⟨⟨(m, b), hmb⟩, r⟩
            have hi := hDf_seg i t
            have hj := hE_inr (eE.symm (Sum.inr (eqS i).1)) (eqS i).1 (Equiv.apply_symm_apply _ _)
            have hEqS : eqS i = ⟨⟨(m, b), hmb⟩, r⟩ := Equiv.apply_symm_apply _ _
            have hi' : swarmV5FinalUCore fb m b (closedD2SegPath (aSeg ⟨(m, b), hmb⟩ r) (bSeg ⟨(m, b), hmb⟩ r) t) ∉
                Set.range D_fin.core := by
              rw [hj.1] at hi; generalize eqS i = p at hi hEqS; subst hEqS; exact hi
            exact hi' ⟨y, hy.trans (congrArg (swarmV5FinalUCore fb m b) hxt.symm)⟩
          · rw [hDne h] at hy; exact st.avoid_Useg l (hlt_ne hl h) m b x hx ⟨y, hy⟩
        avoid_UM := fun l hl m j b s x u hUM ⟨y, hy⟩ => by
          by_cases h : l = k
          · subst h; rw [hDk] at hy
            have hmb : (m, b) ∈ NearU := ⟨D_fin.core y, hSub1 (D_fin.range_core_subset ⟨y, rfl⟩),
              (Udisc m b).range_core_subset ⟨x, by rw [hUc]; exact hy.symm⟩⟩
            have hjM : j ∈ NearM := ⟨D_fin.core y, hSub1 (D_fin.range_core_subset ⟨y, rfl⟩), by
              rw [hy, hUM]; cases s
              · exact Or.inl (Or.inl ((pre.MA_par j).range_core_subset ⟨u, rfl⟩))
              · exact Or.inl (Or.inr ((pre.MB_par j).range_core_subset ⟨u, rfl⟩))⟩
            exact Set.disjoint_left.mp hDf_Z ⟨y, rfl⟩ (Or.inr (Set.mem_iUnion.mpr
              ⟨⟨(m, b), hmb⟩, Set.mem_iUnion.mpr ⟨⟨j, hjM⟩, Set.mem_iUnion.mpr ⟨s, (x, u), hUM, hy.symm⟩⟩⟩))
          · rw [hDne h] at hy; exact st.avoid_UM l (hlt_ne hl h) m j b s x u hUM ⟨y, hy⟩
        init_ge := fun l hl => by
          rw [hDne (fun h => by rw [h, hk_eq] at hl; omega)]; exact st.init_ge l (by omega) },
        fun l hl => hDne (fun h => by rw [h, hk_eq] at hl; omega)⟩
    · refine ⟨{ st with
        self_tr := fun l hl => st.self_tr l (lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hex ⟨l, he⟩)
        pair_tr := fun l₁ l₂ h1 h2 => st.pair_tr l₁ l₂
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun he => hex ⟨l₁, he⟩)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun he => hex ⟨l₂, he⟩)
        cap_tr := fun l hl => st.cap_tr l (lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hex ⟨l, he⟩)
        no_triple := fun l₁ l₂ l₃ h1 h2 h3 => st.no_triple l₁ l₂ l₃
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun he => hex ⟨l₁, he⟩)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun he => hex ⟨l₂, he⟩)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h3) fun he => hex ⟨l₃, he⟩)
        cap_avoid_dp := fun l₁ l₂ h1 h2 => st.cap_avoid_dp l₁ l₂
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h1) fun he => hex ⟨l₁, he⟩)
          (lt_of_le_of_ne (Nat.lt_succ_iff.mp h2) fun he => hex ⟨l₂, he⟩)
        avoid_Useg := fun l hl => st.avoid_Useg l (lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hex ⟨l, he⟩)
        avoid_UM := fun l hl => st.avoid_UM l (lt_of_le_of_ne (Nat.lt_succ_iff.mp hl) fun he => hex ⟨l, he⟩)
        init_ge := fun l hl => st.init_ge l (Nat.le_of_succ_le hl) }, fun _ _ => rfl⟩
  -- 5. Build sequence by recursion and stabilize at `n = enum k + 1`:
  let seq : ∀ n : ℕ, SweepState st1 ClAll ClInt enum n :=
    Nat.rec stInit fun n st => (hstep_ex n st).choose
  have hstab : ∀ {k n : ℕ} (l : κ), enum l < k → k ≤ n → (seq n).D l = (seq k).D l := by
    intro k n l hlk hkn; induction hkn with
    | refl => rfl
    | @step m hkm ih => exact ((hstep_ex m (seq m)).choose_spec l (lt_of_lt_of_le hlk hkm)).trans ih
  let W' : ∀ k, CInfFramedDisc (fb.B.S3.S.b_W k) := fun k => (seq (enum k + 1)).D k
  have hWeq : ∀ {N : ℕ} (l : κ), enum l < N → (seq N).D l = W' l := fun l hl => hstab l (Nat.lt_succ_self _) hl
  exact ⟨{
    W'
    hW'_bij := fun k => (seq (enum k + 1)).bij k
    hW'_band_eq := fun k => (seq (enum k + 1)).band_eq k
    hW'_band_self_avoid := fun k => (seq (enum k + 1)).band_avoid k
    hW'_self_central := fun k => (seq (enum k + 1)).self_central k
    hW'_sub := fun k => (seq (enum k + 1)).sub k
    hW'_small := fun k => (st1.hW₁_small k).mono ((seq (enum k + 1)).sub k)
    hW'_lf := st1.hW₁_lf.subset fun k => (seq (enum k + 1)).sub k
    hW'_env_small_fine := fun l =>
      swarmV5Seal_m2_starUnion_small_fine (fb.W_small_doubleFine l) pre.env_small_doubleFine
        (Set.union_subset (((seq (enum l + 1)).sub l).trans (st1.hW₁_rng_sub l))
          (Set.subset_union_of_subset_right
            (Set.subset_biUnion_of_mem (u := pre.closedEnvelope) (x := l)
              (⟨pre.sym_q l, (W₀ l).range_core_subset ⟨pre.x_sym l, pre.x_sym_hit l⟩,
                Or.inr ⟨_, hcp_b2, rfl⟩⟩ : (Set.range (W₀ l).framing ∩ pre.closedEnvelope l).Nonempty)) _))
    hW'_central_collar := fun k x hx hm => by
      by_cases hxb : ‖x.1‖ < bS k
      · exact (seq (enum k + 1)).clInt_av k x hxb hm
      · have h0 : (W' k).core x = (W₀ k).core x :=
          (seq (enum k + 1)).band_eq k (x, ⟨0, mem_closedBall_self zero_le_one⟩) (le_of_not_gt hxb)
        exact fb.B.S3.central_core_clear k x hx (h0 ▸ hm)
    hW'_foreign_collar := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hm
      exact (seq (enum k + 1)).clAll_av k x
        (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨l, hkl.symm⟩, hm⟩)))))))
    hW'_q_ev := fun k x hx => (st1.hx_q_uniq k x hx) ▸ (seq (enum k + 1)).q_ev k
    hW'_own_bodyPunc := fun k => (seq (enum k + 1)).own_bp k
    hW'_foreign_bodyPunc := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hm
      exact (seq (enum l + 1)).clAll_av l x (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, hm⟩))))))
    hW'_bodyDisc_eq := fun l => (seq (enum l + 1)).bodyDisc_eq l
    hW'_transverse := fun k l x y hne hEq => by
      let N := max (enum k) (enum l) + 1
      have hkN : enum k < N := Nat.lt_succ_of_le (le_max_left _ _)
      have hlN : enum l < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hWeq k hkN, ← hWeq l hlN] at hEq ⊢
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
      have hc : ((seq N).D k).core x = ((seq N).D l).core y := by simpa only [discCoreMap4D_eq_core] using hEq
      by_cases hkl : k = l
      · subst hkl; exact (seq N).self_tr k hkN x y (fun h => hne (by rw [h])) hc
      · exact (seq N).pair_tr k l hkN hlN hkl x y hc
    hW'_no_triple := fun k l m x y z h12 h13 h23 hEq12 hEq13 => by
      let N := max (max (enum k) (enum l)) (enum m) + 1
      have hk : enum k < N := Nat.lt_succ_of_le ((le_max_left _ _).trans (le_max_left _ _))
      have hl : enum l < N := Nat.lt_succ_of_le ((le_max_right _ _).trans (le_max_left _ _))
      have hm : enum m < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hWeq k hk, ← hWeq l hl] at hEq12; rw [← hWeq k hk, ← hWeq m hm] at hEq13
      exact (seq N).no_triple k l m hk hl hm x y z h12 h13 h23 hEq12 hEq13
    hW'_outer_meridian_disj := fun k l b => Set.disjoint_left.mpr (by
      rintro _ ⟨x, rfl⟩ hm
      exact (seq (enum l + 1)).clAll_av l x (Or.inl (Or.inl (Or.inr
        (Set.mem_iUnion.mpr ⟨k, Set.mem_iUnion.mpr ⟨b, hm⟩⟩)))))
    hW'_sym_hit := fun k => (seq (enum k + 1)).sym_hit k
    hW'_sym_tr := fun k => (seq (enum k + 1)).sym_tr k
    hW'_sym_uniq_own := fun k => (seq (enum k + 1)).sym_uniq_own k
    hW'_sym_core_off_diag := fun k l hkl => Set.disjoint_left.mpr (by
      rintro _ ⟨u, rfl⟩ ⟨x, hx⟩
      exact (seq (enum l + 1)).clAll_av l x (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨⟨k, hkl⟩, u, hx.symm⟩))))
    cap_whitney_transverse := fun k l b x y hEq => by
      rw [← hUm k b] at hEq ⊢
      refine (manifoldTransverseSign4D_ne_zero_iff_transverse P.orient hEq).mp ?_ hEq
      have hsw := swarmW13_part2C_sign_swap P.orient hEq.symm
      rw [hsw]
      exact (seq (enum l + 1)).cap_tr l (Nat.lt_succ_self _) k b y x
        (by rw [← hUc]; simpa only [discCoreMap4D_eq_core] using hEq.symm)
    cap_avoid_W'_dp := fun k b x l₁ l₂ y₁ y₂ hne hEq => by
      let N := max (enum l₁) (enum l₂) + 1
      have h1 : enum l₁ < N := Nat.lt_succ_of_le (le_max_left _ _)
      have h2 : enum l₂ < N := Nat.lt_succ_of_le (le_max_right _ _)
      rw [← hWeq l₁ h1, ← hWeq l₂ h2] at hEq; rw [← hWeq l₁ h1]
      exact (seq N).cap_avoid_dp l₁ l₂ h1 h2 k b x y₁ y₂ hne hEq
    W'_avoid_U_segs := fun k l b x hx => (seq (enum l + 1)).avoid_Useg l (Nat.lt_succ_self _) k b x hx
    W'_avoid_U_M_par_hits := fun k l m b s x u hUM =>
      (seq (enum l + 1)).avoid_UM l (Nat.lt_succ_self _) k m b s x u (by cases s <;> exact hUM) }⟩

end Stage2Sweep

end Poincare4DModern.Core
