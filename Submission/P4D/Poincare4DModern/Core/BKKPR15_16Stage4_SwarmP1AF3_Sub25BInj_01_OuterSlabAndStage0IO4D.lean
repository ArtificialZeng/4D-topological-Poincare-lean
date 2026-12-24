import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CaseASep_03B_BReplacementPushoff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24_03A2_Stage0ParCapFamily4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Sub25BInj Module 01: Outer B-Collar Slab, Stage-0 `sub24_parCap0` `hIO`, and Inner-Half `M_B1` Reduction

Provides the exact outer-collar slab geometry and Stage-0 / inner-half `M_B1` B-core separation
criteria feeding into `CaseASep_01` and `Sub25BInj_02`:

1. **Closed Outer B-Collar Slice Union (`sub25BInjOuterBSlabUnion Qv`)**:
   Restricts the outer B-collar model to the 3D slice
   `{p : StandardHandle | 1/2 ≤ ‖p.1‖ ∧ p.2 0 = 0 ∧ |p.2 1| ≤ 1/2}` containing every initial
   B-side outer core `(extra05E_sub25_initCap sep y).disc.core v` (`1/2 ≤ ‖v‖`). Proved closed
   under `SwarmP1AStage3ExtraFull`, reducing inner-to-outer avoidance (`hIO`) to avoidance of this
   single closed set.
2. **Stage-0 `sub24_parCap0` Unconditional `hIO` & Outer Injectivity**:
   Proves unconditionally via `Sub24_03A2.sub24_combined_hit_lt_half` that the Stage-0 parallel
   B-caps `sub24_parCap0 ... (x, true)` satisfy BOTH outer-collar collective injectivity AND
   inner-to-outer avoidance `hIO`, and reduces their full collective core injectivity to inner-half
   (`‖u‖ < 1/2`) collective injectivity (or inner-slice collective injectivity of
   `outCaps.toF3S2.clean.capB`).
3. **Strict Inner-Half Strengthening of `CaseASep_03B`**:
   Using `sep.hM1_hit_inner`, proves that full-disk collective injectivity of `sep.M_B1` and
   full-disk disjointness of `sep.M_B1` from `sep.M_A1` follow automatically from their pure
   inner-half (`‖u‖ < 1/2 ∧ ‖v‖ < 1/2`) restrictions, yielding `sub25BInj_exists_embedded_B_sep_of_inner_MB1`
   and `sub25BInj_exists_embedded_B_sep_of_orig_inner_M1`.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option linter.unusedVariables true
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff Classical

/-! ## Section 1: Closed Outer B-Collar Slice Union & `hIO` Criterion -/

section OuterBSlab

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Exact 3D model slice of `StandardHandle` swept by all B-side parallel outer collars
`{p | 1/2 ≤ ‖p.1‖ ∧ p.2 0 = 0 ∧ |p.2 1| ≤ 1/2}`. -/
def sub25BInjOuterBSlice : Set StandardHandle :=
  {p : StandardHandle |
    (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ ∧ (p.2 : Euc 2) 0 = 0 ∧ |(p.2 : Euc 2) 1| ≤ 1 / 2}

lemma sub25BInjOuterBSlice_isClosed : IsClosed sub25BInjOuterBSlice := by
  have h1 : IsClosed {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
    isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
  have h2 : IsClosed {p : StandardHandle | (p.2 : Euc 2) 0 = 0} :=
    isClosed_eq ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)) continuous_const
  have h3 : IsClosed {p : StandardHandle | |(p.2 : Euc 2) 1| ≤ 1 / 2} :=
    isClosed_le ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp
      (continuous_subtype_val.comp continuous_snd)).abs continuous_const
  exact h1.inter (h2.inter h3)

lemma sub25BInjOuterBSlice_isCompact : IsCompact sub25BInjOuterBSlice := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace StandardHandle := inferInstance
  exact sub25BInjOuterBSlice_isClosed.isCompact

/-- Corner-chart lift of `sub25BInjOuterBSlice` along `swarmModelMeridianB` at corner `l`. -/
def sub25BInjOuterBSlab (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) : Set M :=
  (Qv.Q.cornerChart l).chart.scaledEmbed '' (swarmModelMeridianB.framing '' sub25BInjOuterBSlice)

/-- Global union of all outer B-collar slices across corners `l : Qv.Q.S.κ`. -/
def sub25BInjOuterBSlabUnion (Qv : P1APreparedStage3Output_v5 η P) : Set M :=
  ⋃ l : Qv.Q.S.κ, sub25BInjOuterBSlab Qv l

lemma sub25BInjOuterBSlab_subset_imgBall (l : Qv.Q.S.κ) :
    sub25BInjOuterBSlab Qv l ⊆ (Qv.Q.cornerChart l).chart.imgBall := by
  rintro _ ⟨_, ⟨p, _, rfl⟩, rfl⟩
  exact caseASep_modelMeridianB_mem_imgBall l p

lemma sub25BInjOuterBSlab_isCompact (l : Qv.Q.S.κ) :
    IsCompact (sub25BInjOuterBSlab Qv l) := by
  have h1 : IsCompact (swarmModelMeridianB.framing '' sub25BInjOuterBSlice) :=
    sub25BInjOuterBSlice_isCompact.image swarmModelMeridianB.framing.continuous
  exact h1.image_of_continuousOn <|
    ((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
      fun z ⟨p, _, hp⟩ => hp ▸ Metric.ball_subset_closedBall
        (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)
          (swarmModelMeridianB_framing_subset_ball2 ⟨p, rfl⟩))

/-- `sub25BInjOuterBSlabUnion Qv` is closed in `M` under `SwarmP1AStage3ExtraFull`. -/
theorem sub25BInjOuterBSlabUnion_isClosed
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift) :
    IsClosed (sub25BInjOuterBSlabUnion Qv) :=
  (hFull.cornerChart_lf.subset sub25BInjOuterBSlab_subset_imgBall).isClosed_iUnion
    fun l => (sub25BInjOuterBSlab_isCompact l).isClosed

/-- Every initial B-side cap `extra05E_sub25_initCap sep y` (`y.2.1.isRight = true`) on
`{1/2 ≤ ‖v‖}` lands inside `sub25BInjOuterBSlab Qv` of its target Stage-1 torus corner label. -/
theorem sub25BInj_initB_outer_mem_outerBSlab
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true) (v : ClosedD2) (hv : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖) :
    (extra05E_sub25_initCap sep y).disc.core v ∈
      sub25BInjOuterBSlab Qv
        (S1.parTorusLabel y.1 ((Sum.elim id id y.2.1).cast (sep.hG_eq y.1)) y.2.2) := by
  rcases y with ⟨k, ⟨j | j, h⟩⟩
  · simp at hy
  · let j' := j.cast (sep.hG_eq k)
    let l := S1.parTorusLabel k j' h
    let sgn := S1.parTorusSgn k j' h
    let α := S1.parTorusAlpha k j' h
    let hb := S1.parTorus_bounds k j' h
    let C := outCaps.toF3S2.clean.capB l
    have hcol : (sep.C_parB k j h).disc.core v =
        (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core v :=
      (sep.hCpar_collar k j h (v, ⟨0, mem_closedBall_self zero_le_one⟩) hv).2
    let p : StandardHandle :=
      (⟨swarmPuncDiskDiffeo2D.toEquiv v.1, by
          rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
          exact mem_closedBall_zero_iff.mp v.2⟩,
       ⟨SwarmV5.swarmCapOffset (-(8 * α)), by
          rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
          exact (extra05E_abs_neg_eight_le_half hb.1).trans (by norm_num)⟩)
    have hcore :
        (C.swarmParSubCap sgn (extra05E_abs_neg_eight_le_half hb.1) hb.2.1 hb.2.2).disc.core v =
          C.disc.framing p :=
      caseASep_swarmParSubCap_core_eq_framing C sgn (extra05E_abs_neg_eight_le_half hb.1)
        hb.2.1 hb.2.2 v
    have hp1 : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ := by
      change (1 / 2 : ℝ) ≤ ‖swarmPuncDiskDiffeo2D.toEquiv v.1‖
      rwa [norm_swarmPuncDiskDiffeo2D]
    have hp_slice : p ∈ sub25BInjOuterBSlice := by
      refine ⟨hp1, ?_, ?_⟩
      · change SwarmV5.swarmCapOffset (-(8 * α)) 0 = 0
        simp [SwarmV5.swarmCapOffset]
      · change |SwarmV5.swarmCapOffset (-(8 * α)) 1| ≤ 1 / 2
        simpa [SwarmV5.swarmCapOffset] using extra05E_abs_neg_eight_le_half hb.1
    have hEq : (sep.C_parB k j h).disc.core v =
        (Qv.Q.cornerChart l).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
      hcol.trans (hcore.trans (outCaps.toF3S2.clean.capB_outer_eq l p hp1))
    change (sep.C_parB k j h).disc.core v ∈ sub25BInjOuterBSlab Qv l
    rw [hEq]
    exact ⟨swarmModelMeridianB.framing p, ⟨p, hp_slice, rfl⟩, rfl⟩

lemma sub25BInj_initB_outer_mem_outerBSlabUnion
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq)
    (hy : y.2.1.isRight = true) (v : ClosedD2) (hv : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖) :
    (extra05E_sub25_initCap sep y).disc.core v ∈ sub25BInjOuterBSlabUnion Qv :=
  mem_iUnion.mpr ⟨_, sub25BInj_initB_outer_mem_outerBSlab sep y hy v hv⟩

/-- Closed-obstacle `hIO` criterion: if every B-side inner core `{‖u‖ < 1/2}` avoids
`sub25BInjOuterBSlabUnion Qv`, then inner-to-outer avoidance (`hIO`) holds unconditionally. -/
theorem sub25BInj_hIO_of_inner_disj_outerBSlabUnion
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hAvoid : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ sub25BInjOuterBSlabUnion Qv) :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖ →
      (extra05E_sub25_initCap sep x).disc.core u ≠
        (extra05E_sub25_initCap sep y).disc.core v := by
  intro x y u v hx hy hu hv hEq
  exact hAvoid x u hx hu (hEq ▸ sub25BInj_initB_outer_mem_outerBSlabUnion sep y hy v hv)

/-- Full collective B-core injectivity from inner-half (`‖u‖ < 1/2`) collective injectivity plus
avoidance of the closed outer B-collar slice union `sub25BInjOuterBSlabUnion Qv`. -/
theorem sub25BInj_initB_core_inj_of_inner_and_outerBSlab
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hCorner_pw : Pairwise (Disjoint on fun l : Qv.Q.S.κ => (Qv.Q.cornerChart l).chart.imgBall))
    (hIn : ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v))
    (hAvoid : ∀ (x : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u : ClosedD2),
      x.2.1.isRight = true → ‖(u : Euc 2)‖ < 1 / 2 →
      (extra05E_sub25_initCap sep x).disc.core u ∉ sub25BInjOuterBSlabUnion Qv) :
    ∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep.hG_eq) (u v : ClosedD2),
      x.2.1.isRight = true → y.2.1.isRight = true →
      (extra05E_sub25_initCap sep x).disc.core u =
        (extra05E_sub25_initCap sep y).disc.core v → (x, u) = (y, v) :=
  (caseASep_initB_core_inj_iff_inner (sep := sep) hCorner_pw).mpr
    ⟨hIn, sub25BInj_hIO_of_inner_disj_outerBSlabUnion sep hAvoid⟩

end OuterBSlab

/-! ## Section 2: Stage-0 `sub24_parCap0` Unconditional `hIO` & Clean-`capB` Criterion -/

section Stage0ParCapB

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η_fill : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}

/-- **Unconditional `hIO` for Stage-0 Parallel B-Caps (`sub24_parCap0`)**:
Before Step-F Whitney moves, every Stage-0 parallel B-cap inner core `{‖u‖ < 1/2}` is
unconditionally disjoint from every Stage-0 parallel B-cap outer collar `{1/2 ≤ ‖v‖}`. -/
theorem sub25BInj_stage0_parCap0_B_hIO
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2)
    (hu : ‖(u : Euc 2)‖ < 1 / 2) (hv : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖) :
    (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core u ≠
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core v := by
  intro hEq
  have hne : ((Sum.inl (x, true) : SwarmV5.SwarmCombinedCapIdx S1), u) ≠
      ((Sum.inl (y, true) : SwarmV5.SwarmCombinedCapIdx S1), v) := by
    intro h
    have huv : u = v := congrArg Prod.snd h
    rw [huv] at hu
    linarith
  have hlt := sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B
    (Sum.inl (x, true)) (Sum.inl (y, true)) u v hne hEq
  linarith [hlt.2]

/-- **Unconditional Outer-Collar Collective Injectivity for Stage-0 Parallel B-Caps**:
Directly from `sub24_combined_hit_lt_half`, Stage-0 parallel B-caps are collectively injective on
`{1/2 ≤ ‖u‖}`. -/
theorem sub25BInj_stage0_parCap0_B_outer_inj
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2)
    (hu : (1 / 2 : ℝ) ≤ ‖(u : Euc 2)‖) (_hv : (1 / 2 : ℝ) ≤ ‖(v : Euc 2)‖)
    (hEq : (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core u =
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core v) :
    (x, u) = (y, v) := by
  by_contra hne
  have hne' : ((Sum.inl (x, true) : SwarmV5.SwarmCombinedCapIdx S1), u) ≠
      ((Sum.inl (y, true) : SwarmV5.SwarmCombinedCapIdx S1), v) := by
    intro h
    apply hne
    have h1 := Sum.inl.inj (congrArg Prod.fst h)
    have hxy : x = y := congrArg Prod.fst h1
    have huv : u = v := congrArg Prod.snd h
    exact Prod.ext hxy huv
  have hlt := sub24_combined_hit_lt_half hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B
    (Sum.inl (x, true)) (Sum.inl (y, true)) u v hne' hEq
  linarith [hlt.1]

/-- Exact equivalence: full collective core injectivity of Stage-0 parallel B-caps `sub24_parCap0`
holds iff they are collectively core-injective on the inner half `{‖u‖ < 1/2}`. -/
theorem sub25BInj_stage0_parCap0_B_core_inj_iff_inner
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p)) :
    (∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2),
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core u =
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core v → (x, u) = (y, v)) ↔
      (∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2),
        ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core u =
          (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core v → (x, u) = (y, v)) := by
  constructor
  · exact fun hAll x y u v _ _ hEq => hAll x y u v hEq
  · intro hIn x y u v hEq
    by_cases hu : ‖(u : Euc 2)‖ < 1 / 2
    · by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
      · exact hIn x y u v hu hv hEq
      · exact False.elim (sub25BInj_stage0_parCap0_B_hIO hFull outCaps hε hεA S1 hClear
          hG_eq hB_A hB_B x y u v hu (not_lt.mp hv) hEq)
    · by_cases hv : ‖(v : Euc 2)‖ < 1 / 2
      · exact False.elim (sub25BInj_stage0_parCap0_B_hIO hFull outCaps hε hεA S1 hClear
          hG_eq hB_A hB_B y x v u hv (not_lt.mp hu) hEq.symm)
      · exact sub25BInj_stage0_parCap0_B_outer_inj hFull outCaps hε hεA S1 hClear
          hG_eq hB_A hB_B x y u v (not_lt.mp hu) (not_lt.mp hv) hEq

/-- Direct `capB` inner-slice criterion for Stage-0 `sub24_parCap0`:
if `outCaps.toF3S2.clean.capB` is collectively injective on the inner 3D slice
`{p : StandardHandle | ‖p.1‖ < 1/2 ∧ p.2 0 = 0 ∧ |p.2 1| ≤ 1/2}`, then ALL Stage-0 parallel
B-caps `sub24_parCap0` are globally collectively core-injective. -/
theorem sub25BInj_stage0_parCap0_B_core_inj_of_capB_inner_slice_inj
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} (hε : ∀ i, 0 < ε i ∧ ε i ≤ 1 / 4)
    (hεA : ∀ l, ε ⟨l, extra05_capAIdx Qv l⟩ ≤ outCaps.toF3S2.deltaInjA l / 2)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (hClear : P1AStage4Stage1Clear ε outCaps.toF3S2.clean.carrierUnion S1)
    (hG_eq : ∀ k, (S1.T k).stage.toThickened.genus = (S1.C k).g)
    (hB_A : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisA (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisAMap p))
    (hB_B : ∀ k (j : Fin (S1.C k).g) (p : attachingRegion),
      ((S1.T k).stage.toThickened.basisB (j.cast (hG_eq k).symm)).map p =
        (S1.t k).torusMap j (torusBasisBMap p))
    (hCapB_in : ∀ (l₁ l₂ : Qv.Q.S.κ) (p₁ p₂ : StandardHandle),
      ‖(p₁.1 : Euc 2)‖ < 1 / 2 → (p₁.2 : Euc 2) 0 = 0 → |(p₁.2 : Euc 2) 1| ≤ 1 / 2 →
      ‖(p₂.1 : Euc 2)‖ < 1 / 2 → (p₂.2 : Euc 2) 0 = 0 → |(p₂.2 : Euc 2) 1| ≤ 1 / 2 →
      (outCaps.toF3S2.clean.capB l₁).disc.framing p₁ =
        (outCaps.toF3S2.clean.capB l₂).disc.framing p₂ → (l₁, p₁) = (l₂, p₂)) :
    ∀ (x y : SwarmV5.SwarmStage1ParPunctureIdx S1) (u v : ClosedD2),
      (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (x, true)).disc.core u =
        (sub24_parCap0 outCaps S1 hG_eq hB_A hB_B (y, true)).disc.core v → (x, u) = (y, v) := by
  rw [sub25BInj_stage0_parCap0_B_core_inj_iff_inner hFull outCaps hε hεA S1 hClear hG_eq hB_A hB_B]
  intro x y u v hu hv hEq
  rw [sub24_parCap0_core_eq, sub24_parCap0_core_eq] at hEq
  let lx := S1.parTorusLabel x.1 x.2.1 x.2.2
  let ly := S1.parTorusLabel y.1 y.2.1 y.2.2
  let αx := S1.parTorusAlpha x.1 x.2.1 x.2.2
  let αy := S1.parTorusAlpha y.1 y.2.1 y.2.2
  let hbx := S1.parTorus_bounds x.1 x.2.1 x.2.2
  let hby := S1.parTorus_bounds y.1 y.2.1 y.2.2
  let px : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv u.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
        exact mem_closedBall_zero_iff.mp u.2⟩,
     ⟨SwarmV5.swarmCapOffset (-(8 * αx)), by
        rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
        exact (extra05E_abs_neg_eight_le_half hbx.1).trans (by norm_num)⟩)
  let py : StandardHandle :=
    (⟨swarmPuncDiskDiffeo2D.toEquiv v.1, by
        rw [mem_closedBall_zero_iff, norm_swarmPuncDiskDiffeo2D]
        exact mem_closedBall_zero_iff.mp v.2⟩,
     ⟨SwarmV5.swarmCapOffset (-(8 * αy)), by
        rw [mem_closedBall_zero_iff, SwarmV5.swarmCapOffset_norm]
        exact (extra05E_abs_neg_eight_le_half hby.1).trans (by norm_num)⟩)
  have hcx : (sub24_parCap0Raw outCaps S1 (x, true)).disc.core u =
      (outCaps.toF3S2.clean.capB lx).disc.framing px := by
    dsimp only [sub24_parCap0Raw, sub24_baseCap0]
    exact caseASep_swarmParSubCap_core_eq_framing (outCaps.toF3S2.clean.capB lx)
      (S1.parTorusSgn x.1 x.2.1 x.2.2) (extra05E_abs_neg_eight_le_half hbx.1) hbx.2.1 hbx.2.2 u
  have hcy : (sub24_parCap0Raw outCaps S1 (y, true)).disc.core v =
      (outCaps.toF3S2.clean.capB ly).disc.framing py := by
    dsimp only [sub24_parCap0Raw, sub24_baseCap0]
    exact caseASep_swarmParSubCap_core_eq_framing (outCaps.toF3S2.clean.capB ly)
      (S1.parTorusSgn y.1 y.2.1 y.2.2) (extra05E_abs_neg_eight_le_half hby.1) hby.2.1 hby.2.2 v
  have hEq' : (outCaps.toF3S2.clean.capB lx).disc.framing px =
      (outCaps.toF3S2.clean.capB ly).disc.framing py :=
    hcx.symm.trans (hEq.trans hcy)
  have hPair := hCapB_in lx ly px py
    (by change ‖swarmPuncDiskDiffeo2D.toEquiv u.1‖ < 1 / 2; rwa [norm_swarmPuncDiskDiffeo2D])
    (by change SwarmV5.swarmCapOffset (-(8 * αx)) 0 = 0; simp [SwarmV5.swarmCapOffset])
    (by change |SwarmV5.swarmCapOffset (-(8 * αx)) 1| ≤ 1 / 2
        simpa [SwarmV5.swarmCapOffset] using extra05E_abs_neg_eight_le_half hbx.1)
    (by change ‖swarmPuncDiskDiffeo2D.toEquiv v.1‖ < 1 / 2; rwa [norm_swarmPuncDiskDiffeo2D])
    (by change SwarmV5.swarmCapOffset (-(8 * αy)) 0 = 0; simp [SwarmV5.swarmCapOffset])
    (by change |SwarmV5.swarmCapOffset (-(8 * αy)) 1| ≤ 1 / 2
        simpa [SwarmV5.swarmCapOffset] using extra05E_abs_neg_eight_le_half hby.1)
    hEq'
  have hl_eq : lx = ly := congrArg Prod.fst hPair
  have hp_eq : px = py := congrArg Prod.snd hPair
  have hu_eq : u = v := Subtype.ext <| swarmPuncDiskDiffeo2D.toEquiv.injective <|
    congrArg (fun p : StandardHandle => (p.1 : Euc 2)) hp_eq
  have hα_eq : αx = αy := by
    have hOff := SwarmV5.swarmCapOffset_injective
      (congrArg (fun p : StandardHandle => (p.2 : Euc 2)) hp_eq)
    linarith
  have hsig_eq : (⟨x.1, x.2.1⟩ : Σ k, Fin (S1.C k).g) = ⟨y.1, y.2.1⟩ := by
    by_contra hne_sig
    exact extra05E_stage1_parTorus_alpha_ne S1 hne_sig x.2.2 y.2.2 hl_eq hα_eq
  rcases x with ⟨kx, ⟨jx, hpx⟩⟩
  rcases y with ⟨ky, ⟨jy, hpy⟩⟩
  have hk_eq : kx = ky := congrArg Sigma.fst hsig_eq
  subst hk_eq
  have hj_eq : jx = jy := eq_of_heq (Sigma.mk.inj hsig_eq).2
  subst hj_eq
  exact Prod.ext rfl hu_eq

end Stage0ParCapB

/-! ## Section 3: Inner-Half Strengthening of `CaseASep_03B` (`sep.M_B1` Push-Off) -/

section InnerHalfMB1Upgrade

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}
  {η η_cap η_pre2 η_sep : ControlRadius}
  {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
  {Qv : P1APreparedStage3Output_v5 η P}
  {hLift : SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}

/-- Because `sep.hM1_hit_inner` unconditionally forces every off-diagonal `M_B1 ∩ M_B1` hit into
`{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, inner-half collective core injectivity of `sep.M_B1` automatically
upgrades to full-disk collective core injectivity. -/
theorem sub25BInj_MB1_full_inj_of_inner
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hMB1_in : ∀ k l (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v)) :
    ∀ k l (u v : ClosedD2),
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v) := by
  intro k l u v hEq
  by_contra hne
  have hne' : ((k, true), u) ≠ ((l, true), v) := by
    intro h
    apply hne
    have hkl : k = l := congrArg (fun p => p.1.1) h
    have huv : u = v := congrArg Prod.snd h
    exact Prod.ext hkl huv
  obtain ⟨hu, hv⟩ := sep.hM1_hit_inner k l true u v hne' hEq
  exact hne (hMB1_in k l u v hu hv hEq)

/-- Because `sep.hM1_hit_inner` (`isB = false`) unconditionally forces every `M_A1 ∩ M_B1` hit into
`{‖u‖ < 1/2 ∧ ‖v‖ < 1/2}`, inner-half disjointness of `sep.M_B1` from `sep.M_A1` automatically
upgrades to full-disk disjointness. -/
theorem sub25BInj_MB1_disj_MA1_of_inner
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hDisj_in : ∀ k m (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v) :
    ∀ k m, Disjoint (Set.range (sep.M_B1 k).disc.core) (Set.range (sep.M_A1 m).disc.core) := by
  intro k m
  rw [Set.disjoint_left]
  rintro _ ⟨u, rfl⟩ ⟨v, hv⟩
  have hne : ((m, false), v) ≠ ((k, true), u) := by
    intro h
    have hf : false = true := congrArg (fun p => p.1.2) h
    cases hf
  obtain ⟨hv_lt, hu_lt⟩ := sep.hM1_hit_inner m k false v u hne hv
  exact hDisj_in k m u v hu_lt hv_lt hv.symm

/-- **Inner-Half `M_B1` Replacement Constructor (Strictly Weaker than `CaseASep_03B`)**:
Constructs a fresh `sep'` with full collective B-core injectivity from PURE inner-half
(`‖u‖ < 1/2`) injectivity of `sep.M_B1` and inner-half disjointness from `sep.M_A1`, with ZERO
hypotheses on original `sep.C_parB`. -/
theorem sub25BInj_exists_embedded_B_sep_of_inner_MB1
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMB1_in : ∀ k l (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v)
    (hMB1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}))
    (hMA1_inner_outerB : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖})) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      sep'.hG_eq = sep.hG_eq ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) :=
  caseASep_exists_embedded_B_sep_of_clean_MB1 sep hFull hClear
    (sub25BInj_MB1_full_inj_of_inner sep hMB1_in)
    (sub25BInj_MB1_disj_MA1_of_inner sep hMB1_disj_MA1_in)
    hMB1_inner_outerB hMA1_inner_outerB

/-- Specialization to original outward caps (`sep.M_A1 = capA`, `sep.M_B1 = capB`):
outer-meridian avoidance is discharged automatically from `hFull.cap_outer_meridian_disj`, so ONLY
inner-half (`‖u‖ < 1/2`) `capB` collective injectivity and inner-half `capB`/`capA` disjointness
are needed. -/
theorem sub25BInj_exists_embedded_B_sep_of_orig_inner_M1
    (sep : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {ε : SwarmV5.SwarmV4CapLabel Qv → ℝ} {Z_extra : Set M}
    (hClear : P1AStage4Stage1Clear ε Z_extra S1)
    (hMA1_eq : sep.M_A1 = outCaps.toF3S2.clean.capA)
    (hMB1_eq : sep.M_B1 = outCaps.toF3S2.clean.capB)
    (hMB1_in : ∀ k l (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u = (sep.M_B1 l).disc.core v → (k, u) = (l, v))
    (hMB1_disj_MA1_in : ∀ k m (u v : ClosedD2),
      ‖(u : Euc 2)‖ < 1 / 2 → ‖(v : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ≠ (sep.M_A1 m).disc.core v) :
    ∃ sep' : Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1,
      sep'.hG_eq = sep.hG_eq ∧
      (∀ (x y : SwarmV5.SwarmOblig2BParBranchIdx S1 sep'.hG_eq) (u v : ClosedD2),
        x.2.1.isRight = true → y.2.1.isRight = true →
        (extra05E_sub25_initCap sep' x).disc.core u =
          (extra05E_sub25_initCap sep' y).disc.core v → (x, u) = (y, v)) := by
  have hMB1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_B1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMB1_eq, outCaps.toF3S2.capB_eq_orig k]
    change (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capBIdx] using
      hFull.cap_outer_meridian_disj k l true true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  have hMA1_io : ∀ k l (u : ClosedD2), ‖(u : Euc 2)‖ < 1 / 2 →
      (sep.M_A1 k).disc.core u ∉ (Qv.Q.cornerChart l).chart.scaledEmbed ''
        (swarmModelMeridianB.framing '' {q : StandardHandle | (1 / 2 : ℝ) ≤ ‖(q.1 : Euc 2)‖}) := by
    intro k l u hu
    rw [hMA1_eq, outCaps.capA_core_eq_inner25 k u (by linarith)]
    change (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.framing
      (u, ⟨0, mem_closedBall_self zero_le_one⟩) ∉ _
    simpa [extra05_capAIdx] using
      hFull.cap_outer_meridian_disj k l false true (u, ⟨0, mem_closedBall_self zero_le_one⟩) (Or.inr hu)
  exact sub25BInj_exists_embedded_B_sep_of_inner_MB1 sep hFull hClear
    hMB1_in hMB1_disj_MA1_in hMB1_io hMA1_io

end InnerHalfMB1Upgrade

#print axioms sub25BInjOuterBSlabUnion_isClosed
#print axioms sub25BInj_initB_outer_mem_outerBSlab
#print axioms sub25BInj_hIO_of_inner_disj_outerBSlabUnion
#print axioms sub25BInj_initB_core_inj_of_inner_and_outerBSlab
#print axioms sub25BInj_stage0_parCap0_B_hIO
#print axioms sub25BInj_stage0_parCap0_B_outer_inj
#print axioms sub25BInj_stage0_parCap0_B_core_inj_iff_inner
#print axioms sub25BInj_stage0_parCap0_B_core_inj_of_capB_inner_slice_inj
#print axioms sub25BInj_MB1_full_inj_of_inner
#print axioms sub25BInj_MB1_disj_MA1_of_inner
#print axioms sub25BInj_exists_embedded_B_sep_of_inner_MB1
#print axioms sub25BInj_exists_embedded_B_sep_of_orig_inner_M1

end Poincare4DModern.Core
