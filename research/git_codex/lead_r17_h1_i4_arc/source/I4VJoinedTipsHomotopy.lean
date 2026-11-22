import I4VHalfBallHomotopy

/-!
# Homotopy-Retaining Tip Joining (`I4VJoinedTipsHomotopy`)

Proves UNCONDITIONALLY (zero recursive defs, standard axioms only):
`joined_tips_path_homotopic`: given `B : Seed N A` and straightened endpoint collars `Cs, Ct`,
constructs a path `η : Path (seedTipDom N A B) (axisTipDom N A Ct)` staying strictly inside
`exterior A` such that `((seedPathDom B).trans η).trans (axisPathDom Ct).symm` is
path-homotopic in `Dom N A` to `liftedRequestPathDom N A`.
-/
noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false
open Set Function Topology TopologicalSpace Metric ContinuousMap
open scoped Manifold ContDiff Classical unitInterval

namespace Poincare4D.H1.Handle.I4V
open Poincare4D Poincare4D.H1 Poincare4D.H1.Handle Poincare4D.H1.Handle.I4C
open Poincare4D.H1.Handle.I4U Poincare4D.H1.Handle.H1I2 Poincare4D.H1.Handle.H1I2.ARCTransport
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- **HEADLINE**: Explicit exterior path `η` from `B.tip` to `Ct.axis (3 * Ct.ε)` whose concatenation
with `seedPathDom B` and `(axisPathDom Ct).symm` is path-homotopic in `Dom N A` to `liftedRequestPathDom N A`. -/
theorem joined_tips_path_homotopic {X : Set (W U)} (N : NeatFrontier U X) (A : ArcRequest X)
    (B : Seed N A) (Cs : TargetCollar N (reverseRequest A)) (Ct : TargetCollar N A)
    (hCs : ∀ w ∈ Cs.chart.source, w.val ∈ A.support ∧ (Cs.chart w).2 = N.c - N.ρ w.val)
    (hCt : ∀ w ∈ Ct.chart.source, w.val ∈ A.support ∧ (Ct.chart w).2 = N.c - N.ρ w.val) :
    ∃ η : Path (seedTipDom N A B) (axisTipDom N A Ct),
      (∀ t, (η t).val ∈ exterior A) ∧
      Path.Homotopic (((seedPathDom N A B).trans η).trans (axisPathDom N A Ct).symm)
        (liftedRequestPathDom N A) := by
  let γ := liftedRequestPathDom N A
  have h0s : (0 : EuclideanSpace ℝ (Fin Cs.dim) × ℝ) ∈ Cs.chart.target :=
    Cs.axis_in 0 ⟨by linarith [Cs.positive], by linarith [Cs.positive]⟩
  obtain ⟨rs, hrs0, hrs⟩ := Metric.isOpen_iff.mp Cs.chart.open_target 0 h0s
  let Vs : Set (St A) := Cs.chart.source ∩ Cs.chart ⁻¹' ball 0 rs
  have hVs_open : IsOpen Vs := Cs.chart.continuousOn.isOpen_inter_preimage Cs.chart.open_source isOpen_ball
  have hsrc_Vs : requestSource A ∈ Vs := by
    have hEq : Cs.axis 0 = requestSource A := Subtype.ext Cs.center
    rw [← hEq]; refine ⟨Cs.chart.map_target h0s, ?_⟩
    change Cs.chart (Cs.chart.symm (0, (0 : ℝ))) ∈ ball 0 rs
    rw [show ((0 : EuclideanSpace ℝ (Fin Cs.dim)), (0 : ℝ)) = 0 from rfl, Cs.chart.right_inv h0s]
    exact mem_ball_self hrs0
  have h0t : (0 : EuclideanSpace ℝ (Fin Ct.dim) × ℝ) ∈ Ct.chart.target :=
    Ct.axis_in 0 ⟨by linarith [Ct.positive], by linarith [Ct.positive]⟩
  obtain ⟨rt, hrt0, hrt⟩ := Metric.isOpen_iff.mp Ct.chart.open_target 0 h0t
  let Vt : Set (St A) := Ct.chart.source ∩ Ct.chart ⁻¹' ball 0 rt
  have hVt_open : IsOpen Vt := Ct.chart.continuousOn.isOpen_inter_preimage Ct.chart.open_source isOpen_ball
  have htgt_Vt : requestTarget A ∈ Vt := by
    have hEq : Ct.axis 0 = requestTarget A := Subtype.ext Ct.center
    rw [← hEq]; refine ⟨Ct.chart.map_target h0t, ?_⟩
    change Ct.chart (Ct.chart.symm (0, (0 : ℝ))) ∈ ball 0 rt
    rw [show ((0 : EuclideanSpace ℝ (Fin Ct.dim)), (0 : ℝ)) = 0 from rfl, Ct.chart.right_inv h0t]
    exact mem_ball_self hrt0
  obtain ⟨r1, hr1, hr1sub⟩ := Metric.mem_nhds_iff.mp
    ((seedTrace_continuous B).continuousAt.preimage_mem_nhds (hVs_open.mem_nhds (by rw [seedTrace_source]; exact hsrc_Vs)))
  let s1 : ℝ := -1 + min (r1 / 2) (1 / 2)
  have hs1_gt : -1 < s1 := by dsimp [s1]; linarith [lt_min (half_pos hr1) (by norm_num : (0 : ℝ) < 1 / 2)]
  have hs1_lt : s1 < 1 := by dsimp [s1]; linarith [min_le_right (r1 / 2) (1 / 2)]
  have hseed_Vs : ∀ s ∈ Icc (-1 : ℝ) s1, seedTrace B s ∈ Vs := fun s hs => hr1sub (by
    rw [mem_ball, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
    have : s1 - (-1) ≤ r1 / 2 := by dsimp [s1]; linarith [min_le_left (r1 / 2) (1 / 2)]
    linarith [hs.2])
  obtain ⟨r2, hr2, hr2sub⟩ := Metric.mem_nhds_iff.mp
    ((continuous_subtype_val.comp γ.continuous).continuousAt.preimage_mem_nhds (hVs_open.mem_nhds (by change (γ 0).val ∈ Vs; rw [γ.source]; exact hsrc_Vs)))
  let t1 : unitInterval := ⟨min (r2 / 2) (1 / 4), ⟨le_min (half_pos hr2).le (by norm_num), (min_le_right _ _).trans (by norm_num)⟩⟩
  have ht1_pos : (0 : unitInterval) < t1 := lt_min (half_pos hr2) (by norm_num)
  have ht1_half : (t1 : ℝ) < 1 / 2 := (min_le_right _ _).trans_lt (by norm_num)
  have hγ_Vs : ∀ t : unitInterval, t ≤ t1 → (γ t).val ∈ Vs := fun t ht => hr2sub (by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_zero, sub_zero, abs_of_nonneg t.property.1]
    exact lt_of_le_of_lt (show (t : ℝ) ≤ (t1 : ℝ) from ht) (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr2)))
  obtain ⟨r3, hr3, hr3sub⟩ := Metric.mem_nhds_iff.mp
    ((continuous_subtype_val.comp γ.continuous).continuousAt.preimage_mem_nhds (hVt_open.mem_nhds (by change (γ 1).val ∈ Vt; rw [γ.target]; exact htgt_Vt)))
  let t2 : unitInterval := ⟨1 - min (r3 / 2) (1 / 4), ⟨by linarith [min_le_right (r3 / 2) (1 / 4)], by linarith [lt_min (half_pos hr3) (by norm_num : (0 : ℝ) < 1 / 4)]⟩⟩
  have ht2_half : (1 / 2 : ℝ) < (t2 : ℝ) := by dsimp [t2]; linarith [min_le_right (r3 / 2) (1 / 4)]
  have ht2_lt : t2 < (1 : unitInterval) := by change (t2 : ℝ) < 1; dsimp [t2]; linarith [lt_min (half_pos hr3) (by norm_num : (0 : ℝ) < 1 / 4)]
  have hγ_Vt : ∀ t : unitInterval, t2 ≤ t → (γ t).val ∈ Vt := fun t ht => hr3sub (by
    rw [mem_ball, Subtype.dist_eq, Real.dist_eq, Set.Icc.coe_one, abs_of_nonpos (sub_nonpos.mpr t.property.2)]
    have : 1 - (t2 : ℝ) ≤ r3 / 2 := by dsimp [t2]; linarith [min_le_left (r3 / 2) (1 / 4)]
    linarith [show (t2 : ℝ) ≤ (t : ℝ) from ht])
  have hCtc : ContinuousAt Ct.axis 0 :=
    (supplied_axis_continuousOn Ct).continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith [Ct.positive], by linarith [Ct.positive]⟩)
  obtain ⟨r4, hr4, hr4sub⟩ := Metric.mem_nhds_iff.mp
    (hCtc.preimage_mem_nhds (hVt_open.mem_nhds (by rw [supplied_axis_target]; exact htgt_Vt)))
  let q1 : ℝ := min (r4 / 2) Ct.ε
  have hq1_pos : 0 < q1 := lt_min (half_pos hr4) Ct.positive
  have hq1_lt : q1 < 3 * Ct.ε := lt_of_le_of_lt (min_le_right _ _) (by linarith [Ct.positive])
  have haxis_Vt : ∀ q ∈ Icc 0 q1, Ct.axis q ∈ Vt := fun q hq => hr4sub (by
    rw [mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hq.1]
    exact lt_of_le_of_lt hq.2 (lt_of_le_of_lt (min_le_left _ _) (half_lt_self hr4)))
  let fSeed := seedTraceDom N A B
  have hfSeed_cont : ContinuousOn fSeed (Icc (-1 : ℝ) 1) := (seedTraceDom_cont N A B).continuousOn
  let fAxis := axisDom N A Ct
  have hfAxis_cont : ContinuousOn fAxis (Icc 0 (3 * Ct.ε)) := (axisDom_cont N A Ct).continuousOn
  have hs1_I : s1 ∈ Icc (-1 : ℝ) 1 := ⟨hs1_gt.le, hs1_lt.le⟩
  have hq1_I : q1 ∈ Icc 0 (3 * Ct.ε) := ⟨hq1_pos.le, hq1_lt.le⟩
  let pSeedLo : Path (requestSourceDom N A) (fSeed s1) :=
    (intervalPath fSeed hs1_gt.le (hfSeed_cont.mono (Icc_subset_Icc_right hs1_lt.le))).cast
      (Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_source B)).symm) rfl
  let pSeedHi : Path (fSeed s1) (seedTipDom N A B) :=
    (intervalPath fSeed hs1_lt.le (hfSeed_cont.mono (Icc_subset_Icc_left hs1_gt.le))).cast
      rfl (Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_tip B)).symm)
  let pAxisLo : Path (requestTargetDom N A) (fAxis q1) :=
    (intervalPath fAxis hq1_pos.le (hfAxis_cont.mono (Icc_subset_Icc_right hq1_lt.le))).cast
      (Subtype.ext ((axisDom_eq N A Ct ⟨le_rfl, by linarith [Ct.positive]⟩).trans (supplied_axis_target Ct)).symm) rfl
  let pAxisHi : Path (fAxis q1) (axisTipDom N A Ct) :=
    (intervalPath fAxis hq1_lt.le (hfAxis_cont.mono (Icc_subset_Icc_left hq1_pos.le))).cast
      rfl (Subtype.ext (axisDom_eq N A Ct ⟨by linarith [Ct.positive], le_rfl⟩).symm)
  obtain ⟨js0, hjs_ext, hjs_Vs⟩ := halfBall_exterior_join N (A := reverseRequest A) Cs hCs hrs
    (x := fSeed s1) (y := γ t1)
    (by rw [seedTraceDom_eq N A B hs1_I]; exact hseed_Vs s1 ⟨hs1_gt.le, le_rfl⟩) (hγ_Vs t1 le_rfl)
    (by rw [seedTraceDom_eq N A B hs1_I]; exact seedTrace_exterior B hs1_gt hs1_lt.le)
    (liftedRequestPath_exterior A t1 (ne_of_gt ht1_pos)
      (ne_of_lt (show t1 < (1 : unitInterval) from show (t1 : ℝ) < 1 from ht1_half.trans (by norm_num))))
  let js : @Path (Dom N A) _ (fSeed s1) (γ t1) := js0
  obtain ⟨jt, hjt_ext, hjt_Vt⟩ := halfBall_exterior_join N Ct hCt hrt
    (x := γ t2) (y := fAxis q1)
    (hγ_Vt t2 le_rfl) (by rw [axisDom_eq N A Ct hq1_I]; exact haxis_Vt q1 ⟨hq1_pos.le, le_rfl⟩)
    (liftedRequestPath_exterior A t2
      (ne_of_gt (show (0 : unitInterval) < t2 from show (0 : ℝ) < (t2 : ℝ) from lt_trans (by norm_num : (0 : ℝ) < 1 / 2) ht2_half))
      (ne_of_lt ht2_lt))
    (by rw [axisDom_eq N A Ct hq1_I]; exact supplied_axis_exterior Ct hq1_pos hq1_lt.le)
  let η : Path (seedTipDom N A B) (axisTipDom N A Ct) :=
    ((pSeedHi.symm.trans js).trans ((segPath γ t1 t2).trans (jt.trans pAxisHi)))
  have hpSeedHi_ext (u : unitInterval) : (pSeedHi u).val ∈ exterior A := by
    change (seedTraceDom N A B (s1 + (1 - s1) * (u : ℝ))).val ∈ exterior A
    have hm : s1 + (1 - s1) * (u : ℝ) ∈ Icc (-1 : ℝ) 1 :=
      ⟨by nlinarith [hs1_gt, hs1_lt, u.property.1], by nlinarith [hs1_lt, u.property.2]⟩
    rw [seedTraceDom_eq N A B hm]
    exact seedTrace_exterior B (by nlinarith [hs1_gt, hs1_lt, u.property.1]) hm.2
  have hseg_ext (u : unitInterval) : (segPath γ t1 t2 u).val ∈ exterior A := by
    apply liftedRequestPath_exterior
    · intro hz; have hval : (linTime t1 t2 u : ℝ) = 0 := congrArg Subtype.val hz
      have : (t1 : ℝ) ≤ (linTime t1 t2 u : ℝ) := by dsimp [linTime]; nlinarith [ht1_half, ht2_half, u.property.1, u.property.2]
      linarith [show (0 : ℝ) < (t1 : ℝ) from ht1_pos]
    · intro ho; have hval : (linTime t1 t2 u : ℝ) = 1 := congrArg Subtype.val ho
      have : (linTime t1 t2 u : ℝ) ≤ (t2 : ℝ) := by dsimp [linTime]; nlinarith [ht1_half, ht2_half, u.property.1, u.property.2]
      linarith [show (t2 : ℝ) < 1 from ht2_lt]
  have hpAxisHi_ext (u : unitInterval) : (pAxisHi u).val ∈ exterior A := by
    change (axisDom N A Ct (q1 + (3 * Ct.ε - q1) * (u : ℝ))).val ∈ exterior A
    have hm : q1 + (3 * Ct.ε - q1) * (u : ℝ) ∈ Icc 0 (3 * Ct.ε) :=
      ⟨by nlinarith [hq1_pos, hq1_lt, u.property.1], by nlinarith [hq1_lt, u.property.2]⟩
    rw [axisDom_eq N A Ct hm]
    exact supplied_axis_exterior Ct (by nlinarith [hq1_pos, hq1_lt, u.property.1]) hm.2
  have hpSeedLo_Vs (u : unitInterval) : (pSeedLo u).val ∈ Vs := by
    change (seedTraceDom N A B (-1 + (s1 - -1) * (u : ℝ))).val ∈ Vs
    have hm : -1 + (s1 - -1) * (u : ℝ) ∈ Icc (-1 : ℝ) s1 :=
      ⟨by nlinarith [hs1_gt, u.property.1], by nlinarith [hs1_gt, u.property.2]⟩
    rw [seedTraceDom_eq N A B ⟨hm.1, hm.2.trans hs1_lt.le⟩]; exact hseed_Vs _ hm
  have hpAxisLo_Vt (u : unitInterval) : (pAxisLo u).val ∈ Vt := by
    change (axisDom N A Ct (0 + (q1 - 0) * (u : ℝ))).val ∈ Vt
    have hm : 0 + (q1 - 0) * (u : ℝ) ∈ Icc 0 q1 :=
      ⟨by nlinarith [hq1_pos, u.property.1], by nlinarith [hq1_pos, u.property.2]⟩
    rw [axisDom_eq N A Ct ⟨hm.1, hm.2.trans hq1_lt.le⟩]; exact haxis_Vt _ hm
  have hη_ext : ∀ t, (η t).val ∈ exterior A := fun t => by
    change ((((pSeedHi.symm.trans js).trans ((segPath γ t1 t2).trans (jt.trans pAxisHi)))) t).val ∈ exterior A
    rw [Path.trans_apply]; split_ifs
    · rw [Path.trans_apply]; split_ifs
      · exact hpSeedHi_ext _
      · exact hjs_ext _
    · rw [Path.trans_apply]; split_ifs
      · exact hseg_ext _
      · rw [Path.trans_apply]; split_ifs
        · exact hjt_ext _
        · exact hpAxisHi_ext _
  have hpLo_js_Vs (u : unitInterval) : ((pSeedLo.trans js) u).val ∈ Vs := by
    rw [Path.trans_apply]; split_ifs; exacts [hpSeedLo_Vs _, hjs_Vs _]
  have hjt_pLo_Vt (u : unitInterval) : ((jt.trans pAxisLo.symm) u).val ∈ Vt := by
    rw [Path.trans_apply]; split_ifs; exacts [hjt_Vt _, hpAxisLo_Vt _]
  have hTriS : Path.Homotopic (pSeedLo.trans js) ((segPath γ 0 t1).cast γ.source.symm rfl) :=
    halfBall_paths_homotopic N (A := reverseRequest A) Cs hCs hrs _ _ hpLo_js_Vs
      (fun u => hγ_Vs _ (by change (linTime 0 t1 u : ℝ) ≤ (t1 : ℝ); simp [linTime]; nlinarith [t1.property.1, u.property.2]))
  have hTriT : Path.Homotopic (jt.trans pAxisLo.symm) ((segPath γ t2 1).cast rfl γ.target.symm) :=
    halfBall_paths_homotopic N Ct hCt hrt _ _ hjt_pLo_Vt
      (fun u => hγ_Vt _ (by change (t2 : ℝ) ≤ (linTime t2 1 u : ℝ); simp [linTime]; nlinarith [t2.property.2, u.property.1]))
  have hSplitS : Path.Homotopic (pSeedLo.trans pSeedHi) (seedPathDom N A B) := by
    have hSrcEq : requestSourceDom N A = fSeed (-1) :=
      Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_source B)).symm
    have hTipEq : seedTipDom N A B = fSeed 1 :=
      Subtype.ext ((seedTraceDom_eq N A B (by norm_num)).trans (seedTrace_tip B)).symm
    have h := (intervalPath_split fSeed hs1_gt.le hs1_lt.le hfSeed_cont).pathCast hSrcEq hTipEq
    have hL : ((intervalPath fSeed hs1_gt.le (hfSeed_cont.mono (Icc_subset_Icc_right hs1_lt.le))).trans
        (intervalPath fSeed hs1_lt.le (hfSeed_cont.mono (Icc_subset_Icc_left hs1_gt.le)))).cast
        hSrcEq hTipEq = pSeedLo.trans pSeedHi := by
      apply Path.ext; funext u; simp only [pSeedLo, pSeedHi, Path.cast_coe, Path.trans_apply]
    rwa [hL] at h
  have hSplitT : Path.Homotopic (pAxisLo.trans pAxisHi) (axisPathDom N A Ct) := by
    have hTgtEq : requestTargetDom N A = fAxis 0 :=
      Subtype.ext ((axisDom_eq N A Ct ⟨le_rfl, by linarith [Ct.positive]⟩).trans (supplied_axis_target Ct)).symm
    have hTipEq : axisTipDom N A Ct = fAxis (3 * Ct.ε) :=
      Subtype.ext (axisDom_eq N A Ct ⟨by linarith [Ct.positive], le_rfl⟩).symm
    have h := (intervalPath_split fAxis hq1_pos.le hq1_lt.le hfAxis_cont).pathCast hTgtEq hTipEq
    have hL : ((intervalPath fAxis hq1_pos.le (hfAxis_cont.mono (Icc_subset_Icc_right hq1_lt.le))).trans
        (intervalPath fAxis hq1_lt.le (hfAxis_cont.mono (Icc_subset_Icc_left hq1_pos.le)))).cast
        hTgtEq hTipEq = pAxisLo.trans pAxisHi := by
      apply Path.ext; funext u; simp only [pAxisLo, pAxisHi, Path.cast_coe, Path.trans_apply]
    rwa [hL] at h
  have hSplitγ : Path.Homotopic
      (((segPath γ 0 t1).cast γ.source.symm rfl).trans ((segPath γ t1 t2).trans ((segPath γ t2 1).cast rfl γ.target.symm))) γ := by
    have h1 := segPath_concat γ t1 t2 1
    have h2 := segPath_concat γ 0 t1 1
    have hfull : (segPath γ 0 1).cast γ.source.symm γ.target.symm = γ := by
      apply Path.ext; funext u; exact congrArg γ (Subtype.ext (by simp [linTime]))
    have hcomb := (((Path.Homotopic.refl (segPath γ 0 t1)).hcomp h1).trans h2).pathCast γ.source.symm γ.target.symm
    have hL : ((segPath γ 0 t1).trans ((segPath γ t1 t2).trans (segPath γ t2 1))).cast γ.source.symm γ.target.symm =
        ((segPath γ 0 t1).cast γ.source.symm rfl).trans ((segPath γ t1 t2).trans ((segPath γ t2 1).cast rfl γ.target.symm)) := by
      apply Path.ext; funext u; simp only [Path.cast_coe, Path.trans_apply]
    rwa [hL, hfull] at hcomb
  refine ⟨η, hη_ext, Path.Homotopic.Quotient.eq.mp ?_⟩
  have qS := Path.Homotopic.Quotient.eq.mpr hSplitS
  have qT := Path.Homotopic.Quotient.eq.mpr hSplitT
  have qTriS := Path.Homotopic.Quotient.eq.mpr hTriS
  have qTriT := Path.Homotopic.Quotient.eq.mpr hTriT
  have qγ := Path.Homotopic.Quotient.eq.mpr hSplitγ
  simp only [Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm] at qS qT qTriS qTriT qγ
  have qT_symm : (Path.Homotopic.Quotient.mk (axisPathDom N A Ct)).symm =
      (Path.Homotopic.Quotient.mk pAxisHi).symm.trans (Path.Homotopic.Quotient.mk pAxisLo).symm := by
    set x := Path.Homotopic.Quotient.mk pAxisLo
    set y := Path.Homotopic.Quotient.mk pAxisHi
    set z := Path.Homotopic.Quotient.mk (axisPathDom N A Ct)
    have hcancel : (x.trans y).trans (y.symm.trans x.symm) = Path.Homotopic.Quotient.refl (requestTargetDom N A) := by
      rw [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc y,
        Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans, Path.Homotopic.Quotient.trans_symm]
    have hzR : z.symm.trans (Path.Homotopic.Quotient.refl (requestTargetDom N A)) = z.symm :=
      Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.trans_refl (axisPathDom N A Ct).symm)
    have hzL : z.symm.trans z = Path.Homotopic.Quotient.refl (axisTipDom N A Ct) :=
      Path.Homotopic.Quotient.eq.mpr (Path.Homotopic.symm_trans (axisPathDom N A Ct))
    calc z.symm = z.symm.trans (Path.Homotopic.Quotient.refl (requestTargetDom N A)) := hzR.symm
      _ = z.symm.trans (z.trans (y.symm.trans x.symm)) := by rw [← qT, hcancel]
      _ = (z.symm.trans z).trans (y.symm.trans x.symm) := (Path.Homotopic.Quotient.trans_assoc _ _ _).symm
      _ = y.symm.trans x.symm := by rw [hzL, Path.Homotopic.Quotient.refl_trans]
  simp only [η, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_symm]
  rw [← qS, qT_symm]
  simp only [Path.Homotopic.Quotient.trans_assoc]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk pSeedHi),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk pAxisHi),
    Path.Homotopic.Quotient.trans_symm, Path.Homotopic.Quotient.refl_trans]
  rw [← Path.Homotopic.Quotient.trans_assoc (Path.Homotopic.Quotient.mk pSeedLo) (Path.Homotopic.Quotient.mk js), qTriS]
  rw [qTriT]
  exact qγ

end Poincare4D.H1.Handle.I4V
