import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04A2_TubePush4D
import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B1B_CorePush4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 04B2: Single-Label Clearing Engine
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_04B2_SingleLabelClear4D`)

Combines the three sub-steps for a single Whitney label `l : Qv.Q.S.κ`:
1. **Sub-step 1** (`04B1B.sub24Neck_clear_whitney_core_one`): clears `Set.range (Qv.Q.S.whitney l).core`,
2. **Sub-step 2** (`02C.sub24Neck_chart_polarPush_clear_mid`): clears the middle polar box `P_mid l`,
3. **Sub-step 3** (`04A2.sub24Neck_normal_radial_pushout_tube`): normal radial pushout in `F_tube l`
   clearing ALL of `T_out l` while shrinking incident double-point 4-boxes by `r_p p / 2` and
   preserving `P_box l` and all previously cleared obstacles!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section SingleLabelClear

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Neck_tubeMap_norm_one_in_baseObs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) {u v : Euc 2} (hu1 : ‖u‖ = 1) (hv : v ∈ ClosedD2) :
    sub24NeckTubeMap Qv l ρ a (euc2ProdToEuc4 (u, v)) ∈ s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) := by
  have hbd := thinNormalScale_bounds (r₀ := 2 * a) hρ1 (2 * ‖u‖)
  let s := thinNormalScale ρ (2 * a) (2 * ‖u‖)
  let u_col : ClosedD2 := ⟨(1 / 2 : ℝ) • u, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num⟩
  have hu_n : ‖(u_col : Euc 2)‖ = 1 / 2 := by
    change ‖(1 / 2 : ℝ) • u‖ = 1 / 2
    rw [norm_smul, Real.norm_of_nonneg (by norm_num), hu1]; norm_num
  let v_s : ClosedD2 := ⟨s • v, by
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hbd.1)]
    nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]⟩
  let q : outerCollarAnnulus := ⟨(u_col, v_s), by change (1 / 4 : ℝ) ≤ ‖(u_col : Euc 2)‖; linarith⟩
  have hq_le : ‖(q.1.1 : Euc 2)‖ ≤ 1 / 2 := by change ‖(u_col : Euc 2)‖ ≤ 1 / 2; linarith
  have hprep : preparedInnerHandle q hq_le = (⟨u, mem_closedBall_zero_iff.mpr hu1.le⟩, v_s) := by
    apply Prod.ext
    · apply Subtype.ext; change (2 : ℝ) • ((1 / 2 : ℝ) • u) = u; rw [smul_smul]; norm_num
    · rfl
  refine Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, q, ?_, ?_⟩)))))
  · change (1 / 2 : ℝ) ≤ ‖(u_col : Euc 2)‖; linarith
  · rw [Qv.Q.inner_match l q hq_le, hprep]
    change (Qv.Q.S.whitney l).framing _ = (Qv.Q.S.whitney l).extMap (preparedThinMap ρ a (euc2ProdToEuc4 (u, v)))
    rw [preparedThinMap_product_eq_v3, ← (Qv.Q.S.whitney l).extMap_eq]; rfl

private lemma sub24Neck_tubeMap_regular_open
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (l : Qv.Q.S.κ) {ρ a : ℝ}
    (hρ0 : 0 < ρ) (hρ1 : ρ ≤ 1) (ha0 : 0 < a) (ha1 : a < 1 / 2) :
    ∃ UF : Set Euc4, IsOpen UF ∧
      euc2ProdToEuc4 '' (ClosedD2 ×ˢ ClosedD2) ⊆ UF ∧
      ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (sub24NeckTubeMap Qv l ρ a) UF ∧
      ∀ z ∈ UF, Function.Bijective
        (fderiv ℝ (chartAt Euc4 (sub24NeckTubeMap Qv l ρ a z) ∘ sub24NeckTubeMap Qv l ρ a) z) := by
  let W := Qv.Q.S.whitney l
  let prep := preparedThinMap ρ a
  obtain ⟨U_W, hUW_open, hUW_sub, hUW_bij⟩ := sub24Neck_disc_open_bij_fderiv W (Qv.Q.S.whitney_bij_fderiv l)
  have hPrep_cd : ContDiff ℝ ∞ prep :=
    (contDiff_affDisc4DInv 0 2).comp
      ((contDiff_thinNormalMap4D (by linarith) (by linarith)).comp (contDiff_affDisc4D 0 2))
  have hPrep_bij : ∀ z : Euc4, Function.Bijective (fderiv ℝ prep z) := fun z => by
    have hA := (contDiff_affDisc4D 0 2).differentiable (by simp)
    have hB := (contDiff_thinNormalMap4D (ρ := ρ) (r₀ := 2 * a) (by linarith) (by linarith)).differentiable (by simp)
    have hC := (contDiff_affDisc4DInv 0 2).differentiable (by simp)
    change Function.Bijective (fderiv ℝ (affDisc4DInv 0 2 ∘ thinNormalMap4D ρ (2 * a) ∘ affDisc4D 0 2) z)
    rw [fderiv_comp z (hC _) ((hB.comp hA) z), fderiv_comp z (hB _) (hA z)]
    exact (affDisc4DInv_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _).comp
      ((thinNormalMap4D_bijective_fderiv hρ0 hρ1 (by linarith) (by linarith) _).comp
        (affDisc4D_bijective_fderiv 0 (by norm_num : (2 : ℝ) ≠ 0) _))
  refine ⟨prep ⁻¹' U_W, hUW_open.preimage hPrep_cd.continuous, ?_,
    (W.contMDiff_extMap.comp hPrep_cd.contMDiff).contMDiffOn, fun z hz => ?_⟩
  · rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
    change prep (euc2ProdToEuc4 (u, v)) ∈ U_W
    rw [preparedThinMap_product_eq_v3]
    have hbd := thinNormalScale_bounds (r₀ := 2 * a) hρ1 (2 * ‖u‖)
    refine hUW_sub ⟨(u, thinNormalScale ρ (2 * a) (2 * ‖u‖) • v), ⟨hu, ?_⟩, rfl⟩
    rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (hρ0.le.trans hbd.1)]
    nlinarith [mem_closedBall_zero_iff.mp hv, norm_nonneg v]
  · let e := chartAt Euc4 (W.extMap (prep z))
    have hmd : ContMDiffAt (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (e ∘ W.extMap) (prep z) :=
      ((contMDiffOn_chart (I := 𝓘(ℝ, Euc4)) (x := W.extMap (prep z))).contMDiffAt
        (e.open_source.mem_nhds (mem_chart_source Euc4 _))).comp (prep z) W.contMDiff_extMap.contMDiffAt
    have h1d : DifferentiableAt ℝ (e ∘ W.extMap) (prep z) :=
      (contMDiffAt_iff_contDiffAt.mp hmd).differentiableAt (by simp)
    have h2d : DifferentiableAt ℝ prep z := (hPrep_cd.differentiable (by simp)) z
    change Function.Bijective (fderiv ℝ ((e ∘ W.extMap) ∘ prep) z)
    rw [fderiv_comp z h1d h2d]
    exact (hUW_bij (prep z) hz).comp (hPrep_bij z)

set_option maxHeartbeats 1600000 in
/-- **Single-Label Clearing Engine (`sub24Neck_clear_one_label`)**:
Clears `P_box l ∪ T_out l` from `f` inside `Shell(2/5)` while shrinking incident double-point
4-boxes `R_old p → R_new p := R_old p - r_p p / 2` (and keeping non-incident `R_new p = R_old p`),
fixing `parabLensBdry2D`, and preserving `s24cBaseObs Qv narrowShell`, all foreign `K_other`
(done labels + `K_far`), and all `dpBox p (R_new p)`. -/
theorem sub24Neck_clear_one_label
    {η_fill : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius (stage4TwoRoundEta_v4 η_fill)) K ι}
    (Qv : P1APreparedStage3Output_v5 (stage4TwoRoundEta_v4 η_fill) P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull (stage4TwoRoundEta_v4 η_fill) P Qv hLift)
    (outCaps : Sub24OutwardCaps Qv hLift)
    (probe : Sub24ForeignBaseProbe Qv hLift)
    (ownProbe : S2BOwnBaseProbe Qv hLift)
    {ε_s1 : SwarmV5.SwarmV4CapLabel Qv → ℝ}
    (T : Sub24NeckTrappedStage1 η_fill Qv hLift outCaps probe ownProbe ε_s1)
    {Z_slab : Set M} {C0 : Sub24Stage0CleanFamily η_fill Qv hLift outCaps T.S1 Z_slab}
    (B : S24CStepBRawCollars η_fill Qv hLift outCaps T.S1 Z_slab C0) (i : B.Idx)
    (l : Qv.Q.S.κ)
    {R_old : Sub24NeckDpSet Qv → ℝ}
    (hRold_pos : ∀ p, 0 < R_old p)
    (hRold_le2 : ∀ p, R_old p ≤ 2 * T.env.dp.r_p p)
    (hRold_inc : ∀ p, (T.env.dp.k₁ p = l ∨ T.env.dp.l₁ p = l) →
      R_old p = 2 * T.env.dp.r_p p ∨ R_old p = (3 / 2 : ℝ) * T.env.dp.r_p p)
    {K_other : Set M} (hKother_cl : IsClosed K_other)
    (hKother_sph : Disjoint K_other (Set.range (T.sph l).sphere.core))
    (hKother_core : Disjoint K_other (Set.range (Qv.Q.S.whitney l).core))
    (hKother_Pbig : Disjoint K_other (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * T.env.δ_box l) (2 * T.env.θ_box l)))
    (hKother_Tout : Disjoint K_other (sub24NeckTout Qv l (T.env.r_W l) (T.env.a_band l) (sub24NeckAOut Qv T.env.dp T.env.δ_box l)))
    (hKother_car : Disjoint K_other outCaps.toF3S2.clean.carrierUnion)
    (hWhit_shell : Set.range (Qv.Q.S.whitney l).framing ⊆
      {y : M | dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))})
    (hPbig_shell : sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * T.env.δ_box l) (2 * T.env.θ_box l) ⊆
      {y : M | dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))})
    (hSph_shell : Set.range (T.sph l).sphere.core ⊆
      {y : M | dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r y) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))})
    {f : Euc 2 → M} (hf_cont : ContinuousOn f parabLens2D)
    (hf_bdry : ∀ q ∈ parabLensBdry2D, f q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]))
    (hf_disj : Disjoint (f '' parabLens2D)
      (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
        (⋃ p : Sub24NeckDpSet Qv, T.env.dp.dpBox p (R_old p)) ∪ K_other))
    (hf_shell : ∀ q ∈ parabLens2D,
      dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f q)) <
        (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
          (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) :
    let R_new : Sub24NeckDpSet Qv → ℝ := fun p =>
      if T.env.dp.k₁ p = l ∨ T.env.dp.l₁ p = l then R_old p - T.env.dp.r_p p / 2 else R_old p
    ∃ f₃ : Euc 2 → M,
      ContinuousOn f₃ parabLens2D ∧
      (∀ q ∈ parabLensBdry2D, f₃ q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0])) ∧
      Disjoint (f₃ '' parabLens2D)
        (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
          (⋃ p : Sub24NeckDpSet Qv, T.env.dp.dpBox p (R_new p)) ∪ K_other ∪
          (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + T.env.δ_box l) (T.env.θ_box l) ∪
            sub24NeckTout Qv l (T.env.r_W l) (T.env.a_band l) (sub24NeckAOut Qv T.env.dp T.env.δ_box l))) ∧
      (∀ q ∈ parabLens2D,
        dist (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i))) (r (f₃ q)) <
          (2 / 5 : ℝ) * extra05_r1SlabClearRadius η_fill
            (r ((sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)))) := by
  classical
  let env := T.env
  let dp := env.dp
  let W := Qv.Q.S.whitney l
  let p₀ := (sub24_baseCap0 outCaps (B.baseIdx i)).disc.core (B.vPos i)
  let R := extra05_r1SlabClearRadius η_fill (r p₀)
  let U_25 : Set M := {y : M | dist (r p₀) (r y) < (2 / 5 : ℝ) * R}
  have hU25_open : IsOpen U_25 := isOpen_lt (continuous_const.dist P.continuous_r) continuous_const
  let R_new : Sub24NeckDpSet Qv → ℝ := fun p =>
    if dp.k₁ p = l ∨ dp.l₁ p = l then R_old p - dp.r_p p / 2 else R_old p
  have hRnew_le_old : ∀ p, R_new p ≤ R_old p := fun p => by
    dsimp only [R_new]; split_ifs <;> linarith [dp.hrp_pos p]
  have hBaseObs_cl : IsClosed (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) :=
    s24cBaseObs_isClosed Qv hLift hFull (sub24Neck_narrowShellUnion_isClosed Qv hFull.cornerChart_lf)
  have hDpOld_cl : IsClosed (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_old p)) :=
    (dp.hBox_lf.subset fun p => dp.dpBox_mono p ((hRold_le2 p).trans (by linarith [dp.hrp_pos p]))).isClosed_iUnion
      fun p => (dp.isCompact_dpBox p ((hRold_le2 p).trans (by linarith [dp.hrp_pos p]))).isClosed
  have hDpNew_cl : IsClosed (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_new p)) :=
    (dp.hBox_lf.subset fun p => dp.dpBox_mono p ((hRnew_le_old p).trans ((hRold_le2 p).trans (by linarith [dp.hrp_pos p])))).isClosed_iUnion
      fun p => (dp.isCompact_dpBox p ((hRnew_le_old p).trans ((hRold_le2 p).trans (by linarith [dp.hrp_pos p])))).isClosed
  let K_cur_old : Set M := s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
    (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_old p)) ∪ K_other
  let K_cur_new : Set M := s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪
    (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_new p)) ∪ K_other
  have hKold_cl : IsClosed K_cur_old := (hBaseObs_cl.union hDpOld_cl).union hKother_cl
  have hKnew_cl : IsClosed K_cur_new := (hBaseObs_cl.union hDpNew_cl).union hKother_cl
  have hKnew_sub_old : K_cur_new ⊆ K_cur_old := by
    rintro y ((hB | hDp) | hO)
    · exact Or.inl (Or.inl hB)
    · rcases Set.mem_iUnion.mp hDp with ⟨p, hp⟩
      exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (hRnew_le_old p) hp⟩))
    · exact Or.inr hO
  have hCar_sub_Zbase : outCaps.toF3S2.clean.carrierUnion ⊆ sub24NeckZBase Qv hLift outCaps probe ownProbe :=
    Set.subset_union_left.trans (Set.subset_union_left.trans Set.subset_union_left)
  have hDpOld_car : Disjoint (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_old p)) outCaps.toF3S2.clean.carrierUnion :=
    disjoint_iUnion_left.mpr fun p => (dp.hBox_disj_Z p).mono
      (dp.dpBox_mono p ((hRold_le2 p).trans (by linarith [dp.hrp_pos p]))) hCar_sub_Zbase
  obtain ⟨ρ_c', hρc'0, hρc'_le, hρc'_14, hCol_disj_Kenv⟩ :=
    sub24Neck_collar_shrink_avoids_closed B i (hDpOld_cl.union hKother_cl) (Disjoint.union_left hDpOld_car hKother_car)
  have hCol_disj_Kcur : Disjoint (B.Φ_col i '' Metric.thickening ρ_c' parabLensBdry4D) K_cur_old := by
    have hTh_sub : Metric.thickening ρ_c' parabLensBdry4D ⊆ Metric.thickening (B.ρ_hi i) parabLensBdry4D :=
      Metric.thickening_mono (hρc'_le.trans (B.hρc_lt_hi i).le) _
    have hNar_sub_par : sub24NeckNarrowShellUnion Qv ⊆ s24cParTorusShellUnion Qv :=
      Set.iUnion_mono fun k => Set.image_mono fun _ hz => hz.1
    have hBase_sub_stage1 : s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ⊆
        s24cStage1Obs Qv hLift T.S1 (s24cParTorusShellUnion Qv) :=
      fun _ hy => Or.inl (Or.inl (by rcases hy with h1 | h2; exact Or.inl h1; exact Or.inr (hNar_sub_par h2)))
    exact Disjoint.union_right
      (Disjoint.union_right ((B.hCol_disj_stage1Obs i).mono (Set.image_mono hTh_sub) hBase_sub_stage1)
        (hCol_disj_Kenv.mono_right Set.subset_union_left))
      (hCol_disj_Kenv.mono_right Set.subset_union_right)
  have hBaseObs_disj_sph : Disjoint (s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv)) (Set.range (T.sph l).sphere.core) := by
    rw [Set.disjoint_right]; rintro y hy (((hV | hCr) | hNar))
    · exact Set.disjoint_left.mp (T.sph l).clear_stage4Obs hy hV
    · rcases Set.mem_iUnion.mp hCr with ⟨m, hm⟩; exact Set.disjoint_left.mp ((T.sph l).clear_crescent m) hy hm
    · rcases Set.mem_iUnion.mp hNar with ⟨m, z, hz, hzEq⟩
      exact Set.disjoint_left.mp ((T.sph l).clear_parTorusShell m) hy ⟨z, hz.1, hzEq⟩
  have hDpOld_disj_sph : Disjoint (⋃ p : Sub24NeckDpSet Qv, dp.dpBox p (R_old p)) (Set.range (T.sph l).sphere.core) :=
    disjoint_iUnion_left.mpr fun p => (T.sph l).clear_extra.symm.mono_left fun _ hy =>
      Or.inl (Set.mem_iUnion.mpr ⟨p, dp.dpBox_mono p (hRold_le2 p) hy⟩)
  have hKold_disj_sph : Disjoint K_cur_old (Set.range (T.sph l).sphere.core) :=
    (hBaseObs_disj_sph.union_left hDpOld_disj_sph).union_left hKother_sph
  have hKold_core : K_cur_old ∩ Set.range W.core ⊆
      s24cBaseObs Qv (sub24NeckNarrowShellUnion Qv) ∪ ⋃ p, dp.dpBox p (R_old p) := by
    rintro y ⟨hK, hW⟩
    rcases hK with h1 | hO
    · exact h1
    · exact False.elim (Set.disjoint_left.mp hKother_core hO hW)
  -- Sub-step 1: Clear Whitney core `W.core`
  obtain ⟨f₁, hf₁_cont, hf₁_bdry, hf₁_disj, hf₁_shell⟩ :=
    sub24Neck_clear_whitney_core_one Qv hLift outCaps probe ownProbe T B i l hRold_pos hRold_le2
      hKold_cl (Set.subset_union_left.trans Set.subset_union_left)
      (fun p => (Set.subset_iUnion (fun q => dp.dpBox q (R_old q)) p).trans (Set.subset_union_right.trans Set.subset_union_left))
      hKold_disj_sph hKold_core hρc'0 hρc'_le hρc'_14 hCol_disj_Kcur hWhit_shell hSph_shell
      hf_cont hf_bdry hf_disj hf_shell
  -- Sub-step 2: Clear middle polar box `P_mid l`
  have hr0_l : 0 < env.r_ext l := cliffR0_pos.trans (env.hrgt l)
  have hKold_in_big : K_cur_old ∩ sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * env.δ_box l) (2 * env.θ_box l) ⊆
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell := by
    rintro y ⟨((hB | hDp) | hO), hP⟩
    · exact env.hPbig_baseObs l ⟨hB, hP⟩
    · rcases Set.mem_iUnion.mp hDp with ⟨p, hp⟩
      exact False.elim (Set.disjoint_left.mp (env.hPbig_disj_dp l p) hP
        (dp.dpBox_mono p ((hRold_le2 p).trans (by linarith [dp.hrp_pos p])) hp))
    · exact False.elim (Set.disjoint_left.mp hKother_Pbig hO hP)
  have hf₁_bdry_Pbig : Disjoint (f₁ '' parabLensBdry2D)
      (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + 2 * env.δ_box l) (2 * env.θ_box l)) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ hP
    rw [hf₁_bdry q hq] at hP
    exact Set.disjoint_left.mp (env.hPbig_disj_Z l) hP
      (hCar_sub_Zbase (sub24Neck_collar_bdry_sub_carrierUnion B i ⟨_, ⟨rfl, rfl, hq.1, hq.2⟩, rfl⟩))
  obtain ⟨f₂, hf₂_cont, hf₂_bdry_eq, hf₂_shell, hf₂_disj⟩ :=
    sub24Neck_chart_polarPush_clear_mid l hr0_l (env.hrle l) (env.hD_sub l) (env.hParam l) (env.hOwn l)
      (by nlinarith [cliffR0_pos, env.hδ0 l]) (by linarith [env.hδ0 l]) (env.h2δ_le l)
      (by linarith [env.hθ0 l]) (by linarith [env.hθ0 l]) (env.h2θ_lt l)
      (fun _ ⟨z, hz, hEq⟩ => Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, z, hz, hEq⟩))))
      hKold_in_big hPbig_shell hf₁_cont (by rintro _ ⟨q, hq, rfl⟩; exact hf₁_shell q hq) hf₁_bdry_Pbig hf₁_disj
  have hf₂_bdry : ∀ q ∈ parabLensBdry2D, f₂ q = B.Φ_col i (WithLp.toLp 2 ![(0 : ℝ), q 0, q 1, 0]) :=
    fun q hq => (hf₂_bdry_eq q hq).trans (hf₁_bdry q hq)
  -- Sub-step 3: Normal radial pushout in `F_tube l` clearing `T_out l`
  let F_tube : Euc4 → M := sub24NeckTubeMap Qv l (env.r_W l) (env.a_band l)
  let A_dom : Set (Euc 2) := sub24NeckAOut Qv dp env.δ_box l
  have hAdom_cpt : IsCompact A_dom :=
    sub24Neck_isCompact_AOut Qv dp (fun k => cliffR0_pos.trans (env.hrgt k)) env.h2δ_le env.hδ0 l
  obtain ⟨UF, hUF_open, hUF_sub, hF_cd, hF_bij⟩ :=
    sub24Neck_tubeMap_regular_open Qv l (env.hrW_pos l) (env.hrW_le1 l)
      (by linarith [(env.ha_bounds l).1]) (env.ha_bounds l).2.2
  have hF_cont : Continuous F_tube :=
    W.contMDiff_extMap.continuous.comp
      ((contDiff_affDisc4DInv 0 2).continuous.comp
        ((contDiff_thinNormalMap4D (by linarith [(env.ha_bounds l).1]) (by linarith [(env.ha_bounds l).2.2])).continuous.comp
          (contDiff_affDisc4D 0 2).continuous))
  have hf₂_img_cl : IsClosed (f₂ '' parabLens2D) := (isCompact_parabLens2D.image_of_continuousOn hf₂_cont).isClosed
  let K_1 : Set Euc4 := euc2ProdToEuc4 '' (Metric.sphere (0 : Euc 2) 1 ×ˢ ClosedD2)
  have hK1_cpt : IsCompact K_1 :=
    ((isCompact_sphere (0 : Euc 2) 1).prod (isCompact_closedBall (0 : Euc 2) 1)).image euc2ProdToEuc4CLM.continuous
  obtain ⟨r₁, hr₁0, hr₁_sub⟩ := hK1_cpt.exists_thickening_subset_open (hf₂_img_cl.isOpen_compl.preimage hF_cont)
    (by
      rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩
      have hMem := sub24Neck_tubeMap_norm_one_in_baseObs Qv l (env.hrW_pos l) (env.hrW_le1 l)
        (mem_sphere_zero_iff_norm.mp hu) hv
      exact Set.disjoint_left.mp hf₂_disj.symm (Or.inl (Or.inl (Or.inl (Or.inl hMem)))))
  let η_out : ℝ := min (1 / 8) (r₁ / 4)
  have hηout0 : 0 < η_out := lt_min (by norm_num) (by positivity)
  have hηout_le : η_out ≤ 1 / 8 := min_le_left _ _
  have h2η_lt_r1 : 2 * η_out < r₁ := by have : η_out ≤ r₁ / 4 := min_le_right _ _; linarith
  have hAvoid_outer : ∀ {u v : Euc 2}, u ∈ ClosedD2 → 1 - 2 * η_out ≤ ‖u‖ → v ∈ ClosedD2 →
      F_tube (euc2ProdToEuc4 (u, v)) ∉ f₂ '' parabLens2D := by
    intro u v hu hge hv
    have hu_pos : 0 < ‖u‖ := by linarith
    let u' : Euc 2 := ‖u‖⁻¹ • u
    have hu'1 : ‖u'‖ = 1 := by
      dsimp only [u']; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hu_pos.le), inv_mul_cancel₀ hu_pos.ne']
    have hdu : dist u u' = 1 - ‖u‖ := by
      rw [dist_comm, dist_eq_norm, show u' - u = (‖u‖⁻¹ - 1) • u by dsimp only [u']; rw [sub_smul, one_smul],
        norm_smul, Real.norm_of_nonneg (by linarith [(one_le_inv₀ hu_pos).mpr (mem_closedBall_zero_iff.mp hu)]),
        show (‖u‖⁻¹ - 1) * ‖u‖ = 1 - ‖u‖ by rw [sub_mul, inv_mul_cancel₀ hu_pos.ne', one_mul]]
    have hTh : euc2ProdToEuc4 (u, v) ∈ Metric.thickening r₁ K_1 :=
      Metric.mem_thickening_iff.mpr ⟨euc2ProdToEuc4 (u', v), ⟨(u', v), ⟨mem_sphere_zero_iff_norm.mpr hu'1, hv⟩, rfl⟩,
        (s24c_euc2Prod_dist_le u v u' v).trans_lt (by rw [dist_self, add_zero, hdu]; linarith)⟩
    exact hr₁_sub hTh
  let r54 : ℝ := Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * env.δ_box l) / env.r_ext l
  have hr54_le1 : r54 ≤ 1 := by
    have hsq : Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * env.δ_box l) ≤ env.r_ext l := by
      rw [← Real.sqrt_sq hr0_l.le]; exact Real.sqrt_le_sqrt (by linarith [env.h2δ_le l, env.hδ0 l])
    exact (div_le_one hr0_l).mpr hsq
  have hr34_le_r54 : Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * env.δ_box l) / env.r_ext l ≤ r54 :=
    div_le_div_of_nonneg_right (Real.sqrt_le_sqrt (by linarith [env.hδ0 l])) hr0_l.le
  let DpOpen : Set (Euc 2) := ⋃ p : Sub24NeckDpSet Qv,
    (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 (R_old p - dp.r_p p / 4) else ∅) ∪
    (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 (R_old p - dp.r_p p / 4) else ∅)
  let DpClosed : Set (Euc 2) := ⋃ p : Sub24NeckDpSet Qv,
    (if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 (R_old p - dp.r_p p / 4) else ∅) ∪
    (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 (R_old p - dp.r_p p / 4) else ∅)
  have hDpOpen_open : IsOpen DpOpen := isOpen_iUnion fun p =>
    IsOpen.union (by split_ifs <;> simp [Metric.isOpen_ball]) (by split_ifs <;> simp [Metric.isOpen_ball])
  have hDpClosed_cl : IsClosed DpClosed := by
    let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
    let S_inc : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
    have hSinc_fin : S_inc.Finite := by
      refine (dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range W.core.continuous)).subset fun p hp =>
        ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
          mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
      rcases hp with h | h
      · exact ⟨dp.x₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₁ p⟩
      · exact ⟨dp.y₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₂ p⟩
    have hEq : DpClosed = ⋃ p ∈ S_inc,
        (if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 (R_old p - dp.r_p p / 4) else ∅) ∪
        (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 (R_old p - dp.r_p p / 4) else ∅) := by
      ext u; simp only [DpClosed, Set.mem_iUnion]; constructor
      · rintro ⟨p, h1 | h2⟩
        · by_cases hk : dp.k₁ p = l
          · exact ⟨p, Or.inl hk, Or.inl h1⟩
          · simp [hk] at h1
        · by_cases hl : dp.l₁ p = l
          · exact ⟨p, Or.inr hl, Or.inr h2⟩
          · simp [hl] at h2
      · rintro ⟨p, _, hp⟩; exact ⟨p, hp⟩
    rw [hEq]
    exact hSinc_fin.isClosed_biUnion fun p _ =>
      IsClosed.union (by split_ifs <;> simp [Metric.isClosed_closedBall]) (by split_ifs <;> simp [Metric.isClosed_closedBall])
  let A_push : Set (Euc 2) := A_dom ∩ Metric.closedBall (0 : Euc 2) (1 - η_out) ∩
    ((env.D_ext l).φ '' Metric.ball (0 : Euc 2) r54)ᶜ ∩ DpOpenᶜ
  have hApush_cpt : IsCompact A_push :=
    ((hAdom_cpt.inter_right isClosed_closedBall).inter_right
      (sub24Neck_isOpen_disc_ball (env.D_ext l) (hr54_le1.trans (by norm_num))).isClosed_compl).inter_right
        hDpOpen_open.isClosed_compl
  let U_int : Set (Euc 2) := Metric.ball (0 : Euc 2) (1 - η_out) ∩
    ((env.D_ext l).φ '' Metric.closedBall (0 : Euc 2) r54)ᶜ ∩ DpClosedᶜ
  have hUint_open : IsOpen U_int := by
    have hCpt : IsCompact ((env.D_ext l).φ '' Metric.closedBall (0 : Euc 2) r54) :=
      (isCompact_closedBall (0 : Euc 2) r54).image_of_continuousOn
        ((env.D_ext l).cd_φ.continuousOn.mono (Metric.closedBall_subset_ball (hr54_le1.trans_lt (by norm_num))))
    exact (Metric.isOpen_ball.inter hCpt.isClosed.isOpen_compl).inter hDpClosed_cl.isOpen_compl
  have hUint_sub : U_int ⊆ A_push := by
    rintro u ⟨⟨huB, huNotD⟩, huNotDp⟩
    have hu1 : u ∈ ClosedD2 := mem_closedBall_zero_iff.mpr (by linarith [mem_ball_zero_iff.mp huB])
    have huNotD_b : u ∉ (env.D_ext l).φ '' Metric.ball (0 : Euc 2) r54 := fun h =>
      huNotD (Set.image_mono Metric.ball_subset_closedBall h)
    have huNotD_34 : u ∉ (env.D_ext l).φ '' Metric.ball (0 : Euc 2)
        (Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * env.δ_box l) / env.r_ext l) := fun h =>
      huNotD_b (Set.image_mono (Metric.ball_subset_ball hr34_le_r54) h)
    have huNotDp_o : u ∉ DpOpen := fun h => huNotDp (by
      rcases Set.mem_iUnion.mp h with ⟨p, h1 | h2⟩
      · refine Set.mem_iUnion.mpr ⟨p, Or.inl ?_⟩
        split_ifs at h1 ⊢; exact Metric.ball_subset_closedBall h1; exact h1
      · refine Set.mem_iUnion.mpr ⟨p, Or.inr ?_⟩
        split_ifs at h2 ⊢; exact Metric.ball_subset_closedBall h2; exact h2)
    have huA : u ∈ A_dom := by
      refine ⟨hu1, ?_⟩
      rintro (hDp78 | hD34)
      · rcases Set.mem_iUnion.mp hDp78 with ⟨p, h1 | h2⟩
        · by_cases hk : dp.k₁ p = l
          · simp only [hk, ↓reduceIte] at h1
            have hle : (7 / 8 : ℝ) * dp.r_p p ≤ R_old p - dp.r_p p / 4 := by
              rcases hRold_inc p (Or.inl hk) with h | h <;> linarith [dp.hrp_pos p]
            exact huNotDp (Set.mem_iUnion.mpr ⟨p, Or.inl (by simp only [hk, ↓reduceIte]; exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hle h1))⟩)
          · simp [hk] at h1
        · by_cases hl : dp.l₁ p = l
          · simp only [hl, ↓reduceIte] at h2
            have hle : (7 / 8 : ℝ) * dp.r_p p ≤ R_old p - dp.r_p p / 4 := by
              rcases hRold_inc p (Or.inr hl) with h | h <;> linarith [dp.hrp_pos p]
            exact huNotDp (Set.mem_iUnion.mpr ⟨p, Or.inr (by simp only [hl, ↓reduceIte]; exact Metric.ball_subset_closedBall (Metric.ball_subset_ball hle h2))⟩)
          · simp [hl] at h2
      · exact huNotD_34 hD34
    exact ⟨⟨⟨huA, Metric.ball_subset_closedBall huB⟩, huNotD_b⟩, huNotDp_o⟩
  have hBuf_miss : ∀ {u v : Euc 2}, u ∈ A_dom → u ∉ U_int → v ∈ ClosedD2 →
      F_tube (euc2ProdToEuc4 (u, v)) ∉ f₂ '' parabLens2D := by
    intro u v huA huNotU hv
    by_cases h1 : u ∈ Metric.ball (0 : Euc 2) (1 - η_out)
    · by_cases h2 : u ∈ (env.D_ext l).φ '' Metric.closedBall (0 : Euc 2) r54
      · have hMem := env.hPolar_buf_in l u huA h2 v hv
        rcases hMem with ⟨z, hzO, hzEq⟩
        exact Set.disjoint_left.mp hf₂_disj.symm (Or.inr ⟨z, sub24NeckPolarBoxOpen_sub_closed hzO, hzEq⟩)
      · have h3 : u ∈ DpClosed := by by_contra hn; exact huNotU ⟨⟨h1, h2⟩, hn⟩
        rcases Set.mem_iUnion.mp h3 with ⟨p, hp1 | hp2⟩
        · by_cases hk : dp.k₁ p = l
          · simp only [hk, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm] at hp1
            rcases env.hDp_buf_in l p (R_old p) (hRold_inc p (Or.inl hk)) u huA (Or.inl ⟨hk, hp1⟩) v hv with
              ⟨z, ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩, hzEq⟩
            exact Set.disjoint_left.mp hf₂_disj.symm (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨p, z, ⟨(w₁, w₂), ⟨Metric.ball_subset_closedBall hw₁, Metric.ball_subset_closedBall hw₂⟩, rfl⟩, hzEq⟩)))))
          · simp [hk] at hp1
        · by_cases hl : dp.l₁ p = l
          · simp only [hl, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm] at hp2
            rcases env.hDp_buf_in l p (R_old p) (hRold_inc p (Or.inr hl)) u huA (Or.inr ⟨hl, hp2⟩) v hv with
              ⟨z, ⟨⟨w₁, w₂⟩, ⟨hw₁, hw₂⟩, rfl⟩, hzEq⟩
            exact Set.disjoint_left.mp hf₂_disj.symm (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr
              ⟨p, z, ⟨(w₁, w₂), ⟨Metric.ball_subset_closedBall hw₁, Metric.ball_subset_closedBall hw₂⟩, rfl⟩, hzEq⟩)))))
          · simp [hl] at hp2
    · have hge : 1 - η_out ≤ ‖u‖ := le_of_not_gt (mt mem_ball_zero_iff.mpr h1)
      exact hAvoid_outer (huA.1) (by linarith) hv
  let P_box : Set M := sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + env.δ_box l) (env.θ_box l)
  have hPbox_cl : IsClosed P_box :=
    (sub24Neck_isCompact_polarBoxAt Qv l (by nlinarith [cliffR0_pos, env.hδ0 l])
      (by nlinarith [env.h2δ_le l, env.hδ0 l, env.hrle l]) (by linarith [env.h2θ_lt l, env.hθ0 l])).isClosed
  have hPush_avoid : Disjoint (F_tube '' (euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2))) (K_cur_new ∪ P_box) := by
    rw [Set.disjoint_left]
    rintro _ ⟨_, ⟨⟨u, v⟩, ⟨⟨⟨⟨huA, huLe⟩, huNotD⟩, huNotDp⟩, hv⟩, rfl⟩, rfl⟩ (((hB | hDp) | hO) | hP)
    · exact env.hTout_disj_baseObs_lt1 l u huA (by linarith [mem_closedBall_zero_iff.mp huLe]) v hv hB
    · rcases Set.mem_iUnion.mp hDp with ⟨p, hp⟩
      by_cases hInc : dp.k₁ p = l ∨ dp.l₁ p = l
      · have hRnew_eq : R_new p = R_old p - dp.r_p p / 2 := if_pos hInc
        rw [hRnew_eq] at hp
        refine env.hDp_buf_out l p (R_old p) (hRold_inc p hInc) u huA (fun hk => ?_) (fun hl => ?_) v hv hp
        · by_contra hlt
          exact huNotDp (Set.mem_iUnion.mpr ⟨p, Or.inl (by simp only [hk, ↓reduceIte, Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hlt)⟩)
        · by_contra hlt
          exact huNotDp (Set.mem_iUnion.mpr ⟨p, Or.inr (by simp only [hl, ↓reduceIte, Metric.mem_ball, dist_eq_norm]; exact lt_of_not_ge hlt)⟩)
      · rcases not_or.mp hInc with ⟨hnk, hnl⟩
        exact Set.disjoint_left.mp (env.hTout_disj_forDp l p hnk hnl)
          ⟨_, ⟨(u, v), ⟨huA, hv⟩, rfl⟩, rfl⟩
          (dp.dpBox_mono p ((hRnew_le_old p).trans ((hRold_le2 p).trans (by linarith [dp.hrp_pos p]))) hp)
    · exact Set.disjoint_left.mp hKother_Tout hO ⟨_, ⟨(u, v), ⟨huA, hv⟩, rfl⟩, rfl⟩
    · exact env.hPolar_buf_out l u huA huNotD v hv (Or.inl hP)
  have hf₂_bdry_miss : Disjoint (f₂ '' parabLensBdry2D) (F_tube '' (euc2ProdToEuc4 '' (A_push ×ˢ ClosedD2))) := by
    rw [Set.disjoint_left]; rintro _ ⟨q, hq, rfl⟩ ⟨_, ⟨⟨u, v⟩, ⟨⟨⟨⟨huA, _⟩, _⟩, _⟩, hv⟩, rfl⟩, hEq⟩
    rw [hf₂_bdry q hq] at hEq
    exact Set.disjoint_left.mp (env.hTout_disj_Z l) ⟨_, ⟨(u, v), ⟨huA, hv⟩, rfl⟩, hEq⟩
      (hCar_sub_Zbase (sub24Neck_collar_bdry_sub_carrierUnion B i ⟨_, ⟨rfl, rfl, hq.1, hq.2⟩, rfl⟩))
  have hf₂_zero_miss : Disjoint (f₂ '' parabLens2D) (F_tube '' (euc2ProdToEuc4 '' (A_push ×ˢ ({(0 : Euc 2)} : Set (Euc 2))))) := by
    rw [Set.disjoint_left]; rintro _ hfMem ⟨_, ⟨⟨u, _⟩, ⟨⟨⟨⟨huA, _⟩, _⟩, _⟩, rfl⟩, rfl⟩, hEq⟩
    have hCore : F_tube (euc2ProdToEuc4 (u, 0)) = W.core ⟨u, huA.1⟩ := by
      change W.extMap (preparedThinMap (env.r_W l) (env.a_band l) (euc2ProdToEuc4 (u, 0))) = _
      rw [preparedThinMap_product_eq_v3, smul_zero]; exact discCoreMap4D_eq_core W ⟨u, huA.1⟩
    exact Set.disjoint_left.mp hf₂_disj hfMem (Or.inl (Or.inr ⟨⟨u, huA.1⟩, hCore.symm.trans hEq⟩))
  have hf₂_front_miss : Disjoint (f₂ '' parabLens2D) (F_tube '' (euc2ProdToEuc4 '' (frontier A_push ×ˢ ClosedD2))) := by
    rw [Set.disjoint_left]; rintro _ hfMem ⟨_, ⟨⟨u, v⟩, ⟨huF, hv⟩, rfl⟩, hEq⟩
    rw [hApush_cpt.isClosed.frontier_eq] at huF
    have huNotU : u ∉ U_int := fun hU => huF.2 (interior_maximal hUint_sub hUint_open hU)
    exact hBuf_miss huF.1.1.1.1 huNotU hv (hEq.symm ▸ hfMem)
  have hf₂_off_miss : Disjoint (f₂ '' parabLens2D) (F_tube '' (euc2ProdToEuc4 '' ((A_dom \ A_push) ×ˢ ClosedD2))) := by
    rw [Set.disjoint_left]; rintro _ hfMem ⟨_, ⟨⟨u, v⟩, ⟨⟨huA, huNotP⟩, hv⟩, rfl⟩, hEq⟩
    exact hBuf_miss huA (fun hU => huNotP (hUint_sub hU)) hv (hEq.symm ▸ hfMem)
  obtain ⟨f₃, hf₃_cont, hf₃_bdry_eq, hf₃_disj, hf₃_shell⟩ :=
    sub24Neck_normal_radial_pushout_tube hUF_open hF_cd hF_bij hAdom_cpt hApush_cpt
      (fun _ h => h.1.1.1) (by rintro _ ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩; exact hUF_sub ⟨(u, v), ⟨hu.1, hv⟩, rfl⟩)
      (env.hTube_inj l) (hKnew_cl.union hPbox_cl) hU25_open hPush_avoid
      (by rintro _ ⟨_, ⟨⟨u, v⟩, ⟨hu, hv⟩, rfl⟩, rfl⟩; exact hWhit_shell (env.tout_sub_whitney l ⟨_, ⟨(u, v), ⟨hu.1.1.1, hv⟩, rfl⟩, rfl⟩))
      hf₂_cont (hf₂_disj.mono_right (fun _ h => by
        rcases h with hK | hP
        · exact Or.inl (Or.inl (hKnew_sub_old hK))
        · rcases hP with ⟨z, hz, rfl⟩
          exact Or.inr ⟨z, ⟨hz.1, by linarith [hz.2.1, env.hδ0 l], by linarith [hz.2.2, env.hθ0 l]⟩, rfl⟩))
      hf₂_shell hf₂_bdry_miss hf₂_zero_miss hf₂_front_miss hf₂_off_miss
  refine ⟨f₃, hf₃_cont, fun q hq => (hf₃_bdry_eq q hq).trans (hf₂_bdry q hq), ?_,
    fun q hq => hf₃_shell ⟨q, hq, rfl⟩⟩
  refine hf₃_disj.mono_right ?_
  rintro y (hK | (hP | hT))
  · exact Or.inl (Or.inl hK)
  · exact Or.inl (Or.inr hP)
  · exact Or.inr hT

end SingleLabelClear

#print axioms sub24Neck_clear_one_label

end Poincare4DModern.Core
