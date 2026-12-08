import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B3_EnvelopeDef4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03B4: Per-Label Thinning & Buffer Radii
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B4_OneLabelBufs4D`)

Modular per-label thinning-radius builders used by `03B5_BuildEnvelope4D`:
1. `sub24Neck_oneLabel_obsRadius` (static obstacles + foreign `K_cb` thickening),
2. `sub24Neck_oneLabel_polarBufs` (polar-box entry/exit buffer radii),
3. `sub24Neck_oneLabel_dpBufs` (double-point 4-box entry/exit buffer radii),
4. `sub24Neck_oneLabel_trapRadius` (inner-complement trapping radius `ρ_t0`).

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section OneLabelBufs

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- Compactness of `sub24NeckPolarBoxAt Qv k ρ θ` for `0 ≤ ρ ≤ (1/4)^2`, `θ < π/4`. -/
lemma sub24Neck_isCompact_polarBoxAt
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (k : Qv.Q.S.κ) {ρ θ : ℝ}
    (hρ0 : 0 ≤ ρ) (hρ14 : ρ ≤ (1 / 4 : ℝ) ^ 2) (hθ : θ < Real.pi / 4) :
    IsCompact (sub24NeckPolarBoxAt Qv k ρ θ) :=
  (isCompact_sub24NeckPolarBox hρ0 hρ14 hθ).image_of_continuousOn
    (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart k).scale_four.le).mono
      ((sub24NeckPolarBox_sub_ball2 hρ0 hρ14).trans
        (Metric.ball_subset_ball (by norm_num)) |>.trans Metric.ball_subset_closedBall))

private lemma sub24Neck_quarterPt_posQuad {r_eff : ℝ} {w : Euc 2}
    (hr0 : 0 < r_eff) (hrle : r_eff ≤ 9 / 64) (hw1 : ‖w‖ ≤ 1) :
    sub24NeckQuarterPt r_eff w ∈ sub24NeckPosQuad := by
  have hw0 := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 0).trans hw1)).1
  have hw1' := (abs_le.mp ((Real.norm_eq_abs _ ▸ PiLp.norm_apply_le w 1).trans hw1)).1
  exact ⟨by simp only [sub24NeckQuarterPt, Matrix.cons_val_zero]; nlinarith,
    by simp only [sub24NeckQuarterPt, Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]; nlinarith⟩

/-- Step 1: Uniform thinning radius `ρ_obs` on `A_lo := A_out l ∩ closedBall 0 (a_band l)` avoiding
all static/foreign obstacles and staying inside `thickening (d_kb / 3) (K_cb l)`. -/
lemma sub24Neck_oneLabel_obsRadius
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P) (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (hrgt : ∀ k, cliffR0 < r_ext k) (hrle : ∀ k, r_ext k ≤ 9 / 64)
    (hParam : ∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney k) ((D_ext k).φ u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (sub24NeckQuarterPt (r_ext k) u))
    (hOwn : ∀ k, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext k ^ 2 →
      (Qv.Q.S.whitney k).core x = (Qv.Q.cornerChart k).chart.scaledEmbed z → x.1 ∈ (D_ext k).disc)
    (hFor : ∀ k m : Qv.Q.S.κ, m ≠ k → ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2,
      cliffRhoSq z ≤ r_ext k ^ 2 →
      (Qv.Q.S.whitney m).core x ≠ (Qv.Q.cornerChart k).chart.scaledEmbed z)
    (hZb_cl : IsClosed Z_base)
    (hZb_whit : ∀ k, Disjoint (Set.range (Qv.Q.S.whitney k).core) Z_base)
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box θ_box a_band : Qv.Q.S.κ → ℝ}
    (hδ0 : ∀ k, 0 < δ_box k) (h2δ_le : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ r_ext k ^ 2)
    (h2θ_lt : ∀ k, 2 * θ_box k < Real.pi / 4)
    (hPbig_img : ∀ k, sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k) ⊆
      (Qv.Q.cornerChart k).chart.imgBall)
    (hPbig_disjForW : ∀ k m, m ≠ k → Disjoint
      (sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k))
      (Set.range (Qv.Q.S.whitney m).core))
    (ha_lt : ∀ k, a_band k < 1 / 2)
    {K_cb : Qv.Q.S.κ → Set M}
    (hKcb_cpt : ∀ k, IsCompact (K_cb k)) (hKcb_lf : LocallyFinite K_cb)
    (hKcb_pw : Pairwise fun k m => Disjoint (K_cb k) (K_cb m))
    (hCore_in_Kcb : ∀ l u, u ∈ sub24NeckAOut Qv dp δ_box l → discCoreMap4D (Qv.Q.S.whitney l) u ∈ K_cb l)
    (hCore_no_dp : ∀ l u (hu : u ∈ sub24NeckAOut Qv dp δ_box l),
      ∀ m (v : ClosedD2), (l, ⟨u, hu.1⟩) ≠ (m, v) →
        (Qv.Q.S.whitney l).core ⟨u, hu.1⟩ ≠ (Qv.Q.S.whitney m).core v)
    (l : Qv.Q.S.κ) :
    ∃ (d_kb ρ_obs : ℝ), 0 < d_kb ∧ 0 < ρ_obs ∧ ρ_obs ≤ 1 ∧
      (∀ k, k ≠ l → ∀ y ∈ K_cb l, ∀ z ∈ K_cb k, d_kb ≤ dist y z) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_obs →
        ∀ u ∈ sub24NeckAOut Qv dp δ_box l ∩ Metric.closedBall (0 : Euc 2) (a_band l),
          ∀ v ∈ ClosedD2,
            let y := (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, ρ • v))
            y ∉ Z_base ∧
            (∀ k, k ≠ l → y ∉ Set.range (Qv.Q.S.whitney k).core) ∧
            (∀ k, k ≠ l → y ∉ sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) ∧
            (∀ p, dp.k₁ p ≠ l → dp.l₁ p ≠ l → y ∉ dp.dpBox p (3 * dp.r_p p)) ∧
            y ∉ stage3WhitneyObstacle P Qv.Q.S.F' ∧
            (∀ k, y ∉ (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∧
            (∀ k, y ∉ Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
              Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ∧
            (∀ k, y ∉ SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∧
            y ∉ sub24NeckNarrowShellUnion Qv ∧
            y ∈ Metric.thickening (d_kb / 3) (K_cb l)) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  have hr0 : ∀ k, 0 < r_ext k := fun k => cliffR0_pos.trans (hrgt k)
  have h2δ_14 : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ (1 / 4 : ℝ) ^ 2 := fun k =>
    (h2δ_le k).trans (by nlinarith [hrle k, hr0 k])
  let W := Qv.Q.S.whitney l
  let A_out := sub24NeckAOut Qv dp δ_box l
  let A_lo := A_out ∩ Metric.closedBall (0 : Euc 2) (a_band l)
  have hAlo_cpt : IsCompact A_lo :=
    (sub24Neck_isCompact_AOut Qv dp hr0 h2δ_le hδ0 l).inter_right isClosed_closedBall
  let ForKcb : Set M := ⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), K_cb k
  have hForKcb_cl : IsClosed ForKcb := by
    refine (hKcb_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hy'
    · exact isClosed_iUnion_of_finite fun _ => (hKcb_cpt k).isClosed
  obtain ⟨d_kb, hdkb0, hdkb⟩ := (hKcb_cpt l).exists_thickening_subset_open hForKcb_cl.isOpen_compl
    fun y hy hF => by
      rcases Set.mem_iUnion.mp hF with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨hkl, hyk⟩
      exact Set.disjoint_left.mp (hKcb_pw (Ne.symm hkl)) hy hyk
  have hForW_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) := by
    refine (Qv.Q.S.whitney_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact (Qv.Q.S.whitney k).range_core_subset hy'
    · exact isClosed_iUnion_of_finite fun _ => (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed
  have hForPbig_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l),
      sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) := by
    refine (hFull.cornerChart_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hPbig_img k hy'
    · exact isClosed_iUnion_of_finite fun _ =>
        (sub24Neck_isCompact_polarBoxAt Qv k (by nlinarith [hδ0 k, sq_nonneg cliffR0]) (h2δ_14 k) (h2θ_lt k)).isClosed
  have hForDp_cl : IsClosed (⋃ p : Sub24NeckDpSet Qv, ⋃ (_ : dp.k₁ p ≠ l ∧ dp.l₁ p ≠ l),
      dp.dpBox p (3 * dp.r_p p)) := by
    refine (dp.hBox_lf.subset fun p => ?_).isClosed_iUnion fun p => ?_
    · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hy'
    · exact isClosed_iUnion_of_finite fun _ => (dp.isCompact_dpBox p le_rfl).isClosed
  have hColU_cl : IsClosed (⋃ k : Qv.Q.S.κ, (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) :=
    (Qv.Q.S.outerCollar_lf.subset fun k => Set.image_subset_range _ _).isClosed_iUnion fun k =>
      (isCompact_outerCollarClosedHalf.image (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hBdyU_cl : IsClosed (⋃ k : Qv.Q.S.κ,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := by
    refine (Qv.Q.transverse_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y (hA | hB)
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ hA))
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ hB))
    · exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).isEmbedding.continuous).isClosed.union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed
  have hNSU_cl : IsClosed (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  let Z_lo : Set M :=
    Z_base ∪ (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) ∪
    (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), sub24NeckPolarBoxAt Qv k (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) ∪
    (⋃ p : Sub24NeckDpSet Qv, ⋃ (_ : dp.k₁ p ≠ l ∧ dp.l₁ p ≠ l), dp.dpBox p (3 * dp.r_p p)) ∪
    stage3WhitneyObstacle P Qv.Q.S.F' ∪
    (⋃ k : Qv.Q.S.κ, (Qv.Q.S.outerCollar k).collarMap '' outerCollarClosedHalf) ∪
    (⋃ k : Qv.Q.S.κ, Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ∪
    (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪ sub24NeckNarrowShellUnion Qv
  have hZlo_cl : IsClosed Z_lo :=
    (((((((hZb_cl.union hForW_cl).union hForPbig_cl).union hForDp_cl).union
      Qv.Q.S.isClosed_obstacleW).union hColU_cl).union hBdyU_cl).union hNSU_cl).union
      (sub24Neck_narrowShellUnion_isClosed Qv hFull.cornerChart_lf)
  have hTh_open : IsOpen (Metric.thickening (d_kb / 3) (K_cb l)) := Metric.isOpen_thickening
  obtain ⟨ρ_obs, hρobs0, hρobs1, hObs_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hAlo_cpt
    (hZlo_cl.isOpen_compl.inter hTh_open) fun u ⟨huA, huLe⟩ => by
      have hu1 : u ∈ ClosedD2 := huA.1
      have hu_lt1 : ‖u‖ < 1 := (mem_closedBall_zero_iff.mp huLe).trans_lt (by linarith [ha_lt l])
      refine ⟨?_, Metric.self_subset_thickening (by linarith) (K_cb l) (hCore_in_Kcb l u huA)⟩
      rw [Set.mem_compl_iff, discCoreMap4D_eq_core W ⟨u, hu1⟩]
      rintro ((((((((hZ | hFW) | hFP) | hFD) | hObs) | hCol) | hBdy) | hNS) | hNar)
      · exact Set.disjoint_left.mp (hZb_whit l) ⟨⟨u, hu1⟩, rfl⟩ hZ
      · rcases Set.mem_iUnion.mp hFW with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨hkl, v, hvEq⟩
        exact hCore_no_dp l u huA k v (fun h => hkl (congrArg Prod.fst h).symm) hvEq.symm
      · rcases Set.mem_iUnion.mp hFP with ⟨k, hk⟩; rcases Set.mem_iUnion.mp hk with ⟨hkl, hPk⟩
        exact Set.disjoint_left.mp (hPbig_disjForW k l hkl.symm) hPk ⟨⟨u, hu1⟩, rfl⟩
      · rcases Set.mem_iUnion.mp hFD with ⟨p, hp⟩; rcases Set.mem_iUnion.mp hp with ⟨⟨hk, hl⟩, hDp⟩
        exact Set.disjoint_left.mp (dp.hBox_disj_foreignWhit p l hk.symm hl.symm) hDp ⟨⟨u, hu1⟩, rfl⟩
      · exact Set.disjoint_left.mp W.disjoint_K (W.range_core_subset ⟨⟨u, hu1⟩, rfl⟩) hObs
      · rcases Set.mem_iUnion.mp hCol with ⟨k, q, hqH, hqEq⟩
        by_cases hkl : k = l
        · subst hkl; exact Qv.Q.central_core_clear k ⟨u, hu1⟩ hu_lt1 ⟨q, hqH, hqEq⟩
        · exact Set.disjoint_left.mp (Qv.Q.foreign_core_clear l k (Ne.symm hkl)) ⟨⟨u, hu1⟩, rfl⟩ ⟨q, hqEq⟩
      · rcases Set.mem_iUnion.mp hBdy with ⟨k, ⟨a, haEq⟩ | ⟨b, hbEq⟩⟩
        · exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capAIdx Qv k))
            ⟨a.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capAIdx Qv k)).disc.agrees_boundary a]; exact haEq⟩
            (Set.mem_iUnion.mpr ⟨l, ⟨u, hu1⟩, rfl⟩)
        · exact Set.disjoint_left.mp (Qv.Q.final_cap_whitney_clear k (extra05_capBIdx Qv k))
            ⟨b.1, by rw [← Qv.capSmooth_eq, (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.agrees_boundary b]; exact hbEq⟩
            (Set.mem_iUnion.mpr ⟨l, ⟨u, hu1⟩, rfl⟩)
      · have hclr := (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).2
        by_cases hq : W.core ⟨u, hu1⟩ = Qv.Q.q l
        · have hq0 : Qv.Q.q l = (Qv.Q.cornerChart l).chart.scaledEmbed (sub24NeckQuarterPt (r_ext l) 0) := by
            have h2 : sub24NeckQuarterPt (r_ext l) 0 = DiffTop.cliffordParam 1 (0, 0) := by
              ext i; fin_cases i <;> simp [sub24NeckQuarterPt, DiffTop.cliffordParam]
            rw [h2]; exact (Qv.Q.body_transverse l).choose_spec.2.1
          have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) (by simp : ‖(0 : Euc 2)‖ ≤ 2)
          rcases hOwn l ⟨u, hu1⟩ _ (Metric.ball_subset_closedBall hqp.2.1)
            (by rw [hqp.2.2]; simp [sq_nonneg]) (hq.trans hq0) with ⟨w, hw, rfl⟩
          have hwEq := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num)
              (sub24NeckQuarterPt_props (hr0 l) (hrle l) ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))).2.1))
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1))
            ((hParam l w hw).symm.trans ((discCoreMap4D_eq_core _ ⟨(D_ext l).φ w, hu1⟩).trans (hq.trans hq0)))
          have hw0 : w = 0 := by
            ext i; fin_cases i
            · have h0 := congrArg (fun z : Euc4 => z 0) hwEq
              dsimp only [sub24NeckQuarterPt] at h0; simp only [Matrix.cons_val_zero] at h0
              exact mul_left_cancel₀ (hr0 l).ne' (by simpa using add_left_cancel h0)
            · have h2 := congrArg (fun z : Euc4 => z 2) hwEq
              dsimp only [sub24NeckQuarterPt] at h2; simp only [Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons] at h2
              exact mul_left_cancel₀ (hr0 l).ne' (by simpa using add_left_cancel h2)
          exact huA.2 (Or.inr ⟨w, by rw [hw0, mem_ball_zero_iff, norm_zero]; exact div_pos (Real.sqrt_pos.mpr (by nlinarith [hδ0 l, sq_nonneg cliffR0])) (hr0 l), rfl⟩)
        · exact hclr l ⟨u, hu1⟩ hq hNS
      · rcases Set.mem_iUnion.mp hNar with ⟨k, z, hzN, hzEq⟩
        have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 := Metric.ball_subset_closedBall (sub24NeckNarrowModelShell_sub_ball2 hzN)
        have hrho_k : cliffRhoSq z ≤ r_ext k ^ 2 := hzN.1.1.trans (by nlinarith [cliffR0_pos, hrgt k])
        by_cases hkl : k = l
        · subst hkl
          rcases hOwn k ⟨u, hu1⟩ z hz2 hrho_k hzEq.symm with ⟨w, hw, rfl⟩
          have hqp := sub24NeckQuarterPt_props (hr0 k) (hrle k) ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))
          have hzw := (Qv.Q.cornerChart k).chart.scaledEmbed_injOn (Qv.Q.cornerChart k).scale_four.le
            (Metric.closedBall_subset_closedBall (by norm_num) hz2)
            (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1))
            (hzEq.trans ((discCoreMap4D_eq_core _ _).symm.trans (hParam k w hw)))
          have hwn : ‖w‖ < Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box k) / r_ext k := by
            have hsq : r_ext k ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 := by rw [← hqp.2.2, ← hzw]; exact hzN.1.1
            rw [lt_div_iff₀ (hr0 k)]
            exact (Real.lt_sqrt (mul_nonneg (norm_nonneg _) (hr0 k).le)).mpr (by nlinarith [hδ0 k])
          exact huA.2 (Or.inr ⟨w, mem_ball_zero_iff.mpr hwn, rfl⟩)
        · exact hFor k l (Ne.symm hkl) ⟨u, hu1⟩ z hz2 hrho_k hzEq.symm
  refine ⟨d_kb, ρ_obs, hdkb0, hρobs0, hρobs1, fun k hkl y hy z hz => ?_, fun ρ hρ0 hρle u hu v hv => ?_⟩
  · by_contra hlt; push Not at hlt
    exact hdkb (Metric.mem_thickening_iff.mpr ⟨y, hy, by rwa [dist_comm]⟩) (Set.mem_iUnion₂.mpr ⟨k, hkl, hz⟩)
  · have h := hObs_ok ρ hρ0 hρle u hu v hv
    refine ⟨fun hZ => h.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl hZ)))))))),
      fun k hkl hW => h.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hW⟩))))))))),
      fun k hkl hP => h.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨k, hkl, hP⟩)))))))),
      fun p hk hl hD => h.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion₂.mpr ⟨p, ⟨hk, hl⟩, hD⟩))))))),
      fun hK => h.1 (Or.inl (Or.inl (Or.inl (Or.inl (Or.inr hK))))),
      fun k hC => h.1 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hC⟩))))),
      fun k hB => h.1 (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hB⟩)))),
      fun k hN => h.1 (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hN⟩))),
      fun hNar => h.1 (Or.inr hNar), h.2⟩

/-- Step 2: Polar-box entry/exit buffer radii `ρ_pA, ρ_pB` at label `l`. -/
lemma sub24Neck_oneLabel_polarBufs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (hrgt : ∀ k, cliffR0 < r_ext k) (hrle : ∀ k, r_ext k ≤ 9 / 64)
    (hParam : ∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney k) ((D_ext k).φ u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (sub24NeckQuarterPt (r_ext k) u))
    (hOwn : ∀ k, ∀ x : ClosedD2, ∀ z ∈ Metric.closedBall (0 : Euc4) 2, cliffRhoSq z ≤ r_ext k ^ 2 →
      (Qv.Q.S.whitney k).core x = (Qv.Q.cornerChart k).chart.scaledEmbed z → x.1 ∈ (D_ext k).disc)
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box θ_box a_band : Qv.Q.S.κ → ℝ}
    (hδ0 : ∀ k, 0 < δ_box k) (hθ0 : ∀ k, 0 < θ_box k)
    (h2δ_le : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ r_ext k ^ 2)
    (h2θ_lt : ∀ k, 2 * θ_box k < Real.pi / 4) (l : Qv.Q.S.κ) :
    ∃ ρ_pol : ℝ, 0 < ρ_pol ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_pol →
        ∀ u ∈ sub24NeckAOut Qv dp δ_box l,
          u ∈ (D_ext l).φ '' Metric.closedBall (0 : Euc 2)
            (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
          ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, ρ • v)) ∈
            sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + (3 / 2 : ℝ) * δ_box l) ((3 / 2 : ℝ) * θ_box l)) ∧
      (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_pol →
        ∀ u ∈ sub24NeckAOut Qv dp δ_box l ∩ Metric.closedBall (0 : Euc 2) (a_band l),
          u ∉ (D_ext l).φ '' Metric.ball (0 : Euc 2)
            (Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l) →
          ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, ρ • v)) ∉
            sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l) ∪
            (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell) := by
  have hr0 : ∀ k, 0 < r_ext k := fun k => cliffR0_pos.trans (hrgt k)
  have h2δ_14 : cliffR0 ^ 2 + 2 * δ_box l ≤ (1 / 4 : ℝ) ^ 2 := (h2δ_le l).trans (by nlinarith [hrle l, hr0 l])
  let W := Qv.Q.S.whitney l
  have hAout_cpt := sub24Neck_isCompact_AOut Qv dp hr0 h2δ_le hδ0 l
  let r54 : ℝ := Real.sqrt (cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l) / r_ext l
  have hr54_le1 : r54 ≤ 1 := (div_le_one (hr0 l)).mpr (by
    rw [← Real.sqrt_sq (hr0 l).le]; exact Real.sqrt_le_sqrt (by linarith [h2δ_le l, hδ0 l]))
  let K_polA := sub24NeckAOut Qv dp δ_box l ∩ (D_ext l).φ '' Metric.closedBall (0 : Euc 2) r54
  have hKpolA_cpt : IsCompact K_polA := hAout_cpt.inter_right
    (((isCompact_closedBall (0 : Euc 2) r54).image_of_continuousOn
      ((D_ext l).cd_φ.continuousOn.mono ((Metric.closedBall_subset_closedBall hr54_le1).trans
        (Metric.closedBall_subset_ball (by norm_num))))).isClosed)
  obtain ⟨ρ_pA, hρpA0, _, hPolA_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKpolA_cpt
    (sub24Neck_isOpen_polarBoxOpenAt Qv l (ρ := cliffR0 ^ 2 + (3 / 2 : ℝ) * δ_box l) (θ := (3 / 2 : ℝ) * θ_box l)
      (by nlinarith [hδ0 l, sq_nonneg cliffR0]) (by linarith [hδ0 l, h2δ_14]))
    fun u hu => by
      rcases hu.2 with ⟨w, hw, rfl⟩
      rw [hParam l w (Metric.closedBall_subset_closedBall hr54_le1 hw)]
      have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans hr54_le1
      have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) (hw1.trans (by norm_num))
      have hposQ := sub24Neck_quarterPt_posQuad (hr0 l) (hrle l) hw1
      refine ⟨sub24NeckQuarterPt (r_ext l) w, ⟨hposQ, ?_, ?_⟩, rfl⟩
      · rw [hqp.2.2]
        have hwn := (le_div_iff₀ (hr0 l)).mp (mem_closedBall_zero_iff.mp hw)
        have hsq : r_ext l ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 + (5 / 4 : ℝ) * δ_box l := by
          have := mul_self_le_mul_self (mul_nonneg (norm_nonneg w) (hr0 l).le) hwn
          rw [Real.mul_self_sqrt (by nlinarith [hδ0 l, sq_nonneg cliffR0])] at this; nlinarith
        linarith [hsq, hδ0 l]
      · rw [(sub24NeckThetaNorm_eq_zero_iff hposQ).mpr hqp.1]; linarith [hθ0 l]
  let K_polB := (sub24NeckAOut Qv dp δ_box l ∩ Metric.closedBall (0 : Euc 2) (a_band l)) \
    (D_ext l).φ '' Metric.ball (0 : Euc 2) r54
  have hKpolB_cpt : IsCompact K_polB :=
    (hAout_cpt.inter_right isClosed_closedBall).diff (sub24Neck_isOpen_disc_ball (D_ext l) (hr54_le1.trans (by norm_num)))
  have hPboxNar_cl : IsClosed (sub24NeckPolarBoxAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l) ∪
      (Qv.Q.cornerChart l).chart.scaledEmbed '' sub24NeckNarrowModelShell) :=
    (sub24Neck_isCompact_polarBoxAt Qv l (by nlinarith [hδ0 l, sq_nonneg cliffR0])
      (by linarith [hδ0 l]) (by linarith [h2θ_lt l, hθ0 l])).isClosed.union
    ((isCompact_sub24NeckNarrowModelShell.image_of_continuousOn
      (((Qv.Q.cornerChart l).chart.scaledEmbed_continuousOn (Qv.Q.cornerChart l).scale_four.le).mono
        (sub24NeckNarrowModelShell_sub_ball2.trans (Metric.ball_subset_ball (by norm_num)) |>.trans
          Metric.ball_subset_closedBall))).isClosed)
  obtain ⟨ρ_pB, hρpB0, _, hPolB_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKpolB_cpt
    hPboxNar_cl.isOpen_compl fun u ⟨⟨huA, _⟩, huOut⟩ => by
      rw [Set.mem_compl_iff, discCoreMap4D_eq_core W ⟨u, huA.1⟩]
      rintro (⟨z, hz, hzEq⟩ | ⟨z, hz, hzEq⟩)
      · have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 := Metric.ball_subset_closedBall
          (sub24NeckPolarBox_sub_ball2 (by nlinarith [hδ0 l, sq_nonneg cliffR0]) (by linarith [hδ0 l, h2δ_14]) hz)
        rcases hOwn l ⟨u, huA.1⟩ z hz2 (hz.2.1.trans (by linarith [h2δ_le l, hδ0 l])) hzEq.symm with ⟨w, hw, rfl⟩
        have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))
        have hzw := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (Metric.closedBall_subset_closedBall (by norm_num) hz2)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1))
          (hzEq.trans ((discCoreMap4D_eq_core _ _).symm.trans (hParam l w hw)))
        have hsq : r_ext l ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 + δ_box l := by rw [← hqp.2.2, ← hzw]; exact hz.2.1
        have hwn : ‖w‖ < r54 := by
          rw [lt_div_iff₀ (hr0 l)]; exact (Real.lt_sqrt (mul_nonneg (norm_nonneg _) (hr0 l).le)).mpr (by nlinarith [hδ0 l])
        exact huOut ⟨w, mem_ball_zero_iff.mpr hwn, rfl⟩
      · have hz2 : z ∈ Metric.closedBall (0 : Euc4) 2 := Metric.ball_subset_closedBall (sub24NeckNarrowModelShell_sub_ball2 hz)
        rcases hOwn l ⟨u, huA.1⟩ z hz2 (hz.1.1.trans (by nlinarith [cliffR0_pos, hrgt l])) hzEq.symm with ⟨w, hw, rfl⟩
        have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) ((mem_closedBall_zero_iff.mp hw).trans (by norm_num))
        have hzw := (Qv.Q.cornerChart l).chart.scaledEmbed_injOn (Qv.Q.cornerChart l).scale_four.le
          (Metric.closedBall_subset_closedBall (by norm_num) hz2)
          (Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) hqp.2.1))
          (hzEq.trans ((discCoreMap4D_eq_core _ _).symm.trans (hParam l w hw)))
        have hsq : r_ext l ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 := by rw [← hqp.2.2, ← hzw]; exact hz.1.1
        have hwn : ‖w‖ < r54 := by
          rw [lt_div_iff₀ (hr0 l)]; exact (Real.lt_sqrt (mul_nonneg (norm_nonneg _) (hr0 l).le)).mpr (by nlinarith [hδ0 l])
        exact huOut ⟨w, mem_ball_zero_iff.mpr hwn, rfl⟩
  exact ⟨min ρ_pA ρ_pB, lt_min hρpA0 hρpB0,
    fun ρ hρ0 hρle u huA huD v hv => hPolA_ok ρ hρ0 (hρle.trans (min_le_left _ _)) u ⟨huA, huD⟩ v hv,
    fun ρ hρ0 hρle u huLo huOut v hv => hPolB_ok ρ hρ0 (hρle.trans (min_le_right _ _)) u ⟨huLo, huOut⟩ v hv⟩

/-- Step 3: Double-point 4-box entry/exit buffer radius `ρ_dp` over all incident double points `S_p`. -/
lemma sub24Neck_oneLabel_dpBufs
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (hr0 : ∀ k, 0 < r_ext k) (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box a_band : Qv.Q.S.κ → ℝ}
    (hδ0 : ∀ k, 0 < δ_box k) (h2δ_le : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ r_ext k ^ 2)
    (l : Qv.Q.S.κ) :
    ∃ ρ_dp : ℝ, 0 < ρ_dp ∧
      (∀ p : Sub24NeckDpSet Qv, (dp.k₁ p = l ∨ dp.l₁ p = l) →
        ∀ R : ℝ, (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) →
        ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_dp →
          (∀ u ∈ sub24NeckAOut Qv dp δ_box l,
            ((dp.k₁ p = l ∧ ‖u - (dp.x₁ p).1‖ ≤ R - dp.r_p p / 4) ∨
             (dp.l₁ p = l ∧ ‖u - (dp.y₁ p).1‖ ≤ R - dp.r_p p / 4)) →
            ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, ρ • v)) ∈
              sub24NeckProdBoxOpen (dp.Ψ p) R) ∧
          (∀ u ∈ sub24NeckAOut Qv dp δ_box l ∩ Metric.closedBall (0 : Euc 2) (a_band l),
            (dp.k₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.x₁ p).1‖) →
            (dp.l₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.y₁ p).1‖) →
            ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u, ρ • v)) ∉
              dp.dpBox p (R - dp.r_p p / 2))) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let W := Qv.Q.S.whitney l
  let A_out := sub24NeckAOut Qv dp δ_box l
  let A_lo := A_out ∩ Metric.closedBall (0 : Euc 2) (a_band l)
  have hAout_cpt := sub24Neck_isCompact_AOut Qv dp hr0 h2δ_le hδ0 l
  have hAlo_cpt : IsCompact A_lo := hAout_cpt.inter_right isClosed_closedBall
  let S_p : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
  have hSp_fin : S_p.Finite := by
    have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range W.core.continuous)
    refine hFin.subset fun p hp => ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
      mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
    rcases hp with h | h
    · exact ⟨dp.x₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₁ p⟩
    · exact ⟨dp.y₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₂ p⟩
  have hOne (p : Sub24NeckDpSet Qv) (R : ℝ) (hR : R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) :
      ∃ ρ_dp : ℝ, 0 < ρ_dp ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_dp → ∀ u ∈ A_out,
          ((dp.k₁ p = l ∧ ‖u - (dp.x₁ p).1‖ ≤ R - dp.r_p p / 4) ∨
           (dp.l₁ p = l ∧ ‖u - (dp.y₁ p).1‖ ≤ R - dp.r_p p / 4)) →
          ∀ v ∈ ClosedD2, W.extMap (euc2ProdToEuc4 (u, ρ • v)) ∈ sub24NeckProdBoxOpen (dp.Ψ p) R) ∧
        (∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_dp → ∀ u ∈ A_lo,
          (dp.k₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.x₁ p).1‖) →
          (dp.l₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.y₁ p).1‖) →
          ∀ v ∈ ClosedD2, W.extMap (euc2ProdToEuc4 (u, ρ • v)) ∉ dp.dpBox p (R - dp.r_p p / 2)) := by
    have hR_le3 : R ≤ 3 * dp.r_p p := by rcases hR with rfl | rfl <;> linarith [dp.hrp_pos p]
    have hRnew_pos : 0 < R - dp.r_p p / 2 := by rcases hR with rfl | rfl <;> linarith [dp.hrp_pos p]
    have hRmid_lt_R : R - dp.r_p p / 4 < R := by linarith [dp.hrp_pos p]
    let K_in : Set (Euc 2) := A_out ∩
      ((if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 (R - dp.r_p p / 4) else ∅) ∪
       (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 (R - dp.r_p p / 4) else ∅))
    have hKin_cpt : IsCompact K_in := hAout_cpt.inter_right
      (IsClosed.union (by split_ifs <;> simp [Metric.isClosed_closedBall]) (by split_ifs <;> simp [Metric.isClosed_closedBall]))
    obtain ⟨ρ1, hρ10, _, h1_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKin_cpt
      (sub24Neck_isOpen_prodBoxOpen dp p hR_le3) fun u hu => by
      rcases hu.2 with h1 | h2
      · split_ifs at h1 with hk
        · have hlt : ‖u - (dp.x₁ p).1‖ < R := (by simpa [Metric.mem_closedBall, dist_eq_norm] using h1 : _ ≤ _).trans_lt hRmid_lt_R
          refine ⟨euc2ProdToEuc4 (u - (dp.x₁ p).1, 0),
            ⟨(u - (dp.x₁ p).1, 0), ⟨mem_ball_zero_iff.mpr hlt, mem_ball_self (by linarith [hRnew_pos])⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₁ p _ (by linarith [dp.h6rp_lt p]), add_sub_cancel, hk]
        · exact h1.elim
      · split_ifs at h2 with hl
        · have hlt : ‖u - (dp.y₁ p).1‖ < R := (by simpa [Metric.mem_closedBall, dist_eq_norm] using h2 : _ ≤ _).trans_lt hRmid_lt_R
          refine ⟨euc2ProdToEuc4 (0, u - (dp.y₁ p).1),
            ⟨(0, u - (dp.y₁ p).1), ⟨mem_ball_self (by linarith [hRnew_pos]), mem_ball_zero_iff.mpr hlt⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₂ p _ (by linarith [dp.h6rp_lt p]), add_sub_cancel, hl]
        · exact h2.elim
    let K_out : Set (Euc 2) := A_lo \
      ((if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 (R - dp.r_p p / 4) else ∅) ∪
       (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 (R - dp.r_p p / 4) else ∅))
    have hKout_cpt : IsCompact K_out := hAlo_cpt.diff
      (IsOpen.union (by split_ifs <;> simp [Metric.isOpen_ball]) (by split_ifs <;> simp [Metric.isOpen_ball]))
    obtain ⟨ρ2, hρ20, _, h2_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKout_cpt
      (dp.isCompact_dpBox p (R := R - dp.r_p p / 2) (by linarith [hR_le3, dp.hrp_pos p])).isClosed.isOpen_compl fun u ⟨⟨huA, _⟩, huOut⟩ => by
      rw [Set.mem_compl_iff, discCoreMap4D_eq_core W ⟨u, huA.1⟩]
      dsimp only [W, Sub24NeckDpBoxData.dpBox]
      rw [dp.hBox_preimage p l ⟨u, huA.1⟩ hRnew_pos (by linarith [hR_le3, dp.hrp_pos p])]
      rintro (⟨hk, hle⟩ | ⟨hl, hle⟩)
      · exact huOut (Or.inl (by simp only [hk.symm, ↓reduceIte, Metric.mem_ball, dist_eq_norm]; linarith [dp.hrp_pos p]))
      · exact huOut (Or.inr (by simp only [hl.symm, ↓reduceIte, Metric.mem_ball, dist_eq_norm]; linarith [dp.hrp_pos p]))
    refine ⟨min ρ1 ρ2, lt_min hρ10 hρ20, fun ρ hρ0 hρle u huA hIn v hv => ?_,
      fun ρ hρ0 hρle u huLo hK hL v hv => ?_⟩
    · apply h1_ok ρ hρ0 (hρle.trans (min_le_left _ _)) u ⟨huA, ?_⟩ v hv
      rcases hIn with ⟨hk, hle⟩ | ⟨hl, hle⟩
      · exact Or.inl (by simp only [hk, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm]; exact hle)
      · exact Or.inr (by simp only [hl, ↓reduceIte, Metric.mem_closedBall, dist_eq_norm]; exact hle)
    · apply h2_ok ρ hρ0 (hρle.trans (min_le_right _ _)) u ⟨huLo, ?_⟩ v hv
      rintro (h1 | h2)
      · split_ifs at h1 with hk
        · have hlt : ‖u - (dp.x₁ p).1‖ < R - dp.r_p p / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using h1
          linarith [hK hk]
        · exact h1
      · split_ifs at h2 with hl
        · have hlt : ‖u - (dp.y₁ p).1‖ < R - dp.r_p p / 4 := by simpa [Metric.mem_ball, dist_eq_norm] using h2
          linarith [hL hl]
        · exact h2
  have hPair (p : Sub24NeckDpSet Qv) : ∃ ρp : ℝ, 0 < ρp ∧
      ∀ R, (R = 2 * dp.r_p p ∨ R = (3 / 2 : ℝ) * dp.r_p p) → ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρp →
        (∀ u ∈ A_out, ((dp.k₁ p = l ∧ ‖u - (dp.x₁ p).1‖ ≤ R - dp.r_p p / 4) ∨
           (dp.l₁ p = l ∧ ‖u - (dp.y₁ p).1‖ ≤ R - dp.r_p p / 4)) →
          ∀ v ∈ ClosedD2, W.extMap (euc2ProdToEuc4 (u, ρ • v)) ∈ sub24NeckProdBoxOpen (dp.Ψ p) R) ∧
        (∀ u ∈ A_lo, (dp.k₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.x₁ p).1‖) →
          (dp.l₁ p = l → R - dp.r_p p / 4 ≤ ‖u - (dp.y₁ p).1‖) →
          ∀ v ∈ ClosedD2, W.extMap (euc2ProdToEuc4 (u, ρ • v)) ∉ dp.dpBox p (R - dp.r_p p / 2)) := by
    obtain ⟨ρa, hρa0, ha1, ha2⟩ := hOne p (2 * dp.r_p p) (Or.inl rfl)
    obtain ⟨ρb, hρb0, hb1, hb2⟩ := hOne p ((3 / 2 : ℝ) * dp.r_p p) (Or.inr rfl)
    refine ⟨min ρa ρb, lt_min hρa0 hρb0, fun R hR ρ hρ0 hρle => ?_⟩
    rcases hR with rfl | rfl
    · exact ⟨ha1 ρ hρ0 (hρle.trans (min_le_left _ _)), ha2 ρ hρ0 (hρle.trans (min_le_left _ _))⟩
    · exact ⟨hb1 ρ hρ0 (hρle.trans (min_le_right _ _)), hb2 ρ hρ0 (hρle.trans (min_le_right _ _))⟩
  choose ρp hρp0 hρp_ok using hPair
  let radFin : Finset ℝ := hSp_fin.toFinset.image ρp
  by_cases hne : radFin.Nonempty
  · refine ⟨radFin.min' hne, (Finset.lt_min'_iff radFin hne).mpr fun x hx => ?_, fun p hp R hR ρ hρ0 hρle => ?_⟩
    · rcases Finset.mem_image.mp hx with ⟨q, _, rfl⟩; exact hρp0 q
    · exact hρp_ok p R hR ρ hρ0 (hρle.trans (Finset.min'_le radFin _ (Finset.mem_image.mpr
        ⟨p, hSp_fin.mem_toFinset.mpr hp, rfl⟩)))
  · rw [Finset.not_nonempty_iff_eq_empty] at hne
    refine ⟨1, one_pos, fun p hp => ?_⟩
    have : ρp p ∈ radFin := Finset.mem_image.mpr ⟨p, hSp_fin.mem_toFinset.mpr hp, rfl⟩
    rw [hne] at this; exact (Finset.notMem_empty _ this).elim

/-- Step 4: Inner-complement trapping radius `ρ_t0` sending `(ClosedD2 \ A_out l) × ClosedD2` into
`(⋃ p, dpBoxOpen p (r_p p)) ∪ P_boxOpen l`. -/
lemma sub24Neck_oneLabel_trapRadius
    {η : ControlRadius} {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D} {Z_base : Set M}
    (hrgt : ∀ k, cliffR0 < r_ext k) (hrle : ∀ k, r_ext k ≤ 9 / 64)
    (hParam : ∀ k, ∀ u ∈ Metric.closedBall (0 : Euc 2) 1,
      discCoreMap4D (Qv.Q.S.whitney k) ((D_ext k).φ u) =
        (Qv.Q.cornerChart k).chart.scaledEmbed (sub24NeckQuarterPt (r_ext k) u))
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    {δ_box θ_box : Qv.Q.S.κ → ℝ}
    (hδ0 : ∀ k, 0 < δ_box k) (hθ0 : ∀ k, 0 < θ_box k)
    (h2δ_le : ∀ k, cliffR0 ^ 2 + 2 * δ_box k ≤ r_ext k ^ 2) (l : Qv.Q.S.κ) :
    ∃ ρ_t0 : ℝ, 0 < ρ_t0 ∧
      ∀ ρ : ℝ, 0 < ρ → ρ ≤ ρ_t0 → ∀ u : ClosedD2, u.1 ∉ sub24NeckAOut Qv dp δ_box l →
        ∀ v ∈ ClosedD2, (Qv.Q.S.whitney l).extMap (euc2ProdToEuc4 (u.1, ρ • v)) ∈
          (⋃ p, sub24NeckProdBoxOpen (dp.Ψ p) (dp.r_p p)) ∪
          sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have hr0 : ∀ k, 0 < r_ext k := fun k => cliffR0_pos.trans (hrgt k)
  have h2δ_14 : cliffR0 ^ 2 + 2 * δ_box l ≤ (1 / 4 : ℝ) ^ 2 := (h2δ_le l).trans (by nlinarith [hrle l, hr0 l])
  let W := Qv.Q.S.whitney l
  let S_p : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
  have hSp_fin : S_p.Finite := by
    have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range W.core.continuous)
    refine hFin.subset fun p hp => ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
      mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
    rcases hp with h | h
    · exact ⟨dp.x₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₁ p⟩
    · exact ⟨dp.y₁ p, by dsimp only [W]; rw [← h]; exact dp.hcore₂ p⟩
  let r34 : ℝ := Real.sqrt (cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l) / r_ext l
  have hr34_le1 : r34 ≤ 1 := (div_le_one (hr0 l)).mpr (by
    rw [← Real.sqrt_sq (hr0 l).le]; exact Real.sqrt_le_sqrt (by linarith [h2δ_le l, hδ0 l]))
  let K_trap : Set (Euc 2) :=
    (⋃ p ∈ S_p,
      (if dp.k₁ p = l then Metric.closedBall (dp.x₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅) ∪
      (if dp.l₁ p = l then Metric.closedBall (dp.y₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅)) ∪
    (D_ext l).φ '' Metric.closedBall (0 : Euc 2) r34
  have hKtrap_cpt : IsCompact K_trap :=
    (hSp_fin.isCompact_biUnion fun p _ =>
      IsCompact.union (by split_ifs <;> simp [isCompact_closedBall]) (by split_ifs <;> simp [isCompact_closedBall])).union
      ((isCompact_closedBall (0 : Euc 2) r34).image_of_continuousOn
        ((D_ext l).cd_φ.continuousOn.mono ((Metric.closedBall_subset_closedBall hr34_le1).trans
          (Metric.closedBall_subset_ball (by norm_num)))))
  have hUtrap_open : IsOpen ((⋃ p, sub24NeckProdBoxOpen (dp.Ψ p) (dp.r_p p)) ∪
      sub24NeckPolarBoxOpenAt Qv l (cliffR0 ^ 2 + δ_box l) (θ_box l)) :=
    (isOpen_iUnion fun p => sub24Neck_isOpen_prodBoxOpen dp p (by linarith [dp.hrp_pos p])).union
      (sub24Neck_isOpen_polarBoxOpenAt Qv l (by nlinarith [hδ0 l, sq_nonneg cliffR0]) (by linarith [hδ0 l]))
  obtain ⟨ρ_t0, hρt0, _, hTrap_ok⟩ := sub24Neck_exists_thin_radius_on_compact W hKtrap_cpt hUtrap_open fun u hu => by
    rcases hu with hDp | ⟨w, hw, rfl⟩
    · rcases Set.mem_iUnion₂.mp hDp with ⟨p, _, h1 | h2⟩
      · split_ifs at h1 with hk
        · left; refine Set.mem_iUnion.mpr ⟨p, euc2ProdToEuc4 (u - (dp.x₁ p).1, 0),
            ⟨(u - (dp.x₁ p).1, 0), ⟨mem_ball_zero_iff.mpr (by
              have : ‖u - (dp.x₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h1
              linarith [dp.hrp_pos p]), mem_ball_self (dp.hrp_pos p)⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₁ p _ (by
            have : ‖u - (dp.x₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h1
            linarith [dp.h6rp_lt p, dp.hrp_pos p]), add_sub_cancel, hk]
        · exact h1.elim
      · split_ifs at h2 with hl
        · left; refine Set.mem_iUnion.mpr ⟨p, euc2ProdToEuc4 (0, u - (dp.y₁ p).1),
            ⟨(0, u - (dp.y₁ p).1), ⟨mem_ball_self (dp.hrp_pos p), mem_ball_zero_iff.mpr (by
              have : ‖u - (dp.y₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h2
              linarith [dp.hrp_pos p])⟩, rfl⟩, ?_⟩
          rw [dp.hΨ_sheet₂ p _ (by
            have : ‖u - (dp.y₁ p).1‖ ≤ (7 / 8 : ℝ) * dp.r_p p := by simpa [Metric.mem_closedBall, dist_eq_norm] using h2
            linarith [dp.h6rp_lt p, dp.hrp_pos p]), add_sub_cancel, hl]
        · exact h2.elim
    · right; rw [hParam l w (Metric.closedBall_subset_closedBall hr34_le1 hw)]
      have hw1 : ‖w‖ ≤ 1 := (mem_closedBall_zero_iff.mp hw).trans hr34_le1
      have hqp := sub24NeckQuarterPt_props (hr0 l) (hrle l) (hw1.trans (by norm_num))
      have hposQ := sub24Neck_quarterPt_posQuad (hr0 l) (hrle l) hw1
      refine ⟨sub24NeckQuarterPt (r_ext l) w, ⟨hposQ, ?_, ?_⟩, rfl⟩
      · rw [hqp.2.2]
        have hwn := (le_div_iff₀ (hr0 l)).mp (mem_closedBall_zero_iff.mp hw)
        have hsq : r_ext l ^ 2 * ‖w‖ ^ 2 ≤ cliffR0 ^ 2 + (3 / 4 : ℝ) * δ_box l := by
          have := mul_self_le_mul_self (mul_nonneg (norm_nonneg w) (hr0 l).le) hwn
          rw [Real.mul_self_sqrt (by nlinarith [hδ0 l, sq_nonneg cliffR0])] at this; nlinarith
        linarith [hsq, hδ0 l]
      · rw [(sub24NeckThetaNorm_eq_zero_iff hposQ).mpr hqp.1]; exact hθ0 l
  refine ⟨ρ_t0, hρt0, fun ρ hρ0 hρle u huNot v hv => ?_⟩
  have huK : u.1 ∈ K_trap := by
    have hbad : u.1 ∈ (⋃ p : Sub24NeckDpSet Qv,
        (if dp.k₁ p = l then Metric.ball (dp.x₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅) ∪
        (if dp.l₁ p = l then Metric.ball (dp.y₁ p).1 ((7 / 8 : ℝ) * dp.r_p p) else ∅)) ∪
      (D_ext l).φ '' Metric.ball (0 : Euc 2) r34 := by
      by_contra hnot; exact huNot ⟨u.2, hnot⟩
    rcases hbad with hDp | ⟨w, hw, hwEq⟩
    · rcases Set.mem_iUnion.mp hDp with ⟨p, h1 | h2⟩
      · split_ifs at h1 with hk
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, Or.inl hk, Or.inl (by simp only [hk, ↓reduceIte]; exact Metric.ball_subset_closedBall h1)⟩)
        · exact h1.elim
      · split_ifs at h2 with hl
        · exact Or.inl (Set.mem_iUnion₂.mpr ⟨p, Or.inr hl, Or.inr (by simp only [hl, ↓reduceIte]; exact Metric.ball_subset_closedBall h2)⟩)
        · exact h2.elim
    · exact Or.inr ⟨w, Metric.ball_subset_closedBall hw, hwEq⟩
  exact hTrap_ok ρ hρ0 hρle u.1 huK v hv

end OneLabelBufs

#print axioms sub24Neck_oneLabel_obsRadius
#print axioms sub24Neck_oneLabel_polarBufs
#print axioms sub24Neck_oneLabel_dpBufs
#print axioms sub24Neck_oneLabel_trapRadius

end Poincare4DModern.Core
