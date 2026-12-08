import Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B1_PolarBoxSetup4D

/-!
# Frontier #3 `Sub2.4` Parallel-Neck Repair — Module 03B2: Pairwise-Disjoint Outer Bands `a_band`
(`BKKPR15_16Stage4_SwarmP1AF3_Sub24Neck_03B2_OuterBandSetup4D`)

Constructs `a_band : Qv.Q.S.κ → ℝ` with `max (7/16) (bandStart l) < a_band l < 1/2` so that all
outer collar bands `W_l.framing '' {a_band l ≤ ‖p.1‖}` are pairwise disjoint across `l`, lie outside
all punctures and double-point balls, and avoid `Z_base`, all `dpBox`, all `P_big`, all `exactNeckAndSlab`,
all `b_A k ∪ b_B k`, `sub24NeckNarrowShellUnion Qv`, and all foreign Whitney cores/collars.

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop SwarmV5Geom
open scoped Manifold ContDiff Classical

section OuterBandSetup

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

private lemma sub24Neck_closedBall_sub_ball_of_half {c : Euc 2} {ρ : ℝ} (hρ0 : 0 < ρ)
    (h : Metric.closedBall c ρ ⊆ Metric.ball (0 : Euc 2) (1 / 2)) :
    ‖c‖ + ρ < 1 / 2 := by
  by_cases hc : c = 0
  · subst hc
    have hpt : (WithLp.toLp 2 ![ρ, 0] : Euc 2) ∈ Metric.closedBall (0 : Euc 2) ρ := by
      rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp [Real.sqrt_sq hρ0.le]
    have hlt := mem_ball_zero_iff.mp (h hpt)
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at hlt
    simp [Real.sqrt_sq hρ0.le] at hlt
    rw [norm_zero, zero_add]; linarith
  · let dir : Euc 2 := c + (ρ / ‖c‖) • c
    have hcn : 0 < ‖c‖ := norm_pos_iff.mpr hc
    have hmem : dir ∈ Metric.closedBall c ρ := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have : dir - c = (ρ / ‖c‖) • c := by simp [dir]
      rw [this, norm_smul, Real.norm_of_nonneg (by positivity), div_mul_cancel₀ _ hcn.ne']
    have hlt := mem_ball_zero_iff.mp (h hmem)
    have hdir : dir = (1 + ρ / ‖c‖) • c := by dsimp only [dir]; rw [add_smul, one_smul]
    rw [hdir, norm_smul, Real.norm_of_nonneg (by positivity), add_mul, one_mul,
      div_mul_cancel₀ _ hcn.ne'] at hlt
    exact hlt

set_option maxHeartbeats 1200000 in
/-- Constructs `a_band : Qv.Q.S.κ → ℝ` with `max (7/16) (bandStart l) < a_band l < 1/2` so that
all outer bands `W_l.framing '' {a_band l ≤ ‖p.1‖}` are pairwise disjoint across `l`, lie outside
all punctures and double-point balls, and avoid `Z_base`, all `dpBox`, all `P_big`, all
`exactNeckAndSlab`, all `b_A k ∪ b_B k`, `sub24NeckNarrowShellUnion Qv`, and all foreign Whitney
cores/collars. -/
theorem sub24Neck_exists_aBand_all
    {η : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (hFull : SwarmP1AStage3ExtraFull η P Qv hLift)
    {r_ext : Qv.Q.S.κ → ℝ} {D_ext : Qv.Q.S.κ → EmbeddedDisc2D}
    {Z_base : Set M} (hZb_cl : IsClosed Z_base)
    (hZb_col : ∀ k : Qv.Q.S.κ, Disjoint (Set.range (Qv.Q.S.outerCollar k).collarMap) Z_base)
    (dp : Sub24NeckDpBoxData Qv r_ext D_ext Z_base)
    (δ_box θ_box : Qv.Q.S.κ → ℝ)
    (hδ0 : ∀ l, 0 < δ_box l) (_hθ0 : ∀ l, 0 < θ_box l)
    (h2δ_le : ∀ l, cliffR0 ^ 2 + 2 * δ_box l ≤ (1 / 4 : ℝ) ^ 2)
    (h2θ_lt : ∀ l, 2 * θ_box l < Real.pi / 4)
    (hPbig_img : ∀ l, (Qv.Q.cornerChart l).chart.scaledEmbed ''
        sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l) ⊆ (Qv.Q.cornerChart l).chart.imgBall)
    (hPbig_col : ∀ l k, Disjoint ((Qv.Q.cornerChart l).chart.scaledEmbed ''
        sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box l) (2 * θ_box l))
        (Set.range (Qv.Q.S.outerCollar k).collarMap)) :
    ∃ a_band : Qv.Q.S.κ → ℝ,
      (∀ l, 7 / 16 < a_band l ∧ Qv.Q.bandStart l < a_band l ∧ a_band l < 1 / 2) ∧
      (∀ l (j : Fin (SwarmV5.swarmS1Choice Qv l).g),
        ‖(SwarmV5.swarmS1Choice Qv l).u j‖ + (SwarmV5.swarmS1Choice Qv l).radiusMax j < a_band l) ∧
      (∀ p, Metric.closedBall (dp.x₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.k₁ p)) ∧
        Metric.closedBall (dp.y₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) (a_band (dp.l₁ p))) ∧
      (∀ l, Disjoint ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖})
        (Z_base ∪ (⋃ p, dp.dpBox p (3 * dp.r_p p)) ∪
          (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
            sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) ∪
          (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪
          (⋃ k, Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
            Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ∪
          sub24NeckNarrowShellUnion Qv ∪
          (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) ∪
          (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.outerCollar k).collarMap))) ∧
      Pairwise fun l k => Disjoint
        ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | a_band l ≤ ‖(p.1 : Euc 2)‖})
        ((Qv.Q.S.whitney k).framing '' {p : StandardHandle | a_band k ≤ ‖(p.1 : Euc 2)‖}) := by
  classical
  let _ : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  let _ : CompactSpace StandardHandle := instCompactSpaceProd
  let _ : CompactSpace outerCollarAnnulus :=
    isCompact_iff_compactSpace.mp
      (isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact
  have hDpU_cl : IsClosed (⋃ p, dp.dpBox p (3 * dp.r_p p)) :=
    dp.hBox_lf.isClosed_iUnion fun p => (dp.isCompact_dpBox p le_rfl).isClosed
  have hPbigU_cl : IsClosed (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
      sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) := by
    refine (hFull.cornerChart_lf.subset hPbig_img).isClosed_iUnion fun k => ?_
    have hcpt := isCompact_sub24NeckPolarBox (by nlinarith [hδ0 k, sq_nonneg cliffR0]) (h2δ_le k) (h2θ_lt k)
    have hsub := sub24NeckPolarBox_sub_ball2 (θ_max := 2 * θ_box k) (by nlinarith [hδ0 k, sq_nonneg cliffR0]) (h2δ_le k)
    exact (hcpt.image_of_continuousOn (((Qv.Q.cornerChart k).chart.scaledEmbed_continuousOn
      (Qv.Q.cornerChart k).scale_four.le).mono (hsub.trans (Metric.ball_subset_ball (by norm_num)) |>.trans
        Metric.ball_subset_closedBall))).isClosed
  have hNSU_cl : IsClosed (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hAtt_cpt : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have hBdyU_cl : IsClosed (⋃ k,
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
      Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := by
    refine (Qv.Q.transverse_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
    · rintro y (hA | hB)
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ hA))
      · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ hB))
    · exact (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).isEmbedding.continuous).isClosed.union
        (isCompact_range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).isEmbedding.continuous).isClosed
  have hNarU_cl : IsClosed (sub24NeckNarrowShellUnion Qv) :=
    sub24Neck_narrowShellUnion_isClosed Qv hFull.cornerChart_lf
  have hCol_disj_NS : ∀ l k, Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap)
      (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) := fun l k => by
    rw [Set.disjoint_left]; rintro _ ⟨q, rfl⟩ (⟨w, hw, hEq⟩ | ⟨_, ⟨p, hp, rfl⟩, hEq⟩)
    · have hcar : (Qv.Q.cornerChart k).chart.scaledEmbed (swarmBlendNeckShifted (1 / 16) (w.1, 0)) ∈
          Qv.swarmClosedTorusCarrier k := by
        rcases swarmBlendNeckShifted_core_mem_body_or_puncture (1 / 16) hw with hB | ⟨p, hp⟩
        · left; rw [hLift.body_thickening_eq k]; exact ⟨_, hB, rfl⟩
        · right; exact ⟨p, by rw [hLift.puncture_framing_eq k p, hp]⟩
      exact Set.disjoint_left.mp (Qv.swarm_closed_torus_carrier_collar_clear k l) (hEq ▸ hcar) ⟨q, rfl⟩
    · have hcol : ∀ p' : StandardHandle, (1 / 2 : ℝ) ≤ ‖(p'.1 : Euc 2)‖ →
          (Qv.capSmooth k (extra05_capBIdx Qv k)).disc.framing p' =
            (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p') := fun p' hp' => by
        rw [Qv.capSmooth_eq, Qv.capB_matches_model_collar k p' hp']
      have hdisj := SwarmV5.swarm_twoRound_capB_collar_clear_collars_whitney Qv k
        (Qv.capSmooth k (extra05_capBIdx Qv k)) hcol
      exact Set.disjoint_left.mp hdisj ⟨p, hp.1, (hcol p hp.1).trans hEq⟩
        (Or.inl (Set.mem_iUnion.mpr ⟨l, q, rfl⟩))
  have hCol_disj_Bdy : ∀ l k, Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap)
      (Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
       Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) := fun l k => by
    refine (Qv.Q.transverse_full_collar_clear k l).symm.mono_right ?_
    rintro y (hA | hB)
    · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisA_subset _ hA))
    · exact Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ hB))
  have hCol_disj_Nar : ∀ l, Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap)
      (sub24NeckNarrowShellUnion Qv) := fun l =>
    (disjoint_iUnion_right.mpr fun k =>
      (Qv.swarm_closed_torus_carrier_collar_clear k l).symm.mono_right
        (s24cParTorusShell_sub_carrier Qv hLift k)).mono_right (sub24Neck_narrowShellUnion_sub_shell Qv)
  have hOne (l : Qv.Q.S.κ) :
      ∃ a : ℝ,
        7 / 16 < a ∧ Qv.Q.bandStart l < a ∧ a < 1 / 2 ∧
        (∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
          ‖(SwarmV5.swarmS1Choice Qv l).u j‖ + (SwarmV5.swarmS1Choice Qv l).radiusMax j < a) ∧
        (∀ p, (dp.k₁ p = l → Metric.closedBall (dp.x₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) a) ∧
          (dp.l₁ p = l → Metric.closedBall (dp.y₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) a)) ∧
        Disjoint ((Qv.Q.S.whitney l).framing '' {p : StandardHandle | a ≤ ‖(p.1 : Euc 2)‖})
          (Z_base ∪ (⋃ p, dp.dpBox p (3 * dp.r_p p)) ∪
            (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
              sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) ∪
            (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪
            (⋃ k, Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
              Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ∪
            sub24NeckNarrowShellUnion Qv ∪
            (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) ∪
            (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.outerCollar k).collarMap)) ∧
        (∀ y ∈ (Qv.Q.S.whitney l).framing '' {p : StandardHandle | a ≤ ‖(p.1 : Euc 2)‖},
          ∀ k, k ≠ l → ∀ z ∈ Set.range (Qv.Q.S.outerCollar k).collarMap,
            ∃ y₀ ∈ Set.range (Qv.Q.S.outerCollar l).collarMap, dist y y₀ < dist y₀ z / 3) := by
    have hForW_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) := by
      refine (Qv.Q.S.whitney_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
      · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact (Qv.Q.S.whitney k).range_core_subset hy'
      · exact isClosed_iUnion_of_finite fun _ => (isCompact_range (Qv.Q.S.whitney k).core.continuous).isClosed
    have hForC_cl : IsClosed (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.outerCollar k).collarMap) := by
      refine (Qv.Q.S.outerCollar_lf.subset fun k => ?_).isClosed_iUnion fun k => ?_
      · rintro y hy; rcases Set.mem_iUnion.mp hy with ⟨_, hy'⟩; exact hy'
      · exact isClosed_iUnion_of_finite fun _ =>
          (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).isClosed
    let Z_l : Set M :=
      Z_base ∪ (⋃ p, dp.dpBox p (3 * dp.r_p p)) ∪
        (⋃ k, (Qv.Q.cornerChart k).chart.scaledEmbed ''
          sub24NeckPolarBox (cliffR0 ^ 2 + 2 * δ_box k) (2 * θ_box k)) ∪
        (⋃ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k) ∪
        (⋃ k, Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capAIdx Qv k)).map ∪
          Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map) ∪
        sub24NeckNarrowShellUnion Qv ∪
        (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.whitney k).core) ∪
        (⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.outerCollar k).collarMap)
    have hZl_cl : IsClosed Z_l :=
      ((((((hZb_cl.union hDpU_cl).union hPbigU_cl).union hNSU_cl).union hBdyU_cl).union hNarU_cl).union
        hForW_cl).union hForC_cl
    have hCol_disj_Zl : Disjoint (Set.range (Qv.Q.S.outerCollar l).collarMap) Z_l := by
      refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right
        (Disjoint.union_right (Disjoint.union_right (Disjoint.union_right (hZb_col l) ?_) ?_) ?_) ?_)
        (hCol_disj_Nar l)) ?_) ?_
      · exact disjoint_iUnion_right.mpr fun p => (dp.hBox_disj_collar p l).symm
      · exact disjoint_iUnion_right.mpr fun k => (hPbig_col k l).symm
      · exact disjoint_iUnion_right.mpr fun k => hCol_disj_NS l k
      · exact disjoint_iUnion_right.mpr fun k => hCol_disj_Bdy l k
      · exact disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hkl =>
          (Qv.Q.foreign_core_clear k l hkl).symm
      · exact disjoint_iUnion_right.mpr fun k => disjoint_iUnion_right.mpr fun hkl =>
          Qv.Q.S.outerCollar_pw (Ne.symm hkl)
    let K_half : Set M := (Qv.Q.S.whitney l).framing '' {p : StandardHandle | (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖}
    have hKhalf_sub : K_half ⊆ Set.range (Qv.Q.S.outerCollar l).collarMap :=
      Qv.Q.protected_band_subset_collar l
    have hKhalf_cpt : IsCompact K_half :=
      ((isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm).isCompact).image
        (Qv.Q.S.whitney l).framing.continuous
    let ForC : Set M := ⋃ k : Qv.Q.S.κ, ⋃ (_ : k ≠ l), Set.range (Qv.Q.S.outerCollar k).collarMap
    obtain ⟨d_col, hdcol0, hdcol⟩ : ∃ d_col : ℝ, 0 < d_col ∧
        Metric.thickening d_col K_half ⊆ ForCᶜ :=
      hKhalf_cpt.exists_thickening_subset_open hForC_cl.isOpen_compl fun y hy hF =>
        Set.disjoint_left.mp hCol_disj_Zl (hKhalf_sub hy) (Or.inr hF)
    let S_p : Set (Sub24NeckDpSet Qv) := {p | dp.k₁ p = l ∨ dp.l₁ p = l}
    have hSp_fin : S_p.Finite := by
      have hFin := dp.hBox_lf.finite_nonempty_inter_compact (isCompact_range (Qv.Q.S.whitney l).core.continuous)
      refine hFin.subset fun p hp => ?_
      refine ⟨p.1, ⟨0, ⟨(0, 0), ⟨mem_closedBall_self (by linarith [dp.hrp_pos p]),
        mem_closedBall_self (by linarith [dp.hrp_pos p])⟩, euc2ProdToEuc4CLM.map_zero⟩, dp.hΨ_0 p⟩, ?_⟩
      rcases hp with h | h
      · exact ⟨dp.x₁ p, by rw [← h]; exact dp.hcore₁ p⟩
      · exact ⟨dp.y₁ p, by rw [← h]; exact dp.hcore₂ p⟩
    let radP (p : Sub24NeckDpSet Qv) : ℝ :=
      max (if dp.k₁ p = l then ‖(dp.x₁ p).1‖ + 3 * dp.r_p p else 0)
          (if dp.l₁ p = l then ‖(dp.y₁ p).1‖ + 3 * dp.r_p p else 0)
    have hradP_lt : ∀ p : Sub24NeckDpSet Qv, radP p < 1 / 2 := fun p => max_lt
      (by split_ifs
          · exact sub24Neck_closedBall_sub_ball_of_half (by linarith [dp.hrp_pos p]) (dp.hBall_half p).1
          · norm_num)
      (by split_ifs
          · exact sub24Neck_closedBall_sub_ball_of_half (by linarith [dp.hrp_pos p]) (dp.hBall_half p).2
          · norm_num)
    let s_vals : Finset ℝ :=
      {7 / 16, Qv.Q.bandStart l} ∪
      (Finset.univ.image fun j : Fin (SwarmV5.swarmS1Choice Qv l).g =>
        ‖(SwarmV5.swarmS1Choice Qv l).u j‖ + (SwarmV5.swarmS1Choice Qv l).radiusMax j) ∪
      (hSp_fin.toFinset.image radP)
    have hs_ne : s_vals.Nonempty := ⟨7 / 16, by simp [s_vals]⟩
    let M_lo : ℝ := s_vals.max' hs_ne
    have hM_lt : M_lo < 1 / 2 := (Finset.max'_lt_iff s_vals hs_ne).mpr fun x hx => by
      simp only [s_vals, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Finset.mem_image,
        Finset.mem_univ, true_and, Set.Finite.mem_toFinset] at hx
      rcases hx with ((rfl | rfl) | ⟨j, rfl⟩) | ⟨p, _, rfl⟩
      · norm_num
      · exact Qv.Q.bandStart_lt_half l
      · exact (SwarmV5.swarmS1Choice Qv l).half j
      · exact hradP_lt p
    let a_lo : ℝ := (M_lo + 1 / 2) / 2
    have hM_lt_a : M_lo < a_lo := by dsimp only [a_lo]; linarith
    have ha716 : 7 / 16 < a_lo := lt_of_le_of_lt (Finset.le_max' s_vals _ (by simp [s_vals])) hM_lt_a
    have haBs : Qv.Q.bandStart l < a_lo := lt_of_le_of_lt (Finset.le_max' s_vals _ (by simp [s_vals])) hM_lt_a
    have haLo_lt : a_lo < 1 / 2 := by dsimp only [a_lo]; linarith
    have haPunc : ∀ j : Fin (SwarmV5.swarmS1Choice Qv l).g,
        ‖(SwarmV5.swarmS1Choice Qv l).u j‖ + (SwarmV5.swarmS1Choice Qv l).radiusMax j < a_lo := fun j =>
      lt_of_le_of_lt (Finset.le_max' s_vals _ (by simp [s_vals])) hM_lt_a
    have haDp : ∀ p, (dp.k₁ p = l → Metric.closedBall (dp.x₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) a_lo) ∧
        (dp.l₁ p = l → Metric.closedBall (dp.y₁ p).1 (3 * dp.r_p p) ⊆ Metric.ball (0 : Euc 2) a_lo) := fun p =>
      ⟨fun hk u hu => by
        rw [mem_ball_zero_iff]
        have hle : ‖(dp.x₁ p).1‖ + 3 * dp.r_p p ≤ radP p := by simp [radP, hk]
        have hrad : radP p ≤ M_lo := Finset.le_max' s_vals _ (by
          simp only [s_vals, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
          exact Or.inr ⟨p, Or.inl hk, rfl⟩)
        have h1 : ‖u - (dp.x₁ p).1‖ ≤ 3 * dp.r_p p := by rwa [← dist_eq_norm]
        have htri : ‖u‖ ≤ ‖u - (dp.x₁ p).1‖ + ‖(dp.x₁ p).1‖ := by
          simpa [sub_add_cancel] using norm_add_le (u - (dp.x₁ p).1) (dp.x₁ p).1
        linarith,
       fun hl u hu => by
        rw [mem_ball_zero_iff]
        have hle : ‖(dp.y₁ p).1‖ + 3 * dp.r_p p ≤ radP p := by simp [radP, hl]
        have hrad : radP p ≤ M_lo := Finset.le_max' s_vals _ (by
          simp only [s_vals, Finset.mem_union, Finset.mem_image, Set.Finite.mem_toFinset]
          exact Or.inr ⟨p, Or.inr hl, rfl⟩)
        have h1 : ‖u - (dp.y₁ p).1‖ ≤ 3 * dp.r_p p := by rwa [← dist_eq_norm]
        have htri : ‖u‖ ≤ ‖u - (dp.y₁ p).1‖ + ‖(dp.y₁ p).1‖ := by
          simpa [sub_add_cancel] using norm_add_le (u - (dp.y₁ p).1) (dp.y₁ p).1
        linarith⟩
    let U_band : Set M := Z_lᶜ ∩ Metric.thickening (d_col / 3) K_half
    have hUband_open : IsOpen U_band := hZl_cl.isOpen_compl.inter Metric.isOpen_thickening
    have hKhalf_sub_U : K_half ⊆ U_band := fun y hy =>
      ⟨Set.disjoint_left.mp hCol_disj_Zl (hKhalf_sub hy),
       Metric.self_subset_thickening (by linarith) K_half hy⟩
    let S_bad : Set StandardHandle := ((Qv.Q.S.whitney l).framing ⁻¹' U_band)ᶜ
    have hSbad_cpt : IsCompact S_bad := (hUband_open.preimage (Qv.Q.S.whitney l).framing.continuous).isClosed_compl.isCompact
    obtain ⟨a, ha_ge, ha_lt, ha_U⟩ : ∃ a : ℝ, a_lo ≤ a ∧ a < 1 / 2 ∧
        ∀ p : StandardHandle, a ≤ ‖(p.1 : Euc 2)‖ → (Qv.Q.S.whitney l).framing p ∈ U_band := by
      by_cases hne : S_bad.Nonempty
      · obtain ⟨pm, hpm, hmax⟩ := hSbad_cpt.exists_isMaxOn hne
          ((continuous_subtype_val.comp continuous_fst).norm).continuousOn
        have hpm_lt : ‖(pm.1 : Euc 2)‖ < 1 / 2 := lt_of_not_ge fun hge =>
          hpm (hKhalf_sub_U ⟨pm, hge, rfl⟩)
        let a := max a_lo ((‖(pm.1 : Euc 2)‖ + 1 / 2) / 2)
        refine ⟨a, le_max_left _ _, max_lt haLo_lt (by linarith), fun p hp => ?_⟩
        by_contra hnot
        have hle : ‖(p.1 : Euc 2)‖ ≤ ‖(pm.1 : Euc 2)‖ := hmax hnot
        have hlt : ‖(pm.1 : Euc 2)‖ < a := lt_of_lt_of_le (by linarith) (le_max_right _ _)
        linarith
      · rw [Set.not_nonempty_iff_eq_empty] at hne
        exact ⟨a_lo, le_rfl, haLo_lt, fun p _ => by
          by_contra hnot; have : p ∈ S_bad := hnot; rw [hne] at this; exact this⟩
    refine ⟨a, ha716.trans_le ha_ge, haBs.trans_le ha_ge, ha_lt,
      fun j => (haPunc j).trans_le ha_ge,
      fun p => ⟨fun hk => (haDp p).1 hk |>.trans (Metric.ball_subset_ball ha_ge),
                fun hl => (haDp p).2 hl |>.trans (Metric.ball_subset_ball ha_ge)⟩, ?_, ?_⟩
    · rw [Set.disjoint_left]; rintro _ ⟨p, hp, rfl⟩; exact (ha_U p hp).1
    · rintro _ ⟨p, hp, rfl⟩ k hkl z hz
      obtain ⟨y₀, hy₀K, hdist⟩ := Metric.mem_thickening_iff.mp (ha_U p hp).2
      refine ⟨y₀, hKhalf_sub hy₀K, ?_⟩
      have hd_ge : d_col ≤ dist y₀ z := by
        by_contra hlt; push Not at hlt
        exact hdcol (Metric.mem_thickening_iff.mpr ⟨y₀, hy₀K, by rwa [dist_comm]⟩)
          (Set.mem_iUnion₂.mpr ⟨k, hkl, hz⟩)
      linarith
  choose a_band h716 hBs hLt hPunc hDp hDisj hThick using hOne
  refine ⟨a_band, fun l => ⟨h716 l, hBs l, hLt l⟩, hPunc,
    fun p => ⟨(hDp (dp.k₁ p) p).1 rfl, (hDp (dp.l₁ p) p).2 rfl⟩, hDisj, ?_⟩
  intro l k hlk
  rw [Set.disjoint_left]; intro y hyl hyk
  have h1 := hThick l y hyl k hlk.symm
  have h2 := hThick k y hyk l hlk
  let u1 : ClosedD2 := ⟨WithLp.toLp 2 ![(1 : ℝ), 0], by
    rw [mem_closedBall_zero_iff, EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num⟩
  have hseed : (Qv.Q.S.whitney k).framing (u1, ⟨0, mem_closedBall_self zero_le_one⟩) ∈
      Set.range (Qv.Q.S.outerCollar k).collarMap :=
    Qv.Q.protected_band_subset_collar k ⟨(u1, ⟨0, mem_closedBall_self zero_le_one⟩), by
      change (1 / 2 : ℝ) ≤ ‖(u1 : Euc 2)‖
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two]; norm_num [u1], rfl⟩
  obtain ⟨y₀, hy₀, _⟩ := h1 _ hseed
  obtain ⟨z₀, hz₀, _⟩ := h2 y₀ hy₀
  obtain ⟨yM, hyM_col, hyM_min⟩ :=
    (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).exists_isMinOn
      ⟨y₀, hy₀⟩ (continuous_const.dist continuous_id).continuousOn
  obtain ⟨zM, hzM_col, hzM_min⟩ :=
    (isCompact_range (Qv.Q.S.outerCollar k).isEmbedding.continuous).exists_isMinOn
      ⟨z₀, hz₀⟩ (continuous_const.dist continuous_id).continuousOn
  obtain ⟨y₂, hy₂_col, hy₂_lt⟩ := h1 zM hzM_col
  obtain ⟨z₂, hz₂_col, hz₂_lt⟩ := h2 yM hyM_col
  have hd_y : dist y yM ≤ dist y y₂ := hyM_min hy₂_col
  have hd_z : dist y zM ≤ dist y z₂ := hzM_min hz₂_col
  have ht1 : dist y₂ zM ≤ dist y y₂ + dist y zM := dist_triangle_left y₂ zM y
  have ht2 : dist z₂ yM ≤ dist y z₂ + dist y yM := dist_triangle_left z₂ yM y
  linarith [dist_nonneg (x := y) (y := yM), dist_nonneg (x := y) (y := zM)]

end OuterBandSetup

#print axioms sub24Neck_exists_aBand_all

end Poincare4DModern.Core
