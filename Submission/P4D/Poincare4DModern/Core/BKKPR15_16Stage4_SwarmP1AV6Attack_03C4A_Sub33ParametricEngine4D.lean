import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C2B2_SlopeCapPushOff4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AV6Attack_03C3B_SeqCapPatchMove4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AExtra_05C_Sub3Reduction4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Frontier #3 `Sub3.3` Parametric Engine: Simultaneous Push-Off & Sequential Whitney Move
(`BKKPR15_16Stage4_SwarmP1AV6Attack_03C4A_Sub33ParametricEngine4D`)

Proves `v6attack_sub33_round2SeparatedCores_gen`, completely parametric over
`(K_fill, η_r1, η_r2W, η_top)` (requiring only `stage3WhitneyObstacle ⊆ K_fill`,
`∀ k, exactNeckAndSlab Qv k ⊆ K_fill`, per-hit guiding-slope clearance `hDisc_open_slope_off_capBdy`,
and `η_r1, η_r2W ≤ chainControlRadius η_top 3`), producing frozen `05C`'s
`Nonempty (Extra05Round2SeparatedCoresGen η_top Qv hLift S1 S2_r1)`:
- **Step 1 (`03C2B2` `v6attack_depth1_push_lf_capB_collar_slope`)**: globally pushes the locally-finite
  B-cap family `M_B0` off all Round-2 Whitney disc interiors `(W i).wCore '' parabLensInt2D`,
  preserving the outer half-collar `{1/2 ≤ ‖p.1‖}`, preserving every lower strip
  `P_keep k = ⋃_{capBIdx i = k} φ_F i '' A_F i`, keeping every moved core point off `K_avoid` AND
  off every full Whitney disc `(W i).wCore '' parabLens2D`, discharging `open_disj_bdy` via per-hit
  clean guiding slopes (`03C2B1`/`03C2B2`), and achieving `LocallyFinite` +
  `HasControlDiameter r η_top`.
- **Step 2 (`03C3B` `v6attack_cancel_cap_patch_seq`)**: for each Stage-2 top cap `t`, sequentially
  Whitney-moves `topCap0 t` across the finitely many `W i` attached to `t`, canceling all
  remaining intersections with `M_B'`, preserving `doublePoints.Finite`, `HasControlDiameter r η_top`,
  and all Stage-1/Stage-2/outer-collar/exact-dual-core clearances!

All declarations depend strictly on `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

section Sub33Helpers

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

omit [SecondCountableTopology M] in
/-- Shrink only `r_top` of a `FramedWhitneyDiscOnCollar4D` to `min W.r_top δ`, keeping `r_W`,
`Ψ_W`, `wCore`, `m`, `ε`, and `lam_box` definitionally identical. -/
private def v6attack_shrink_rtop_whitney
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    (δ : ℝ) (hδ0 : 0 < δ) :
    FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col where
  m := W.m
  ε := W.ε
  lam_box := W.lam_box
  r_W := W.r_W
  r_top := min W.r_top δ
  hε_pos := W.hε_pos
  hε_le := W.hε_le
  hlam_pos := W.hlam_pos
  hlam_lt := W.hlam_lt
  hrW_pos := W.hrW_pos
  hrW_lt := W.hrW_lt
  hrtop_pos := lt_min W.hrtop_pos hδ0
  hrtop_le := (min_le_left _ _).trans W.hrtop_le
  hrtop_lt := lt_of_le_of_lt (min_le_left _ _) W.hrtop_lt
  Ψ_W := W.Ψ_W
  contMDiffOn_Ψ := W.contMDiffOn_Ψ
  bij_fderiv_Ψ := W.bij_fderiv_Ψ
  eq_topTwist_near_bdry := fun z hz =>
    W.eq_topTwist_near_bdry z (Metric.thickening_mono (min_le_left _ _) _ hz)
  eq_parabSheetF := fun s t hs ht =>
    W.eq_parabSheetF s t (hs.trans (by linarith [min_le_left W.r_top δ]))
      (ht.trans_le (by linarith [min_le_left W.r_top δ]))
  eq_parabSheetG := fun t s hs ht =>
    W.eq_parabSheetG t s (hs.trans (by linarith [min_le_left W.r_top δ]))
      (ht.trans_le (by linarith [min_le_left W.r_top δ]))
  disj_K := W.disj_K
  small := W.small
  core_imm := W.core_imm
  core_self_transv := W.core_self_transv
  core_finite_dp := W.core_finite_dp
  core_dp_int := W.core_dp_int
  core_outer_eq_collarTwist := W.core_outer_eq_collarTwist

omit [SecondCountableTopology M] in
private lemma v6attack_wCore_on_lower_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = p 0 ^ 2 - 1) :
    W.wCore p = Φ_col (parabSheetF (WithLp.toLp 2 ![p 0, 0])) := by
  have hmem : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈
      Metric.thickening W.r_top parabLensBdry4D :=
    Metric.self_subset_thickening W.hrtop_pos _ ⟨rfl, rfl, hp0, Or.inl hp1⟩
  have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
      parabSheetF (WithLp.toLp 2 ![p 0, 0]) := by
    ext k; fin_cases k <;> simp [parabSheetF, hp1]
  rw [FramedWhitneyDiscOnCollar4D.wCore, W.eq_topTwist_near_bdry _ hmem, hEq,
    topTwistDiffeo_fixes_parabSheetF]

omit [SecondCountableTopology M] in
private lemma v6attack_wCore_on_upper_bdry
    {r : M → HalfLine} {δ_W : ControlRadius} {K_fill : Set M} {ρ_c : ℝ} {Φ_col : Euc4 → M}
    (W : FramedWhitneyDiscOnCollar4D r δ_W K_fill ρ_c Φ_col)
    {p : Euc 2} (hp0 : |p 0| ≤ 1) (hp1 : p 1 = 1 - p 0 ^ 2) :
    W.wCore p = Φ_col (parabSheetG (WithLp.toLp 2 ![0, p 0])) := by
  have hmem : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) ∈
      Metric.thickening W.r_top parabLensBdry4D :=
    Metric.self_subset_thickening W.hrtop_pos _ ⟨rfl, rfl, hp0, Or.inr hp1⟩
  have hEq : (WithLp.toLp 2 ![(0 : ℝ), p 0, p 1, 0] : Euc4) =
      parabSheetG (WithLp.toLp 2 ![0, p 0]) := by
    ext k; fin_cases k <;> simp [parabSheetG, hp1]
  rw [FramedWhitneyDiscOnCollar4D.wCore, W.eq_topTwist_near_bdry _ hmem, hEq,
    topTwistDiffeo_fixes_parabSheetG]

private lemma v6attack_extra05_topCapBdry_sub_body
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η η_branch : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    {Qv : P1APreparedStage3Output_v5 η P} {hLift : SwarmCliffordModelLiftEq_v5 Qv}
    {S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (t : Extra05TopCapIdx S2_r1) :
    Set.range (extra05_topCapBdry S2_r1 t).map ⊆
      (if t.2.2.1 then (S2_r1.GB t.1 t.2.1).bodyCarrier else (S2_r1.GA t.1 t.2.1).bodyCarrier) := by
  rcases t with ⟨l, j, b1, b2, i⟩
  cases b1 <;> cases b2 <;> dsimp [extra05_topCapBdry]
  · exact ((S2_r1.GA l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GA l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisA_subset i).trans
      (subset_union_left.trans subset_union_left)
  · exact ((S2_r1.GB l j).stage.toThickened.basisB_subset i).trans
      (subset_union_left.trans subset_union_left)

private lemma v6attack_sub33_lf_families
    {r : M → HalfLine} {K : Set M} {ι : Type}
    {η η_branch η_r1 : ControlRadius}
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing))
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing)) :
    LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) ∧
    LocallyFinite (fun k : Qv.Q.S.κ =>
      (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)) ∧
    LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) := by
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  let p₀ : attachingRegion :=
    ⟨(boundaryS1ToD2 basePointS1, ⟨0, mem_closedBall_self zero_le_one⟩), basePointS1.2⟩
  have hMB0_lf : LocallyFinite (fun k : Qv.Q.S.κ => Set.range (M_B0 k).disc.framing) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.transverse_lf ?_
    intro R
    obtain ⟨L, _, hL⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    refine ⟨R + L, fun k x hx hxr => ?_⟩
    let y : M := (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map p₀
    have hy_MB : y ∈ Set.range (M_B0 k).disc.framing := ⟨p₀.1, (M_B0 k).disc.agrees_boundary p₀⟩
    have hy_car : y ∈ (Qv.Q.transverseSurface k).carrier :=
      Or.inl (Or.inl ((Qv.Q.transverseSurface k).body.basisB_subset _ ⟨p₀, rfl⟩))
    have hd : |(r x).1 - (r y).1| ≤ L := by
      simpa [Subtype.dist_eq, Real.dist_eq] using (hMB0_small k x hx y hy_MB).le.trans (hL _ hxr)
    exact ⟨y, hy_car, by linarith [(abs_le.mp hd).1]⟩
  let bodyK (k : Qv.Q.S.κ) : Set M :=
    (S1.T k).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA k j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB k j).bodyCarrier)
  let topK (k : Qv.Q.S.κ) : Set M :=
    ⋃ t : {t : Extra05TopCapIdx S2_r1 // t.1 = k}, Set.range (topCap0 t.1).disc.framing
  have hBT_lf : LocallyFinite (fun k : Qv.Q.S.κ => bodyK k ∪ topK k) := by
    refine locallyFinite_of_proper_r_proximity P.continuous_r P.proper_r Qv.Q.S.whitney_lf ?_
    intro R
    obtain ⟨L₁, hL1_nn, hL1⟩ := exists_bound_controlRadius_on_Iic η_r1 R
    obtain ⟨L₂, hL2_nn, hL2⟩ := exists_bound_controlRadius_on_Iic η_branch (R + L₁)
    obtain ⟨L₃, hL3_nn, hL3⟩ := exists_bound_controlRadius_on_Iic (stage4CapSepRadius_A3 η) (R + L₁ + L₂)
    refine ⟨R + L₁ + L₂ + L₃, fun k x hx hxr => ?_⟩
    let y : M := (Qv.Q.S.b_W k).map p₀
    have hy_w : y ∈ Set.range (Qv.Q.S.whitney k).framing := ⟨p₀.1, (Qv.Q.S.whitney k).agrees_boundary p₀⟩
    have hy_s1 : y ∈ (S1.T k).stage.toThickened.thickening :=
      (S1.T k).stage.toThickened.bdry_subset ⟨p₀, rfl⟩
    have hFromS1 : ∀ w ∈ (S1.T k).stage.toThickened.thickening, (r w).1 ≤ R + L₁ + L₂ →
        (r y).1 ≤ R + L₁ + L₂ + L₃ := fun w hw hwr => by
      have hd : |(r w).1 - (r y).1| ≤ L₃ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S1.stage1_small_capSep k w hw y hy_s1).le.trans (hL3 _ hwr)
      linarith [(abs_le.mp hd).1]
    have hFromGA : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GA k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisA j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisA_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GA k j).bodyCarrier :=
        ((S2_r1.GA k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inl j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    have hFromGB : ∀ (j : Fin (S1.T k).stage.toThickened.genus) (z : M),
        z ∈ (S2_r1.GB k j).bodyCarrier → (r z).1 ≤ R + L₁ → (r y).1 ≤ R + L₁ + L₂ + L₃ := fun j z hz hzr => by
      let w : M := ((S1.T k).stage.toThickened.basisB j).map p₀
      have hw_s1 : w ∈ (S1.T k).stage.toThickened.thickening :=
        (S1.T k).stage.toThickened.basisB_subset j ⟨p₀, rfl⟩
      have hw_G : w ∈ (S2_r1.GB k j).bodyCarrier :=
        ((S2_r1.GB k j).stage.toThickened.bdry_subset.trans
          (subset_union_left.trans subset_union_left)) ⟨p₀, rfl⟩
      have hd : |(r z).1 - (r w).1| ≤ L₂ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using
          (S2_r1.branchSmall k (.inr j) z (Or.inl hz) w (Or.inl hw_G)).le.trans (hL2 _ hzr)
      exact hFromS1 w hw_s1 (by linarith [(abs_le.mp hd).1])
    refine ⟨y, hy_w, ?_⟩
    rcases hx with ((hxS1 | hxGA) | hxGB) | hxTop
    · exact hFromS1 x hxS1 (by linarith)
    · rcases Set.mem_iUnion.mp hxGA with ⟨j, hj⟩
      exact hFromGA j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxGB with ⟨j, hj⟩
      exact hFromGB j x hj (by linarith)
    · rcases Set.mem_iUnion.mp hxTop with ⟨⟨t, rfl⟩, ht⟩
      let z : M := (extra05_topCapBdry S2_r1 t).map p₀
      have hz_top : z ∈ Set.range (topCap0 t).disc.framing := ⟨p₀.1, (topCap0 t).disc.agrees_boundary p₀⟩
      have hd : |(r x).1 - (r z).1| ≤ L₁ := by
        simpa [Subtype.dist_eq, Real.dist_eq] using (hTop0_small t x ht z hz_top).le.trans (hL1 _ hxr)
      have hzr : (r z).1 ≤ R + L₁ := by linarith [(abs_le.mp hd).1]
      have hz_body := v6attack_extra05_topCapBdry_sub_body S2_r1 t ⟨p₀, rfl⟩
      rcases t with ⟨k', j, b1, b2, i⟩
      cases b1
      · exact hFromGA j z hz_body hzr
      · exact hFromGB j z hz_body hzr
  have hBody_lf : LocallyFinite bodyK := hBT_lf.subset fun _ => subset_union_left
  have hTop_lf : LocallyFinite (fun t : Extra05TopCapIdx S2_r1 => Set.range (topCap0 t).disc.framing) := by
    intro x
    obtain ⟨U, hU, hfinK⟩ := (hBT_lf.subset fun _ => subset_union_right) x
    refine ⟨U, hU, ?_⟩
    have hFib (k : Qv.Q.S.κ) : ({t : Extra05TopCapIdx S2_r1 | t.1 = k}).Finite := by
      let f : (Σ (j : Fin (S1.T k).stage.toThickened.genus) (b1 : Bool) (_b2 : Bool),
          Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)) →
          Extra05TopCapIdx S2_r1 := fun ⟨j, b1, b2, i⟩ => ⟨k, j, b1, b2, i⟩
      refine (Set.finite_range f).subset ?_
      rintro ⟨l, j, b1, b2, i⟩ (rfl : l = k)
      exact ⟨⟨j, b1, b2, i⟩, rfl⟩
    refine (hfinK.biUnion fun k _ => hFib k).subset fun t ⟨y, hyT, hyU⟩ => ?_
    exact Set.mem_biUnion ⟨y, Set.mem_iUnion.mpr ⟨⟨t, rfl⟩, hyT⟩, hyU⟩ rfl
  exact ⟨hMB0_lf, hBody_lf, hTop_lf⟩

end Sub33Helpers

section Sub33MasterProof

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {K : Set M} {ι : Type}

/-- **Obstacle- & Scale-Parametric Simultaneous Push-Off & Move (`v6attack_sub33_round2SeparatedCores_gen`)**:
Given any clean Round-2 tubed Whitney family `(M_B0, topCap0, disc, Φ_col, φ_F, φ_G, ...)`
avoiding any obstacle `K_fill` containing `stage3WhitneyObstacle` and `exactNeckAndSlab`, plus
`hDisj_bB`, produces `Nonempty (Extra05Round2SeparatedCoresGen η_top Qv hLift S1 S2_r1)` at any
`η_top` with `η_r1, η_r2W ≤ chainControlRadius η_top 3`. -/
theorem v6attack_sub33_round2SeparatedCores_gen
    {η η_branch η_r1 η_r2W η_top : ControlRadius}
    (hη_r1 : ∀ t, η_r1 t ≤ chainControlRadius η_top 3 (by omega) t)
    (hη_r2W : ∀ t, η_r2W t ≤ chainControlRadius η_top 3 (by omega) t)
    {P : TwoScaleGenuineSmoothCInfDETInput r (p1aPieceInputRadius η) K ι}
    (Qv : P1APreparedStage3Output_v5 η P)
    (hLift : SwarmCliffordModelLiftEq_v5 Qv)
    (S1 : SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift)
    (S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 η_branch)
    {K_fill : Set M}
    (hStage3_sub : stage3WhitneyObstacle P Qv.Q.S.F' ⊆ K_fill)
    (hNeckSlab_sub : ∀ k, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k ⊆ K_fill)
    (M_B0 : ∀ k : Qv.Q.S.κ,
      SmoothCap4D (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)))
    (hMB0_collar : ∀ k (p : StandardHandle), (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖ →
      (M_B0 k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p))
    (hMB0_small : ∀ k, HasControlDiameter r η_r1 (Set.range (M_B0 k).disc.framing))
    (hMB0_outerCollar : ∀ k l,
      Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hMB0_whitney : ∀ k l,
      Disjoint (Set.range (M_B0 k).disc.core) (Set.range (Qv.Q.S.whitney l).core))
    (hMB0_tor : ∀ k l j,
      Disjoint ((S1.t l).torusMap j '' modelPuncturedTorus4D)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)))
    (hMB0_s2Body : ∀ k l j,
      Disjoint (S2_r1.GA l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)) ∧
      Disjoint (S2_r1.GB l j).bodyCarrier (SwarmV5.swarmRound2ExactDualCore Qv k (M_B0 k)))
    (topCap0 : ∀ t : Extra05TopCapIdx S2_r1, SmoothCap4D (extra05_topCapBdry S2_r1 t))
    (hTop0_finDP : ∀ t, (topCap0 t).disc.doublePoints.Finite)
    (hTop0_small : ∀ t, HasControlDiameter r η_r1 (Set.range (topCap0 t).disc.framing))
    (hTop0_ownBranch : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
      (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
      Disjoint (swarmTwoRoundOpenCap (topCap0 ⟨k, j, b1, b2, i⟩))
        ((S1.T k).stage.toThickened.thickening ∪
          if b1 then (S2_r1.GB k j).bodyCarrier else (S2_r1.GA k j).bodyCarrier))
    (hTop0_otherOwn : ∀ (k : Qv.Q.S.κ) (j : Fin (S1.T k).stage.toThickened.genus) (b1 b2 : Bool)
      (i : Fin (if b1 then (S2_r1.GB k j).stage.toThickened.genus else (S2_r1.GA k j).stage.toThickened.genus)),
      Disjoint (Set.range (topCap0 ⟨k, j, b1, b2, i⟩).disc.core)
        (if b1 then
          (⋃ j', (S2_r1.GA k j').bodyCarrier) ∪ (⋃ j' : {j' // j' ≠ j}, (S2_r1.GB k j'.1).bodyCarrier)
        else
          (⋃ j' : {j' // j' ≠ j}, (S2_r1.GA k j'.1).bodyCarrier) ∪ (⋃ j', (S2_r1.GB k j').bodyCarrier)))
    (hTop0_foreignBody : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
      Disjoint (Set.range (topCap0 t).disc.core)
        ((S1.T m).stage.toThickened.thickening ∪
          (⋃ j', (S2_r1.GA m j').bodyCarrier) ∪ (⋃ j', (S2_r1.GB m j').bodyCarrier)))
    (hTop0_ownCollar : ∀ t : Extra05TopCapIdx S2_r1,
      Disjoint (Set.range (topCap0 t).disc.core)
        ((Qv.Q.S.outerCollar t.1).collarMap '' outerCollarClosedHalf))
    (hTop0_foreignCollar : ∀ (t : Extra05TopCapIdx S2_r1) (m : Qv.Q.S.κ), m ≠ t.1 →
      Disjoint (Set.range (topCap0 t).disc.core) (Set.range (Qv.Q.S.outerCollar m).collarMap))
    (hTop0_clear_neckSlab : ∀ k (t : Extra05TopCapIdx S2_r1),
      Disjoint (Set.range (topCap0 t).disc.core) (SwarmV5.swarmRound2ModelExactNeckAndSlab Qv k))
    {Idx : Type}
    (topIdx : Idx → Extra05TopCapIdx S2_r1)
    (capBIdx : Idx → Qv.Q.S.κ)
    (uPos uNeg vPos vNeg : Idx → ClosedD2)
    (hCoverHits : ∀ (k : Qv.Q.S.κ) (t : Extra05TopCapIdx S2_r1) (u v : ClosedD2),
      (topCap0 t).disc.core u = (M_B0 k).disc.core v →
        ∃ i : Idx, topIdx i = t ∧ capBIdx i = k ∧
          ((u = uPos i ∧ v = vPos i) ∨ (u = uNeg i ∧ v = vNeg i)))
    (ρ_c : Idx → ℝ) (hρc0 : ∀ i, 0 < ρ_c i) (hρc1 : ∀ i, ρ_c i < 1 / 4)
    (Φ_col : Idx → Euc4 → M)
    (hΦ_sm : ∀ i, ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_inj : ∀ i, Set.InjOn (Φ_col i) (Metric.thickening (ρ_c i) parabLensBdry4D))
    (hΦ_bij : ∀ i, ∀ z ∈ Metric.thickening (ρ_c i) parabLensBdry4D,
      Function.Bijective (fderiv ℝ (chartAt Euc4 (Φ_col i z) ∘ Φ_col i) z))
    (φ_F φ_G : Idx → (Euc 2 ≃ₜ Euc 2))
    (hφG_cd : ∀ i, ContDiff ℝ ∞ (φ_G i)) (hφG_inv : ∀ i, ContDiff ℝ ∞ (φ_G i).symm)
    (δ_strip : Idx → ℝ) (hδs0 : ∀ i, 0 < δ_strip i) (_hδs_lt : ∀ i, δ_strip i < ρ_c i / 4)
    (hφF_pts : ∀ i, φ_F i (WithLp.toLp 2 ![(1 : ℝ), 0]) = (vPos i).1 ∧
      φ_F i (WithLp.toLp 2 ![(-1 : ℝ), 0]) = (vNeg i).1)
    (hφG_pts : ∀ i, φ_G i (WithLp.toLp 2 ![(0 : ℝ), 1]) = (uPos i).1 ∧
      φ_G i (WithLp.toLp 2 ![(0 : ℝ), -1]) = (uNeg i).1)
    (hφF_ball : ∀ i, φ_F i '' {p : Euc 2 | |p 0| ≤ 1 + δ_strip i ∧ |p 1| ≤ δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hφG_ball : ∀ i, φ_G i '' {p : Euc 2 | |p 0| ≤ δ_strip i ∧ |p 1| ≤ 1 + δ_strip i} ⊆ Metric.ball (0 : Euc 2) (1 / 2))
    (hΦ_sheetF : ∀ i, ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) = discCoreMap4D (M_B0 (capBIdx i)).disc (φ_F i (WithLp.toLp 2 ![s, t])))
    (hΦ_sheetG : ∀ i, ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) = discCoreMap4D (topCap0 (topIdx i)).disc (φ_G i (WithLp.toLp 2 ![t, s])))
    (hF_strip_clean : ∀ i k (v : ClosedD2), ∀ s t : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      (M_B0 k).disc.core v = Φ_col i (parabSheetF (WithLp.toLp 2 ![s, t])) →
        k = capBIdx i ∧ v.1 = φ_F i (WithLp.toLp 2 ![s, t]))
    (hG_strip_clean : ∀ i (u : ClosedD2), ∀ t s : ℝ, |s| ≤ 1 + δ_strip i → |t| ≤ δ_strip i →
      (topCap0 (topIdx i)).disc.core u = Φ_col i (parabSheetG (WithLp.toLp 2 ![t, s])) →
        u.1 = φ_G i (WithLp.toLp 2 ![t, s]))
    (disc : ∀ i, FramedWhitneyDiscOnCollar4D r η_r2W K_fill (ρ_c i) (Φ_col i))
    (hCol_lf : LocallyFinite fun i : Idx => (disc i).wCore '' parabLens2D)
    (hCol_bdry_pw : Pairwise fun i j : Idx =>
      Disjoint (Φ_col i '' Metric.thickening (ρ_c i) parabLensBdry4D)
        (Φ_col j '' Metric.thickening (ρ_c j) parabLensBdry4D))
    (hDisj_stage1 : ∀ i l, Disjoint ((disc i).wCore '' parabLens2D) (S1.T l).stage.toThickened.thickening)
    (hDisj_s2Body : ∀ i l j, Disjoint ((disc i).wCore '' parabLens2D)
      ((S2_r1.GA l j).bodyCarrier ∪ (S2_r1.GB l j).bodyCarrier))
    (hDisj_collar : ∀ i l, Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.outerCollar l).collarMap))
    (hDisj_whitney : ∀ i l, Disjoint ((disc i).wCore '' parabLens2D) (Set.range (Qv.Q.S.whitney l).core))
    (hDisc_open_slope_off_capBdy : ∀ (i : Idx) (k : Qv.Q.S.κ) (p_q : Euc 2) (v : ClosedD2),
      p_q ∈ parabLensInt2D → (disc i).wCore p_q = (M_B0 k).disc.core v →
      ∃ c : ℝ, |p_q 0 + c| < 1 ∧
        ∀ τ ∈ Set.Icc (0 : ℝ) 1,
          (disc i).wCore (parabGuidingArcDiffeo (p_q 0) (p_q 1) c (WithLp.toLp 2 ![(0 : ℝ), τ])) ∉
            Set.range (preparedCapBoundary (Qv.Q.transverseSurface k) (extra05_capBIdx Qv k)).map)
    (hDisc_fin_MB : ∀ i k,
      {pv : Euc 2 × ClosedD2 | pv.1 ∈ parabLensInt2D ∧ (disc i).wCore pv.1 = (M_B0 k).disc.core pv.2}.Finite)
    (hDisc_fin_top : ∀ i (t : Extra05TopCapIdx S2_r1),
      {pu : Euc 2 × ClosedD2 | pu.1 ∈ parabLensInt2D ∧ (disc i).wCore pu.1 = (topCap0 t).disc.core pu.2}.Finite)
    (hDisc_fin_cross : ∀ i j, i ≠ j →
      {pq : Euc 2 × Euc 2 | pq.1 ∈ parabLens2D ∧ pq.2 ∈ parabLens2D ∧ (disc i).wCore pq.1 = (disc j).wCore pq.2}.Finite)
    (hDisc_cross_int : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      (disc i).wCore p = (disc j).wCore q → p ∈ parabLensInt2D ∧ q ∈ parabLensInt2D)
    (hDisc_transv_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (M_B0 k).disc.core v →
        ‖(v : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (M_B0 k).disc) p v.1)
    (hDisc_transv_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (topCap0 t).disc.core u →
        ‖(u : Euc 2)‖ < 1 / 2 ∧ IsManifoldTransverseAt 4 (disc i).wCore (discCoreMap4D (topCap0 t).disc) p u.1)
    (hDisc_transv_cross : ∀ i j, i ≠ j → ∀ p ∈ parabLens2D, ∀ q ∈ parabLens2D,
      IsManifoldTransverseAt 4 (disc i).wCore (disc j).wCore p q)
    (hDisc_MB_no_dp_W : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (M_B0 k).disc.core v →
        ∀ p' ∈ parabLens2D, p' ≠ p → (disc i).wCore p' ≠ (disc i).wCore p)
    (hDisc_MB_no_dp_MB : ∀ i k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (M_B0 k).disc.core v →
        ∀ v' : ClosedD2, (M_B0 k).disc.core v' = (disc i).wCore p → v' = v)
    (hDisc_MB_no_cross : ∀ i j, i ≠ j → ∀ k (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ (disc j).wCore '' parabLens2D)
    (hDisc_MB_no_top : ∀ i k (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (v : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (M_B0 k).disc.core v → (disc i).wCore p ∉ Set.range (topCap0 t).disc.core)
    (hDisc_int_disj_Fstrip : ∀ i j, ∀ p ∈ parabLensInt2D, ∀ s t : ℝ,
      |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j → (disc i).wCore p ≠ Φ_col j (parabSheetF (WithLp.toLp 2 ![s, t])))
    (hDisc_int_disj_Garc_self : ∀ i, ∀ p ∈ parabLensInt2D, ∀ s : ℝ,
      |s| ≤ 1 + δ_strip i → (disc i).wCore p ≠ Φ_col i (parabSheetG (WithLp.toLp 2 ![0, s])))
    (hDisc_int_disj_Gstrip_ne : ∀ i j, i ≠ j → ∀ p ∈ parabLensInt2D, ∀ t s : ℝ,
      |s| ≤ 1 + δ_strip j → |t| ≤ δ_strip j → (disc i).wCore p ≠ Φ_col j (parabSheetG (WithLp.toLp 2 ![t, s])))
    (hDisc_top_no_dp_top : ∀ i (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2), p ∈ parabLensInt2D →
      (disc i).wCore p = (topCap0 t).disc.core u →
        ∀ u' : ClosedD2, (topCap0 t).disc.core u' = (disc i).wCore p → u' = u)
    (hDisc_top_no_cross : ∀ i j, i ≠ j → ∀ (t : Extra05TopCapIdx S2_r1) (p : Euc 2) (u : ClosedD2),
      p ∈ parabLensInt2D → (disc i).wCore p = (topCap0 t).disc.core u →
      (disc i).wCore p ∉ (disc j).wCore '' parabLens2D)
    (hDisc_cross_uniq : ∀ i, ∀ p ∈ parabLens2D, ∀ j₁ q₁ j₂ q₂,
      j₁ ≠ i → j₂ ≠ i → q₁ ∈ parabLens2D → q₂ ∈ parabLens2D →
      (disc i).wCore p = (disc j₁).wCore q₁ → (disc i).wCore p = (disc j₂).wCore q₂ → j₁ = j₂ ∧ q₁ = q₂) :
    Nonempty (Extra05Round2SeparatedCoresGen η_top Qv hLift S1 S2_r1) := by
  classical
  let : LocallyCompactSpace M := ChartedSpace.locallyCompactSpace Euc4 M
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Euc 2) 1)
  have : CompactSpace attachingRegion := by
    have hcl : IsClosed {p : StandardHandle | (p.1 : Euc 2) ∈ Metric.sphere (0 : Euc 2) 1} :=
      isClosed_sphere.preimage (continuous_subtype_val.comp continuous_fst)
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  have : CompactSpace outerCollarAnnulus := by
    have hcl : IsClosed {p : StandardHandle | (1 / 4 : ℝ) ≤ ‖(p.1 : Euc 2)‖} :=
      isClosed_le continuous_const (continuous_subtype_val.comp continuous_fst).norm
    exact isCompact_iff_compactSpace.mp hcl.isCompact
  -- Step 0: Shrink `r_top` to `≤ δ_strip i` and narrow 4D thickenings to be `LocallyFinite`!
  let disc0 : ∀ i : Idx, FramedWhitneyDiscOnCollar4D r η_r2W K_fill (ρ_c i) (Φ_col i) :=
    fun i => v6attack_shrink_rtop_whitney (disc i) (δ_strip i) (hδs0 i)
  have hr_proper : IsProperMap r := isProperMap_iff_tendsto_cocompact.mpr ⟨P.continuous_r, P.proper_r⟩
  obtain ⟨W, hW_core0, _, _, _, hW_rtop_le, _, hW_th_lf⟩ :=
    v6attack_exists_lf_narrow_whitney P.continuous_r hr_proper disc0 hCol_lf
      (fun _ => ∅) (fun _ => isClosed_empty) (fun _ => disjoint_empty _)
  have hW_core (i : Idx) : (W i).wCore = (disc i).wCore := hW_core0 i
  have hW_rtop_strip (i : Idx) : (W i).r_top ≤ δ_strip i :=
    (hW_rtop_le i).trans (min_le_right _ _)
  have hW_lf : LocallyFinite fun i : Idx => (W i).wCore '' parabLens2D := by
    simpa only [hW_core] using hCol_lf
  -- Step 0B: Locally-finite & closed obstacle unions.
  obtain ⟨hMB0_lf, hBody_lf, hTop0_lf⟩ :=
    v6attack_sub33_lf_families Qv hLift S1 S2_r1 M_B0 hMB0_small topCap0 hTop0_small
  let bodyK (l : Qv.Q.S.κ) : Set M :=
    (S1.T l).stage.toThickened.thickening ∪
      (⋃ j, (S2_r1.GA l j).bodyCarrier) ∪ (⋃ j, (S2_r1.GB l j).bodyCarrier)
  have hBodyK_cl (l : Qv.Q.S.κ) : IsClosed (bodyK l) :=
    (((S1.T l).stage.toThickened.isCompact_thickening.union
      (isCompact_iUnion fun j => (S2_r1.GA l j).isCompact_bodyCarrier)).union
      (isCompact_iUnion fun j => (S2_r1.GB l j).isCompact_bodyCarrier)).isClosed
  have hKobs_cl : IsClosed (stage3WhitneyObstacle P Qv.Q.S.F') :=
    P.isClosed_K_union_bdy.union
      ((Qv.Q.S.FG'_lf.subset fun i => (Qv.Q.S.F' i).range_core_subset.trans Set.subset_union_left).isClosed_iUnion
        fun i => (isCompact_range (Qv.Q.S.F' i).core.continuous).isClosed)
  have hNeckSlab_cl : IsClosed (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) :=
    (SwarmV5.swarm_torus_exactNeckAndSlab_union_closed_and_clear Qv hLift).1
  have hOuterCollar_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap) :=
    Qv.Q.S.outerCollar_lf.isClosed_iUnion fun l =>
      (isCompact_range (Qv.Q.S.outerCollar l).isEmbedding.continuous).isClosed
  have hWhitney_cl : IsClosed (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) :=
    (Qv.Q.S.whitney_lf.subset fun l => (Qv.Q.S.whitney l).range_core_subset).isClosed_iUnion
      fun l => (isCompact_range (Qv.Q.S.whitney l).core.continuous).isClosed
  have hTop0_union_cl : IsClosed (⋃ t : Extra05TopCapIdx S2_r1, Set.range (topCap0 t).disc.core) :=
    (hTop0_lf.subset fun t => (topCap0 t).disc.range_core_subset).isClosed_iUnion fun t =>
      (isCompact_range (topCap0 t).disc.core.continuous).isClosed
  -- Useful boundary-arc non-hit lemmas from `hCoverHits` + `hCol_bdry_pw` + `hΦ_inj`:
  have hLower_open_no_top (i : Idx) (p : Euc 2) (hp0 : |p 0| < 1) (hp1 : p 1 = p 0 ^ 2 - 1)
      (t : Extra05TopCapIdx S2_r1) (u : ClosedD2) :
      (W i).wCore p ≠ (topCap0 t).disc.core u := by
    intro hEq
    rw [hW_core i] at hEq
    have hF := v6attack_wCore_on_lower_bdry (disc i) hp0.le hp1
    rw [hF] at hEq
    have hq_mem : (WithLp.toLp 2 ![p 0, (0 : ℝ)] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ 1 + δ_strip i ∧ |q 1| ≤ δ_strip i} :=
      ⟨by simp; linarith [hδs0 i], by simp [(hδs0 i).le]⟩
    let v : ClosedD2 := ⟨φ_F i (WithLp.toLp 2 ![p 0, 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hφF_ball i ⟨_, hq_mem, rfl⟩))⟩
    have hFv : Φ_col i (parabSheetF (WithLp.toLp 2 ![p 0, 0])) = (M_B0 (capBIdx i)).disc.core v := by
      rw [hΦ_sheetF i (p 0) 0 (by linarith [hδs0 i]) (by simp [(hδs0 i).le]),
        v6attack_discCoreMap4D_eq_core (M_B0 (capBIdx i)) v]
    obtain ⟨j, _, hjk, hpair⟩ := hCoverHits (capBIdx i) t u v (hEq.symm.trans hFv)
    have hv_eq : ∃ sgn : ℝ, |sgn| = 1 ∧ v.1 = φ_F j (WithLp.toLp 2 ![sgn, 0]) := by
      rcases hpair with ⟨_, hv_p⟩ | ⟨_, hv_n⟩
      · exact ⟨1, by simp, by rw [hv_p]; exact (hφF_pts j).1.symm⟩
      · exact ⟨-1, by simp, by rw [hv_n]; exact (hφF_pts j).2.symm⟩
    obtain ⟨sgn, hsgn, hvs⟩ := hv_eq
    have hFj : Φ_col j (parabSheetF (WithLp.toLp 2 ![sgn, 0])) = (M_B0 (capBIdx i)).disc.core v := by
      have h1 := hΦ_sheetF j sgn 0 (by linarith [hδs0 j, hsgn]) (by simp [(hδs0 j).le])
      rw [← hvs, v6attack_discCoreMap4D_eq_core] at h1
      exact h1.trans (congrArg (fun k' => (M_B0 k').disc.core v) hjk)
    have hColEq : Φ_col i (parabSheetF (WithLp.toLp 2 ![p 0, 0])) =
        Φ_col j (parabSheetF (WithLp.toLp 2 ![sgn, 0])) := hFv.trans hFj.symm
    have hm_i : parabSheetF (WithLp.toLp 2 ![p 0, 0]) ∈ Metric.thickening (ρ_c i) parabLensBdry4D :=
      stage3_parabSheetF_mem_bdryThickening (hρc0 i) (by linarith [hρc1 i]) (p 0) 0
        (by linarith [hρc0 i]) (by simp; linarith [hρc0 i])
    have hm_j : parabSheetF (WithLp.toLp 2 ![sgn, 0]) ∈ Metric.thickening (ρ_c j) parabLensBdry4D :=
      stage3_parabSheetF_mem_bdryThickening (hρc0 j) (by linarith [hρc1 j]) sgn 0
        (by linarith [hρc0 j, hsgn]) (by simp; linarith [hρc0 j])
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hCol_bdry_pw hne) ⟨_, hm_i, rfl⟩ ⟨_, hm_j, hColEq.symm⟩
    subst hij
    have hpz := hΦ_inj i hm_i hm_j hColEq
    have hcoord := congrArg (fun z : Euc4 => z 1) hpz
    simp [parabSheetF] at hcoord
    rw [hcoord, hsgn] at hp0
    exact lt_irrefl 1 hp0
  have hUpper_open_no_MB0 (i : Idx) (p : Euc 2) (hp0 : |p 0| < 1) (hp1 : p 1 = 1 - p 0 ^ 2)
      (k : Qv.Q.S.κ) (v : ClosedD2) :
      (W i).wCore p ≠ (M_B0 k).disc.core v := by
    intro hEq
    rw [hW_core i] at hEq
    have hG := v6attack_wCore_on_upper_bdry (disc i) hp0.le hp1
    rw [hG] at hEq
    have hq_mem : (WithLp.toLp 2 ![(0 : ℝ), p 0] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ δ_strip i ∧ |q 1| ≤ 1 + δ_strip i} :=
      ⟨by simp [(hδs0 i).le], by simp; linarith [hδs0 i]⟩
    let u : ClosedD2 := ⟨φ_G i (WithLp.toLp 2 ![0, p 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hφG_ball i ⟨_, hq_mem, rfl⟩))⟩
    have hGu : Φ_col i (parabSheetG (WithLp.toLp 2 ![0, p 0])) = (topCap0 (topIdx i)).disc.core u := by
      rw [hΦ_sheetG i 0 (p 0) (by linarith [hδs0 i]) (by simp [(hδs0 i).le]),
        v6attack_discCoreMap4D_eq_core (topCap0 (topIdx i)) u]
    obtain ⟨j, hjt, _, hpair⟩ := hCoverHits k (topIdx i) u v (hGu.symm.trans hEq)
    have hu_eq : ∃ sgn : ℝ, |sgn| = 1 ∧ u.1 = φ_G j (WithLp.toLp 2 ![0, sgn]) := by
      rcases hpair with ⟨hu_p, _⟩ | ⟨hu_n, _⟩
      · exact ⟨1, by simp, by rw [hu_p]; exact (hφG_pts j).1.symm⟩
      · exact ⟨-1, by simp, by rw [hu_n]; exact (hφG_pts j).2.symm⟩
    obtain ⟨sgn, hsgn, hus⟩ := hu_eq
    have hGj : Φ_col j (parabSheetG (WithLp.toLp 2 ![0, sgn])) = (topCap0 (topIdx i)).disc.core u := by
      have h1 := hΦ_sheetG j 0 sgn (by linarith [hδs0 j, hsgn]) (by simp [(hδs0 j).le])
      rw [← hus, v6attack_discCoreMap4D_eq_core] at h1
      exact h1.trans (congrArg (fun t' => (topCap0 t').disc.core u) hjt)
    have hColEq : Φ_col i (parabSheetG (WithLp.toLp 2 ![0, p 0])) =
        Φ_col j (parabSheetG (WithLp.toLp 2 ![0, sgn])) := hGu.trans hGj.symm
    have hm_i : parabSheetG (WithLp.toLp 2 ![0, p 0]) ∈ Metric.thickening (ρ_c i) parabLensBdry4D :=
      stage3_parabSheetG_mem_bdryThickening (hρc0 i) (by linarith [hρc1 i]) 0 (p 0)
        (by linarith [hρc0 i]) (by simp; linarith [hρc0 i])
    have hm_j : parabSheetG (WithLp.toLp 2 ![0, sgn]) ∈ Metric.thickening (ρ_c j) parabLensBdry4D :=
      stage3_parabSheetG_mem_bdryThickening (hρc0 j) (by linarith [hρc1 j]) 0 sgn
        (by linarith [hρc0 j, hsgn]) (by simp; linarith [hρc0 j])
    have hij : i = j := by
      by_contra hne
      exact Set.disjoint_left.mp (hCol_bdry_pw hne) ⟨_, hm_i, rfl⟩ ⟨_, hm_j, hColEq.symm⟩
    subst hij
    have hpz := hΦ_inj i hm_i hm_j hColEq
    have hcoord := congrArg (fun z : Euc4 => z 1) hpz
    simp [parabSheetG] at hcoord
    rw [hcoord, hsgn] at hp0
    exact lt_irrefl 1 hp0
  -- ============================================================================
  -- STEP 1: Push `M_B0` off all Whitney interiors `(W i).wCore '' parabLensInt2D`
  -- ============================================================================
  let r_F (i : Idx) : ℝ := min ((W i).r_top / 8) (ρ_c i / 8)
  have hrF0 (i : Idx) : 0 < r_F i := lt_min (by linarith [(W i).hrtop_pos]) (by linarith [hρc0 i])
  have hrF_le_strip (i : Idx) : r_F i ≤ δ_strip i :=
    (min_le_left _ _).trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos])
  let A_F (i : Idx) : Set (Euc 2) := {q : Euc 2 | |q 0| ≤ 1 + r_F i ∧ |q 1| ≤ r_F i}
  let P_keep (k : Qv.Q.S.κ) : Set (Euc 2) :=
    ⋃ i : {i : Idx // capBIdx i = k}, φ_F i.1 '' A_F i.1
  have hCapB_fib_fin (k : Qv.Q.S.κ) : ({i : Idx | capBIdx i = k}).Finite := by
    refine (hW_lf.finite_nonempty_inter_compact (isCompact_range (M_B0 k).disc.core.continuous)).subset ?_
    intro i hik
    have h0_mem : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈
        {q : Euc 2 | |q 0| ≤ 1 + δ_strip i ∧ |q 1| ≤ δ_strip i} :=
      ⟨by simp; linarith [hδs0 i], by simp [(hδs0 i).le]⟩
    let v₀ : ClosedD2 := ⟨φ_F i (WithLp.toLp 2 ![0, 0]),
      Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hφF_ball i ⟨_, h0_mem, rfl⟩))⟩
    have hlo_mem : (WithLp.toLp 2 ![(0 : ℝ), -1] : Euc 2) ∈ parabLens2D := by
      refine ⟨by simp, by simp, by simp⟩
    have hEq : (W i).wCore (WithLp.toLp 2 ![0, -1]) = (M_B0 k).disc.core v₀ := by
      rw [hW_core i, v6attack_wCore_on_lower_bdry (disc i) (by simp) (by simp)]
      have h1 := hΦ_sheetF i 0 0 (by simp; linarith [hδs0 i]) (by simp [(hδs0 i).le])
      rw [v6attack_discCoreMap4D_eq_core (M_B0 (capBIdx i)) v₀] at h1
      exact h1.trans (congrArg (fun k' => (M_B0 k').disc.core v₀) hik)
    exact ⟨(M_B0 k).disc.core v₀, ⟨WithLp.toLp 2 ![0, -1], hlo_mem, hEq⟩, ⟨v₀, rfl⟩⟩
  have hPkeep_cl (k : Qv.Q.S.κ) : IsClosed (P_keep k) := by
    have : Finite {i : Idx // capBIdx i = k} := (hCapB_fib_fin k).to_subtype
    refine isClosed_iUnion_of_finite fun i => ?_
    have hAF_cpt : IsCompact (A_F i.1) := by
      have hsub : A_F i.1 ⊆ Metric.closedBall (0 : Euc 2) ((1 + r_F i.1) + r_F i.1) := fun q hq => by
        rw [mem_closedBall_zero_iff]
        have hsq : ‖q‖ ^ 2 = (q 0) ^ 2 + (q 1) ^ 2 := by
          rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
        have h1 : (q 0) ^ 2 ≤ (1 + r_F i.1) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 0), hrF0 i.1]) hq.1
        have h2 : (q 1) ^ 2 ≤ (r_F i.1) ^ 2 := by
          rw [← sq_abs]; exact sq_le_sq' (by linarith [abs_nonneg (q 1), hrF0 i.1]) hq.2
        nlinarith [norm_nonneg q, hrF0 i.1]
      have hcl : IsClosed (A_F i.1) :=
        (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
          (isClosed_le (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
      exact (isCompact_closedBall (0 : Euc 2) _).of_isClosed_subset hcl hsub
    exact (hAF_cpt.image (φ_F i.1).continuous).isClosed
  let L_shared : Set M :=
    stage3WhitneyObstacle P Qv.Q.S.F' ∪
      (⋃ m : Qv.Q.S.κ, SwarmV5.swarmRound2ModelExactNeckAndSlab Qv m) ∪
      (⋃ l : Qv.Q.S.κ, bodyK l) ∪
      (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.outerCollar l).collarMap)
  have hLshared_cl : IsClosed L_shared :=
    ((hKobs_cl.union hNeckSlab_cl).union (hBody_lf.isClosed_iUnion hBodyK_cl)).union hOuterCollar_cl
  have hW_disj_Lshared (i : Idx) : Disjoint ((W i).wCore '' parabLens2D) L_shared := by
    refine Disjoint.union_right (Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_) ?_
    · exact ((W i).disj_K.mono_left (fun _ ⟨p, hp, hEq⟩ => hEq ▸ v6attack_wCore_mem_thickening (W i) hp)).mono_right hStage3_sub
    · exact disjoint_iUnion_right.mpr fun m =>
        ((W i).disj_K.mono_left (fun _ ⟨p, hp, hEq⟩ => hEq ▸ v6attack_wCore_mem_thickening (W i) hp)).mono_right (hNeckSlab_sub m)
    · refine disjoint_iUnion_right.mpr fun l =>
        Disjoint.union_right (Disjoint.union_right ?_ ?_) ?_
      · rw [hW_core i]; exact hDisj_stage1 i l
      · exact disjoint_iUnion_right.mpr fun j => by
          rw [hW_core i]; exact (hDisj_s2Body i l j).mono_right subset_union_left
      · exact disjoint_iUnion_right.mpr fun j => by
          rw [hW_core i]; exact (hDisj_s2Body i l j).mono_right subset_union_right
    · exact disjoint_iUnion_right.mpr fun l => by rw [hW_core i]; exact hDisj_collar i l
  let K_avoid : Set M :=
    L_shared ∪ (⋃ l : Qv.Q.S.κ, Set.range (Qv.Q.S.whitney l).core) ∪
      (⋃ t : Extra05TopCapIdx S2_r1, Set.range (topCap0 t).disc.core)
  have hKavoid_cl : IsClosed K_avoid :=
    (hLshared_cl.union hWhitney_cl).union hTop0_union_cl
  let Z_W (i : Idx) : Set (Euc 2) :=
    {p ∈ parabLensInt2D | ∃ t u, (W i).wCore p = (topCap0 t).disc.core u} ∪
    {p ∈ parabLens2D | ∃ j : Idx, j ≠ i ∧ (W i).wCore p ∈ (W j).wCore '' parabLens2D}
  have hZ_fin (i : Idx) : (Z_W i).Finite := by
    have hT_fin : {t : Extra05TopCapIdx S2_r1 |
        ((W i).wCore '' parabLens2D ∩ Set.range (topCap0 t).disc.core).Nonempty}.Finite :=
      ((hTop0_lf.subset fun t => (topCap0 t).disc.range_core_subset).finite_nonempty_inter_compact
        (v6attack_wCore_isCompact (W i))).subset fun t ⟨y, hyW, hyT⟩ => ⟨y, hyT, hyW⟩
    have h1 : {p ∈ parabLensInt2D | ∃ t u, (W i).wCore p = (topCap0 t).disc.core u}.Finite := by
      refine (hT_fin.biUnion fun t _ => (hDisc_fin_top i t).image Prod.fst).subset ?_
      rintro p ⟨hp, t, u, hEq⟩
      rw [hW_core i] at hEq
      exact Set.mem_biUnion ⟨(disc i).wCore p, ⟨p, v6attack_parabLensInt2D_sub hp, by rw [hW_core i]⟩,
        ⟨u, hEq.symm⟩⟩ ⟨(p, u), ⟨hp, hEq⟩, rfl⟩
    have hJ_fin : {j : Idx | ((W i).wCore '' parabLens2D ∩ (W j).wCore '' parabLens2D).Nonempty}.Finite :=
      (hW_lf.finite_nonempty_inter_compact (v6attack_wCore_isCompact (W i))).subset
        fun j ⟨y, hyi, hyj⟩ => ⟨y, hyj, hyi⟩
    have h2 : {p ∈ parabLens2D | ∃ j : Idx, j ≠ i ∧ (W i).wCore p ∈ (W j).wCore '' parabLens2D}.Finite := by
      let S_j (j : Idx) : Set (Euc 2) :=
        {p ∈ parabLens2D | i ≠ j ∧ (disc i).wCore p ∈ (disc j).wCore '' parabLens2D}
      have hSj_fin (j : Idx) : (S_j j).Finite := by
        by_cases hne : i ≠ j
        · exact ((hDisc_fin_cross i j hne).image Prod.fst).subset
            fun p ⟨hp, _, q, hq, hEq⟩ => ⟨(p, q), ⟨hp, hq, hEq.symm⟩, rfl⟩
        · exact Set.finite_empty.subset fun p hp => absurd hp.2.1 hne
      refine (hJ_fin.biUnion fun j _ => hSj_fin j).subset ?_
      rintro p ⟨hp, j, hji, q, hq, hEq⟩
      exact Set.mem_biUnion ⟨(W i).wCore p, ⟨p, hp, rfl⟩, ⟨q, hq, hEq⟩⟩
        ⟨hp, hji.symm, q, hq, by simpa only [hW_core] using hEq⟩
    exact h1.union h2
  obtain ⟨M_B', hMB'_half, hMB'_keep, hMB'_mov, hMB'_clr, _, hMB'_small, hMB'_lf⟩ :=
    v6attack_depth1_push_lf_capB_collar_slope hη_r1 hη_r2W (fun _ _ => le_rfl)
      W hW_lf hW_th_lf hρc0 hρc1 hΦ_inj M_B0 hMB0_small hMB0_lf hKobs_cl hZ_fin
      (fun i p hp hmem => absurd hmem (Set.disjoint_left.mp
        ((hW_disj_Lshared i).mono_right (subset_union_left.trans (subset_union_left.trans subset_union_left)))
        ⟨p, hp, rfl⟩))
      hKavoid_cl
      (fun i p hp hlt hmem => by
        rcases hmem with (hL | hWh) | hTop
        · exact absurd hL (Set.disjoint_left.mp (hW_disj_Lshared i) ⟨p, hp, rfl⟩)
        · rcases Set.mem_iUnion.mp hWh with ⟨l, hl⟩
          have hD : Disjoint ((W i).wCore '' parabLens2D) (Set.range (Qv.Q.S.whitney l).core) := by
            rw [hW_core i]; exact hDisj_whitney i l
          exact absurd hl (Set.disjoint_left.mp hD ⟨p, hp, rfl⟩)
        · rcases Set.mem_iUnion.mp hTop with ⟨t, u, hu⟩
          by_cases hpint : p ∈ parabLensInt2D
          · exact Or.inl ⟨hpint, t, u, hu.symm⟩
          · have hpb : p 1 = p 0 ^ 2 - 1 := by
              by_contra hne
              have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hne)
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact hpint ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, hlt⟩
            have hp0_lt : |p 0| < 1 := by
              have h0sq : p 0 ^ 2 < 1 := by linarith
              exact abs_lt.mpr ⟨by nlinarith, by nlinarith⟩
            exact absurd hu.symm (hLower_open_no_top i p hp0_lt hpb t u))
      (fun i j hne p hp hmem => Or.inr ⟨hp, j, hne.symm, hmem⟩)
      (fun i p hp q hq0 hq1 hEq => by
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
        rw [hqv, hW_core i] at hEq
        exact absurd hEq (hDisc_int_disj_Fstrip i i p hp (q 0) (q 1)
          (hq0.trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos]))
          (hq1.trans (by linarith [hW_rtop_strip i, (W i).hrtop_pos]))))
      (fun _ => isOpen_univ) (fun _ _ _ _ _ => trivial)
      hPkeep_cl
      (fun k i u hu p hp hEq => by
        rcases Set.mem_iUnion.mp hu with ⟨⟨j, rfl⟩, q, hq, hqu⟩
        have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext a; fin_cases a <;> rfl
        have hFq : (M_B0 (capBIdx j)).disc.core u = Φ_col j (parabSheetF (WithLp.toLp 2 ![q 0, q 1])) := by
          rw [hΦ_sheetF j (q 0) (q 1) (hq.1.trans (by linarith [hrF_le_strip j])) (hq.2.trans (hrF_le_strip j)),
            ← hqv, hqu, v6attack_discCoreMap4D_eq_core (M_B0 (capBIdx j)) u]
        rw [hW_core i] at hEq
        exact hDisc_int_disj_Fstrip i j p hp (q 0) (q 1)
          (hq.1.trans (by linarith [hrF_le_strip j])) (hq.2.trans (hrF_le_strip j)) (hEq.symm.trans hFq))
      (fun k i => ((hDisc_fin_MB i k).image Prod.snd).subset fun u ⟨p, hp, hEq⟩ =>
        ⟨(p, u), ⟨hp, by rw [← hW_core i]; exact hEq.symm⟩, rfl⟩)
      (fun k i u p hp hEq => by
        rw [hW_core i] at hEq
        obtain ⟨hn, htr⟩ := hDisc_transv_MB i k p u hp hEq.symm
        refine ⟨hn, ?_,
          fun p' hp' hne => by rw [hW_core i]; exact hDisc_MB_no_dp_W i k p u hp hEq.symm p' hp' hne,
          fun u' hu' => hDisc_MB_no_dp_MB i k p u hp hEq.symm u' (by rw [← hW_core i]; exact hu'),
          by rw [hW_core i]; exact htr,
          by simpa only [hW_core] using hDisc_open_slope_off_capBdy i k p u hp hEq.symm⟩
        rintro (⟨_, t, u', hT⟩ | ⟨_, j, hji, hC⟩)
        · rw [hW_core i] at hT
          exact hDisc_MB_no_top i k t p u hp hEq.symm ⟨u', hT.symm⟩
        · rw [hW_core i] at hC
          have hC' : (disc i).wCore p ∈ (disc j).wCore '' parabLens2D := by simpa only [hW_core] using hC
          exact hDisc_MB_no_cross i j hji.symm k p u hp hEq.symm hC')
  have hMB'_collar (k : Qv.Q.S.κ) (p : StandardHandle) (hp : (1 / 2 : ℝ) ≤ ‖(p.1 : Euc 2)‖) :
      (M_B' k).disc.framing p = (Qv.Q.cornerChart k).chart.scaledEmbed (swarmModelMeridianB.framing p) :=
    (hMB'_half k p hp).trans (hMB0_collar k p hp)
  -- ============================================================================
  -- STEP 2: For each Stage-2 top cap `t`, sequentially Whitney-move `topCap0 t`
  -- ============================================================================
  let K_MB'_off (i : Idx) : Set M :=
    (⋃ k : {k : Qv.Q.S.κ // k ≠ capBIdx i}, Set.range (M_B' k.1).disc.core) ∪
    ((M_B' (capBIdx i)).disc.core '' {v : ClosedD2 | v.1 ∉ φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}})
  have hKMB'_off_cl (i : Idx) : IsClosed (K_MB'_off i) := by
    have h1 : IsClosed (⋃ k : {k : Qv.Q.S.κ // k ≠ capBIdx i}, Set.range (M_B' k.1).disc.core) :=
      ((hMB'_lf.subset fun k => (M_B' k).disc.range_core_subset).comp_injective
        Subtype.val_injective).isClosed_iUnion fun k =>
        (isCompact_range (M_B' k.1).disc.core.continuous).isClosed
    have hopenQ : IsOpen {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i} :=
      (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.abs continuous_const).inter
        (isOpen_lt (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.abs continuous_const)
    have hopenImg : IsOpen (φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}) :=
      (φ_F i).isOpenMap _ hopenQ
    have hclV : IsClosed {v : ClosedD2 | v.1 ∉ φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i}} :=
      hopenImg.isClosed_compl.preimage continuous_subtype_val
    exact h1.union (hclV.isCompact.image (M_B' (capBIdx i)).disc.core.continuous).isClosed
  have hW_disj_KMB'_off (i : Idx) : Disjoint ((W i).wCore '' parabLens2D) (K_MB'_off i) := by
    rw [Set.disjoint_left]
    rintro _ ⟨p, hp, rfl⟩ hmem
    have hAnalyze : ∀ (k : Qv.Q.S.κ) (v : ClosedD2), (M_B' k).disc.core v = (W i).wCore p →
        k = capBIdx i ∧ v.1 ∈ φ_F i '' {q : Euc 2 | |q 0| < 1 + r_F i ∧ |q 1| < r_F i} := by
      intro k v hEq
      have hsame : (M_B' k).disc.core v = (M_B0 k).disc.core v := by
        rcases hMB'_mov k v with h | ⟨_, hnoW⟩
        · exact h
        · exact absurd ⟨p, hp, hEq.symm⟩ (hnoW i)
      have hnot_int : p ∉ parabLensInt2D := fun hpint => hMB'_clr k i p hpint v hEq
      have hEq0 : (M_B0 k).disc.core v = (W i).wCore p := hsame.symm.trans hEq
      have hbdry : p 1 = p 0 ^ 2 - 1 ∨ p 1 = 1 - p 0 ^ 2 := by
        by_contra hnb; push Not at hnb
        have h1 : p 0 ^ 2 - 1 < p 1 := lt_of_le_of_ne hp.2.1 (Ne.symm hnb.1)
        have h2 : p 1 < 1 - p 0 ^ 2 := lt_of_le_of_ne hp.2.2 hnb.2
        have h0sq : p 0 ^ 2 < 1 := by linarith
        exact hnot_int ⟨abs_lt.mpr ⟨by nlinarith, by nlinarith⟩, h1, h2⟩
      have hlo : p 1 = p 0 ^ 2 - 1 := by
        rcases hbdry with h1 | h1
        · exact h1
        · by_cases hlt : |p 0| < 1
          · exact absurd hEq0.symm (hUpper_open_no_MB0 i p hlt h1 k v)
          · have hsq : p 0 ^ 2 = 1 := by
              have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
              rw [← sq_abs, hab]; norm_num
            linarith
      rw [hW_core i, v6attack_wCore_on_lower_bdry (disc i) hp.1 hlo] at hEq0
      obtain ⟨hk, hv⟩ := hF_strip_clean i k v (p 0) 0 (by linarith [hp.1, hδs0 i]) (by simp [(hδs0 i).le]) hEq0
      refine ⟨hk, WithLp.toLp 2 ![p 0, 0], ⟨by simp; linarith [hp.1, hrF0 i], by simp [hrF0 i]⟩, hv.symm⟩
    rcases hmem with hFor | ⟨v, hv_out, hEq⟩
    · rcases Set.mem_iUnion.mp hFor with ⟨⟨k, hkne⟩, v, hEq⟩
      exact hkne (hAnalyze k v hEq).1
    · exact hv_out (hAnalyze (capBIdx i) v hEq).2
  have hEachTop : ∀ t : Extra05TopCapIdx S2_r1, ∃ A' : SmoothCap4D (extra05_topCapBdry S2_r1 t),
      A'.disc.doublePoints.Finite ∧
      HasControlDiameter r η_top (Set.range A'.disc.framing) ∧
      (∀ (S_ob : Set M), S_ob ⊆ L_shared → Disjoint (swarmTwoRoundOpenCap (topCap0 t)) S_ob →
        Disjoint (swarmTwoRoundOpenCap A') S_ob) ∧
      (∀ (S_ob : Set M), S_ob ⊆ L_shared → Disjoint (Set.range (topCap0 t).disc.core) S_ob →
        Disjoint (Set.range A'.disc.core) S_ob) ∧
      (∀ k : Qv.Q.S.κ, Disjoint (Set.range A'.disc.core)
        (SwarmV5.swarmRound2ExactDualCore Qv k (M_B' k))) := by
    intro t
    have hIt_fin : ({i : Idx | topIdx i = t}).Finite := by
      refine (hW_lf.finite_nonempty_inter_compact (isCompact_range (topCap0 t).disc.core.continuous)).subset ?_
      intro i hit
      have h0_mem : (WithLp.toLp 2 ![(0 : ℝ), 0] : Euc 2) ∈
          {q : Euc 2 | |q 0| ≤ δ_strip i ∧ |q 1| ≤ 1 + δ_strip i} :=
        ⟨by simp [(hδs0 i).le], by simp; linarith [hδs0 i]⟩
      let u₀ : ClosedD2 := ⟨φ_G i (WithLp.toLp 2 ![0, 0]),
        Metric.ball_subset_closedBall (Metric.ball_subset_ball (by norm_num) (hφG_ball i ⟨_, h0_mem, rfl⟩))⟩
      have hhi_mem : (WithLp.toLp 2 ![(0 : ℝ), 1] : Euc 2) ∈ parabLens2D := by
        refine ⟨by simp, by simp, by simp⟩
      have hEq : (W i).wCore (WithLp.toLp 2 ![0, 1]) = (topCap0 t).disc.core u₀ := by
        rw [hW_core i, v6attack_wCore_on_upper_bdry (disc i) (by simp) (by simp)]
        have h1 := hΦ_sheetG i 0 0 (by simp; linarith [hδs0 i]) (by simp [(hδs0 i).le])
        rw [v6attack_discCoreMap4D_eq_core (topCap0 (topIdx i)) u₀] at h1
        exact h1.trans (congrArg (fun t' => (topCap0 t').disc.core u₀) hit)
      exact ⟨(topCap0 t).disc.core u₀, ⟨WithLp.toLp 2 ![0, 1], hhi_mem, hEq⟩, ⟨u₀, rfl⟩⟩
    let s : Finset Idx := hIt_fin.toFinset
    let e : Fin s.card ≃ {i : Idx // i ∈ s} := s.equivFin.symm
    let idx : Fin s.card → Idx := fun a => (e a).1
    have hidx_inj : Function.Injective idx := fun a b h => e.injective (Subtype.ext h)
    have hidx_top (a : Fin s.card) : topIdx (idx a) = t := hIt_fin.mem_toFinset.mp (e a).2
    have hCoreTopEq (a : Fin s.card) (u : ClosedD2) :
        (topCap0 (topIdx (idx a))).disc.core u = (topCap0 t).disc.core u :=
      congrArg (fun t' => (topCap0 t').disc.core u) (hidx_top a)
    have hDiscCoreMapEq (a : Fin s.card) (x : Euc 2) :
        discCoreMap4D (topCap0 (topIdx (idx a))).disc x = discCoreMap4D (topCap0 t).disc x :=
      congrArg (fun t' => discCoreMap4D (topCap0 t').disc x) (hidx_top a)
    let δ_s (a : Fin s.card) : ℝ := min (δ_strip (idx a)) (ρ_c (idx a) / 8)
    have hδs'_pos (a : Fin s.card) : 0 < δ_s a := lt_min (hδs0 _) (by linarith [hρc0 (idx a)])
    have hδs'_le_strip (a : Fin s.card) : δ_s a ≤ δ_strip (idx a) := min_le_left _ _
    have hδs'_le_rho (a : Fin s.card) : δ_s a ≤ ρ_c (idx a) / 8 := min_le_right _ _
    have hBdy_sub_L : Set.range (extra05_topCapBdry S2_r1 t).map ⊆ L_shared := by
      refine (v6attack_extra05_topCapBdry_sub_body S2_r1 t).trans ?_
      intro y hy
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.1, ?_⟩))
      cases hb : t.2.2.1
      · simp only [hb, Bool.false_eq_true, ↓reduceIte] at hy
        exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, hy⟩))
      · simp only [hb, ↓reduceIte] at hy
        exact Or.inr (Set.mem_iUnion.mpr ⟨t.2.1, hy⟩)
    obtain ⟨t_0, s_0, A', S_all, hts, _, hSdisj, _, hout, hin, _, hopen, hfinDP, hSmall⟩ :=
      v6attack_cancel_cap_patch_seq P.orient hη_r1 hη_r2W s.card (topCap0 t) (hTop0_finDP t) (hTop0_small t)
        (fun _ _ => le_rfl) hδs'_pos (fun a => hρc0 (idx a)) (fun a => hρc1 (idx a)) hδs'_le_rho
        (fun a => hΦ_sm (idx a)) (fun a => hΦ_inj (idx a)) (fun a => hΦ_bij (idx a))
        (fun a => W (idx a)) (fun a => hrF0 (idx a)) (fun _ => le_rfl)
        (fun a => φ_G (idx a)) (fun a => hφG_cd (idx a)) (fun a => hφG_inv (idx a))
        (fun a _ ⟨p, hp, hpeq⟩ => hφG_ball (idx a)
          ⟨p, ⟨hp.1.trans (hδs'_le_strip a), hp.2.trans (by linarith [hδs'_le_strip a])⟩, hpeq⟩)
        (fun a b hab => by
          dsimp only
          rw [Set.disjoint_left]
          rintro u ⟨p, hp, rfl⟩ ⟨q, hq, hqu⟩
          have hpv : p = WithLp.toLp 2 ![p 0, p 1] := by ext c; fin_cases c <;> rfl
          have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
          have h1 : Φ_col (idx a) (parabSheetG p) = discCoreMap4D (topCap0 t).disc (φ_G (idx a) p) := by
            rw [hpv]
            exact (hΦ_sheetG (idx a) (p 0) (p 1) (hp.2.trans (by linarith [hδs'_le_strip a]))
              (hp.1.trans (hδs'_le_strip a))).trans (hDiscCoreMapEq a _)
          have h2 : Φ_col (idx b) (parabSheetG q) = discCoreMap4D (topCap0 t).disc (φ_G (idx b) q) := by
            rw [hqv]
            exact (hΦ_sheetG (idx b) (q 0) (q 1) (hq.2.trans (by linarith [hδs'_le_strip b]))
              (hq.1.trans (hδs'_le_strip b))).trans (hDiscCoreMapEq b _)
          have hm1 : parabSheetG p ∈ Metric.thickening (ρ_c (idx a)) parabLensBdry4D := by
            rw [hpv]
            exact stage3_parabSheetG_mem_bdryThickening (hρc0 _) (by linarith [hρc1 (idx a)]) (p 0) (p 1)
              (hp.2.trans (by linarith [hδs'_le_rho a])) (hp.1.trans (hδs'_le_rho a))
          have hm2 : parabSheetG q ∈ Metric.thickening (ρ_c (idx b)) parabLensBdry4D := by
            rw [hqv]
            exact stage3_parabSheetG_mem_bdryThickening (hρc0 _) (by linarith [hρc1 (idx b)]) (q 0) (q 1)
              (hq.2.trans (by linarith [hδs'_le_rho b])) (hq.1.trans (hδs'_le_rho b))
          exact Set.disjoint_left.mp (hCol_bdry_pw fun h => hab (hidx_inj h))
            ⟨_, hm1, rfl⟩ ⟨_, hm2, (h2.trans (hqu ▸ h1.symm))⟩)
        (fun a b hab => hCol_bdry_pw fun h => hab (hidx_inj h))
        (fun a t0 s0 hs0 ht0 =>
          (hΦ_sheetG (idx a) t0 s0 (hs0.trans (by linarith [hδs'_le_strip a]))
            (ht0.trans (hδs'_le_strip a))).trans (hDiscCoreMapEq a _))
        (fun a u t0 s0 hs0 ht0 hEq =>
          hG_strip_clean (idx a) u t0 s0 (hs0.trans (by linarith [hδs'_le_strip a]))
            (ht0.trans (hδs'_le_strip a)) ((hCoreTopEq a u).trans hEq))
        (fun a p hp q hq0 hq1 hEq => by
          have hqv : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
          rw [hqv, hW_core (idx a)] at hEq
          exact hDisc_int_disj_Fstrip (idx a) (idx a) p hp (q 0) (q 1)
            (hq0.trans (by linarith [hrF_le_strip (idx a)])) (hq1.trans (hrF_le_strip (idx a))) hEq)
        (fun a p hp s0 hs0 => by
          rw [hW_core (idx a)]
          exact hDisc_int_disj_Garc_self (idx a) p hp s0 (hs0.trans (by linarith [hδs'_le_strip a])))
        (fun a b hab p hp t0 s0 hs0 ht0 => by
          rw [hW_core (idx a)]
          exact hDisc_int_disj_Gstrip_ne (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp t0 s0
            (hs0.trans (by linarith [hδs'_le_strip b])) (ht0.trans (hδs'_le_strip b)))
        (fun a => by simpa only [hW_core] using hDisc_fin_top (idx a) t)
        (fun a p hp u hEq => by
          rw [hW_core (idx a)] at hEq ⊢
          exact hDisc_transv_top (idx a) t p u hp hEq)
        (fun a p hp u hEq u' hu' => by
          rw [hW_core (idx a)] at hEq hu'
          exact hDisc_top_no_dp_top (idx a) t p u hp hEq u' hu')
        (fun a b hab p hp u hEq hmem => by
          rw [hW_core (idx a)] at hEq hmem
          have hmem' : (disc (idx a)).wCore p ∈ (disc (idx b)).wCore '' parabLens2D := by
            simpa only [hW_core] using hmem
          exact hDisc_top_no_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) t p u hp hEq hmem')
        (fun a p hp u hEq => by
          have hhi : p 1 = 1 - p 0 ^ 2 := by
            rcases hp.2 with hlo | hhi
            · by_cases hlt : |p 0| < 1
              · exact absurd hEq (hLower_open_no_top (idx a) p hlt hlo t u)
              · have hsq : p 0 ^ 2 = 1 := by
                  have hab : |p 0| = 1 := le_antisymm hp.1 (not_lt.mp hlt)
                  rw [← sq_abs, hab]; norm_num
                linarith
            · exact hhi
          rw [hW_core (idx a), v6attack_wCore_on_upper_bdry (disc (idx a)) hp.1 hhi] at hEq
          exact ⟨hhi, hG_strip_clean (idx a) u 0 (p 0) (by linarith [hp.1, hδs0 (idx a)])
            (by simp [(hδs0 (idx a)).le]) ((hCoreTopEq a u).trans hEq.symm)⟩)
        (fun a b hab p hp q hq hEq => by
          rw [hW_core, hW_core] at hEq
          exact hDisc_cross_int (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq hEq)
        (fun a b hab p hp q hq => by
          rw [hW_core, hW_core]
          exact hDisc_transv_cross (idx a) (idx b) (fun h => hab (hidx_inj h)) p hp q hq)
        (fun a p hp b₁ q₁ b₂ q₂ hb₁ hb₂ hq₁ hq₂ h1 h2 => by
          rw [hW_core, hW_core] at h1 h2
          have ⟨hj, hq⟩ := hDisc_cross_uniq (idx a) p hp (idx b₁) q₁ (idx b₂) q₂
            (fun h => hb₁ (hidx_inj h)) (fun h => hb₂ (hidx_inj h)) hq₁ hq₂ h1 h2
          exact ⟨hidx_inj hj, hq⟩)
        (K_disj := fun a => L_shared ∪ K_MB'_off (idx a)) (L_global := L_shared)
        (fun a => hLshared_cl.union (hKMB'_off_cl (idx a))) hLshared_cl
        (fun a => (hW_disj_Lshared (idx a)).union_right (hW_disj_KMB'_off (idx a)))
        (fun a => hW_disj_Lshared (idx a))
        (subset_union_left.trans (subset_union_left.trans subset_union_left))
        hBdy_sub_L
    let P_G (a : Fin s.card) : Set (Euc 2) := {p : Euc 2 | |p 0| ≤ t_0 a ∧ |p 1| ≤ s_0 a}
    refine ⟨A', hfinDP, hSmall, ?_, ?_, ?_⟩
    · intro S_ob hSob hD0
      exact ((hD0.union_left (hSdisj.mono_right hSob)).mono_left hopen)
    · intro S_ob hSob hD0
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ hxS
      by_cases hmem : ∃ a : Fin s.card, x.1 ∈ φ_G (idx a) '' P_G a
      · rcases hmem with ⟨a, ha⟩
        exact (hin a x ha).1 (Or.inl (hSob hxS))
      · push Not at hmem
        rw [hout x hmem] at hxS
        exact Set.disjoint_left.mp hD0 ⟨x, rfl⟩ hxS
    · intro k
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      rw [Set.disjoint_left]; rintro _ ⟨x, rfl⟩ (hNS | ⟨v, _, hv⟩)
      · by_cases hmem : ∃ a : Fin s.card, x.1 ∈ φ_G (idx a) '' P_G a
        · rcases hmem with ⟨a, ha⟩
          exact (hin a x ha).1 (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, hNS⟩)))))
        · push Not at hmem
          rw [hout x hmem] at hNS
          exact Set.disjoint_left.mp (hTop0_clear_neckSlab k t) ⟨x, rfl⟩ hNS
      · by_cases hmem : ∃ a : Fin s.card, x.1 ∈ φ_G (idx a) '' P_G a
        · rcases hmem with ⟨a, ha⟩
          obtain ⟨hnoK, hnoF⟩ := hin a x ha
          by_cases hk : k = capBIdx (idx a)
          · subst hk
            by_cases hv_in : v.1 ∈ φ_F (idx a) '' {q : Euc 2 | |q 0| < 1 + r_F (idx a) ∧ |q 1| < r_F (idx a)}
            · rcases hv_in with ⟨q, hq, hqv⟩
              have hv_keep : v.1 ∈ P_keep (capBIdx (idx a)) :=
                Set.mem_iUnion.mpr ⟨⟨idx a, rfl⟩, q, ⟨hq.1.le, hq.2.le⟩, hqv⟩
              have hsame := hMB'_keep (capBIdx (idx a)) v hv_keep
              have hqv' : q = WithLp.toLp 2 ![q 0, q 1] := by ext c; fin_cases c <;> rfl
              have hEqF : (M_B' (capBIdx (idx a))).disc.core v = Φ_col (idx a) (parabSheetF q) := by
                rw [hsame, hqv']
                have h1 := hΦ_sheetF (idx a) (q 0) (q 1)
                  (hq.1.le.trans (by linarith [hrF_le_strip (idx a)])) (hq.2.le.trans (hrF_le_strip (idx a)))
                rw [← hqv', hqv, v6attack_discCoreMap4D_eq_core (M_B0 (capBIdx (idx a))) v] at h1
                exact h1.symm
              exact hnoF q hq.1.le hq.2.le (hv.symm.trans hEqF)
            · exact hnoK (Or.inr (Or.inr ⟨v, hv_in, hv⟩))
          · exact hnoK (Or.inr (Or.inl (Set.mem_iUnion.mpr ⟨⟨k, hk⟩, v, hv⟩)))
        · push Not at hmem
          rw [hout x hmem] at hv
          have hsame : (M_B' k).disc.core v = (M_B0 k).disc.core v := by
            rcases hMB'_mov k v with h | ⟨hnoK, _⟩
            · exact h
            · exact absurd (Or.inr (Set.mem_iUnion.mpr ⟨t, ⟨x, hv.symm⟩⟩) : (M_B' k).disc.core v ∈ K_avoid) hnoK
          obtain ⟨i, hit, _, hpair⟩ := hCoverHits k t x v (hv.symm.trans hsame)
          have his : i ∈ s := hIt_fin.mem_toFinset.mpr hit
          let a : Fin s.card := e.symm ⟨i, his⟩
          have ha_eq : idx a = i := congrArg Subtype.val (e.apply_symm_apply ⟨i, his⟩)
          refine hmem a ?_
          rw [ha_eq]
          rcases hpair with ⟨rfl, _⟩ | ⟨rfl, _⟩
          · exact ⟨WithLp.toLp 2 ![0, 1], ⟨by simp [(hts a).1.le], by simp [(hts a).2.2.1.le]⟩, (hφG_pts i).1⟩
          · exact ⟨WithLp.toLp 2 ![0, -1], ⟨by simp [(hts a).1.le], by simp [(hts a).2.2.1.le]⟩, (hφG_pts i).2⟩
  choose topCap' hTopFinDP hTopSmall hTopOpenDisj hTopCoreDisj hTopCore_clear using hEachTop
  -- Assemble `Extra05Round2SeparatedCoresGen`!
  refine ⟨{
    topCap' := topCap'
    hTopFinDP := hTopFinDP
    hTopSmall := hTopSmall
    hTopOwnBranch := fun k j b1 b2 i => hTopOpenDisj ⟨k, j, b1, b2, i⟩ _ (by
      rintro y (hS | hB)
      · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, Or.inl (Or.inl hS)⟩))
      · refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
        cases b1
        · exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩))
        · exact Or.inr (Set.mem_iUnion.mpr ⟨j, hB⟩)) (hTop0_ownBranch k j b1 b2 i)
    hTopOtherOwn := fun k j b1 b2 i => hTopCoreDisj ⟨k, j, b1, b2, i⟩ _ (by
      intro y hy
      refine Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨k, ?_⟩))
      cases b1
      · rcases hy with hA | hB
        · rcases Set.mem_iUnion.mp hA with ⟨j', hj'⟩
          exact Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩))
        · exact Or.inr hB
      · rcases hy with hA | hB
        · exact Or.inl (Or.inr hA)
        · rcases Set.mem_iUnion.mp hB with ⟨j', hj'⟩
          exact Or.inr (Set.mem_iUnion.mpr ⟨j'.1, hj'⟩)) (hTop0_otherOwn k j b1 b2 i)
    hTopForeignBody := fun t m hm => hTopCoreDisj t _
      (fun _ hy => Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩))) (hTop0_foreignBody t m hm)
    hTopOwnCollar := fun t => hTopCoreDisj t _
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨t.1, Set.image_subset_range _ _ hy⟩)) (hTop0_ownCollar t)
    hTopForeignCollar := fun t m hm => hTopCoreDisj t _
      (fun _ hy => Or.inr (Set.mem_iUnion.mpr ⟨m, hy⟩)) (hTop0_foreignCollar t m hm)
    M_B' := M_B'
    hMB'_collar := hMB'_collar
    hMB'_small := hMB'_small
    hMB'_outerCollar := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hl
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hl; exact Set.disjoint_left.mp (hMB0_outerCollar k l) ⟨u, rfl⟩ hl
      · exact hnoK (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩))))
    hMB'_whitney := fun k l => by
      rw [Set.disjoint_left]; rintro _ ⟨u, rfl⟩ hl
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hl; exact Set.disjoint_left.mp (hMB0_whitney k l) ⟨u, rfl⟩ hl
      · exact hnoK (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, hl⟩)))
    hTor_clear := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      refine Disjoint.union_right
        ((hMB0_tor k l j).mono_right (extra05_neckSlab_sub_exactDualCore Qv k (M_B0 k) (hMB0_collar k))) ?_
      rw [Set.disjoint_left]; rintro _ hT ⟨u, _, hu⟩
      rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
      · rw [hsame] at hu
        exact Set.disjoint_left.mp (hMB0_tor k l j) hT (Or.inr ⟨u, hu⟩)
      · have hS1 : (M_B' k).disc.core u ∈ (S1.T l).stage.toThickened.thickening := by
          rw [hu, S1.stage1_thickening_eq l]; exact Or.inr (Set.mem_iUnion.mpr ⟨j, hT⟩)
        exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l, Or.inl (Or.inl hS1)⟩)))))
    hS2Body_clear := fun k l j => by
      rw [extra05_exactDualCore_eq_neckSlab_union_innerCore Qv k (M_B' k) (hMB'_collar k)]
      constructor
      · refine Disjoint.union_right
          ((hMB0_s2Body k l j).1.mono_right (extra05_neckSlab_sub_exactDualCore Qv k (M_B0 k) (hMB0_collar k))) ?_
        rw [Set.disjoint_left]; rintro _ hG ⟨u, _, hu⟩
        rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
        · rw [hsame] at hu
          exact Set.disjoint_left.mp (hMB0_s2Body k l j).1 hG (Or.inr ⟨u, hu⟩)
        · exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,
            Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨j, hu ▸ hG⟩))⟩)))))
      · refine Disjoint.union_right
          ((hMB0_s2Body k l j).2.mono_right (extra05_neckSlab_sub_exactDualCore Qv k (M_B0 k) (hMB0_collar k))) ?_
        rw [Set.disjoint_left]; rintro _ hG ⟨u, _, hu⟩
        rcases hMB'_mov k u with hsame | ⟨hnoK, _⟩
        · rw [hsame] at hu
          exact Set.disjoint_left.mp (hMB0_s2Body k l j).2 hG (Or.inr ⟨u, hu⟩)
        · exact hnoK (Or.inl (Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨l,
            Or.inr (Set.mem_iUnion.mpr ⟨j, hu ▸ hG⟩)⟩)))))
    hTopCore_clear := fun k t => hTopCore_clear t k
  }⟩

end Sub33MasterProof

#print axioms v6attack_sub33_round2SeparatedCores_gen

end Poincare4DModern.Core
