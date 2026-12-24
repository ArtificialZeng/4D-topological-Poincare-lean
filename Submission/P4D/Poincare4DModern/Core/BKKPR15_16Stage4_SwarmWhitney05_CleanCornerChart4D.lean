import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmWhitney03_CornerChart4D
import Submission.P4D.Poincare4DModern.Core.BKKPR15_16Stage4_SwarmShiftedClifford4D

set_option maxSynthPendingDepth 3

noncomputable section


/-!
# Swarm Whitney 05 — clean corner charts and the lifted Clifford model at every Whitney corner

Module 03 gives a `SmoothTransverseChart` at every Whitney corner. Its planes lie inside the two
`F'` sheets (`planeA_subset`, `planeB_subset`), but the chart ball may also meet other parts of the
obstacle `stage3WhitneyObstacle P S.F'`. Then `swarmLiftCliffordModel` cannot be applied: its
arguments `hObsBody` / `hObsPunc` ask the lifted Clifford body and puncture to miss the obstacle.

This module builds, **unconditionally for every `S : Stage3CleanDualOutput P δ_3`, every control
radius and either corner**, a corner chart in the literal type of
`P1APreparedStage3Output_piece.cornerChart` that is **clean** on the scaled ball of radius `4`:
- every obstacle point `scaledEmbed z` with `‖z‖ ≤ 4` has `z ∈ PlaneA ∪ PlaneB`;
- conversely `scaledEmbed (PlaneA ∩ closedBall 0 4)` lies in the first sheet and
  `scaledEmbed (PlaneB ∩ closedBall 0 4)` in the second.

So inside the chart ball the obstacle is exactly the two straightened coordinate planes.

Proof.
- **Generic clean chart** (`swarmW05_exists_cleanTransverseChart`). The library's straightening
  `exists_euc4_smooth_transverse_straightening` gives a local diffeomorphism `ph` with
  `ph (z, 0) = e₀ (g₁ (x₁ + z))` and `ph (0, w) = e₀ (g₂ (x₂ + w))` on a ball of radius `R`. Suppose the
  obstacle is covered by a closed set `Rest` (not containing the corner) together with the two sheet
  pieces `g₁ '' ball x₁ R` and `g₂ '' ball x₂ R`. Shrink the chart radius to `R' ≤ R` so that the chart
  ball misses `Rest`. A sheet point `g₁ y` in the chart ball is then `e₀.symm (ph w)` and also
  `e₀.symm (ph (y - x₁, 0))`, and `ph` is injective, so `w` lies in `PlaneA`.
- **Stage 3 remainder** (`swarmW05Rest`). `K ∪ ⋃ boundary` together with the cores of the `F'` discs
  minus the two open parameter balls around the paired points. It is closed because `FG'_lf` is
  locally finite and the pieces are compact. It misses the corner by `no_triple`: a third preimage of
  the corner would be a triple point.

Consequences:
- `swarmW05_body_clear`, `swarmW05_puncture_clear`: the lifted model body and puncture miss the
  obstacle, because both lie in `cliffordTubularNhd 1 ⊆ ball 0 2` and that set misses both planes
  (`swarmW05_tubNhd_disjoint_planes`).
- `swarmW05CliffordModel`: **`swarmLiftCliffordModel` instantiated unconditionally at every Whitney
  corner of every `S`**, with obstacle `stage3WhitneyObstacle P S.F'`.
- `swarmW05_body_hit_of_quarterNormalForm`: suppose a Whitney disc core meets the scaled ball of radius
  `4` exactly in the model quarter `ModelWhitneyQuarter`. Then the lifted body core meets that disc
  exactly at `scaledEmbed (cliffordParam 1 (0, 0))`. This is the hypothesis form of the piece's
  `body_hit`.

Not provided here: that the Whitney discs of `S` are in the quarter normal form in this chart. That
depends on how the Whitney discs are built (`SwarmW02WhitneyDiscObligation`, Module 04).
-/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Core

open Set Metric Topology Function Filter
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-! ## Section 1: model facts — the Clifford tube misses both coordinate planes -/

section Model

/-- The open tube `cliffordTubularNhd 1` misses both coordinate planes. On `PlaneA` the second
radius is `0`, and on `PlaneB` the first radius is `0`. Either way one summand is already `1`. -/
theorem swarmW05_tubNhd_disjoint_planes :
    Disjoint (DiffTop.cliffordTubularNhd 1) (PlaneA ∪ PlaneB) := by
  rw [Set.disjoint_left]
  intro z hz hzP
  have h : (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1) ^ 2 +
      (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1) ^ 2 < (1 / 2 : ℝ) ^ 2 := hz
  have hs0 : Real.sqrt ((0 : ℝ) ^ 2 + 0 ^ 2) = 0 := by norm_num
  rcases hzP with hA | hB
  · have h2 : z 2 = 0 := hA.1
    have h3 : z 3 = 0 := hA.2
    rw [h2, h3, hs0] at h
    nlinarith [sq_nonneg (Real.sqrt (z 0 ^ 2 + z 1 ^ 2) - 1)]
  · have h0 : z 0 = 0 := hB.1
    have h1 : z 1 = 0 := hB.2
    rw [h0, h1, hs0] at h
    nlinarith [sq_nonneg (Real.sqrt (z 2 ^ 2 + z 3 ^ 2) - 1)]

/-- The shifted Clifford model body misses both coordinate planes. -/
theorem swarmW05_body_disjoint_planes :
    Disjoint swarmModelStage.toThickened.thickening (PlaneA ∪ PlaneB) :=
  swarmW05_tubNhd_disjoint_planes.mono_left swarmModelStage_thickening_subset_tubNhd

/-- The shifted Clifford model puncture misses both coordinate planes. -/
theorem swarmW05_puncture_disjoint_planes :
    Disjoint (Set.range swarmModelPuncture.framing) (PlaneA ∪ PlaneB) :=
  swarmW05_tubNhd_disjoint_planes.mono_left swarmModelPuncture_framing_subset_tubNhd

lemma swarmW05_body_subset_closedBall4 :
    swarmModelStage.toThickened.thickening ⊆ Metric.closedBall (0 : Euc4) 4 :=
  swarmModelStage_thickening_subset_ball2.trans
    ((Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall)

lemma swarmW05_puncture_subset_closedBall4 :
    Set.range swarmModelPuncture.framing ⊆ Metric.closedBall (0 : Euc4) 4 := by
  rintro _ ⟨p, rfl⟩
  change swarmModelPunctureExt (handleToEuc4 p) ∈ _
  exact Metric.ball_subset_closedBall
    (Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4) (swarmModelPunctureExt_mem_ball2 _))

end Model

/-! ## Section 2: vectors in the two coordinate planes -/

section PlaneVectors

/-- `(v₀, v₁, 0, 0) ∈ PlaneA`. -/
lemma swarmW05_vecA_mem (v : Euc 2) :
    (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) ∈ PlaneA := by
  refine ⟨?_, ?_⟩ <;> simp

/-- `(0, 0, v₀, v₁) ∈ PlaneB`. -/
lemma swarmW05_vecB_mem (v : Euc 2) :
    (WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1] : Euc4) ∈ PlaneB := by
  refine ⟨?_, ?_⟩ <;> simp

lemma swarmW05_projLeft_vecA (v : Euc 2) :
    projLeft (rfl : 2 + 2 = 4) (WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4) = v := by
  ext i
  fin_cases i <;> simp [projLeft_apply]

lemma swarmW05_projRight_vecB (v : Euc 2) :
    projRight (rfl : 2 + 2 = 4) (WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1] : Euc4) = v := by
  ext i
  fin_cases i <;> simp [projRight_apply]

lemma swarmW05_norm_vecA (v : Euc 2) :
    ‖(WithLp.toLp 2 ![v 0, v 1, (0 : ℝ), 0] : Euc4)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]
  simp

lemma swarmW05_norm_vecB (v : Euc 2) :
    ‖(WithLp.toLp 2 ![(0 : ℝ), 0, v 0, v 1] : Euc4)‖ = ‖v‖ := by
  rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq, Fin.sum_univ_four, Fin.sum_univ_two]
  simp

lemma swarmW05_smul_mem_planeA {c : ℝ} {z : Euc4} (hz : z ∈ PlaneA) : c • z ∈ PlaneA := by
  refine ⟨?_, ?_⟩
  · change c * z 2 = 0
    rw [hz.1, mul_zero]
  · change c * z 3 = 0
    rw [hz.2, mul_zero]

lemma swarmW05_smul_mem_planeB {c : ℝ} {z : Euc4} (hz : z ∈ PlaneB) : c • z ∈ PlaneB := by
  refine ⟨?_, ?_⟩
  · change c * z 0 = 0
    rw [hz.1, mul_zero]
  · change c * z 1 = 0
    rw [hz.2, mul_zero]

lemma swarmW05_mem_planeA_of_smul {c : ℝ} (hc : c ≠ 0) {z : Euc4} (hz : c • z ∈ PlaneA) :
    z ∈ PlaneA := by
  have h2 : c * z 2 = 0 := hz.1
  have h3 : c * z 3 = 0 := hz.2
  exact ⟨(mul_eq_zero.mp h2).resolve_left hc, (mul_eq_zero.mp h3).resolve_left hc⟩

lemma swarmW05_mem_planeB_of_smul {c : ℝ} (hc : c ≠ 0) {z : Euc4} (hz : c • z ∈ PlaneB) :
    z ∈ PlaneB := by
  have h0 : c * z 0 = 0 := hz.1
  have h1 : c * z 1 = 0 := hz.2
  exact ⟨(mul_eq_zero.mp h0).resolve_left hc, (mul_eq_zero.mp h1).resolve_left hc⟩

end PlaneVectors

/-! ## Section 3: the generic clean straightening chart -/

section CleanChart

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- `e₀.trans ph.symm` lies in the maximal atlas when `ph` is `C^∞` in both directions (the same
statement as the private helper of `TransverseChartAndFramedDisc4D`). -/
lemma swarmW05_trans_symm_mem_maximalAtlas
    {e₀ : OpenPartialHomeomorph M Euc4}
    (he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M)
    {ph : OpenPartialHomeomorph Euc4 Euc4}
    (hph_cd : ContDiffOn ℝ ∞ ph ph.source)
    (hph_symm_cd : ContDiffOn ℝ ∞ ph.symm ph.target) :
    e₀.trans ph.symm ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M := by
  refine (e₀.trans ph.symm).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · have he₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ e₀.source :=
      contMDiffOn_of_mem_maximalAtlas he₀
    have hps_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ph.symm ph.target :=
      hph_symm_cd.contMDiffOn
    exact hps_cd.comp (he₀_cd.mono Set.inter_subset_left) (fun _ hx => hx.2)
  · have he₀s_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀.symm e₀.target :=
      contMDiffOn_symm_of_mem_maximalAtlas he₀
    have hp_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ ph ph.source :=
      hph_cd.contMDiffOn
    exact he₀s_cd.comp (hp_cd.mono Set.inter_subset_left) (fun _ hz => hz.2)

/-- **Generic clean transverse chart.** Two `C^∞` surfaces `g₁, g₂` cross transversely at
`p = g₁ x₁ = g₂ x₂ ∉ K`. Suppose that for every `ρ > 0` an obstacle `Obs` is covered by a closed set
missing `p` together with the two sheet pieces `g₁ '' ball x₁ ρ` and `g₂ '' ball x₂ ρ`. Then there is
a `SmoothTransverseChart` at `p` whose scaled ball of radius `4` meets `Obs` only in the two
coordinate planes. Both planes, up to radius `4`, lie in the sheets. -/
theorem swarmW05_exists_cleanTransverseChart
    {r : M → HalfLine} (hr : Continuous r) (δ : ControlRadius)
    {K : Set M} (hK : IsClosed K)
    {g₁ g₂ : Euc 2 → M}
    (hg₁ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₁)
    (hg₂ : ContMDiff (𝓘(ℝ, Euc 2)) (𝓘(ℝ, Euc4)) ∞ g₂)
    {U₁ U₂ : Set (Euc 2)} (hU₁ : IsOpen U₁) (hU₂ : IsOpen U₂)
    {x₁ x₂ : Euc 2} (hx₁ : x₁ ∈ U₁) (hx₂ : x₂ ∈ U₂)
    (hEq : g₁ x₁ = g₂ x₂) {p : M} (hp : g₁ x₁ = p) (hpK : p ∉ K)
    (htrans : IsManifoldTransverseAt 4 g₁ g₂ x₁ x₂)
    {Obs : Set M}
    (hObs : ∀ ρ : ℝ, 0 < ρ → ∃ Rest : Set M, IsClosed Rest ∧ p ∉ Rest ∧
      Obs ⊆ Rest ∪ g₁ '' Metric.ball x₁ ρ ∪ g₂ '' Metric.ball x₂ ρ) :
    ∃ T : SmoothTransverseChart r δ K (g₁ '' U₁) (g₂ '' U₂) p,
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, T.chart.scaledEmbed z ∈ Obs → z ∈ PlaneA ∪ PlaneB) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA → T.chart.scaledEmbed z ∈ g₁ '' U₁) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB → T.chart.scaledEmbed z ∈ g₂ '' U₂) := by
  classical
  subst hp
  let e₀ := chartAt Euc4 (g₁ x₁)
  have he₀ : e₀ ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    IsManifold.chart_mem_maximalAtlas (I := 𝓘(ℝ, Euc4)) (n := ∞) (g₁ x₁)
  have hp_src : g₁ x₁ ∈ e₀.source := mem_chart_source Euc4 (g₁ x₁)
  have hp_src₂ : g₂ x₂ ∈ e₀.source := hEq ▸ hp_src
  have htr_e₀ : IsTransverseAt (e₀ ∘ g₁) (e₀ ∘ g₂) x₁ x₂ :=
    (isManifoldTransverseAt_iff_chart hg₁.contMDiffAt hg₂.contMDiffAt he₀ hp_src hp_src₂).mp
      htrans
  -- Open parameter domains on which the chart compositions are `C^∞`.
  let V₁ : Set (Euc 2) := U₁ ∩ g₁ ⁻¹' e₀.source
  let V₂ : Set (Euc 2) := U₂ ∩ g₂ ⁻¹' e₀.source
  have hV₁_open : IsOpen V₁ := hg₁.continuous.continuousOn.isOpen_inter_preimage hU₁ e₀.open_source
  have hV₂_open : IsOpen V₂ := hg₂.continuous.continuousOn.isOpen_inter_preimage hU₂ e₀.open_source
  have hx₁V : x₁ ∈ V₁ := ⟨hx₁, hp_src⟩
  have hx₂V : x₂ ∈ V₂ := ⟨hx₂, hp_src₂⟩
  have he₀_cd : ContMDiffOn (𝓘(ℝ, Euc4)) (𝓘(ℝ, Euc4)) ∞ e₀ e₀.source :=
    contMDiffOn_of_mem_maximalAtlas he₀
  have h1_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₁) V₁ :=
    contMDiffOn_iff_contDiffOn.mp (he₀_cd.comp hg₁.contMDiffOn Set.inter_subset_right)
  have h2_cd : ContDiffOn ℝ ∞ (e₀ ∘ g₂) V₂ :=
    contMDiffOn_iff_contDiffOn.mp (he₀_cd.comp hg₂.contMDiffOn Set.inter_subset_right)
  -- The control neighbourhood, exactly as in `exists_maxSmoothTransverseChart_of_manifold_transverse`.
  have hη_pos : 0 < δ (r (g₁ x₁)) / 3 := by linarith [δ.pos (r (g₁ x₁))]
  have hδ_cont : Continuous (fun x : M => δ (r x)) := δ.continuous_toFun.comp hr
  let W_ctrl : Set M :=
    {x : M | dist (r x) (r (g₁ x₁)) < δ (r (g₁ x₁)) / 3 ∧ 2 / 3 * δ (r (g₁ x₁)) < δ (r x)}
  have hW_ctrl_open : IsOpen W_ctrl :=
    (isOpen_lt (hr.dist continuous_const) continuous_const).inter
      (isOpen_lt continuous_const hδ_cont)
  have hp_ctrl : g₁ x₁ ∈ W_ctrl := by
    refine ⟨by simpa [dist_self] using hη_pos, ?_⟩
    linarith [δ.pos (r (g₁ x₁))]
  let W_M : Set M := (e₀.source ∩ Kᶜ) ∩ W_ctrl
  have hW_M_open : IsOpen W_M := (e₀.open_source.inter hK.isOpen_compl).inter hW_ctrl_open
  have hp_WM : g₁ x₁ ∈ W_M := ⟨⟨hp_src, hpK⟩, hp_ctrl⟩
  let W_euc : Set Euc4 := e₀.target ∩ e₀.symm ⁻¹' W_M
  have hW_euc_open : IsOpen W_euc :=
    e₀.continuousOn_symm.isOpen_inter_preimage e₀.open_target hW_M_open
  have hp_Weuc : (e₀ ∘ g₁) x₁ ∈ W_euc :=
    ⟨e₀.map_source hp_src, by
      change e₀.symm (e₀ (g₁ x₁)) ∈ W_M
      rw [e₀.left_inv hp_src]
      exact hp_WM⟩
  -- Straighten both sheets.
  obtain ⟨ph, R, hR_pos, hph_cd, hph_symm_cd, hR_src, hph0, hR_W, hPlaneA, hPlaneB⟩ :=
    exists_euc4_smooth_transverse_straightening hV₁_open hV₂_open h1_cd h2_cd
      hx₁V hx₂V (congrArg e₀ hEq) htr_e₀ hW_euc_open hp_Weuc
  -- The closed remainder for the sheet radius `R`.
  obtain ⟨Rest, hRest_closed, hpRest, hObsSub⟩ := hObs R hR_pos
  have h0src : (0 : Euc4) ∈ ph.source := hR_src (Metric.mem_closedBall_self hR_pos.le)
  have hph0' : ph 0 = e₀ (g₁ x₁) := hph0
  have hF0 : e₀.symm (ph 0) = g₁ x₁ := by rw [hph0']; exact e₀.left_inv hp_src
  have hcont : ContinuousAt (fun z => e₀.symm (ph z)) 0 := by
    have h1 : ContinuousAt ph 0 := ph.continuousAt h0src
    have h2 : ContinuousAt e₀.symm (ph 0) := by
      rw [hph0']
      exact e₀.continuousAt_symm (e₀.map_source hp_src)
    exact h2.comp h1
  have hnhds : (fun z => e₀.symm (ph z)) ⁻¹' Restᶜ ∈ 𝓝 (0 : Euc4) := by
    refine hcont.preimage_mem_nhds (hRest_closed.isOpen_compl.mem_nhds ?_)
    change e₀.symm (ph 0) ∉ Rest
    rw [hF0]
    exact hpRest
  obtain ⟨ε, hε_pos, hε_sub⟩ := Metric.mem_nhds_iff.mp hnhds
  -- Shrink the chart radius so that the chart ball misses `Rest`.
  let R' : ℝ := min R (ε / 2)
  have hR'_pos : 0 < R' := lt_min hR_pos (half_pos hε_pos)
  have hR'_le : R' ≤ R := min_le_left _ _
  have hsubR : Metric.closedBall (0 : Euc4) R' ⊆ Metric.closedBall 0 R :=
    Metric.closedBall_subset_closedBall hR'_le
  have hR'_rest : ∀ z ∈ Metric.closedBall (0 : Euc4) R', e₀.symm (ph z) ∉ Rest := by
    intro z hz
    have hzε : z ∈ Metric.ball (0 : Euc4) ε :=
      Metric.mem_ball.mpr (lt_of_le_of_lt (Metric.mem_closedBall.mp hz)
        (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hε_pos)))
    have := hε_sub hzε
    exact this
  -- The chart.
  let e_new : OpenPartialHomeomorph M Euc4 := e₀.trans ph.symm
  have he_new_max : e_new ∈ IsManifold.maximalAtlas (𝓘(ℝ, Euc4)) ∞ M :=
    swarmW05_trans_symm_mem_maximalAtlas he₀ hph_cd hph_symm_cd
  have hcb_tgt : Metric.closedBall (0 : Euc4) R' ⊆ e_new.target := by
    intro z hz
    change z ∈ ph.symm.target ∧ ph.symm.symm z ∈ e₀.target
    exact ⟨hR_src (hsubR hz), (hR_W ⟨z, hsubR hz, rfl⟩).1⟩
  have hdisj_K : Disjoint (e_new.symm '' Metric.closedBall (0 : Euc4) R') K := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hmemK
    have hWM : e₀.symm (ph z) ∈ W_M := (hR_W ⟨z, hsubR hz, rfl⟩).2
    exact hWM.1.2 hmemK
  let C : MaxSmoothChart4D M K :=
    { e := e_new
      e_mem_maximalAtlas := he_new_max
      center := 0
      radius := R'
      radius_pos := hR'_pos
      scale := R' / 8
      scale_pos := by positivity
      closedBall_subset_target := hcb_tgt
      disjoint_K := hdisj_K }
  have hT_emb : ∀ z, C.toSmoothChart4D.scaledEmbed z = e₀.symm (ph ((R' / 8) • z)) := fun z => by
    change e₀.symm (ph ((0 : Euc4) + (R' / 8) • z)) = _
    rw [zero_add]
  have hscale4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (R' / 8) • z ∈ Metric.closedBall (0 : Euc4) R' := fun z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity : (0 : ℝ) < R' / 8)]
    nlinarith
  have hR8 : R' / 8 ≠ 0 := (by positivity : (0 : ℝ) < R' / 8).ne'
  -- Planes lie in the sheets, up to scaled radius `4`.
  have hA4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
      e₀.symm (ph ((R' / 8) • z)) ∈ g₁ '' U₁ := by
    intro z hz hzA
    have hw : (R' / 8) • z ∈ Metric.closedBall (0 : Euc4) R := hsubR (hscale4 z hz)
    obtain ⟨hmem, hph_eq⟩ := hPlaneA _ hw (swarmW05_smul_mem_planeA hzA)
    refine ⟨x₁ + projLeft (rfl : 2 + 2 = 4) ((R' / 8) • z), hmem.1, ?_⟩
    rw [hph_eq]
    exact (e₀.left_inv hmem.2).symm
  have hB4 : ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
      e₀.symm (ph ((R' / 8) • z)) ∈ g₂ '' U₂ := by
    intro z hz hzB
    have hw : (R' / 8) • z ∈ Metric.closedBall (0 : Euc4) R := hsubR (hscale4 z hz)
    obtain ⟨hmem, hph_eq⟩ := hPlaneB _ hw (swarmW05_smul_mem_planeB hzB)
    refine ⟨x₂ + projRight (rfl : 2 + 2 = 4) ((R' / 8) • z), hmem.1, ?_⟩
    rw [hph_eq]
    exact (e₀.left_inv hmem.2).symm
  -- Cleanliness: an obstacle point in the scaled ball of radius `4` lies on a plane.
  have hclean : ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      e₀.symm (ph ((R' / 8) • z)) ∈ Obs → z ∈ PlaneA ∪ PlaneB := by
    intro z hz hzObs
    have hwR' : (R' / 8) • z ∈ Metric.closedBall (0 : Euc4) R' := hscale4 z hz
    have hwR : (R' / 8) • z ∈ Metric.closedBall (0 : Euc4) R := hsubR hwR'
    have hwT : ph ((R' / 8) • z) ∈ e₀.target := (hR_W ⟨_, hwR, rfl⟩).1
    have he₀q : e₀ (e₀.symm (ph ((R' / 8) • z))) = ph ((R' / 8) • z) := e₀.right_inv hwT
    rcases hObsSub hzObs with (hRest | ⟨y, hy, hyq⟩) | ⟨y, hy, hyq⟩
    · exact absurd hRest (hR'_rest _ hwR')
    · left
      have hz'A := swarmW05_vecA_mem (y - x₁)
      have hz'R : (WithLp.toLp 2 ![(y - x₁) 0, (y - x₁) 1, (0 : ℝ), 0] : Euc4) ∈
          Metric.closedBall (0 : Euc4) R := by
        rw [mem_closedBall_zero_iff, swarmW05_norm_vecA]
        exact (mem_ball_iff_norm.mp hy).le
      obtain ⟨_, hph'⟩ := hPlaneA _ hz'R hz'A
      rw [swarmW05_projLeft_vecA, add_sub_cancel] at hph'
      have heq : ph (WithLp.toLp 2 ![(y - x₁) 0, (y - x₁) 1, (0 : ℝ), 0] : Euc4) =
          ph ((R' / 8) • z) := by
        rw [hph']
        change e₀ (g₁ y) = _
        rw [hyq, he₀q]
      have hzw := ph.injOn (hR_src hz'R) (hR_src hwR) heq
      rw [hzw] at hz'A
      exact swarmW05_mem_planeA_of_smul hR8 hz'A
    · right
      have hz'B := swarmW05_vecB_mem (y - x₂)
      have hz'R : (WithLp.toLp 2 ![(0 : ℝ), 0, (y - x₂) 0, (y - x₂) 1] : Euc4) ∈
          Metric.closedBall (0 : Euc4) R := by
        rw [mem_closedBall_zero_iff, swarmW05_norm_vecB]
        exact (mem_ball_iff_norm.mp hy).le
      obtain ⟨_, hph'⟩ := hPlaneB _ hz'R hz'B
      rw [swarmW05_projRight_vecB, add_sub_cancel] at hph'
      have heq : ph (WithLp.toLp 2 ![(0 : ℝ), 0, (y - x₂) 0, (y - x₂) 1] : Euc4) =
          ph ((R' / 8) • z) := by
        rw [hph']
        change e₀ (g₂ y) = _
        rw [hyq, he₀q]
      have hzw := ph.injOn (hR_src hz'R) (hR_src hwR) heq
      rw [hzw] at hz'B
      exact swarmW05_mem_planeB_of_smul hR8 hz'B
  -- Assemble the transverse chart.
  have hball1 : Metric.closedBall (0 : Euc4) 1 ⊆ Metric.closedBall (0 : Euc4) 4 :=
    Metric.closedBall_subset_closedBall (by norm_num)
  refine ⟨{
    chart := C.toSmoothChart4D
    center_eq := by rw [hT_emb, smul_zero, hF0]
    scale_four := by change 4 * (R' / 8) < R'; linarith
    imgBall_small := ?_
    planeA_subset := ?_
    planeB_subset := ?_ }, ?_, ?_, ?_⟩
  · rintro _ ⟨z₁, hz₁, rfl⟩ _ ⟨z₂, hz₂, rfl⟩
    have hw1 : e₀.symm (ph z₁) ∈ W_ctrl := (hR_W ⟨z₁, hsubR hz₁, rfl⟩).2.2
    have hw2 : e₀.symm (ph z₂) ∈ W_ctrl := (hR_W ⟨z₂, hsubR hz₂, rfl⟩).2.2
    calc dist (r (e₀.symm (ph z₁))) (r (e₀.symm (ph z₂)))
        ≤ dist (r (e₀.symm (ph z₁))) (r (g₁ x₁)) + dist (r (g₁ x₁)) (r (e₀.symm (ph z₂))) :=
          dist_triangle _ _ _
      _ = dist (r (e₀.symm (ph z₁))) (r (g₁ x₁)) + dist (r (e₀.symm (ph z₂))) (r (g₁ x₁)) := by
          rw [dist_comm (r (g₁ x₁))]
      _ < δ (r (g₁ x₁)) / 3 + δ (r (g₁ x₁)) / 3 := add_lt_add hw1.1 hw2.1
      _ = 2 / 3 * δ (r (g₁ x₁)) := by ring
      _ < δ (r (e₀.symm (ph z₁))) := hw1.2
  · rintro _ ⟨z, ⟨hzA, hz1⟩, rfl⟩
    rw [hT_emb]
    exact hA4 z (hball1 hz1) hzA
  · rintro _ ⟨z, ⟨hzB, hz1⟩, rfl⟩
    rw [hT_emb]
    exact hB4 z (hball1 hz1) hzB
  · intro z hz hzObs
    rw [hT_emb] at hzObs
    exact hclean z hz hzObs
  · intro z hz hzA
    rw [hT_emb]
    exact hA4 z hz hzA
  · intro z hz hzB
    rw [hT_emb]
    exact hB4 z hz hzB

end CleanChart

/-! ## Section 4: clean corner charts at every Whitney corner of a Stage 3 output -/

section Stage3

variable {M : Type} [MetricSpace M] [SecondCountableTopology M]
  [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]
  {r : M → HalfLine} {δ_geom δ_3 : ControlRadius} {K : Set M} {ι : Type}
  {P : TwoScaleGenuineSmoothCInfDETInput r δ_geom K ι}

/-- The obstacle with the two open parameter balls of radius `ρ` around `x₁` (on disc `a`) and `x₂`
(on disc `b`) cut out of the `F'` cores. -/
def swarmW05Rest (S : Stage3CleanDualOutput P δ_3) (a b : ι) (x₁ x₂ : Euc 2) (ρ : ℝ) : Set M :=
  (K ∪ ⋃ j, Set.range (P.boundary j).map) ∪
    ⋃ i, (S.F' i).core '' {y : ClosedD2 |
      ¬ ((i = a ∧ (y : Euc 2) ∈ Metric.ball x₁ ρ) ∨ (i = b ∧ (y : Euc 2) ∈ Metric.ball x₂ ρ))}

/-- The remainder is closed: the `F'` family is locally finite and each piece is compact. -/
theorem swarmW05Rest_closed (S : Stage3CleanDualOutput P δ_3) (a b : ι) (x₁ x₂ : Euc 2)
    (ρ : ℝ) : IsClosed (swarmW05Rest S a b x₁ x₂ ρ) := by
  have : CompactSpace ClosedD2 := isCompact_iff_compactSpace.mp (isCompact_closedBall _ _)
  refine P.isClosed_K_union_bdy.union ?_
  refine LocallyFinite.isClosed_iUnion (S.FG'_lf.subset fun i => ?_) fun i => ?_
  · rintro _ ⟨y, _, rfl⟩
    exact Or.inl ((S.F' i).range_core_subset ⟨y, rfl⟩)
  · have h1 : IsOpen {y : ClosedD2 | i = a ∧ (y : Euc 2) ∈ Metric.ball x₁ ρ} :=
      isOpen_const.and (Metric.isOpen_ball.preimage continuous_subtype_val)
    have h2 : IsOpen {y : ClosedD2 | i = b ∧ (y : Euc 2) ∈ Metric.ball x₂ ρ} :=
      isOpen_const.and (Metric.isOpen_ball.preimage continuous_subtype_val)
    have hopen : IsOpen {y : ClosedD2 |
        (i = a ∧ (y : Euc 2) ∈ Metric.ball x₁ ρ) ∨ (i = b ∧ (y : Euc 2) ∈ Metric.ball x₂ ρ)} :=
      h1.union h2
    exact (hopen.isClosed_compl.isCompact.image (S.F' i).core.continuous).isClosed

/-- The obstacle is covered by the remainder and the two sheet pieces. -/
theorem swarmW05_obstacle_subset (S : Stage3CleanDualOutput P δ_3) (a b : ι) (x₁ x₂ : Euc 2)
    (ρ : ℝ) :
    stage3WhitneyObstacle P S.F' ⊆ swarmW05Rest S a b x₁ x₂ ρ ∪
      discCoreMap4D (S.F' a) '' Metric.ball x₁ ρ ∪ discCoreMap4D (S.F' b) '' Metric.ball x₂ ρ := by
  rintro q ((hK | hB) | hF)
  · exact Or.inl (Or.inl (Or.inl (Or.inl hK)))
  · exact Or.inl (Or.inl (Or.inl (Or.inr hB)))
  · obtain ⟨i, y, rfl⟩ := Set.mem_iUnion.mp hF
    by_cases h : (i = a ∧ (y : Euc 2) ∈ Metric.ball x₁ ρ) ∨ (i = b ∧ (y : Euc 2) ∈ Metric.ball x₂ ρ)
    · rcases h with ⟨rfl, hy⟩ | ⟨rfl, hy⟩
      · exact Or.inl (Or.inr ⟨y.1, hy, discCoreMap4D_eq_core _ y⟩)
      · exact Or.inr ⟨y.1, hy, discCoreMap4D_eq_core _ y⟩
    · exact Or.inl (Or.inl (Or.inr (Set.mem_iUnion.mpr ⟨i, y, h, rfl⟩)))

/-- The corner is not in the remainder. A preimage outside the two cut-out balls would be a third
sheet through the corner, which `no_triple` forbids. -/
theorem swarmW05_corner_not_mem_rest (S : Stage3CleanDualOutput P δ_3) (k : S.κ) (s : Bool)
    {ρ : ℝ} (hρ : 0 < ρ) :
    (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s) ∉
      swarmW05Rest S (S.whitneyPair k).firstDisc (S.whitneyPair k).secondDisc
        ((S.whitneyPair k).firstPoint s).1 ((S.whitneyPair k).secondPoint s).1 ρ := by
  have hopen := swarmW03_pair_points_open S k s
  rintro (hKB | hF)
  · exact swarmW03_core_not_mem_obstacle S _ _ hopen.1 hKB
  · obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hF
    obtain ⟨y, hy, hyp⟩ := hi
    have hAB : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) :
        SheetDom ι) ≠ Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) :=
      fun h => (S.whitneyPair k).distinct s (Sum.inl_injective h)
    have hAC : (Sum.inl ((S.whitneyPair k).firstDisc, (S.whitneyPair k).firstPoint s) :
        SheetDom ι) ≠ Sum.inl (i, y) := by
      intro h
      have h' := Sum.inl_injective h
      have h1 : (S.whitneyPair k).firstDisc = i := congrArg Prod.fst h'
      have h2 : (S.whitneyPair k).firstPoint s = y := congrArg Prod.snd h'
      subst h1 h2
      exact hy (Or.inl ⟨rfl, Metric.mem_ball_self hρ⟩)
    have hBC : (Sum.inl ((S.whitneyPair k).secondDisc, (S.whitneyPair k).secondPoint s) :
        SheetDom ι) ≠ Sum.inl (i, y) := by
      intro h
      have h' := Sum.inl_injective h
      have h1 : (S.whitneyPair k).secondDisc = i := congrArg Prod.fst h'
      have h2 : (S.whitneyPair k).secondPoint s = y := congrArg Prod.snd h'
      subst h1 h2
      exact hy (Or.inr ⟨rfl, Metric.mem_ball_self hρ⟩)
    exact S.no_triple _ _ _ hAB hAC hBC ((S.whitneyPair k).same_image s) hyp.symm

/-- **Clean corner chart at either corner of every Whitney pair of `S`, for every control
radius.** It has the literal type of `P1APreparedStage3Output_piece.cornerChart`. On its scaled ball
of radius `4` the obstacle `stage3WhitneyObstacle P S.F'` is exactly the two coordinate planes:
obstacle points lie on `PlaneA ∪ PlaneB`, and the planes lie in the two sheets. -/
theorem swarmW05_exists_cleanCornerChart (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (k : S.κ) (s : Bool) :
    ∃ T : SmoothTransverseChart r δ K
        (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
        (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
        ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s)),
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4,
        T.chart.scaledEmbed z ∈ stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
        T.chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).firstDisc).core) ∧
      (∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
        T.chart.scaledEmbed z ∈ Set.range (S.F' (S.whitneyPair k).secondDisc).core) := by
  have hopen := swarmW03_pair_points_open S k s
  have hEq : discCoreMap4D (S.F' (S.whitneyPair k).firstDisc) ((S.whitneyPair k).firstPoint s).1 =
      discCoreMap4D (S.F' (S.whitneyPair k).secondDisc) ((S.whitneyPair k).secondPoint s).1 := by
    rw [discCoreMap4D_eq_core, discCoreMap4D_eq_core]
    exact (S.whitneyPair k).same_image s
  have hpK : (S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint s) ∉
      K ∪ ⋃ j, Set.range (P.boundary j).map :=
    swarmW03_core_not_mem_obstacle S _ _ hopen.1
  obtain ⟨T, hclean, hA4, hB4⟩ := swarmW05_exists_cleanTransverseChart P.continuous_r δ
    P.isClosed_K_union_bdy
    (swarmW03_contMDiff_discCoreMap4D (S.F' (S.whitneyPair k).firstDisc))
    (swarmW03_contMDiff_discCoreMap4D (S.F' (S.whitneyPair k).secondDisc))
    Metric.isOpen_ball Metric.isOpen_ball hopen.1 hopen.2 hEq
    (discCoreMap4D_eq_core _ _) hpK (swarmW03_pair_transverse S k s)
    (Obs := stage3WhitneyObstacle P S.F')
    (fun ρ hρ => ⟨_, swarmW05Rest_closed S _ _ _ _ ρ, swarmW05_corner_not_mem_rest S k s hρ,
      swarmW05_obstacle_subset S _ _ _ _ ρ⟩)
  refine ⟨T.monoSheets Set.subset_union_left
      (swarmW03_discCoreMap4D_image_openD2_subset _)
      (swarmW03_discCoreMap4D_image_openD2_subset _), hclean,
    fun z hz hzA => swarmW03_discCoreMap4D_image_openD2_subset _ (hA4 z hz hzA),
    fun z hz hzB => swarmW03_discCoreMap4D_image_openD2_subset _ (hB4 z hz hzB)⟩

/-- Chosen clean corner charts, in the literal shape of `P1APreparedStage3Output_piece.cornerChart`
once `δ := stage4PieceRadius_A3 η_fill` and `δ_3 := stage4PieceRadius_A3 η_fill`. -/
def swarmW05CleanCornerChart (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    SmoothTransverseChart r δ K
      (Set.range (S.F' (S.whitneyPair k).firstDisc).core)
      (Set.range (S.F' (S.whitneyPair k).secondDisc).core)
      ((S.F' (S.whitneyPair k).firstDisc).core ((S.whitneyPair k).firstPoint (cornerSide k))) :=
  (swarmW05_exists_cleanCornerChart S δ k (cornerSide k)).choose

theorem swarmW05CleanCornerChart_clean (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    ∀ z ∈ Metric.closedBall (0 : Euc4) 4,
      (swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed z ∈
        stage3WhitneyObstacle P S.F' → z ∈ PlaneA ∪ PlaneB :=
  (swarmW05_exists_cleanCornerChart S δ k (cornerSide k)).choose_spec.1

theorem swarmW05CleanCornerChart_planeA (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneA →
      (swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed z ∈
        Set.range (S.F' (S.whitneyPair k).firstDisc).core :=
  (swarmW05_exists_cleanCornerChart S δ k (cornerSide k)).choose_spec.2.1

theorem swarmW05CleanCornerChart_planeB (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    ∀ z ∈ Metric.closedBall (0 : Euc4) 4, z ∈ PlaneB →
      (swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed z ∈
        Set.range (S.F' (S.whitneyPair k).secondDisc).core :=
  (swarmW05_exists_cleanCornerChart S δ k (cornerSide k)).choose_spec.2.2

/-- The obstacle inside the clean chart ball of radius `4` is exactly the image of the two planes. -/
theorem swarmW05CleanCornerChart_obstacle_eq (S : Stage3CleanDualOutput P δ_3)
    (δ : ControlRadius) (cornerSide : S.κ → Bool) (k : S.κ) :
    (swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed '' Metric.closedBall 0 4 ∩
        stage3WhitneyObstacle P S.F' =
      (swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed ''
        ((PlaneA ∪ PlaneB) ∩ Metric.closedBall 0 4) := by
  ext q
  constructor
  · rintro ⟨⟨z, hz, rfl⟩, hq⟩
    exact ⟨z, ⟨swarmW05CleanCornerChart_clean S δ cornerSide k z hz hq, hz⟩, rfl⟩
  · rintro ⟨z, ⟨hzP, hz⟩, rfl⟩
    refine ⟨⟨z, hz, rfl⟩, ?_⟩
    rcases hzP with hzA | hzB
    · exact Or.inr (Set.mem_iUnion.mpr ⟨_, swarmW05CleanCornerChart_planeA S δ cornerSide k z hz hzA⟩)
    · exact Or.inr (Set.mem_iUnion.mpr ⟨_, swarmW05CleanCornerChart_planeB S δ cornerSide k z hz hzB⟩)

/-- The lifted Clifford model body misses the obstacle (`hObsBody` of `swarmLiftCliffordModel`). -/
theorem swarmW05_body_clear (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    Disjoint ((swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed ''
      swarmModelStage.toThickened.thickening) (stage3WhitneyObstacle P S.F') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_body_disjoint_planes hz
    (swarmW05CleanCornerChart_clean S δ cornerSide k z (swarmW05_body_subset_closedBall4 hz) hObs)

/-- The lifted Clifford model puncture misses the obstacle (`hObsPunc` of
`swarmLiftCliffordModel`). -/
theorem swarmW05_puncture_clear (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    Disjoint ((swarmW05CleanCornerChart S δ cornerSide k).chart.scaledEmbed ''
      Set.range swarmModelPuncture.framing) (stage3WhitneyObstacle P S.F') := by
  rw [Set.disjoint_left]
  rintro _ ⟨z, hz, rfl⟩ hObs
  exact Set.disjoint_left.mp swarmW05_puncture_disjoint_planes hz
    (swarmW05CleanCornerChart_clean S δ cornerSide k z (swarmW05_puncture_subset_closedBall4 hz)
      hObs)

/-- `K ⊆ stage3WhitneyObstacle P F'`. -/
lemma swarmW05_K_subset_obstacle (S : Stage3CleanDualOutput P δ_3) :
    K ⊆ stage3WhitneyObstacle P S.F' :=
  Set.subset_union_left.trans Set.subset_union_left

/-- **The lifted shifted Clifford model at every Whitney corner of every `S`**, with obstacle
`stage3WhitneyObstacle P S.F'`. It is unconditional. -/
def swarmW05CliffordModel (S : Stage3CleanDualOutput P δ_3) (δ : ControlRadius)
    (cornerSide : S.κ → Bool) (k : S.κ) :
    SwarmLiftedCliffordModel (swarmW05CleanCornerChart S δ cornerSide k).chart
      (swarmW05_K_subset_obstacle S) :=
  swarmLiftCliffordModel _ (swarmW05CleanCornerChart S δ cornerSide k).scale_four
    (swarmW05_K_subset_obstacle S) (swarmW05_body_clear S δ cornerSide k)
    (swarmW05_puncture_clear S δ cornerSide k)

end Stage3

/-! ## Section 5: the Whitney quarter normal form, as a hypothesis -/

section QuarterNormalForm

variable {M : Type} [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold (𝓘(ℝ, Euc4)) ∞ M]

/-- Suppose a set `D` (for example the core of a Whitney disc) meets the scaled ball of radius `4` of
a chart exactly in the model quarter. Then the lifted Clifford body core meets `D` exactly at the
model hit point `scaledEmbed (cliffordParam 1 (0, 0))`. This is the hypothesis form of the piece's
`body_hit` field. -/
theorem swarmW05_body_hit_of_quarterNormalForm {K Obs : Set M} (C : SmoothChart4D M K)
    (hKObs : K ⊆ Obs) (W : SwarmLiftedCliffordModel C hKObs) {D : Set M}
    (hD : D ∩ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 =
      C.scaledEmbed '' (DiffTop.ModelWhitneyQuarter ∩ Metric.closedBall (0 : Euc4) 4)) :
    W.model.toThickened.coreSurface ∩ D = {C.scaledEmbed (DiffTop.cliffordParam 1 (0, 0))} := by
  have hcore4 : W.model.toThickened.coreSurface ⊆ C.scaledEmbed '' Metric.closedBall (0 : Euc4) 4 :=
    W.model.toThickened.coreSurface_subset.trans (W.body_in_ball2.trans (Set.image_mono
      ((Metric.ball_subset_ball (by norm_num : (2 : ℝ) ≤ 4)).trans Metric.ball_subset_closedBall)))
  rw [← W.body_core_inter_whitney, ← hD]
  ext q
  constructor
  · rintro ⟨hq, hqD⟩
    exact ⟨hq, hqD, hcore4 hq⟩
  · rintro ⟨hq, hqD, _⟩
    exact ⟨hq, hqD⟩

end QuarterNormalForm

#print axioms swarmW05_tubNhd_disjoint_planes
#print axioms swarmW05_body_disjoint_planes
#print axioms swarmW05_puncture_disjoint_planes
#print axioms swarmW05_trans_symm_mem_maximalAtlas
#print axioms swarmW05_exists_cleanTransverseChart
#print axioms swarmW05Rest_closed
#print axioms swarmW05_obstacle_subset
#print axioms swarmW05_corner_not_mem_rest
#print axioms swarmW05_exists_cleanCornerChart
#print axioms swarmW05CleanCornerChart
#print axioms swarmW05CleanCornerChart_clean
#print axioms swarmW05CleanCornerChart_planeA
#print axioms swarmW05CleanCornerChart_planeB
#print axioms swarmW05CleanCornerChart_obstacle_eq
#print axioms swarmW05_body_clear
#print axioms swarmW05_puncture_clear
#print axioms swarmW05CliffordModel
#print axioms swarmW05_body_hit_of_quarterNormalForm

end Poincare4DModern.Core
