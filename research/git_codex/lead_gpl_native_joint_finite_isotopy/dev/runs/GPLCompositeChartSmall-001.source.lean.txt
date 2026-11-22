import GPLJointPlanStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

/-- On the compact region of possible motion, one metric tolerance controls
the final displacement in a genuine original atlas chart at both endpoints. -/
theorem compactCompositeChartMargin {X : Type*} [TopologicalSpace X]
    {M : IntersectionAmbient X} (D : Geometry M) {U : Set M.Space}
    (hU : IsCompact U) (hr : U ⊆ M.charts.regular) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ x ∈ U, ∀ y, D.metric.dist y x < δ → ∃ i : Fin D.atlas.count,
      x ∈ (M.charts.chart (D.atlas.anchor i)).source ∧
      y ∈ (M.charts.chart (D.atlas.anchor i)).source ∧
      dist (M.charts.chart (D.atlas.anchor i) y) (M.charts.chart (D.atlas.anchor i) x) < ε := by
  classical
  let : MetricSpace M.Space := D.metric
  let c := fun i => M.charts.chart (D.atlas.anchor i)
  have hloc (z : U) : ∃ (i : Fin D.atlas.count) (r : ℝ), 0 < r ∧
      ball z.val (2 * r) ⊆ (c i).source ∩ c i ⁻¹' ball (c i z.val) (ε / 2) := by
    obtain ⟨i, hi⟩ := D.atlas.cover z.val (hr z.property)
    let V := (c i).source ∩ c i ⁻¹' ball (c i z.val) (ε / 2)
    have hV : IsOpen V := (c i).continuousOn.isOpen_inter_preimage (c i).open_source isOpen_ball
    have hVm : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace V := by
      rw [D.compatible]
      exact hV
    obtain ⟨r, hpos, hsub⟩ := Metric.isOpen_iff.mp hVm z.val ⟨hi, mem_ball_self (half_pos hε)⟩
    refine ⟨i, r / 2, half_pos hpos, ?_⟩
    rwa [mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  choose i r hpos hsub using hloc
  have hopen (z : U) : IsOpen (ball z.val (r z)) := by
    have h : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace
        (ball z.val (r z)) := isOpen_ball
    rwa [D.compatible] at h
  obtain ⟨s, hs⟩ := hU.elim_finite_subcover (fun z : U => ball z.val (r z)) hopen
    (fun x hx => mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hpos ⟨x, hx⟩)⟩)
  have hmin (s : Finset U) : ∃ δ > 0, ∀ z ∈ s, δ ≤ r z := by
    induction s using Finset.induction_on with
    | empty => exact ⟨1, one_pos, by simp⟩
    | @insert z s _ ih =>
      obtain ⟨δ, hδ, hle⟩ := ih
      refine ⟨min (r z) δ, lt_min (hpos z) hδ, ?_⟩
      intro w hw
      rcases Finset.mem_insert.mp hw with rfl | hw
      · exact min_le_left _ _
      · exact (min_le_right _ _).trans (hle w hw)
  obtain ⟨δ, hδ, hle⟩ := hmin s
  refine ⟨δ, hδ, ?_⟩
  intro x hx y hxy
  obtain ⟨z, hz, hxz⟩ := mem_iUnion₂.mp (hs hx)
  have hxz' : dist x z.val < r z := hxz
  have hyz : dist y z.val < 2 * r z := by
    have hyx : dist y x < r z := hxy.trans_le (hle z hz)
    linarith [dist_triangle y x z.val]
  have hxc := hsub z (mem_ball.mpr (by linarith [hpos z] : dist x z.val < 2 * r z))
  have hyc := hsub z (mem_ball.mpr hyz)
  have hxc' : dist (c (i z) x) (c (i z) z.val) < ε / 2 := hxc.2
  have hyc' : dist (c (i z) y) (c (i z) z.val) < ε / 2 := hyc.2
  refine ⟨i z, hxc.1, hyc.1, ?_⟩
  change dist (c (i z) y) (c (i z) x) < ε
  linarith [dist_triangle (c (i z) y) (c (i z) z.val) (c (i z) x),
    dist_comm (c (i z) z.val) (c (i z) x)]

end Poincare4D.GPL.Global
