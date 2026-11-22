import GPLFixedCaptureStatements

noncomputable section
set_option autoImplicit false
open Set Metric Topology
namespace Poincare4D.GPL.Global
open Thm51Rows34.R2

variable {X A B : Type*} [TopologicalSpace X] [TopologicalSpace A] [TopologicalSpace B]
  {M : IntersectionAmbient X} {D : Geometry M} {f f' f'' : C(A, X)} {g : C(B, X)}
  {S : ImmersedSurface M f} {S' : ImmersedSurface M f'} {S'' : ImmersedSurface M f''}
  {T : ImmersedSurface M g}
  {P : Problem D S T} {Q : Problem D S' T} {R : Problem D S'' T} {x : M.Space}

theorem SameWindowGeometry.trans (h : SameWindowGeometry P Q) (k : SameWindowGeometry Q R) :
    SameWindowGeometry P R := by
  refine ⟨k.source.trans h.source, k.first_window.trans h.first_window,
    k.first_count.trans h.first_count, ?_, k.second.trans h.second,
    k.fixed.trans h.fixed, k.region.trans h.region⟩
  intro i
  obtain ⟨hK, hc, hs⟩ := h.first_pieces i
  obtain ⟨kK, kc, ks⟩ := k.first_pieces (Fin.cast h.first_count.symm i)
  have hcast : Fin.cast k.first_count.symm (Fin.cast h.first_count.symm i) =
      Fin.cast (k.first_count.trans h.first_count).symm i := Fin.ext rfl
  rw [← hcast]
  exact ⟨kK.trans hK, kc.trans hc, ks.trans hs⟩

/-- The actual one-step refresh specializes to the cumulative interface. -/
def MarkedWindowRefresh.ofRefreshed {k : X ≃ₜ X}
    {I : ImmersedSurface M (moved k f)} (V : RefreshedProblem P I)
    (H : M.Space ≃ₜ M.Space) (hm : ∀ y, M.into (k y) = H (M.into y)) :
    MarkedWindowRefresh P V.problem :=
  ⟨⟨V.same_source, V.first_window, V.first_count, V.first_pieces,
    V.second, V.fixedSet, V.region⟩, H, k, rfl, hm⟩

def MarkedWindowRefresh.trans (h : MarkedWindowRefresh P Q) (k : MarkedWindowRefresh Q R) :
    MarkedWindowRefresh P R where
  geometry := h.geometry.trans k.geometry
  H := h.H.trans k.H
  lift := h.lift.trans k.lift
  literal := by
    apply ContinuousMap.ext
    intro a
    change f'' a = k.lift (h.lift (f a))
    have hh : f' a = h.lift (f a) := congrArg (fun m : C(A, X) => m a) h.literal
    have hk : f'' a = k.lift (f' a) := congrArg (fun m : C(A, X) => m a) k.literal
    exact hk.trans (congrArg k.lift hh)
  marking := fun y => (k.marking (h.lift y)).trans (congrArg k.H (h.marking y))

theorem MarkedWindowRefresh.point (R : MarkedWindowRefresh P Q) (a : A) :
    M.into (f' a) = R.H (M.into (f a)) :=
  (congrArg (fun m : C(A, X) => M.into (m a)) R.literal).trans (R.marking (f a))

private theorem chart_neighborhood (C : CommonCapture P x) :
    ∃ r : ℝ, 0 < r ∧ closedBall (C.chart x) (4 * r) ⊆ C.chart.target ∧
      C.moveSupport r ⊆ {y | D.metric.dist y x < C.η / 2} := by
  let e := C.chart
  let V : Set M.Space := {y | D.metric.dist y x < C.η / 2}
  have hxV : x ∈ V := by
    let : MetricSpace M.Space := D.metric
    exact mem_ball_self (half_pos C.positive)
  have hV : IsOpen V := by
    have h : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace V := by
      let : MetricSpace M.Space := D.metric
      exact isOpen_ball
    rwa [D.compatible] at h
  have hxe : x ∈ e.source := C.ball_chart (by
    let : MetricSpace M.Space := D.metric
    exact mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η))
  have ht := e.map_source hxe
  have hV' : V ∈ nhds (e.symm (e x)) := by
    rw [e.left_inv hxe]
    exact hV.mem_nhds hxV
  have hpre : e.symm ⁻¹' V ∈ nhds (e x) := e.symm.continuousAt ht hV'
  obtain ⟨s, hs, hsW⟩ := Metric.mem_nhds_iff.mp
    (Filter.inter_mem (e.open_target.mem_nhds ht) hpre)
  have hsub : closedBall (e x) (4 * (s / 8)) ⊆ e.target ∩ e.symm ⁻¹' V := by
    intro z hz
    apply hsW
    exact mem_ball.mpr ((mem_closedBall.mp hz).trans_lt (by linarith))
  refine ⟨s / 8, by linarith, fun z hz => (hsub hz).1, ?_⟩
  rintro y ⟨z, hz, rfl⟩
  exact (hsub hz).2

/-- The planned inner region and all metric tolerances are chosen once from
the original chart and the original separation buffer. -/
theorem fixedChartPlan_holds (P : Problem D S T) (x : M.Space) (C : CommonCapture P x) :
    fixedChartPlanTarget P x C := by
  obtain ⟨r, hr, ht, houter⟩ := chart_neighborhood C
  let : MetricSpace M.Space := D.metric
  let e := C.chart
  let K := D.captureBall x (2 * C.η)
  let L := D.captureBall x C.η
  have hK : @IsCompact M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace K := by
    rw [D.compatible]
    exact D.compact_balls _ _
  have hL : @IsCompact M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace L := by
    rw [D.compatible]
    exact D.compact_balls _ _
  have hOpen : @IsOpen M.Space D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace e.source := by
    rw [D.compatible]
    exact e.open_source
  have hLK : L ⊆ K := by
    intro y hy
    change D.metric.dist y x ≤ 2 * C.η
    have h : D.metric.dist y x ≤ C.η := hy
    linarith [C.positive]
  have hcont : @ContinuousOn M.Space E D.metric.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace inferInstance e L := by
    rw [D.compatible]
    exact e.continuousOn.mono (hLK.trans C.ball_chart)
  obtain ⟨a, ha, haK⟩ := hK.exists_thickening_subset_open hOpen C.ball_chart
  obtain ⟨b, hb, hbL⟩ := Metric.uniformContinuousOn_iff.mp
    (hL.uniformContinuousOn_of_continuous hcont) r hr
  let δ := min (min (C.η / 2) (P.buffer / 4)) (min a b)
  have hδ : 0 < δ := lt_min (lt_min (half_pos C.positive) (by linarith [P.buffer_pos]))
    (lt_min ha hb)
  have h₁ : δ ≤ C.η / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have h₂ : δ ≤ P.buffer / 4 := (min_le_left _ _).trans (min_le_right _ _)
  have h₃ : δ ≤ a := (min_le_right _ _).trans (min_le_left _ _)
  have h₄ : δ ≤ b := (min_le_right _ _).trans (min_le_right _ _)
  exact ⟨⟨r, hr, ht, houter, δ, hδ, h₁, h₂,
    fun y hy z hz => haK (mem_thickening_iff.mpr ⟨y, hy, hz.trans_le h₃⟩),
    fun y hy z hz hd => hbL z hz y hy (hd.trans_le h₄)⟩⟩

theorem FixedChartPlan.open_inner {C : CommonCapture P x} (L : FixedChartPlan C) :
    IsOpen L.inner :=
  C.chart.continuousOn.isOpen_inter_preimage C.chart.open_source isOpen_ball

theorem FixedChartPlan.center_inner {C : CommonCapture P x} (L : FixedChartPlan C) :
    x ∈ L.inner := by
  let : MetricSpace M.Space := D.metric
  exact ⟨C.ball_chart (mem_closedBall_self (by linarith [C.positive] : 0 ≤ 2 * C.η)),
    mem_ball_self L.positive⟩

theorem FixedChartPlan.inner_middle {C : CommonCapture P x} (L : FixedChartPlan C) :
    L.inner ⊆ L.middle := by
  intro y hy
  refine ⟨C.chart y, ?_, C.chart.left_inv hy.1⟩
  have h : dist (C.chart y) (C.chart x) < L.r := hy.2
  exact mem_closedBall.mpr (by linarith [L.positive])

theorem FixedChartPlan.middle_outer {C : CommonCapture P x} (L : FixedChartPlan C) :
    L.middle ⊆ L.outer :=
  image_mono (closedBall_subset_closedBall (by linarith [L.positive]))

theorem FixedChartPlan.compact_middle {C : CommonCapture P x} (L : FixedChartPlan C) :
    IsCompact L.middle :=
  (isCompact_closedBall _ _).image_of_continuousOn
    (C.chart.continuousOn_symm.mono ((closedBall_subset_closedBall (by linarith [L.positive])).trans L.target))

theorem FixedChartPlan.compact_outer {C : CommonCapture P x} (L : FixedChartPlan C) :
    IsCompact L.outer :=
  (isCompact_closedBall _ _).image_of_continuousOn (C.chart.continuousOn_symm.mono L.target)

theorem FixedChartPlan.outer_region {C : CommonCapture P x} (L : FixedChartPlan C) :
    L.outer ⊆ P.region \ P.fixedSet := by
  intro y hy
  have h : D.metric.dist y x < C.η / 2 := L.support_inner hy
  apply C.ball_region
  change D.metric.dist y x ≤ 2 * C.η
  linarith [C.positive]

/-- A point within the preplanned metric tolerance of a new inner hit lies
in the fixed closed cutoff-one chart ball. -/
theorem FixedChartPlan.near_middle {C : CommonCapture P x} (L : FixedChartPlan C)
    {y z : M.Space} (hy : y ∈ L.inner) (hd : D.metric.dist y z < L.δ) :
    z ∈ L.middle := by
  let : MetricSpace M.Space := D.metric
  have hyη : dist y x < C.η / 2 := L.support_inner (L.middle_outer (L.inner_middle hy))
  have hzy : dist z y < L.δ := by rwa [dist_comm]
  have hzη : z ∈ D.captureBall x C.η := by
    change dist z x ≤ C.η
    linarith [dist_triangle z y x, L.δ_half]
  have hy' : y ∈ D.captureBall x C.η := by
    change dist y x ≤ C.η
    linarith [C.positive]
  have hzS : z ∈ C.chart.source := by
    apply C.ball_chart
    have h : dist z x ≤ C.η := hzη
    change dist z x ≤ 2 * C.η
    linarith [C.positive]
  have hdcoord := L.coordinate_margin y hy' z hzη hzy
  have hinner : dist (C.chart y) (C.chart x) < L.r := hy.2
  refine ⟨C.chart z, mem_closedBall.mpr ?_, C.chart.left_inv hzS⟩
  linarith [dist_triangle (C.chart z) (C.chart y) (C.chart x)]

end Poincare4D.GPL.Global
