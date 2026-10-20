import ActualCollaredRetainedHalfspace

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology
open scoped Manifold ContDiff

namespace Poincare4D.SourceSafeRetainedHalfspaceChart
open ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer ActualCollaredRetainedHalfspace RetainedClosedComponents

variable {M : Type} {X : Type*} [TopologicalSpace M] [TopologicalSpace X]
  [ChartedSpace Euclidean4 M] [IsManifold 𝓘(ℝ,Euclidean4) ∞ M] [T2Space M]

/-- A true whole-tube ambient chart with two source-safe retained halfspace
collars, on the ENTIRE closed normal foot disks. This is produced data, not
an extra certificate assumed by the original-data theorem. -/
structure RetainedHalfspaceChart {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} {S : Set M} (C : CollaredNeatTube T f a S)
    (g : X → ℝ) (ι : M → X) where
  chart : PartialDiffeomorph ArcModel 𝓘(ℝ,Euclidean4) ArcParameters M ∞
  width : ℝ
  width_pos : 0 < width
  whole_source : ∀ z : ClosedArcTubeDomain C.neat.radius,
    ((z.1 : ℝ),(z.2 : Fin 3 → ℝ)) ∈ chart.source
  formula : ∀ z : ArcParameters, chart z = T.chart (C.neat.correction z)
  initial : ∀ t (v : Fin 3 → ℝ), ‖v‖ ≤ C.neat.radius → |t| < width →
    (t,v) ∈ chart.source ∧ chart (t,v) ∈ D ∧
      (ι (chart (t,v)) ∈ retained {y : X | a ≤ g y} ↔ t ≤ 0)
  terminal : ∀ t (v : Fin 3 → ℝ), ‖v‖ ≤ C.neat.radius → |t-1| < width →
    (t,v) ∈ chart.source ∧ chart (t,v) ∈ D ∧
      (ι (chart (t,v)) ∈ retained {y : X | a ≤ g y} ↔ 1 ≤ t)

/-- Shrink the actually produced collared tube while retaining the SAME
correction and obtaining uniform source/D safety on both entire feet. -/
theorem exists_source_safe_retained_halfspace_chart
    {D : Set M} {p q : M} {T : RegularArcTube D p q}
    {f : M → ℝ} {a : ℝ} (g : X → ℝ) (ι : M → X) (hι : Continuous ι)
    (hbaseline : ∀ x, g (ι x) = f x)
    (C : CollaredNeatTube T f a {x : M | ι x ∈ retained {y : X | a ≤ g y}})
    (hD : IsOpen D) (hf : ContMDiff 𝓘(ℝ,Euclidean4) 𝓘(ℝ,ℝ) ∞ f)
    (h0 : f (T.center 0) = a) (h1 : f (T.center 1) = a)
    (hanchor0 : ι (T.center 0) ∈ retained {y : X | a ≤ g y})
    (hanchor1 : ι (T.center 1) ∈ retained {y : X | a ≤ g y})
    (hd0 : deriv (fun t => f (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => f (T.center t)) 1) :
    ∃ C' : CollaredNeatTube T f a {x : M | ι x ∈ retained {y : X | a ≤ g y}},
      C'.neat.correction = C.neat.correction ∧
      C'.neat.radius ≤ C.neat.radius ∧ C'.neat.radius < C'.width ∧
      range C'.neat.map ⊆ range C.neat.map ∧
      Nonempty (RetainedHalfspaceChart C' g ι) := by
  obtain ⟨C1,hG1,hwidth1,hr1,hrwidth,hrange1,A,hsource,hformula⟩ :=
    exists_charted_collared_neat_tube C
  obtain ⟨δ,hδ,hδC,hside⟩ := exists_actual_retained_halfspace_width
    g ι hι hbaseline C1 hf h0 h1 hanchor0 hanchor1 hd0 hd1
  let safe : Set ArcParameters := A.source ∩ A ⁻¹' D
  have hsafe : IsOpen safe :=
    A.toOpenPartialHomeomorph.continuousOn.isOpen_inter_preimage A.open_source hD
  have hsafe0 : ((0 : ℝ),(0 : Fin 3 → ℝ)) ∈ safe := by
    refine ⟨hsource (⟨0,by constructor <;> norm_num⟩,
      ⟨0,Metric.mem_closedBall_self C1.neat.radius_pos.le⟩),?_⟩
    change A (0,0) ∈ D
    rw [hformula]
    exact C1.neat.image_mem (⟨0,by constructor <;> norm_num⟩,
      ⟨0,Metric.mem_closedBall_self C1.neat.radius_pos.le⟩)
  have hsafe1 : ((1 : ℝ),(0 : Fin 3 → ℝ)) ∈ safe := by
    refine ⟨hsource (⟨1,by constructor <;> norm_num⟩,
      ⟨0,Metric.mem_closedBall_self C1.neat.radius_pos.le⟩),?_⟩
    change A (1,0) ∈ D
    rw [hformula]
    exact C1.neat.image_mem (⟨1,by constructor <;> norm_num⟩,
      ⟨0,Metric.mem_closedBall_self C1.neat.radius_pos.le⟩)
  obtain ⟨d0,hd0pos,hball0⟩ := Metric.mem_nhds_iff.mp (hsafe.mem_nhds hsafe0)
  obtain ⟨d1,hd1pos,hball1⟩ := Metric.mem_nhds_iff.mp (hsafe.mem_nhds hsafe1)
  let ε : ℝ := min δ (min (d0/2) (d1/2))
  have hε : 0 < ε := lt_min hδ (lt_min (half_pos hd0pos) (half_pos hd1pos))
  have hεδ : ε ≤ δ := min_le_left _ _
  have hε0 : ε < d0 :=
    ((min_le_right _ _).trans (min_le_left _ _)).trans_lt (half_lt_self hd0pos)
  have hε1 : ε < d1 :=
    ((min_le_right _ _).trans (min_le_right _ _)).trans_lt (half_lt_self hd1pos)
  let r : ℝ := min C1.neat.radius (ε/2)
  have hr : 0 < r := lt_min C1.neat.radius_pos (half_pos hε)
  have hrC1 : r ≤ C1.neat.radius := min_le_left _ _
  have hrε : r < ε := (min_le_right _ _).trans_lt (half_lt_self hε)
  let C' := C1.restrictRadius r hr hrC1
  have hrange : range C'.neat.map ⊆ range C.neat.map :=
    (NeatTubeAmbientChart.restrictRadius_range_subset C1.neat r hr hrC1).trans hrange1
  refine ⟨C',hG1,hrC1.trans hr1,hrC1.trans_lt hrwidth,hrange,?_⟩
  refine ⟨⟨A,ε,hε,?_,hformula,?_,?_⟩⟩
  · intro z
    exact hsource (NeatTubeAmbientChart.tubeDomainInclusion hrC1 z)
  · intro t v hv ht
    have hz : (t,v) ∈ safe := by
      apply hball0
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,sub_zero,dist_zero_right,max_lt_iff]
      exact ⟨ht.trans hε0,hv.trans_lt (hrε.trans hε0)⟩
    refine ⟨hz.1,hz.2,?_⟩
    rw [hformula]
    exact (hside t v (hv.trans (hrε.le.trans hεδ))).1 (ht.trans_le hεδ)
  · intro t v hv ht
    have hz : (t,v) ∈ safe := by
      apply hball1
      rw [Metric.mem_ball,Prod.dist_eq,Real.dist_eq,dist_zero_right,max_lt_iff]
      exact ⟨ht.trans hε1,hv.trans_lt (hrε.trans hε1)⟩
    refine ⟨hz.1,hz.2,?_⟩
    rw [hformula]
    exact (hside t v (hv.trans (hrε.le.trans hεδ))).2 (ht.trans_le hεδ)

end Poincare4D.SourceSafeRetainedHalfspaceChart
