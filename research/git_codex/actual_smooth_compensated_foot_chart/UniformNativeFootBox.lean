import TopCalibratedNativeChart

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.CalibratedNativeChart
open NativeArcNormalLift NativeSmoothEndCollar ManifoldArcRealization

/-- Compactness of the ENTIRE prescribed normal disk supplies one actual
half-box in a genuine native partial chart. No source-box certificate is an
input. The half-interval coordinate is kept in its native topology. -/
theorem exists_uniform_native_foot_box
    {W : Type} [TopologicalSpace W]
    [ChartedSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) W]
    (G : PartialDiffeomorph arcEndModel endModel ArcEndParameters W ∞)
    (c r : ℝ)
    (hfoot : ∀v : Metric.closedBall (0:Fin 3→ℝ) r,
      ((c,(v:Fin 3→ℝ)),(0:unitInterval))∈G.source) :
    ∃ ε : ℝ, 0<ε ∧ ε<1/2 ∧
      ∀ t (v : Metric.closedBall (0:Fin 3→ℝ) r) (s : unitInterval),
        |t-c|≤ε → (s:ℝ)≤ε → ((t,(v:Fin 3→ℝ)),s)∈G.source := by
  have hev : ∀ᶠ q : ℝ×unitInterval in 𝓝 (c,0),
      ∀v∈(univ:Set (Metric.closedBall (0:Fin 3→ℝ) r)),
        ((q.1,(v:Fin 3→ℝ)),q.2)∈G.source := by
    apply isCompact_univ.eventually_forall_of_forall_eventually
    intro v _
    exact (G.open_source.preimage (by fun_prop : Continuous
      (fun z : (ℝ×unitInterval) × Metric.closedBall (0:Fin 3→ℝ) r =>
        ((z.1.1,(z.2:Fin 3→ℝ)),z.1.2)))).mem_nhds
        (show ((c,(0:unitInterval)),v) ∈
          (fun z : (ℝ×unitInterval) × Metric.closedBall (0:Fin 3→ℝ) r =>
            ((z.1.1,(z.2:Fin 3→ℝ)),z.1.2)) ⁻¹' G.source
          from hfoot v)
  obtain ⟨d,hd,hball⟩ := Metric.mem_nhds_iff.mp hev
  let ε : ℝ := min (d/2) (1/4)
  have hε : 0<ε := lt_min (half_pos hd) (by norm_num)
  have hεd : ε<d := (min_le_left _ _).trans_lt (half_lt_self hd)
  refine ⟨ε,hε,(min_le_right _ _).trans_lt (by norm_num),?_⟩
  intro t v s ht hs
  have hts : (t,s) ∈ Metric.ball (c,(0:unitInterval)) d := by
    rw [Metric.mem_ball,Prod.dist_eq]
    change max (dist t c) (dist (s:ℝ) (0:ℝ))<d
    rw [Real.dist_eq,Real.dist_eq,sub_zero,abs_of_nonneg s.property.1]
    exact max_lt (ht.trans_lt hεd) (hs.trans_lt hεd)
  exact hball hts v (mem_univ _)

end Poincare4D.CalibratedNativeChart
