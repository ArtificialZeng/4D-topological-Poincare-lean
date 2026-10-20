import NativeTimeDerivative
import Mathlib.Analysis.Calculus.TangentCone.Real

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleAmbientFeet
open ActualSmoothRetainedHalfhandle ActualWholeCalibratedHalfhandle ActualCompactEndCollar
  ActualWholeHalfhandleNativeExtension NativeArcNormalLift NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart
  ActualClosedTailCompactRegion

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- The SAME arbitrary native chart is forced to have the original height
on a one-sided real time germ of each complete old foot parameter. -/
theorem exists_inner_foot_height_germ (S : BottomSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) (y : FootParameters S.calibrated.base.radius) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-c| < e →
      R.function (S.chart (footAmbient t y)) = R.bottom_function (T.center t) := by
  let F := S.calibrated
  let Q := F.parameters
  let ν : ℝ := Q.width * (y.2 : ℝ)
  have hνnonneg : 0 ≤ ν := mul_nonneg Q.width_pos.le y.2.property.1
  have hνabs : |ν| ≤ Q.control_width := by
    rw [abs_of_nonneg hνnonneg]
    have hle : ν ≤ Q.width := mul_le_of_le_one_right Q.width_pos.le y.2.property.2
    linarith [Q.width_le_control_half, Q.control_width_pos]
  have hcontinuous : Continuous (fun t : ℝ => |Q.scalar (t, ν) - c|) :=
    ((Q.scalar_smooth.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hmem : {t : ℝ | |Q.scalar (t, ν) - c| < C.width} ∈ 𝓝 c :=
    (isOpen_lt hcontinuous continuous_const).mem_nhds (Q.endpoint_window c hc y.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let e : ℝ := min δ Q.control_width
  refine ⟨e, lt_min hδ Q.control_width_pos, ?_⟩
  intro t ht hte
  let z : WholeHalfHandleDomain F.base.radius := ((⟨t, ht⟩, y.1), y.2)
  have hwindow : |((Q.map z).1.1 : ℝ) - c| < C.width := by
    rw [Q.scalar_formula]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact hte.trans_le (min_le_left _ _)
  change R.function (S.chart (wholeAmbientParameters z)) = _
  rw [S.restriction, F.height, BottomWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ hc hwindow, Q.scalar_formula]
  have hte' : |t-c| < Q.control_width := hte.trans_le (min_le_right _ _)
  rcases hc with rfl | rfl
  · exact (Q.scalar_local t ν hνabs).1 (by simpa using hte')
  · exact (Q.scalar_local t ν hνabs).2 hte'

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The SAME arbitrary native chart is forced to have the original height
on a one-sided real time germ of each complete old foot parameter. -/
theorem exists_inner_foot_height_germ (S : TopSmoothRetainedHalfhandle R m C H)
    (c : ℝ) (hc : c = 0 ∨ c = 1) (y : FootParameters S.calibrated.base.radius) :
    ∃ e : ℝ, 0 < e ∧ ∀ t ∈ Icc (0 : ℝ) 1, |t-c| < e →
      R.function (S.chart (footAmbient t y)) = R.top_function (T.center t) := by
  let F := S.calibrated
  let Q := F.parameters
  let ν : ℝ := Q.width * (y.2 : ℝ)
  have hνnonneg : 0 ≤ ν := mul_nonneg Q.width_pos.le y.2.property.1
  have hνabs : |ν| ≤ Q.control_width := by
    rw [abs_of_nonneg hνnonneg]
    have hle : ν ≤ Q.width := mul_le_of_le_one_right Q.width_pos.le y.2.property.2
    linarith [Q.width_le_control_half, Q.control_width_pos]
  have hcontinuous : Continuous (fun t : ℝ => |Q.scalar (t, ν) - c|) :=
    ((Q.scalar_smooth.continuous.comp (continuous_id.prodMk continuous_const)).sub continuous_const).abs
  have hmem : {t : ℝ | |Q.scalar (t, ν) - c| < C.width} ∈ 𝓝 c :=
    (isOpen_lt hcontinuous continuous_const).mem_nhds (Q.endpoint_window c hc y.2)
  obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp hmem
  let e : ℝ := min δ Q.control_width
  refine ⟨e, lt_min hδ Q.control_width_pos, ?_⟩
  intro t ht hte
  let z : WholeHalfHandleDomain F.base.radius := ((⟨t, ht⟩, y.1), y.2)
  have hwindow : |((Q.map z).1.1 : ℝ) - c| < C.width := by
    rw [Q.scalar_formula]
    apply hball
    rw [Metric.mem_ball, Real.dist_eq]
    exact hte.trans_le (min_le_left _ _)
  change R.function (S.chart (wholeAmbientParameters z)) = _
  rw [S.restriction, F.height, TopWholeCalibratedHalfhandle.base_point,
    F.base.endpoint_readout _ hc hwindow, Q.scalar_formula]
  have hte' : |t-c| < Q.control_width := hte.trans_le (min_le_right _ _)
  rcases hc with rfl | rfl
  · exact (Q.scalar_local t ν hνabs).1 (by simpa using hte')
  · exact (Q.scalar_local t ν hνabs).2 hte'

end Top

end Poincare4D.ActualWholeHalfhandleAmbientFeet
