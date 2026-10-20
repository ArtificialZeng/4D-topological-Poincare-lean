import ActualWholeCalibratedHalfhandle

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualWholeCalibratedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents

namespace WholeHalfHandleParameters

theorem native_clock_le_half {h : ℝ → ℝ} {w d r : ℝ}
    (Q : WholeHalfHandleParameters h w d r) (hw : 0 < w) (q) :
    ((Q.map q).2:ℝ) ≤ 1/2 := by
  rw [Q.native_normal]
  have hclock : 0 < Q.width/w := div_pos Q.width_pos hw
  have hclockhalf : Q.width/w ≤ 1/2 := (div_le_iff₀ hw).mpr (by
    linarith [Q.width_le_collar])
  exact (mul_le_mul_of_nonneg_left q.2.property.2 hclock.le).trans
    (by simpa only [mul_one] using hclockhalf)
end WholeHalfHandleParameters

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

namespace BottomWholeCalibratedHalfhandle
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

theorem original_correction (F : BottomWholeCalibratedHalfhandle R C H) :
    F.base.tube.correction = C.neat.correction := rfl

theorem base_in_original_domain (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    F.base_point q ∈ D := F.base.tube.image_mem (F.parameters.map q).1

theorem native_chart (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = H.chart
      (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
        (q.1.2:Fin 3 → ℝ)) := by
  rw [F.native_base,base_point,F.base.chart_formula H,
    F.parameters.scalar_formula,F.parameters.normal]

theorem chart_source (F : BottomWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) :
    (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
      (q.1.2:Fin 3 → ℝ)) ∈ H.chart.source := by
  have hs := F.base.chart_source H (F.parameters.map q).1
  rw [F.parameters.scalar_formula,F.parameters.normal] at hs
  exact hs

theorem native_original_chart (F : BottomWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = T.chart (C.neat.correction
      (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
        (q.1.2:Fin 3 → ℝ))) := by
  rw [F.native_chart,H.formula]

end BottomWholeCalibratedHalfhandle

namespace TopWholeCalibratedHalfhandle
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

theorem original_correction (F : TopWholeCalibratedHalfhandle R C H) :
    F.base.tube.correction = C.neat.correction := rfl

theorem base_in_original_domain (F : TopWholeCalibratedHalfhandle R C H) (q) :
    F.base_point q ∈ D := F.base.tube.image_mem (F.parameters.map q).1

theorem native_chart (F : TopWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = (H.chart
      (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
        (q.1.2:Fin 3 → ℝ))).val := by
  rw [F.native_base,base_point,F.base.chart_formula H,
    F.parameters.scalar_formula,F.parameters.normal]

theorem chart_source (F : TopWholeCalibratedHalfhandle R C H)
    (q : WholeHalfHandleDomain F.base.radius) :
    (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
      (q.1.2:Fin 3 → ℝ)) ∈ H.chart.source := by
  have hs := F.base.chart_source H (F.parameters.map q).1
  rw [F.parameters.scalar_formula,F.parameters.normal] at hs
  exact hs

theorem native_original_chart (F : TopWholeCalibratedHalfhandle R C H) (q) :
    (F.map q).val.1 = (T.chart (C.neat.correction
      (F.parameters.scalar ((q.1.1:ℝ),F.parameters.width*(q.2:ℝ)),
        (q.1.2:Fin 3 → ℝ)))).val := by
  rw [F.native_chart,H.formula]
end TopWholeCalibratedHalfhandle
end Poincare4D.ActualWholeCalibratedHalfhandle
