import WholeHalfhandleClockRestriction

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualWholeHalfhandleNativeExtension
open ActualWholeCalibratedHalfhandle ActualCompactEndCollar NativeSmoothEndCollar
  ProperCobordism OriginalCountableMorseDecomposition ManifoldArcRealization
  RegularEmbeddedArcTube ActualOriginalNeatTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- The native chart is built at the old selected packet's actual width,
then restricted to the original bottom neighborhood. No second collar is chosen. -/
def nativeChart (F : BottomWholeCalibratedHalfhandle R C H) (u : U) :
    PartialDiffeomorph endModel endModel (P × unitInterval) (CappedCylinder (U:Set P)) ∞ :=
  restrictNativeTarget
    (bottomRawChart U u (2 * F.parameters.width) (mul_pos (by norm_num) F.parameters.width_pos)
      (by linarith [F.parameters.width_small]))
    R.data.bottom_neighborhood R.data.bottom_open

/-- Literal original-W base/time coordinates identify the complete map with
the genuine native raw chart, regardless of the old collar's chosen definition. -/
theorem nativeChart_restriction (F : BottomWholeCalibratedHalfhandle R C H) (u : U)
    (q : WholeHalfHandleDomain F.base.radius) :
    nativeChart F u
      (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
        (q.1.2 : Fin 3 → ℝ)), halfClock q.2) = F.map q := by
  have hc := bottomRawChart_coordinates U u (2 * F.parameters.width) (mul_pos (by norm_num) F.parameters.width_pos)
    (by linarith [F.parameters.width_small])
    (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2)
  apply Subtype.ext
  apply Prod.ext
  · exact hc.1.trans (F.native_chart q).symm
  · apply Subtype.ext
    calc
      _ = (2 * F.parameters.width) * (halfClock q.2 : ℝ) := hc.2
      _ = _ := by
        rw [F.native_time]
        change (2 * F.parameters.width) * ((1 / 2 : ℝ) * (q.2 : ℝ)) = _
        ring

/-- The ENTIRE old closed handle lies in this native chart's true source. -/
theorem nativeChart_whole_source (F : BottomWholeCalibratedHalfhandle R C H) (u : U)
    (q : WholeHalfHandleDomain F.base.radius) :
    (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2) ∈ (nativeChart F u).source := by
  apply (restrictNativeTarget_source _ _ _ _).mpr
  constructor
  · apply (bottomRawChart_source U u _ _ _ _).mpr
    change (1 / 2 : ℝ) * (q.2 : ℝ) < 1
    nlinarith [q.2.property.2]
  · change nativeChart F u
      (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
        (q.1.2 : Fin 3 → ℝ)), halfClock q.2) ∈ _
    rw [nativeChart_restriction]
    exact F.in_neighborhood q

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U:Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

def nativeChart (F : TopWholeCalibratedHalfhandle R C H) (u : U) :
    PartialDiffeomorph endModel endModel (U × unitInterval) (CappedCylinder (U:Set P)) ∞ :=
  restrictNativeTarget
    (topRawChart U u (2 * F.parameters.width) (mul_pos (by norm_num) F.parameters.width_pos)
      (by linarith [F.parameters.width_small]))
    R.data.top_neighborhood R.data.top_open

theorem nativeChart_restriction (F : TopWholeCalibratedHalfhandle R C H) (u : U)
    (q : WholeHalfHandleDomain F.base.radius) :
    nativeChart F u
      (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
        (q.1.2 : Fin 3 → ℝ)), halfClock q.2) = F.map q := by
  have hc := topRawChart_coordinates U u (2 * F.parameters.width) (mul_pos (by norm_num) F.parameters.width_pos)
    (by linarith [F.parameters.width_small])
    (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2)
  apply Subtype.ext
  apply Prod.ext
  · exact hc.1.trans (F.native_chart q).symm
  · apply Subtype.ext
    calc
      _ = 1 - (2 * F.parameters.width) * (halfClock q.2 : ℝ) := hc.2
      _ = _ := by
        rw [F.native_time]
        change 1 - (2 * F.parameters.width) * ((1 / 2 : ℝ) * (q.2 : ℝ)) = _
        ring

theorem nativeChart_whole_source (F : TopWholeCalibratedHalfhandle R C H) (u : U)
    (q : WholeHalfHandleDomain F.base.radius) :
    (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
      (q.1.2 : Fin 3 → ℝ)), halfClock q.2) ∈ (nativeChart F u).source := by
  apply (restrictNativeTarget_source _ _ _ _).mpr
  constructor
  · apply (topRawChart_source U u _ _ _ _).mpr
    change (1 / 2 : ℝ) * (q.2 : ℝ) < 1
    nlinarith [q.2.property.2]
  · change nativeChart F u
      (H.chart (F.parameters.scalar ((q.1.1 : ℝ), F.parameters.width * (q.2 : ℝ)),
        (q.1.2 : Fin 3 → ℝ)), halfClock q.2) ∈ _
    rw [nativeChart_restriction]
    exact F.in_neighborhood q

end Top
end Poincare4D.ActualWholeHalfhandleNativeExtension
