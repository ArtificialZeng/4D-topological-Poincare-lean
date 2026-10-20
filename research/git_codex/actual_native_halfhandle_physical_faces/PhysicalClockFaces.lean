import ActualWholeHalfhandleNativeExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeHalfhandlePhysicalFaces
open ProperCobordism ActualWholeCalibratedHalfhandle NativeSmoothEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart RetainedClosedComponents NativeArcNormalLift
  NormalPreservingNativeLift CalibratedNativeChart OriginalCountableMorseDecomposition

/-- Bottom membership in the actual capped cobordism is exactly native time zero. -/
theorem mem_bottom_iff_clock_zero {X : Type*} [TopologicalSpace X] {U : Set X}
    (x : CappedCylinder U) :
    x ∈ range (bottom U) ↔ (x.val.2 : ℝ) = 0 := by
  constructor
  · rintro ⟨p, hp⟩
    have ht := congrArg (fun y : CappedCylinder U => (y.val.2 : ℝ)) hp
    change 0 = (x.val.2 : ℝ) at ht
    exact ht.symm
  · intro ht
    refine ⟨x.val.1, ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact ht.symm

/-- At native time one the capped-space condition supplies the actual U-valued top base. -/
theorem mem_top_iff_clock_one {X : Type*} [TopologicalSpace X] {U : Set X}
    (x : CappedCylinder U) :
    x ∈ range (top U) ↔ (x.val.2 : ℝ) = 1 := by
  constructor
  · rintro ⟨p, hp⟩
    have ht := congrArg (fun y : CappedCylinder U => (y.val.2 : ℝ)) hp
    change 1 = (x.val.2 : ℝ) at ht
    exact ht.symm
  · intro ht
    have hbase : x.val.1 ∈ U := by
      rcases x.property with hclock | hmem
      · have hclock' : (x.val.2 : ℝ) < 1 := hclock
        rw [ht] at hclock'
        exact False.elim (lt_irrefl _ hclock')
      · exact hmem
    refine ⟨⟨x.val.1, hbase⟩, ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    exact ht.symm

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.bottom_function a
    {x | bottom (U : Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (bottom (U : Set P))}

theorem clock_coefficient_pos (F : BottomWholeCalibratedHalfhandle R C H) :
    0 < 2 * F.parameters.width := mul_pos (by norm_num) F.parameters.width_pos

theorem clock_coefficient_lt_one (F : BottomWholeCalibratedHalfhandle R C H) :
    2 * F.parameters.width < 1 := by linarith [F.parameters.width_small]

/-- The actual W-clock of the entire forward raw chart is independent of the
scalar calibration and all transverse labels. No source hypothesis is needed. -/
theorem rawChart_clock (F : BottomWholeCalibratedHalfhandle R C H) (u : U)
    (B : PartialDiffeomorph planeModel planeModel (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hn : ∀ z ∈ B.source, (B z).2 = z.2) (w : ℝ) (hw : 0 < w)
    (z : ArcEndParameters) :
    ((rawChart H.chart (ActualWholeHalfhandleNativeExtension.Bottom.nativeChart F u)
      B hn w hw z).val.2 : ℝ) = (2 * F.parameters.width) * (z.2 : ℝ) := by
  rw [rawChart_apply]
  exact (bottomRawChart_coordinates U u (2 * F.parameters.width)
    (clock_coefficient_pos F) (clock_coefficient_lt_one F)
    (H.chart ((B (z.1.1, w * (z.2 : ℝ))).1, z.1.2), z.2)).2

/-- The true target restriction places every actual source point in the
original selected bottom neighborhood. -/
theorem rawChart_in_neighborhood (F : BottomWholeCalibratedHalfhandle R C H) (u : U)
    (B : PartialDiffeomorph planeModel planeModel (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hn : ∀ z ∈ B.source, (B z).2 = z.2) (w : ℝ) (hw : 0 < w)
    (z : ArcEndParameters)
    (hz : z ∈ (rawChart H.chart
      (ActualWholeHalfhandleNativeExtension.Bottom.nativeChart F u) B hn w hw).source) :
    rawChart H.chart (ActualWholeHalfhandleNativeExtension.Bottom.nativeChart F u)
      B hn w hw z ∈ R.data.bottom_neighborhood := hz.2.2

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q} {a : ℝ}
  {C : CollaredNeatTube T R.top_function a
    {x | top (U : Set P) x ∈ retained {y | a ≤ R.function y}}}
  {H : RetainedHalfspaceChart C R.function (top (U : Set P))}

theorem clock_coefficient_pos (F : TopWholeCalibratedHalfhandle R C H) :
    0 < 2 * F.parameters.width := mul_pos (by norm_num) F.parameters.width_pos

theorem clock_coefficient_lt_one (F : TopWholeCalibratedHalfhandle R C H) :
    2 * F.parameters.width < 1 := by linarith [F.parameters.width_small]

/-- The actual top W-clock is one minus the same positive compressed native
clock, for every total forward-chart argument. -/
theorem rawChart_clock (F : TopWholeCalibratedHalfhandle R C H) (u : U)
    (B : PartialDiffeomorph planeModel planeModel (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hn : ∀ z ∈ B.source, (B z).2 = z.2) (w : ℝ) (hw : 0 < w)
    (z : ArcEndParameters) :
    ((rawChart H.chart (ActualWholeHalfhandleNativeExtension.Top.nativeChart F u)
      B hn w hw z).val.2 : ℝ) = 1 - (2 * F.parameters.width) * (z.2 : ℝ) := by
  rw [rawChart_apply]
  exact (topRawChart_coordinates U u (2 * F.parameters.width)
    (clock_coefficient_pos F) (clock_coefficient_lt_one F)
    (H.chart ((B (z.1.1, w * (z.2 : ℝ))).1, z.1.2), z.2)).2

theorem rawChart_in_neighborhood (F : TopWholeCalibratedHalfhandle R C H) (u : U)
    (B : PartialDiffeomorph planeModel planeModel (ℝ × ℝ) (ℝ × ℝ) ∞)
    (hn : ∀ z ∈ B.source, (B z).2 = z.2) (w : ℝ) (hw : 0 < w)
    (z : ArcEndParameters)
    (hz : z ∈ (rawChart H.chart
      (ActualWholeHalfhandleNativeExtension.Top.nativeChart F u) B hn w hw).source) :
    rawChart H.chart (ActualWholeHalfhandleNativeExtension.Top.nativeChart F u)
      B hn w hw z ∈ R.data.top_neighborhood := hz.2.2

end Top
end Poincare4D.ActualNativeHalfhandlePhysicalFaces
