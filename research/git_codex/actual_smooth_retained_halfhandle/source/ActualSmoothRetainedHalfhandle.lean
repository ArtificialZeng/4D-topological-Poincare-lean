import ActualWholeRetainedHalfhandle
import ActualWholeHalfhandleNativeExtension

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff unitInterval

namespace Poincare4D.ActualSmoothRetainedHalfhandle
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube ActualOriginalNeatTube
  CollaredNeatTubeProducer SourceSafeRetainedHalfspaceChart RetainedClosedComponents
  ActualWholeCalibratedHalfhandle ActualWholeRetainedHalfhandle
  ActualWholeHalfhandleNativeExtension ActualClosedTailCompactRegion
  NativeArcNormalLift NativeSmoothEndCollar

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} (R : OriginalRealization U) (m : ℕ)

/-- One and the same whole map has an actual native smooth extension and the
exact two-foot intersection with the original retained set. -/
structure BottomSmoothRetainedHalfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P))) where
  calibrated : BottomWholeCalibratedHalfhandle R C H
  chart : PartialDiffeomorph arcEndModel endModel ArcEndParameters
    (CappedCylinder (U:Set P)) ∞
  whole_source : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    wholeAmbientParameters q ∈ chart.source
  restriction : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    chart (wholeAmbientParameters q) = calibrated.map q
  retained : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    calibrated.map q ∈ retainedSet R m ↔ (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1

structure TopSmoothRetainedHalfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P))) where
  calibrated : TopWholeCalibratedHalfhandle R C H
  chart : PartialDiffeomorph arcEndModel endModel ArcEndParameters
    (CappedCylinder (U:Set P)) ∞
  whole_source : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    wholeAmbientParameters q ∈ chart.source
  restriction : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    chart (wholeAmbientParameters q) = calibrated.map q
  retained : ∀ q : WholeHalfHandleDomain calibrated.base.radius,
    calibrated.map q ∈ retainedSet R m ↔ (q.1.1:ℝ)=0 ∨ (q.1.1:ℝ)=1

/-- Apply the native extension to this already chosen retained halfhandle.
Further positive clock restriction preserves its exact intersection. -/
theorem exists_bottom_smooth_retained_of_retained
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (B : BottomWholeRetainedHalfhandle R m C H) :
    ∃ F : BottomSmoothRetainedHalfhandle R m C H,
      F.calibrated.base = B.calibrated.base ∧
      HEq F.calibrated.collar B.calibrated.collar ∧
      F.calibrated.parameters.scalar = B.calibrated.parameters.scalar := by
  obtain ⟨factor,hfactor,hfactor1,Φ,hs,he⟩ := Bottom.extension_after_shrink B.calibrated
  refine ⟨⟨shrinkBottom B.calibrated factor hfactor hfactor1,Φ,hs,he,?_⟩,
    rfl,HEq.rfl,rfl⟩
  intro q
  exact B.retained_iff_after_shrink factor hfactor hfactor1 q

theorem exists_top_smooth_retained_of_retained
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (B : TopWholeRetainedHalfhandle R m C H) :
    ∃ F : TopSmoothRetainedHalfhandle R m C H,
      F.calibrated.base = B.calibrated.base ∧
      HEq F.calibrated.collar B.calibrated.collar ∧
      F.calibrated.parameters.scalar = B.calibrated.parameters.scalar := by
  obtain ⟨factor,hfactor,hfactor1,Φ,hs,he⟩ := Top.extension_after_shrink B.calibrated
  refine ⟨⟨shrinkTop B.calibrated factor hfactor hfactor1,Φ,hs,he,?_⟩,
    rfl,HEq.rfl,rfl⟩
  intro q
  exact B.retained_iff_after_shrink factor hfactor hfactor1 q

/-- Only the original same-R tube/chart and signed endpoint derivatives are
inputs. The whole map, native inverse and exact retained intersection are outputs. -/
theorem exists_original_bottom_smooth_retained_halfhandle
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    Nonempty (BottomSmoothRetainedHalfhandle R m C H) := by
  obtain ⟨B⟩ := exists_original_bottom_whole_retained_halfhandle R m C H hd0 hd1
  obtain ⟨F,_⟩ := exists_bottom_smooth_retained_of_retained R m B
  exact ⟨F⟩

theorem exists_original_top_smooth_retained_halfhandle
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    Nonempty (TopSmoothRetainedHalfhandle R m C H) := by
  obtain ⟨B⟩ := exists_original_top_whole_retained_halfhandle R m C H hd0 hd1
  obtain ⟨F,_⟩ := exists_top_smooth_retained_of_retained R m B
  exact ⟨F⟩

end Poincare4D.ActualSmoothRetainedHalfhandle
