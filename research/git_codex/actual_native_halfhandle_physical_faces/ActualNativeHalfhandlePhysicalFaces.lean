import PhysicalSmoothRetainedHalfhandle
import OpenPairPhysicalClock

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualNativeHalfhandlePhysicalFaces
open ProperCobordism OriginalCountableMorseDecomposition ActualCompactEndCollar
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualClosedTailCompactRegion NativeArcNormalLift ActualOpenHalfhandleFootPairChart

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

/-- The open retained pairchart together with its LITERAL original-W bottom
face and opposite-end exclusion on the ENTIRE actual open source. -/
structure BottomPhysicalFootPairChart
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H) (c : ℝ) where
  pair : OpenFootPairChart S.smooth.chart (retainedSet R m) S.smooth.calibrated.base.radius c
  clock : ∀ z ∈ pair.chart.source, ((pair.chart z).val.2:ℝ) =
    (2*S.smooth.calibrated.parameters.width)*(z.2:ℝ)
  physical_face : ∀ z ∈ pair.chart.source,
    pair.chart z ∈ range (bottom (U:Set P)) ↔ z.2=0
  not_opposite : ∀ z ∈ pair.chart.source, pair.chart z ∉ range (top (U:Set P))
  in_neighborhood : ∀ z ∈ pair.chart.source, pair.chart z ∈ R.data.bottom_neighborhood
  height : ∀ z ∈ pair.chart.source, R.function (pair.chart z) = R.inputs.level m +
    deriv (fun t => R.bottom_function (T.center t)) c*(z.1.1-c)

structure TopPhysicalFootPairChart
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    {C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m}}
    {H : RetainedHalfspaceChart C R.function (top (U:Set P))}
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H) (c : ℝ) where
  pair : OpenFootPairChart S.smooth.chart (retainedSet R m) S.smooth.calibrated.base.radius c
  clock : ∀ z ∈ pair.chart.source, ((pair.chart z).val.2:ℝ) =
    1-(2*S.smooth.calibrated.parameters.width)*(z.2:ℝ)
  physical_face : ∀ z ∈ pair.chart.source,
    pair.chart z ∈ range (top (U:Set P)) ↔ z.2=0
  not_opposite : ∀ z ∈ pair.chart.source, pair.chart z ∉ range (bottom (U:Set P))
  in_neighborhood : ∀ z ∈ pair.chart.source, pair.chart z ∈ R.data.top_neighborhood
  height : ∀ z ∈ pair.chart.source, R.function (pair.chart z) = R.inputs.level m +
    deriv (fun t => R.top_function (T.center t)) c*(z.1.1-c)

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

/-- The SAME coherent original chart yields the actual physical-end laws on
any of its constructed open paircharts. The old complete foot stays fixed. -/
theorem exists_open_physical_foot_pair_chart
    (S : BottomPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) : Nonempty (BottomPhysicalFootPairChart S c) := by
  obtain ⟨B,hheight⟩ := ActualOpenHalfhandleFootPairChart.Bottom.exists_open_foot_pair_chart
    S.smooth hd0 hd1 c hc
  have hpos := clock_coefficient_pos S.smooth.calibrated
  have hlt := clock_coefficient_lt_one S.smooth.calibrated
  exact ⟨{
    pair := B
    clock := clock_on_pair S.clock B
    physical_face := fun z hz => (faces_on_pair hpos hlt S.clock B z hz).1
    not_opposite := fun z hz => (faces_on_pair hpos hlt S.clock B z hz).2
    in_neighborhood := neighborhood_on_pair R.data.bottom_neighborhood S.in_neighborhood B
    height := hheight }⟩

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

theorem exists_open_physical_foot_pair_chart
    (S : TopPhysicalSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) : Nonempty (TopPhysicalFootPairChart S c) := by
  obtain ⟨B,hheight⟩ := ActualOpenHalfhandleFootPairChart.Top.exists_open_foot_pair_chart
    S.smooth hd0 hd1 c hc
  have hpos := clock_coefficient_pos S.smooth.calibrated
  have hlt := clock_coefficient_lt_one S.smooth.calibrated
  exact ⟨{
    pair := B
    clock := clock_on_pair S.clock B
    physical_face := fun z hz => (faces_on_pair hpos hlt S.clock B z hz).1
    not_opposite := fun z hz => (faces_on_pair hpos hlt S.clock B z hz).2
    in_neighborhood := neighborhood_on_pair R.data.top_neighborhood S.in_neighborhood B
    height := hheight }⟩

end Top

/-- One coherent original whole halfhandle supplies BOTH foot charts. Original
R/C/H and original signed derivatives are the only final geometric inputs. -/
theorem exists_original_bottom_physical_foot_pair_charts
    {D : Set P} {p q : P} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
      {x | bottom (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (bottom (U:Set P)))
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ S : BottomPhysicalSmoothRetainedHalfhandle R m C H,
      ∀ c : ℝ, c=0 ∨ c=1 → Nonempty (BottomPhysicalFootPairChart S c) := by
  obtain ⟨S⟩ := exists_original_bottom_physical_smooth_retained_halfhandle R m C H hd0 hd1
  exact ⟨S,fun c hc => Bottom.exists_open_physical_foot_pair_chart S hd0 hd1 c hc⟩

theorem exists_original_top_physical_foot_pair_charts
    {D : Set U} {p q : U} {T : RegularArcTube D p q}
    (C : CollaredNeatTube T R.top_function (R.inputs.level m)
      {x | top (U:Set P) x ∈ retainedSet R m})
    (H : RetainedHalfspaceChart C R.function (top (U:Set P)))
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1) :
    ∃ S : TopPhysicalSmoothRetainedHalfhandle R m C H,
      ∀ c : ℝ, c=0 ∨ c=1 → Nonempty (TopPhysicalFootPairChart S c) := by
  obtain ⟨S⟩ := exists_original_top_physical_smooth_retained_halfhandle R m C H hd0 hd1
  exact ⟨S,fun c hc => Top.exists_open_physical_foot_pair_chart S hd0 hd1 c hc⟩

end Poincare4D.ActualNativeHalfhandlePhysicalFaces
