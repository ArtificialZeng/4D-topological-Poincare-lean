import ActualActiveFootConstraints

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerStraightening
open ActualFootAdjoiningRegion ActualOpenHalfhandleFootPairChart
  NativeArcNormalLift NativeSmoothEndCollar ActiveFoot

/-- The local finite active junction is proved for the actual SAME pairchart
and actual single Aplus. This is a source formula, not an assumed homeomorphism. -/
theorem actual_union_local_active
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
    {A K : Set X} {r c : ℝ} (hr : 0≤r)
    (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source,B.chart z∈K ↔ wholeBox r c z)
    (z₀ z : ArcEndParameters)
    (hz : z∈B.chart.source ∩ inactiveNeighborhood r z₀) :
    B.chart z∈adjoiningUnion A K ↔
      (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
        ∀ j,j∈active r z₀ → value r z j≤0 := by
  rw [adjoining_union_iff B hwhole z hz.1,local_box_iff_active r hr z₀ z hz.2]

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P} {R : OriginalRealization U} {m : ℕ}

namespace Bottom
variable {D : Set P} {p q : P} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.bottom_function (R.inputs.level m)
    {x | bottom (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (bottom (U:Set P))}

theorem exists_actual_active_union_chart
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ∃ V : Set ArcEndParameters, IsOpen V ∧ z₀∈V ∧ V⊆B.chart.source ∧
          ∀ z∈V, B.chart z∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔
            (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
              ∀ j,j∈active S.calibrated.base.radius z₀ → value S.calibrated.base.radius z j≤0 := by
  obtain ⟨B,hwhole,_⟩ := exists_adjoining_union_chart S hd0 hd1 c hc
  refine ⟨B,?_⟩
  intro z₀ hz₀ hbox
  let V := B.chart.source ∩ inactiveNeighborhood S.calibrated.base.radius z₀
  refine ⟨V,B.chart.open_source.inter (isOpen_inactiveNeighborhood _ _),
    ⟨hz₀,mem_inactiveNeighborhood _ S.calibrated.base.radius_pos.le z₀ hbox⟩,
    inter_subset_left,?_⟩
  intro z hz
  exact actual_union_local_active S.calibrated.base.radius_pos.le B hwhole z₀ z hz
end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

theorem exists_actual_active_union_chart
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ∃ V : Set ArcEndParameters, IsOpen V ∧ z₀∈V ∧ V⊆B.chart.source ∧
          ∀ z∈V, B.chart z∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔
            (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
              ∀ j,j∈active S.calibrated.base.radius z₀ → value S.calibrated.base.radius z j≤0 := by
  obtain ⟨B,hwhole,_⟩ := exists_adjoining_union_chart S hd0 hd1 c hc
  refine ⟨B,?_⟩
  intro z₀ hz₀ hbox
  let V := B.chart.source ∩ inactiveNeighborhood S.calibrated.base.radius z₀
  refine ⟨V,B.chart.open_source.inter (isOpen_inactiveNeighborhood _ _),
    ⟨hz₀,mem_inactiveNeighborhood _ S.calibrated.base.radius_pos.le z₀ hbox⟩,
    inter_subset_left,?_⟩
  intro z hz
  exact actual_union_local_active S.calibrated.base.radius_pos.le B hwhole z₀ z hz
end Top

end Poincare4D.ActualFootCornerStraightening
