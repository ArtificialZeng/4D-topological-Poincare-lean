import ActualCornerChartConsumer

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 8000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerPullback
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle ActualSmoothRetainedHalfhandle
  NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart
  ActualFootAdjoiningRegion ActualFootCornerStraightening ActualActiveSlotCoordinates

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

/-- The SAME actual selected S and one internally supplied B yield real
clock-interior halfspace charts and nativeclock0 TWO-FACE corner charts.
Both feet are covered. All actual coordinate maps/inverses are constructed;
no smooth rounding, ambient isotopy or relative exchange is asserted. -/
theorem exists_actual_corner_charts
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      (∀ z∈B.chart.source,B.chart z∈range S.calibrated.map ↔ wholeBox S.calibrated.base.radius c z) ∧
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ i : Fin 3,z₀.1.2 i=S.calibrated.base.radius ∨
          z₀.1.2 i= -S.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters S.calibrated.base.radius z₀)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
              ∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔ y.1.1≤0) ∧
        (∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive S.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters S.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
            (∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔ y.val.1.1≤0) ∧
            ∀ y∈φ.source,(B.chart.symm (φ y)).2=0 ↔
              y.val.2 (inactiveClock S.calibrated.base.radius z₀ hroof)=0) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Bottom.exists_adjoining_foot_chart S hd0 hd1 c hc
  refine ⟨B,hwhole,?_⟩
  intro z₀ hz₀ hbox hcorner
  have hactive := ActiveFoot.active_nonempty_of_normal_or_roof S.calibrated.base.radius z₀ hcorner
  constructor
  · intro hclock
    exact exists_interior_halfspace_chart S.calibrated.base.radius_pos B hwhole z₀ hz₀ hbox hactive hclock
  · intro hzero
    exact exists_physical_zero_corner_chart S.calibrated.base.radius_pos B hwhole z₀ hz₀ hbox hactive hzero

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The SAME actual selected S and one internally supplied B yield real
clock-interior halfspace charts and nativeclock0 TWO-FACE corner charts.
Both feet are covered. All actual coordinate maps/inverses are constructed;
no smooth rounding, ambient isotopy or relative exchange is asserted. -/
theorem exists_actual_corner_charts
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t=>R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t=>R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      (∀ z∈B.chart.source,B.chart z∈range S.calibrated.map ↔ wholeBox S.calibrated.base.radius c z) ∧
      ∀ z₀∈B.chart.source,
        (‖z₀.1.2‖≤S.calibrated.base.radius ∧ (z₀.2:ℝ)≤1/2) →
        ((∃ i : Fin 3,z₀.1.2 i=S.calibrated.base.radius ∨
          z₀.1.2 i= -S.calibrated.base.radius) ∨ (z₀.2:ℝ)=1/2) →
        ((0<(z₀.2:ℝ) ∧ (z₀.2:ℝ)<1) →
          ∃ φ : OpenPartialHomeomorph (CornerParameters S.calibrated.base.radius z₀)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
              ∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔ y.1.1≤0) ∧
        (∀ hzero : z₀.2=0,
          let hroof := ActiveFoot.physical_zero_roof_inactive S.calibrated.base.radius z₀ hzero
          ∃ φ : OpenPartialHomeomorph (BoundaryCornerParameters S.calibrated.base.radius z₀ hroof)
              (CappedCylinder (U:Set P)),
            B.chart z₀∈φ.target ∧
            (∀ y∈φ.source,φ y∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔ y.val.1.1≤0) ∧
            ∀ y∈φ.source,(B.chart.symm (φ y)).2=0 ↔
              y.val.2 (inactiveClock S.calibrated.base.radius z₀ hroof)=0) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Top.exists_adjoining_foot_chart S hd0 hd1 c hc
  refine ⟨B,hwhole,?_⟩
  intro z₀ hz₀ hbox hcorner
  have hactive := ActiveFoot.active_nonempty_of_normal_or_roof S.calibrated.base.radius z₀ hcorner
  constructor
  · intro hclock
    exact exists_interior_halfspace_chart S.calibrated.base.radius_pos B hwhole z₀ hz₀ hbox hactive hclock
  · intro hzero
    exact exists_physical_zero_corner_chart S.calibrated.base.radius_pos B hwhole z₀ hz₀ hbox hactive hzero

end Top

end Poincare4D.ActualFootCornerPullback
