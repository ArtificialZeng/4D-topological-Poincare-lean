import ActualFootAdjoiningRegion

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootCornerStraightening
open ActualFootAdjoiningRegion ActualOpenHalfhandleFootPairChart
  NativeArcNormalLift NativeSmoothEndCollar

/-- Exact single-branch enlarged-tail set; no geometric recognition is hidden. -/
def adjoiningUnion {X : Type*} (retained whole : Set X) : Set X := retained ∪ whole

/-- The SAME chosen pairchart is consumed, with no new chart selection. -/
theorem adjoining_union_iff
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
    {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    {old : PartialDiffeomorph arcEndModel J ArcEndParameters X ∞}
    {A K : Set X} {r c : ℝ} (B : OpenFootPairChart old A r c)
    (hwhole : ∀ z∈B.chart.source, B.chart z∈K ↔ wholeBox r c z)
    (z : ArcEndParameters) (hz : z∈B.chart.source) :
    B.chart z∈adjoiningUnion A K ↔
      (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
        (‖z.1.2‖≤r ∧ (z.2:ℝ)≤1/2) := by
  change B.chart z∈A ∨ B.chart z∈K ↔ _
  rw [B.retained_iff z hz,hwhole z hz]
  unfold wholeBox
  by_cases hc : c=0
  · simp only [hc,ite_true]
    by_cases ht : z.1.1≤0
    · simp [ht]
    · have hi : 0≤z.1.1 := (lt_of_not_ge ht).le
      simp [ht,hi]
  · simp only [hc,ite_false]
    by_cases ht : 1≤z.1.1
    · simp [ht]
    · have hi : z.1.1≤1 := (lt_of_not_ge ht).le
      simp [ht,hi]

open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualSmoothRetainedHalfhandle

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

theorem exists_adjoining_union_chart
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      (∀ z∈B.chart.source, B.chart z∈range S.calibrated.map ↔ wholeBox S.calibrated.base.radius c z) ∧
      ∀ z∈B.chart.source,
        B.chart z∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔
          (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
            (‖z.1.2‖≤S.calibrated.base.radius ∧ (z.2:ℝ)≤1/2) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Bottom.exists_adjoining_foot_chart S hd0 hd1 c hc
  exact ⟨B,hwhole,adjoining_union_iff B hwhole⟩
end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

theorem exists_adjoining_union_chart
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      (∀ z∈B.chart.source, B.chart z∈range S.calibrated.map ↔ wholeBox S.calibrated.base.radius c z) ∧
      ∀ z∈B.chart.source,
        B.chart z∈adjoiningUnion (retainedSet R m) (range S.calibrated.map) ↔
          (if c=0 then z.1.1≤0 else 1≤z.1.1) ∨
            (‖z.1.2‖≤S.calibrated.base.radius ∧ (z.2:ℝ)≤1/2) := by
  obtain ⟨B,hwhole⟩ := ActualFootAdjoiningRegion.Top.exists_adjoining_foot_chart S hd0 hd1 c hc
  exact ⟨B,hwhole,adjoining_union_iff B hwhole⟩
end Top

end Poincare4D.ActualFootCornerStraightening
