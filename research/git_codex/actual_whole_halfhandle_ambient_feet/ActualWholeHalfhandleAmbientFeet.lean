import WholeFootTimeDerivative
import AmbientFootSaturation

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
  ActualClosedTailCompactRegion ActualCompensatedRetainedFoot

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

/-- A genuine two-sided ambient retained germ of the SAME arbitrary selected
whole native chart, uniformly over its entire closed foot disk and inward
clock, including roof and lateral labels. No desired germ is supplied. -/
theorem exists_ambient_foot (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η →
        ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) S.calibrated.base.radius,
          ∀ s : unitInterval,
            ((t, (v : Fin 3 → ℝ)), halfClock s) ∈ S.chart.source ∧
            (S.chart ((t, (v : Fin 3 → ℝ)), halfClock s) ∈ retainedSet R m ↔
              if c = 0 then t ≤ 0 else 1 ≤ t) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c, hcI⟩, y.1), y.2)
  have hlevel (y : FootParameters S.calibrated.base.radius) :
      R.function (S.chart (footAmbient c y)) = R.inputs.level m := by
    obtain ⟨e, he, hlocal⟩ := exists_inner_foot_height_germ S c hc y
    rw [hlocal c hcI (by simpa using he)]
    exact original_axis_foot_level C hc
  have hanchor (y : FootParameters S.calibrated.base.radius) :
      S.chart (footAmbient c y) ∈ RetainedClosedComponents.retained {x | R.inputs.level m ≤ R.function x} := by
    let q : WholeHalfHandleDomain S.calibrated.base.radius := ((⟨c, hcI⟩, y.1), y.2)
    change S.chart (wholeAmbientParameters q) ∈ retainedSet R m
    rw [S.restriction]
    exact (S.retained q).mpr hc
  have hg : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
      (fun z => R.function (S.chart z)) S.chart.source :=
    R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn
  rcases hc with rfl | rfl
  · have hderiv (y : FootParameters S.calibrated.base.radius) :
        timeDerivative (fun z => R.function (S.chart z)) (footAmbient 0 y) < 0 := by
      rw [foot_time_derivative S 0 (Or.inl rfl) y]
      exact hd0
    obtain ⟨η, hη, hηsmall, hall⟩ := exists_negative_ambient_foot S.chart.open_source
      S.chart.contMDiffOn.continuousOn hg S.calibrated.base.radius 0 (R.inputs.level m)
      hfoot hlevel hanchor hderiv
    refine ⟨η, hη, hηsmall, ?_⟩
    intro t ht v s
    simpa [footAmbient, retainedSet, RetainedClosedComponents.retained] using hall t ht (v, s)
  · have hderiv (y : FootParameters S.calibrated.base.radius) :
        0 < timeDerivative (fun z => R.function (S.chart z)) (footAmbient 1 y) := by
      rw [foot_time_derivative S 1 (Or.inr rfl) y]
      exact hd1
    obtain ⟨η, hη, hηsmall, hall⟩ := exists_positive_ambient_foot S.chart.open_source
      S.chart.contMDiffOn.continuousOn hg S.calibrated.base.radius 1 (R.inputs.level m)
      hfoot hlevel hanchor hderiv
    refine ⟨η, hη, hηsmall, ?_⟩
    intro t ht v s
    simpa [footAmbient, retainedSet, RetainedClosedComponents.retained] using hall t ht (v, s)

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x ∈ retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- A genuine two-sided ambient retained germ of the SAME arbitrary selected
whole native chart, uniformly over its entire closed foot disk and inward
clock, including roof and lateral labels. No desired germ is supplied. -/
theorem exists_ambient_foot (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0 < 0)
    (hd1 : 0 < deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c = 0 ∨ c = 1) :
    ∃ η : ℝ, 0 < η ∧ η < (1 : ℝ) / 4 ∧
      ∀ t, |t-c| ≤ η →
        ∀ v : Metric.closedBall (0 : Fin 3 → ℝ) S.calibrated.base.radius,
          ∀ s : unitInterval,
            ((t, (v : Fin 3 → ℝ)), halfClock s) ∈ S.chart.source ∧
            (S.chart ((t, (v : Fin 3 → ℝ)), halfClock s) ∈ retainedSet R m ↔
              if c = 0 then t ≤ 0 else 1 ≤ t) := by
  have hcI : c ∈ Icc (0 : ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) : footAmbient c y ∈ S.chart.source :=
    S.whole_source ((⟨c, hcI⟩, y.1), y.2)
  have hlevel (y : FootParameters S.calibrated.base.radius) :
      R.function (S.chart (footAmbient c y)) = R.inputs.level m := by
    obtain ⟨e, he, hlocal⟩ := exists_inner_foot_height_germ S c hc y
    rw [hlocal c hcI (by simpa using he)]
    exact original_axis_foot_level C hc
  have hanchor (y : FootParameters S.calibrated.base.radius) :
      S.chart (footAmbient c y) ∈ RetainedClosedComponents.retained {x | R.inputs.level m ≤ R.function x} := by
    let q : WholeHalfHandleDomain S.calibrated.base.radius := ((⟨c, hcI⟩, y.1), y.2)
    change S.chart (wholeAmbientParameters q) ∈ retainedSet R m
    rw [S.restriction]
    exact (S.retained q).mpr hc
  have hg : ContMDiffOn arcEndModel 𝓘(ℝ,ℝ) ∞
      (fun z => R.function (S.chart z)) S.chart.source :=
    R.data.smooth.comp_contMDiffOn S.chart.contMDiffOn
  rcases hc with rfl | rfl
  · have hderiv (y : FootParameters S.calibrated.base.radius) :
        timeDerivative (fun z => R.function (S.chart z)) (footAmbient 0 y) < 0 := by
      rw [foot_time_derivative S 0 (Or.inl rfl) y]
      exact hd0
    obtain ⟨η, hη, hηsmall, hall⟩ := exists_negative_ambient_foot S.chart.open_source
      S.chart.contMDiffOn.continuousOn hg S.calibrated.base.radius 0 (R.inputs.level m)
      hfoot hlevel hanchor hderiv
    refine ⟨η, hη, hηsmall, ?_⟩
    intro t ht v s
    simpa [footAmbient, retainedSet, RetainedClosedComponents.retained] using hall t ht (v, s)
  · have hderiv (y : FootParameters S.calibrated.base.radius) :
        0 < timeDerivative (fun z => R.function (S.chart z)) (footAmbient 1 y) := by
      rw [foot_time_derivative S 1 (Or.inr rfl) y]
      exact hd1
    obtain ⟨η, hη, hηsmall, hall⟩ := exists_positive_ambient_foot S.chart.open_source
      S.chart.contMDiffOn.continuousOn hg S.calibrated.base.radius 1 (R.inputs.level m)
      hfoot hlevel hanchor hderiv
    refine ⟨η, hη, hηsmall, ?_⟩
    intro t ht v s
    simpa [footAmbient, retainedSet, RetainedClosedComponents.retained] using hall t ht (v, s)

end Top

end Poincare4D.ActualWholeHalfhandleAmbientFeet
