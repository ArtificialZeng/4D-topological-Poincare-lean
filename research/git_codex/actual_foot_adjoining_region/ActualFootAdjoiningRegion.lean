import BottomLeftCheckpoint

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualFootAdjoiningRegion
open ProperCobordism OriginalCountableMorseDecomposition ActualClosedTailCompactRegion
  ManifoldArcRealization RegularEmbeddedArcTube CollaredNeatTubeProducer
  SourceSafeRetainedHalfspaceChart ActualWholeCalibratedHalfhandle
  ActualSmoothRetainedHalfhandle ActualWholeHalfhandleAmbientFeet
  NativeArcNormalLift NativeSmoothEndCollar ActualOpenHalfhandleFootPairChart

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

/-- ANY already chosen original smooth retained whole halfhandle has a genuine
open chart about either COMPLETE old foot. Its whole image is EXACTLY the
inward closed rectangular region on the ENTIRE new open source. -/
theorem exists_adjoining_foot_chart
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z∈B.chart.source, B.chart z∈range S.calibrated.map ↔
        (if c=0 then 0≤z.1.1 else z.1.1≤1) ∧
          ‖z.1.2‖≤S.calibrated.base.radius ∧ (z.2:ℝ)≤1/2 := by
  obtain ⟨η,hη,hηsmall,hambient⟩ :=
    ActualWholeHalfhandleAmbientFeet.Bottom.exists_ambient_foot S hd0 hd1 c hc
  obtain ⟨B,_⟩ := ActualOpenHalfhandleFootPairChart.Bottom.exists_open_foot_pair_chart
    S hd0 hd1 c hc
  have hcI : c∈Icc (0:ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) :
      footAmbient c y∈S.chart.source := S.whole_source ((⟨c,hcI⟩,y.1),y.2)
  obtain ⟨B',hband⟩ := exists_restricted_foot_pair B hfoot η hη
  refine ⟨B',?_⟩
  intro z hz
  exact whole_image_iff_box S.calibrated.map S.whole_source S.restriction B' hfoot
    η hηsmall hband (fun t ht v s => (hambient t ht v s).2) hc z hz

end Bottom

namespace Top
variable {D : Set U} {p q : U} {T : RegularArcTube D p q}
  {C : CollaredNeatTube T R.top_function (R.inputs.level m)
    {x | top (U:Set P) x∈retainedSet R m}}
  {H : RetainedHalfspaceChart C R.function (top (U:Set P))}

/-- The identical exact region law for the genuine U-valued top of the SAME W.
No physical-clock law for the opaque selected S is assumed or inferred. -/
theorem exists_adjoining_foot_chart
    (S : TopSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.top_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.top_function (T.center t)) 1)
    (c : ℝ) (hc : c=0 ∨ c=1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius c,
      ∀ z∈B.chart.source, B.chart z∈range S.calibrated.map ↔
        (if c=0 then 0≤z.1.1 else z.1.1≤1) ∧
          ‖z.1.2‖≤S.calibrated.base.radius ∧ (z.2:ℝ)≤1/2 := by
  obtain ⟨η,hη,hηsmall,hambient⟩ :=
    ActualWholeHalfhandleAmbientFeet.Top.exists_ambient_foot S hd0 hd1 c hc
  obtain ⟨B,_⟩ := ActualOpenHalfhandleFootPairChart.Top.exists_open_foot_pair_chart
    S hd0 hd1 c hc
  have hcI : c∈Icc (0:ℝ) 1 := by rcases hc with rfl | rfl <;> constructor <;> norm_num
  have hfoot (y : FootParameters S.calibrated.base.radius) :
      footAmbient c y∈S.chart.source := S.whole_source ((⟨c,hcI⟩,y.1),y.2)
  obtain ⟨B',hband⟩ := exists_restricted_foot_pair B hfoot η hη
  refine ⟨B',?_⟩
  intro z hz
  exact whole_image_iff_box S.calibrated.map S.whole_source S.restriction B' hfoot
    η hηsmall hband (fun t ht v s => (hambient t ht v s).2) hc z hz

end Top
end Poincare4D.ActualFootAdjoiningRegion
