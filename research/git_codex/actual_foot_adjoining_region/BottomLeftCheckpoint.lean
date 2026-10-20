import WholeImageInFootChart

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

/-- First actual checkpoint: the entire whole image is precisely the inward
closed box in one genuine open chart around the complete bottom left foot. -/
theorem exists_left_adjoining_foot_chart
    (S : BottomSmoothRetainedHalfhandle R m C H)
    (hd0 : deriv (fun t => R.bottom_function (T.center t)) 0<0)
    (hd1 : 0<deriv (fun t => R.bottom_function (T.center t)) 1) :
    ∃ B : OpenFootPairChart S.chart (retainedSet R m) S.calibrated.base.radius 0,
      ∀ z∈B.chart.source, B.chart z∈range S.calibrated.map ↔
        0≤z.1.1 ∧ ‖z.1.2‖≤S.calibrated.base.radius ∧ (z.2:ℝ)≤1/2 := by
  obtain ⟨η,hη,hηsmall,hambient⟩ :=
    ActualWholeHalfhandleAmbientFeet.Bottom.exists_ambient_foot S hd0 hd1 0 (Or.inl rfl)
  obtain ⟨B,_⟩ := ActualOpenHalfhandleFootPairChart.Bottom.exists_open_foot_pair_chart
    S hd0 hd1 0 (Or.inl rfl)
  have hfoot (y : FootParameters S.calibrated.base.radius) :
      footAmbient 0 y∈S.chart.source :=
    S.whole_source ((⟨0,by constructor <;> norm_num⟩,y.1),y.2)
  obtain ⟨B',hband⟩ := exists_restricted_foot_pair B hfoot η hη
  refine ⟨B',?_⟩
  intro z hz
  simpa only [wholeBox,ite_true] using
    whole_image_iff_box S.calibrated.map S.whole_source S.restriction B' hfoot
      η hηsmall hband (fun t ht v s => (hambient t ht v s).2) (Or.inl rfl) z hz

end Bottom
end Poincare4D.ActualFootAdjoiningRegion
