import B2SOriginalModifiedCalibrationConsumer

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}

/-- The closure of the original strip's actual nonunit directional derivatives.
It is defined using the original field, not a new chart radius. -/
def originalStripUnitDefect (C : NativePair S) : Set (W U) :=
  closure {x | S.f x ∈ Icc C.a C.b ∧ dfV fiveModel S.f C.strip.V x ≠ -1}

variable [T2Space P]

theorem originalStripUnitDefect_subset_balls (C : NativePair S) :
    originalStripUnitDefect C ⊆ C.strip.closedSmallBalls := by
  apply closure_minimal _ C.strip.isClosed_closedSmallBalls
  intro _ hx
  by_contra h
  exact hx.2 (C.strip.unit _ hx.1 (fun p hp hm =>
    C.strip.notMem_closedSmallBalls_iff.mp h p hp
      (C.strip.smallBall_subset_closedSmallBall p hp hm)))

theorem originalStripUnitDefect_compact (C : NativePair S) :
    IsCompact (originalStripUnitDefect C) := by
  have hb : IsCompact C.strip.closedSmallBalls :=
    isCompact_iUnion fun z => C.strip.isCompact_closedSmallBall z.1 z.2
  exact hb.of_isClosed_subset isClosed_closure (originalStripUnitDefect_subset_balls C)

theorem originalStripUnitDefect_nativeInterior (C : NativePair S) :
    ∀ x ∈ originalStripUnitDefect C, nativeModel.IsInteriorPoint x := by
  intro x hx
  have hb := originalStripUnitDefect_subset_balls C hx
  rcases mem_iUnion.mp hb with ⟨p,hp⟩
  exact NormalChartInterior.morseNormalChart_ball_interior (C.strip.chart p.1 p.2)
    (C.strip.closedSmallBall_subset_image_ball p.1 p.2 hp)

omit [T2Space P] in
theorem originalStripUnitDefect_unit (C : NativePair S) {x : W U}
    (hx : S.f x ∈ Icc C.a C.b) (hn : x ∉ originalStripUnitDefect C) :
    dfV fiveModel S.f C.strip.V x = -1 := by
  by_contra h
  exact hn (subset_closure ⟨hx,h⟩)

omit [T2Space P] in
theorem originalSweep_nativeInterior (C : NativePair S) {d : ℝ} {E : Set (W U)}
    (hE : ∀ x ∈ E, nativeModel.IsInteriorPoint x) :
    ∀ x ∈ originalSweep C d E, nativeModel.IsInteriorPoint x := by
  rintro _ ⟨⟨t,y⟩,⟨_,hy⟩,rfl⟩
  exact (C.flow.flow_interior_iff y t).mpr (hE y hy)

omit [T2Space P] in
/-- Image of the actual time-product respects the two independent supports. -/
theorem originalSweep_union (C : NativePair S) (d : ℝ) (E F : Set (W U)) :
    originalSweep C d (E ∪ F) = originalSweep C d E ∪ originalSweep C d F := by
  apply Subset.antisymm
  · rintro _ ⟨⟨t,x⟩,⟨ht,hx | hx⟩,rfl⟩
    · exact Or.inl ⟨(t,x),⟨ht,hx⟩,rfl⟩
    · exact Or.inr ⟨(t,x),⟨ht,hx⟩,rfl⟩
  · exact union_subset (originalSweep_mono subset_union_left) (originalSweep_mono subset_union_right)

end Poincare4D.B2S
