import I5XCircleNearHomotopy
import I5XCollarAnchoredChart

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I5X

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- An open control of pointwise proximity giving free homotopies inside
the original frontier and band. The finite affine blends take place in
the interior carrier before applying the regular scalar retraction. -/
theorem frontier_circle_homotopy_control {X B : Set (W U)} (N : NeatFrontier U X) (hB : IsOpen B)
    (f : C(CollarCircle,frontier X)) (hf : ∀ t, (f t).val ∈ B ∩ interiorStratum U) :
    ∃ A : Set (W U × W U), IsOpen A ∧ (∀ x, (x,x) ∈ A) ∧
      ∀ g : C(CollarCircle,frontier X), (∀ t, ((f t).val,(g t).val) ∈ A) →
        ∃ H : f.Homotopy g, ∀ z, (H z).val ∈ B := by
  let v : C(frontier X,W U) := ⟨Subtype.val,continuous_subtype_val⟩
  let F := v.comp f
  let K := range F
  have hK : IsCompact K := isCompact_range F.continuous
  have hKF : K ⊆ frontier X := by rintro _ ⟨t,rfl⟩; exact (f t).property
  have hKB : K ⊆ B := by rintro _ ⟨t,rfl⟩; exact (hf t).1
  obtain ⟨O,hO,hKO,_,r,hFix,hRO,_⟩ := frontier_retract_around_marked_compact N hB hK hKF hKB
  have hlocal (t : CollarCircle) : ∃ W : I3Middle.ConvexWindow (W U) O, F t ∈ W.region := by
    have hI : nativeModel.IsInteriorPoint (F t) := by
      change (f t).val ∈ nativeModel.interior (W U)
      rw [← I3Middle.physical_interior_native]
      exact (hf t).2
    obtain ⟨chart,hsource,_,_,_⟩ := DifferentialGeometry.Topology.Manifold.exists_interior_coordinates hI
    exact I3Middle.convex_window_from_chart chart.toOpenPartialHomeomorph hO
      (hKO (mem_range_self t)) hsource
  obtain ⟨A,hA,hAd,hH⟩ := compact_source_homotopy_control
    (L := F) (G := O) (fun t => hKO (mem_range_self t)) hlocal
  refine ⟨A,hA,hAd,?_⟩
  intro g hg
  obtain ⟨T,hT⟩ := hH (v.comp g) hg
  let J (z : unitInterval × CollarCircle) : O := ⟨T z,hT z⟩
  refine ⟨{
    toFun := r ∘ J
    continuous_toFun := r.continuous.comp (T.continuous.subtype_mk _)
    map_zero_left := fun q => ?_
    map_one_left := fun q => ?_ },fun z => hRO (J z)⟩
  · apply Subtype.ext
    have hEq : (J (0,q)).val = (f q).val := T.apply_zero q
    exact (hFix _ (hEq ▸ (f q).property)).trans hEq
  · apply Subtype.ext
    have hEq : (J (1,q)).val = (g q).val := T.apply_one q
    exact (hFix _ (hEq ▸ (g q).property)).trans hEq

end Poincare4D.H1.Handle.I5X
