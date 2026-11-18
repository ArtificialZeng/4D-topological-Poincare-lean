import B2SOriginalModifiedSweep

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}

namespace OriginalSupportedAscentField
variable (A : OriginalSupportedAscentField C K O L)
  {c : SourceData fiveModel S.f C.a C.b} (T : Transit c)

/-- For the existing transit, the chosen times are literally the old lower
and upper height differences off the actual bounded signed sweep. -/
theorem chosen_times_off_calibrationSweep (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∉ A.calibrationSweep) :
    T.τ₀ x = S.f x - C.a ∧ T.τ₁ x = C.b - S.f x := by
  by_cases hs : S.f x ∈ Icc C.a C.b
  · have hunit (y : W U) (hy : S.f y ∈ Icc C.a C.b) (hav : y ∉ A.sweptBad) :
        dfV fiveModel S.f T.cancellationField y = -1 := by
      rw [hfield]
      exact A.sweptBad_exterior_unit hy hav
    exact NativeAvoidingTransit.chosen_times_of_finite_avoidance T A.sweptBad hunit hs
      (fun _ ht => (A.cancellationFlow_eq_original_off_calibrationSweep T hfield hx ht).2)
  · simp only [Transit.τ₀,Transit.τ₁,dite_eq_right hs, and_self]

/-- Lean's existing calibrated function equals the original height on the
open complement of the compact swept region. -/
theorem calibrated_eq_old_off_calibrationSweep (hfield : T.cancellationField = A.field) :
    EqOn (NativeRelativeCancelTransit.calibrated T) S.f A.calibrationSweepᶜ := by
  intro x hx
  by_cases hs : S.f x ∈ Ioo C.a C.b
  · obtain ⟨h₀,h₁⟩ := A.chosen_times_off_calibrationSweep T hfield hx
    exact NativeRelativeCancelTransit.calibrated_eq_of_times T hs h₀ h₁
  · exact NativeRelativeCancelTransit.calibrated_of_notMem T hs

/-- The smooth germ, actual height differential, and original strip-field
directional derivative agree on the exact same open exterior. -/
theorem calibrated_original_germ_off_calibrationSweep (hfield : T.cancellationField = A.field)
    {x : W U} (hx : x ∉ A.calibrationSweep) :
    (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
    mfderiv fiveModel 𝓘(ℝ,ℝ) (NativeRelativeCancelTransit.calibrated T) x =
      mfderiv fiveModel 𝓘(ℝ,ℝ) S.f x ∧
    dfV fiveModel (NativeRelativeCancelTransit.calibrated T) T.cancellationField x =
      dfV fiveModel S.f C.strip.V x := by
  have hopen : IsOpen A.calibrationSweepᶜ := A.calibrationSweep_compact.isClosed.isOpen_compl
  have he := eventuallyEq_of_mem (hopen.mem_nhds hx) (A.calibrated_eq_old_off_calibrationSweep T hfield)
  have hd := he.mfderiv_eq (I := fiveModel) (I' := 𝓘(ℝ,ℝ))
  refine ⟨he,hd,?_⟩
  have hv := A.agreement x (fun hm => hx (A.changeSupport_subset_calibrationSweep hm))
  unfold dfV
  rw [hd,hfield,hv,he.eq_of_nhds]
  rfl

end OriginalSupportedAscentField
end Poincare4D.B2S
