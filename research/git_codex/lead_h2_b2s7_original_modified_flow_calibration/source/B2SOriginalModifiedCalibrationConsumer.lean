import B2SOriginalModifiedElapsedTime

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

/-- If the actual swept support clears the original prescribed
neighborhood, preserve its entire old height germ and the marked base.
No invariance of a smaller marked side under the flow is used. -/
theorem marked_calibration_of_sweep_in_room (hfield : T.cancellationField = A.field)
    (hclear : A.calibrationSweep ⊆ originalCancellationRoom D) :
    InteriorSupport Z D A.calibrationSweep ∧
    EqOn (NativeRelativeCancelTransit.calibrated T) D.base D.N ∧
    ∃ M : Set (W U), IsOpen M ∧ closure D.N ⊆ M ∧
      ∀ x ∈ M, (NativeRelativeCancelTransit.calibrated T =ᶠ[𝓝 x] S.f) ∧
        (∀ᶠ y in 𝓝 x, T.cancellationField y = C.strip.V y) := by
  have hmark : closure D.N ⊆ A.calibrationSweepᶜ := fun x hx h =>
    (hclear h).2 hx
  have hfix := A.calibrated_eq_old_off_calibrationSweep T hfield
  have hopen : IsOpen A.calibrationSweepᶜ := A.calibrationSweep_compact.isClosed.isOpen_compl
  refine ⟨⟨A.calibrationSweep_compact,fun x hx => ⟨(hclear hx).1,
    fun hm => (hclear hx).2 (subset_closure hm)⟩⟩,?_,A.calibrationSweepᶜ,hopen,hmark,?_⟩
  · intro x hx
    exact (hfix (hmark (subset_closure hx))).trans (S.fixed hx)
  · intro x hx
    refine ⟨eventuallyEq_of_mem (hopen.mem_nhds hx) hfix,?_⟩
    filter_upwards [hopen.mem_nhds hx] with y hy
    rw [hfield]
    exact A.agreement y (fun h => hy (A.changeSupport_subset_calibrationSweep h))

omit [T2Space P] in
/-- The earlier original finite sweep room suffices when it contains
both actual pieces, including the fixed old closed chart balls. -/
theorem calibrationSweep_in_marked_room {X : OneCrossing C}
    (R : OriginalSweptRoom X (C.b-C.a)) (hbad : A.sweptBad ⊆ closure R.O) :
    A.calibrationSweep ⊆ originalCancellationRoom D ∧
    ∀ x ∈ A.calibrationSweep, nativeModel.IsInteriorPoint x := by
  have he : A.calibrationSweep ⊆ originalSweep C (C.b-C.a) (closure R.O) :=
    originalSweep_mono hbad
  exact ⟨he.trans R.sweep_in,fun x hx => R.sweep_interior x (he hx)⟩

end OriginalSupportedAscentField

/-- Compose the original crossing producer with the calibration on its
own flow and actual swept set. All physical marks from the original
transit remain part of this output. -/
theorem exists_original_modified_native_transit_with_calibration (X : OneCrossing C)
    (hK : IsCompact K) (hKΓ : closure (range X.gamma) ⊆ interior K)
    (hRoom : K ⊆ originalCancellationRoom D)
    (hLyapunov : ∀ O : Set (W U), IsOpen O → closure (range X.gamma) ⊆ O →
      ∃ L : W U → ℝ, ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ L ∧
        originalLyapunovBad C K L ⊆ O ∧
        ∀ x ∈ originalLyapunovBad C K L, mfderiv fiveModel 𝓘(ℝ,ℝ) L x ≠ 0) :
    ∃ (O : Set (W U)) (L : W U → ℝ) (A : OriginalSupportedAscentField C K O L)
      (c : SourceData fiveModel S.f C.a C.b) (T : Transit c),
      IsOpen O ∧ closure (range X.gamma) ⊆ O ∧ O ⊆ K ∧
      O ⊆ originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b ∧ OriginalNoReturn C K O ∧
      T.cancellationField = A.field ∧
      ContMDiff (𝓘(ℝ,ℝ).prod nativeModel) nativeModel ∞
        (fun q : ℝ × W U => T.cancellationFlow q.1 q.2) ∧
      (∀ x t, (T.cancellationFlow t x ∈ range (bottom (U : Set P)) ↔ x ∈ range (bottom (U : Set P))) ∧
        (T.cancellationFlow t x ∈ range (top (U : Set P)) ↔ x ∈ range (top (U : Set P)))) ∧
      IsCompact A.calibrationSweep ∧
      EqOn (NativeRelativeCancelTransit.calibrated T) S.f A.calibrationSweepᶜ ∧
      ∀ x ∉ A.calibrationSweep, T.τ₀ x = S.f x - C.a ∧ T.τ₁ x = C.b - S.f x := by
  obtain ⟨O,L,A,c,T,hO,hΓO,hOK,hOs,hnr,hfield,hsmooth,hends⟩ :=
    exists_original_modified_native_transit X hK hKΓ hRoom hLyapunov
  exact ⟨O,L,A,c,T,hO,hΓO,hOK,hOs,hnr,hfield,hsmooth,hends,
    A.calibrationSweep_compact,A.calibrated_eq_old_off_calibrationSweep T hfield,
    fun x hx => A.chosen_times_off_calibrationSweep T hfield hx⟩

end Poincare4D.B2S
