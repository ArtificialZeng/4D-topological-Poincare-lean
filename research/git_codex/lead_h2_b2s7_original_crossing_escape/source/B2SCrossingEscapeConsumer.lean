import B2SCrossingNoReturn

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical
namespace Poincare4D.B2S
open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open DifferentialGeometry.Topology.Morse.CellAttachment
open NativeRelativeCriticalSwap
variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D} {C : NativePair S}

/-- The closed original crossing is the entire two-sided trapped set. -/
theorem original_trapped_iff_closedOrbit (X : OneCrossing C) (x : W U) :
    (∀ t : ℝ, S.f (C.flow.flow t x) ∈ Icc C.a C.b) ↔ x ∈ closure (range X.gamma) := by
  constructor
  · intro htrap
    by_contra hx
    rcases originalCrossingEscape_holds X x
      (by simpa only [C.flow.initial] using htrap 0) hx with ⟨t, _, ht⟩ | ⟨t, _, ht⟩
    · exact ht.not_ge (htrap t).1
    · exact ht.not_ge (htrap t).2
  · intro hx t
    have h : C.flow.flow t x ∈ closure (range X.gamma) := by
      rw [← crossing_flow_image_closure X t]
      exact mem_image_of_mem _ hx
    exact Ioo_subset_Icc_self (original_closedOrbit_strictBand X h)

/-- Two actual open neighborhoods with compact closures and nested
containment within the prescribed room and original open band. -/
theorem original_compact_noReturn_neighborhoods (X : OneCrossing C)
    {O : Set (W U)} (hO : IsOpen O) (hΓO : closure (range X.gamma) ⊆ O) :
    ∃ A V : Set (W U), IsOpen A ∧ IsOpen V ∧ closure (range X.gamma) ⊆ V ∧
      IsCompact (closure A) ∧ IsCompact (closure V) ∧
      closure V ⊆ A ∧ closure A ⊆ O ∩ S.f ⁻¹' Ioo C.a C.b ∧
      OriginalNoReturn C A V := by
  let G := O ∩ S.f ⁻¹' Ioo C.a C.b
  have hG : IsOpen G := hO.inter (isOpen_Ioo.preimage S.smooth.continuous)
  have hΓG : closure (range X.gamma) ⊆ G := fun _ hx =>
    ⟨hΓO hx, original_closedOrbit_strictBand X hx⟩
  let : LocallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) :=
    nativeModel.locallyCompactSpace
  let : LocallyCompactSpace (W U) :=
    ChartedSpace.locallyCompactSpace (ModelProd Euclidean4 (EuclideanHalfSpace 1)) (W U)
  obtain ⟨A, hA, hΓA, hclA, hcompA⟩ :=
    exists_open_between_and_isCompact_closure (crossing_closure_compact X) hG hΓG
  obtain ⟨V, hV, hΓV, hcompV, hclV, hnr⟩ := originalCrossingNoReturn_holds X hA hΓA
  have hAb : A ⊆ S.f ⁻¹' Icc C.a C.b := fun _ hx =>
    Ioo_subset_Icc_self (hclA (subset_closure hx)).2
  rw [inter_eq_left.mpr hAb] at hnr hclV
  exact ⟨A, V, hA, hV, hΓV, hcompA, hcompV, hclV, hclA, hnr⟩

theorem original_noReturn_safeRoom (X : OneCrossing C)
    (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N) :
    OriginalCrossingNoReturn X (interior Z.carrier \ closure D.N) :=
  originalCrossingNoReturn_holds X (isOpen_interior.sdiff isClosed_closure) hclear

/-- Apply escape and no-return to the very flow and crossing supplied by
the accepted original two-chart localization. -/
theorem localized_original_escape_noReturn (X : OneCrossing C)
    {O : Set (W U)} (hO : IsOpen O) (hΓO : closure (range X.gamma) ⊆ O)
    (hclear : closure (range X.gamma) ⊆ interior Z.carrier \ closure D.N)
    {bp bq : ℝ} (hbp : 0 < bp) (hbq : 0 < bq) :
    let hp : C.p ∈ ({C.p,C.q} : Finset (W U)) := by simp
    let hq : C.q ∈ ({C.p,C.q} : Finset (W U)) := by simp
    ∃ (rp rq : ℝ) (hrp : 0 < rp) (hrq : 0 < rq)
      (hrp₀ : rp ≤ (C.strip.chart C.p hp).r₀) (hrq₀ : rq ≤ (C.strip.chart C.q hq).r₀),
      let E := shrink₂ (D := C.strip) (original_height_smooth_five S) hp hq C.distinct.symm
        hrp hrp₀ hrq hrq₀
      ∃ (F : RelativeGradientFlow E) (X' : OneCrossing (localizedPair C E F)),
        rp < bp ∧ rq < bq ∧ E.closedSmallBall C.p hp ⊆ O ∧ E.closedSmallBall C.q hq ⊆ O ∧
        range X'.gamma = range X.gamma ∧ X'.gamma 0 = X.gamma 0 ∧
        OriginalCrossingEscape X' ∧
        ∃ R : OriginalSweptRoom X' (C.b - C.a), OriginalCrossingNoReturn X' R.O := by
  obtain ⟨rp, rq, hrp, hrq, hrp₀, hrq₀, F, X', hpb, hqb, _, _, _,
    hpO, hqO, _, _, _, hrange, hz, _, _, ⟨R⟩⟩ :=
    originalTwoChartLocalization_holds X hO hΓO hclear hbp hbq
  exact ⟨rp, rq, hrp, hrq, hrp₀, hrq₀, F, X', hpb, hqb, hpO, hqO, hrange, hz,
    originalCrossingEscape_holds X', R, originalCrossingNoReturn_holds X' R.open_O R.orbit_in⟩

end Poincare4D.B2S
