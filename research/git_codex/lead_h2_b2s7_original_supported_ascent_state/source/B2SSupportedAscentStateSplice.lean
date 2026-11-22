import B2SSupportedAscentHeightCore

noncomputable section
set_option backward.isDefEq.respectTransparency false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.B2S

open ProperCobordism Section10Skeleton NativeComparisonTransport ProperMorseHandleCharts
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.GradientLikeStrip
open NativeRelativeCriticalSwap NativeCancelTimeCalculus NativeRelativeCancelTransit

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private local instance fiveIsManifold : IsManifold fiveModel ∞ (W U) := by
  change IsManifold (nativeModel.transContinuousLinearEquiv fiveCoordinates) ∞ _
  infer_instance

variable {Z : RelTriad U} {D : BoundaryData Z} {S : MorseState D}
  {C : NativePair S} {K O : Set (W U)} {L : W U → ℝ}
  {c : SourceData fiveModel S.f C.a C.b}

/-- The original state actually built from the supported ascent field
and its own calibrated transit. -/
structure OriginalSupportedAscentCancellation
    (A : OriginalSupportedAscentField C K O L) (T : Transit c) where
  state : MorseState D
  changeSupport : Set (W U)
  support : InteriorSupport Z D changeSupport
  change_in_room : changeSupport ⊆ originalCancellationRoom D
  height : state.f = calibrated T
  crit : Crit state = Crit S \ {C.p,C.q}
  index : ∀ x ∈ Crit state, Index state x = Index S x
  exterior_germs : ∀ x ∉ changeSupport,
    state.f =ᶠ[𝓝 x] S.f ∧ ∀ᶠ y in 𝓝 x, state.V y = S.V y
  ascent_germ : ∀ x ∈ originalCalibratedHeightSupport T,
    ∀ᶠ y in 𝓝 x, state.V y = A.field y

namespace OriginalSupportedAscentCancellation

variable {A : OriginalSupportedAscentField C K O L} {T : Transit c}
  (Q : OriginalSupportedAscentCancellation A T)

omit [T2Space P] in
theorem changes : Changes S Q.state :=
  ⟨Q.changeSupport,Q.support,fun _ hx => (Q.exterior_germs _ hx).1.eq_of_nhds,
    fun x hx => (Q.exterior_germs x hx).2.self_of_nhds⟩

omit [T2Space P] in
theorem protected_collar {x : W U} (hx : x ∈ closure D.N) :
    Q.state.f =ᶠ[𝓝 x] S.f ∧ ∀ᶠ y in 𝓝 x, Q.state.V y = S.V y :=
  Q.exterior_germs x (fun hs => (Q.change_in_room hs).2 hx)

include Q in
omit [T2Space P] in
theorem pairRemoval : PairRemoval C := ⟨Q.state,Q.changes,Q.crit,Q.index⟩

end OriginalSupportedAscentCancellation

/-- The same original state is changed only on a compact splice support.
The room and old chart clearance are needed solely for the actual
calibrated height support, not the whole old defect sweep. -/
theorem exists_originalSupportedAscentCancellation (X : OneCrossing C)
    (A : OriginalSupportedAscentField C K O L) (T : Transit c)
    (hfield : T.cancellationField = A.field)
    (hroom : originalCalibratedHeightSupport T ⊆ originalCancellationRoom D)
    (hfoot : Disjoint (originalCalibratedHeightSupport T)
      (originalStateChartFootprint S (Crit S \ {C.p,C.q}))) :
    Nonempty (OriginalSupportedAscentCancellation A T) := by
  let E := originalCalibratedHeightSupport T
  let F := originalStateChartFootprint S (Crit S \ {C.p,C.q})
  let G := (originalCancellationRoom D ∩ S.f ⁻¹' Ioo C.a C.b) \ F
  have hEc : IsCompact E := originalCalibratedHeightSupport_compact A T hfield
  have hf : EqOn (calibrated T) S.f Eᶜ := original_calibrated_eq_off_heightSupport T
  have hG : IsOpen G := ((isOpen_interior.sdiff isClosed_closure).inter
    (isOpen_Ioo.preimage S.smooth.continuous)).sdiff (originalStateChartFootprint_compact S _).isClosed
  have hEG : E ⊆ G := fun x hx =>
    ⟨⟨hroom hx,originalCalibratedHeightSupport_in_open_strip A T hfield hx⟩,
      fun h => Set.disjoint_left.mp hfoot hx h⟩
  have hsafe : G ⊆ originalCancellationRoom D := fun _ hx => hx.1.1
  obtain ⟨J⟩ := exists_originalFieldSplice hEc hG hEG
  have hcrit : originalHeightCrit (Z := Z) (calibrated T) = Crit S \ {C.p,C.q} :=
    original_calibrated_critical_set T X
  have hsurv : originalHeightCrit (Z := Z) (calibrated T) ⊆ Crit S := by
    rw [hcrit]
    exact sdiff_subset
  have hJ : Disjoint J.changeSupport (originalStateChartFootprint S (originalHeightCrit (Z := Z) (calibrated T))) := by
    rw [hcrit]
    exact Set.disjoint_left.mpr fun _ hx => (J.support_in hx).2
  have hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ (calibrated T) :=
    (ContinuousLinearEquiv.contMDiff_transContinuousLinearEquiv_left
      (I := nativeModel) fiveCoordinates).mp (calibrated_contMDiff T)
  have hdesc (x : W U) (hx : x ∈ G) : dfV fiveModel (calibrated T) A.field x < 0 := by
    rw [← hfield]
    exact original_calibrated_transit_negative T hx.1.2
  let S' := originalCalibratedStateSplice J hEc.isClosed hf hsafe hg
    (original_calibrated_range T) A.smooth hdesc hsurv hJ
  have hagree (x : W U) (hx : x ∉ J.changeSupport) : calibrated T =ᶠ[𝓝 x] S.f :=
    eventuallyEq_of_mem (hEc.isClosed.isOpen_compl.mem_nhds
      (fun he => hx (J.core_in_support he))) hf
  have hi (x : W U) (hx : x ∈ Crit S') : Index S' x = Index S x :=
    MonotoneShift.morseIndex_congr_nhds (I := nativeModel)
      (hagree x (originalHeight_survivor_notMem_splice J hsurv hJ hx))
  exact ⟨{
    state := S'
    changeSupport := J.changeSupport
    support := J.relative_support hsafe
    change_in_room := J.support_in.trans hsafe
    height := rfl
    crit := hcrit
    index := hi
    exterior_germs := fun x hx => ⟨hagree x hx,J.outer_germ S.V A.field hx⟩
    ascent_germ := fun _ hx => J.inner_germ S.V A.field hx }⟩

end Poincare4D.B2S
