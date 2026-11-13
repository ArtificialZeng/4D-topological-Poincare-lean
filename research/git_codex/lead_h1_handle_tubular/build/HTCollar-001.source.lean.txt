import HTMain

/-! Restrict the supplied collars to one actual core and a smaller support.
No new flow, normal frame, or tube is asserted. -/
noncomputable section
set_option autoImplicit false
open Set Function Topology TopologicalSpace Metric
open scoped Manifold ContDiff ContinuousMap
namespace Poincare4D.H1.Handle
open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] {U : Opens P}
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- The actual given three flows work on a smaller singleton collar domain.
The compact closure is inherited from `C.G`, without assuming local compactness. -/
def ht_localizeCollar {X : Set (W U)} {N : NeatFrontier U X} {j : ℕ}
    {S : Fin j → HandleSiteR2 X N .attach} {O : Set (W U)}
    (C : CollarData X N S O) (i : Fin j) (V : Set (W U))
    (hV : IsOpen V) (hSV : (S i).disk ⊆ V) :
    CollarData X N (fun _ : Fin 1 => S i) V where
  G := C.G ∩ V
  isOpen := C.isOpen.inter hV
  compact_closure := C.compact_closure.of_isClosed_subset isClosed_closure
    (closure_mono inter_subset_left)
  cores _ _ hx := ⟨C.cores i hx, hSV hx⟩
  sub := inter_subset_right
  ε := C.ε
  ε_pos := C.ε_pos
  fflow := C.fflow
  fflow_smooth := C.fflow_smooth.mono (by
    intro q hq
    exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)
  fflow_zero w hw := C.fflow_zero w hw.1
  fflow_level w hw := C.fflow_level w hw.1
  fflow_strata w hw := C.fflow_strata w hw.1
  bflow := C.bflow
  bflow_smooth := C.bflow_smooth.mono (by
    intro q hq
    exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)
  bflow_zero := C.bflow_zero
  bflow_level p hp := C.bflow_level p hp.1
  bflow_off p hp := C.bflow_off p hp.1
  bflow_inj := C.bflow_inj.mono (by
    intro q hq
    exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)
  tflow := C.tflow
  tflow_smooth := C.tflow_smooth.mono (by
    intro q hq
    exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)
  tflow_zero := C.tflow_zero
  tflow_level p hp := C.tflow_level p hp.1
  tflow_off p hp := C.tflow_off p hp.1
  tflow_inj := C.tflow_inj.mono (by
    intro q hq
    exact ⟨⟨hq.1.1.1, hq.1.2⟩, hq.2⟩)

variable (U) in
/-- Precise OPEN geometric residual: one disk, one given collar, one open
support. This still includes all three placements and smooth boundary inverse. -/
def ht_oneCoreTubularTarget : Prop :=
  ∀ (X : Set (W U)) (N : NeatFrontier U X) (S : HandleSiteR2 X N .attach)
    (V : Set (W U)), CollarData X N (fun _ : Fin 1 => S) V →
      Nonempty (HTLocalTube S V)

theorem ht_singleSiteTubularTarget_of_oneCore
    (h : ht_oneCoreTubularTarget U) : ht_singleSiteTubularTarget U := by
  intro X N j S O C i V hV hSV _hVG
  exact h X N (S i) V (ht_localizeCollar C i V hV hSV)

/-- Exact frozen conclusion with ONLY the stated one-core geometric supplier
unresolved; finite separation and localization of all collar fields are proved. -/
theorem handleTubularTarget_of_oneCore (h : ht_oneCoreTubularTarget U) :
    handleTubularTarget U :=
  handleTubularTarget_holds (ht_singleSiteTubularTarget_of_oneCore h)

end Poincare4D.H1.Handle
