import I3UHalfSurvivors

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C
open I3A (interiorStratum_disjoint_side)

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-- Any compact subarc away from the tips of the curved edge can stay
fixed on the new frontier throughout the first half move. -/
theorem isolated_half_exchange_retains_curved_subarc {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (hB : IsOpen B)
    (J : Set unitInterval) (hJ : IsCompact J) (hTips : ∀ t ∈ J, t ≠ 0 ∧ t ≠ 1) :
    ∃ M : HalfExchange B N,
      M.side = (E.presentation.mark C.i).side ∧
      M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d ∧
      (∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window)) ∧
      Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window) ∧
      ∀ r : M.Result, ∀ t ∈ J, (E.disk C.i).read (C.curved t) ∈ frontier r.tail := by
  obtain ⟨M,hSide,hSite,hOthers,hLower⟩ := isolated_half_exchange C hB
  let f := (E.disk C.i).read
  let K := (f ∘ C.curved) '' J
  have hK : IsCompact K := hJ.image ((E.disk C.i).smooth.continuousOn.comp_continuous
    C.curved.continuous (fun t => (C.curved_level t).1))
  have hDisk : IsCompact M.site.disk := by
    rw [hSite]
    exact isCompact_Icc.image (E.boundary C.i).upper_smooth.continuous
  have hKInt : K ⊆ interiorStratum U := by
    rintro _ ⟨t,ht,rfl⟩
    exact (E.inV C.i ((E.disk C.i).moving (C.curved_inside t
      (hTips t ht).1 (hTips t ht).2))).2
  have hDis : Disjoint M.site.disk K := by
    rw [disjoint_left]
    intro x hx hxK
    obtain ⟨t,ht,rfl⟩ := hSite ▸ hx
    exact disjoint_left.mp (interiorStratum_disjoint_side _) (hKInt hxK)
      ((E.boundary C.i).upper_side (C.interval ht))
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O,hO,hDO,hOK,_⟩ := exists_open_between_and_isCompact_closure hDisk
    (M.open_window.sdiff hK.isClosed) (fun _ hx => ⟨M.disk_in hx,fun hk => disjoint_left.mp hDis hx hk⟩)
  let M' : HalfExchange B N := { M with
    window := O
    open_window := hO
    disk_in := hDO
    band_in := subset_closure.trans (hOK.trans (sdiff_subset.trans M.band_in)) }
  have hSub : closure M'.window ⊆ closure M.window := hOK.trans (sdiff_subset.trans subset_closure)
  refine ⟨M',hSide,hSite,fun j hj => (hOthers j hj).mono_right hSub,hLower.mono_right hSub,?_⟩
  intro r t ht
  have hNo : f (C.curved t) ∉ closure M'.window :=
    fun h => (hOK h).2 (mem_image_of_mem _ ht)
  apply (frontier_eq_off_exchange_closure r.outside _ hNo).mp
  rw [neat_frontier_eq N]
  exact (C.curved_level t).2

end Poincare4D.H1.Handle.I3U
