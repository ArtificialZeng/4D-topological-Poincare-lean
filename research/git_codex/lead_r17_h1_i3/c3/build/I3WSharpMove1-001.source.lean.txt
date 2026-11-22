import I3WOuterSide
import I3UHalfSurvivors

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Filter Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V I3DiskSource I3AttachingCircle I5X

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Opposite-side predicate, sharp Move 1 isolation, and boundary mark survival -/

def oppSide (Y : Set (W U)) (mode : Mode) : Set (W U) :=
  match mode with
  | .subtract => Yᶜ
  | .attach => interior Y

theorem isOpen_oppSide {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    IsOpen (oppSide Y mode) := by
  cases mode
  · exact isOpen_interior
  · exact (neat_isClosed NY).isOpen_compl

theorem oppSide_disjoint_frontier {Y : Set (W U)} (NY : NeatFrontier U Y) (mode : Mode) :
    Disjoint (oppSide Y mode) (frontier Y) := by
  cases mode
  · exact disjoint_left.mpr fun _ hx hf => hf.2 hx
  · exact disjoint_left.mpr fun _ hx hf => hx ((neat_isClosed NY).frontier_subset hf)

theorem oppSide_mono_of_nested {X Y : Set (W U)} {mode : Mode} (h : Nested mode X Y) :
    oppSide X mode ⊆ oppSide Y mode := by
  cases mode
  · exact interior_mono h
  · exact compl_subset_compl.mpr h

theorem core_done_in_oppSide {X : Set (W U)} {N : NeatFrontier U X} {mode : Mode}
    {k : ℕ} {S : Fin k → HandleSiteR2 X N mode} {O : Set (W U)}
    (r : HandleResultR2 X N mode S O) (i : Fin k) :
    (S i).disk ⊆ oppSide r.tail mode := by
  cases mode
  · exact r.core_done i
  · exact disjoint_left.mp (r.core_done i)

theorem isolated_half_exchange_R3_sharp {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry) (hB : IsOpen B) :
    ∃ (M : HalfExchange B N) (W_car : Set (Disk 2)),
      M.side = (S.geometry.presentation.mark C.i).side ∧
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
      closure M.window ⊆ B ∧
      (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window)) ∧
      Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window) ∧
      Disjoint ((S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
        (closure M.window) ∧
      IsOpen W_car ∧ C.carrier ⊆ W_car ∧
      (∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (S.geometry.disk C.i).read z ∈ oppSide X M.mode) ∧
      Disjoint ((S.geometry.disk C.i).read '' (cutDisk \ W_car)) (closure M.window) := by
  obtain ⟨M, hSide, hFlat, hClB, hOther, hLower, hRest⟩ := isolated_half_exchange_R3 S C hB
  obtain ⟨W_car, hWOpen, hCarrW, hOpp⟩ := boundaryCutR2_outer_opposite_side C M hFlat
  let f := (S.geometry.disk C.i).read
  have hFarComp : IsCompact (f '' (cutDisk \ W_car)) :=
    ((isCompact_closedBall (0 : Disk 2) 1).diff hWOpen).image_of_continuousOn
      ((S.geometry.disk C.i).smooth.continuousOn.mono sdiff_subset)
  have hEdgeInC : range C.edge ⊆ C.carrier := by
    obtain ⟨F, hFC, _, hFD, _, _⟩ := boundaryCutR2_schoenflies C
    exact fun z hz => hFD ▸ image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inl hz)
  have hDisjFar : Disjoint M.site.disk (f '' (cutDisk \ W_car)) := by
    rw [disjoint_left]
    rintro x hx ⟨z, ⟨hzD, hzNotW⟩, rfl⟩
    obtain ⟨t, ht, hEq⟩ := hFlat ▸ hx
    have hzE : z = C.edge ⟨t, ht⟩ := (S.geometry.disk C.i).injOn hzD
      (sphere_subset_closedBall (C.edge_on_circle ⟨t, ht⟩)) (hEq.symm.trans (C.edge_read ⟨t, ht⟩).symm)
    exact hzNotW (hCarrW (hEdgeInC (hzE ▸ mem_range_self _)))
  have hMDiskComp : IsCompact M.site.disk := by
    rw [hFlat]; exact isCompact_Icc.image (S.geometry.boundary C.i).upper_smooth.continuous
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O, hO, hDO, hOK, _⟩ := exists_open_between_and_isCompact_closure hMDiskComp
    (M.open_window.sdiff hFarComp.isClosed)
    (fun x hx => ⟨M.disk_in hx, fun hf => disjoint_left.mp hDisjFar hx hf⟩)
  let M' : HalfExchange B N :=
    { M with window := O, open_window := hO, disk_in := hDO
             band_in := subset_closure.trans (hOK.trans (sdiff_subset.trans M.band_in)) }
  have hClSub : closure M'.window ⊆ closure M.window := hOK.trans (sdiff_subset.trans subset_closure)
  refine ⟨M', W_car, hSide, hFlat, hClSub.trans hClB,
    fun j hj => (hOther j hj).mono_right hClSub, hLower.mono_right hClSub, hRest.mono_right hClSub,
    hWOpen, hCarrW, fun z hz => ?_, disjoint_left.mpr fun _ hx ho => (hOK ho).2 hx⟩
  cases hm : M.mode
  · exact (hOpp z hz).2 hm
  · exact (hOpp z hz).1 hm

private theorem deriv_ne_zero_iff_fderiv' {g : ℝ → ℝ} {t : ℝ} :
    deriv g t ≠ 0 ↔ fderiv ℝ g t ≠ 0 := by
  constructor
  · intro hn he; exact hn (by rw [deriv, he]; simp)
  · intro hn he; apply hn; apply ContinuousLinearMap.ext; intro v
    calc fderiv ℝ g t v = fderiv ℝ g t (v • (1 : ℝ)) := by simp
      _ = v • deriv g t := map_smul _ _ _
      _ = 0 := by rw [he, smul_zero]

/-- After Move 1 with sharp isolation, `f = (E.disk C.i).read` already carries an
exact `ExchangeBoundaryMark` for `r.neat` on `cutCircle`. -/
def half_result_boundary_mark {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (W_car : Set (Disk 2)) (hFlat : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d)
    (hLower : Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window))
    (hOpp : ∀ z ∈ (W_car ∩ cutDisk) \ C.carrier, (E.disk C.i).read z ∈ oppSide X M.mode)
    (hFar : Disjoint ((E.disk C.i).read '' (cutDisk \ W_car)) (closure M.window))
    (r : M.Result) :
    ExchangeBoundaryMark r.neat (E.presentation.mark C.i).side (E.disk C.i).read where
  lower_strict t :=
    (strict_level_eq_off_exchange_closure N r.neat r.outside
      (fun ho => disjoint_left.mp hLower (mem_range_self t) ho)).mp ((E.boundary C.i).lower_strict t)
  upper := (E.boundary C.i).upper
  upper_smooth := (E.boundary C.i).upper_smooth
  upper_inj := (E.boundary C.i).upper_inj
  upper_rank := (E.boundary C.i).upper_rank
  upper_side := (E.boundary C.i).upper_side
  upper_exact := (E.boundary C.i).upper_exact
  upper_regular := by
    intro t ht hl
    let f := (E.disk C.i).read
    let D := E.boundary C.i
    obtain ⟨u, hu⟩ := longitude_surjective (⟨t, ht⟩ : unitInterval)
    let z : Disk 2 := Complex.orthonormalBasisOneI.repr (upperSemicircle u).val
    have hzS : z ∈ cutCircle := by
      rw [mem_sphere_zero_iff_norm, Complex.orthonormalBasisOneI.repr.norm_map]; exact I3Collar.upper_diskRadius u
    have hfz : f z = D.upper t := (D.upper_exact u).trans (congrArg (fun v : unitInterval => D.upper v.val) hu)
    have hFrR : D.upper t ∈ frontier r.tail := by rwa [neat_frontier_eq r.neat]
    have hNoWin : D.upper t ∉ closure M.window := by
      intro hWin
      have hzW : z ∈ W_car := by
        by_contra hNotW
        exact disjoint_left.mp hFar ⟨z, ⟨sphere_subset_closedBall hzS, hNotW⟩, hfz⟩ hWin
      by_cases hzC : z ∈ C.carrier
      · obtain ⟨_, _, _, _, hTrace⟩ := C.other_side
        obtain ⟨v, hv⟩ := (hTrace ▸ (show z ∈ C.carrier ∩ cutCircle from ⟨hzC, hzS⟩) : z ∈ range C.edge)
        have hMD : D.upper t ∈ M.site.disk := by
          rw [hFlat]; exact ⟨v.val, v.property, (C.edge_read v).symm.trans (hv.symm ▸ hfz)⟩
        exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode) (core_done_in_oppSide r 0 hMD) hFrR
      · exact disjoint_left.mp (oppSide_disjoint_frontier r.neat M.mode)
          (oppSide_mono_of_nested r.nested (hfz ▸ hOpp z ⟨⟨hzW, sphere_subset_closedBall hzS⟩, hzC⟩)) hFrR
    have hFrX : D.upper t ∈ frontier X := (frontier_eq_off_exchange_closure r.outside _ hNoWin).mpr hFrR
    exact deriv_ne_zero_iff_fderiv'.mpr (scalar_regularity_off_exchange r.outside
      (D.upper_smooth.mdifferentiableAt (by simp)) hFrX hNoWin
      (deriv_ne_zero_iff_fderiv'.mp (D.upper_regular t ht
        (by simpa only [neat_frontier_eq N, mem_ofPred_eq] using hFrX))))

end Poincare4D.H1.Handle.I3W
