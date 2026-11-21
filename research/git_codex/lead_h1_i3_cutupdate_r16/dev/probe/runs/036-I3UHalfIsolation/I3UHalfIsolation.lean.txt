import I3UInteriorIsolation
import I3CExchangeSelection
import I3CBoundaryImages

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3U

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev diskIso : ℂ ≃ₗᵢ[ℝ] Disk 2 := Complex.orthonormalBasisOneI.repr

def lowerBoundaryRead {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (j : Fin E.presentation.count) (t : unitInterval) : W U :=
  (E.disk j).read (diskIso (lowerSemicircle t).val)

theorem lower_boundary_read_continuous {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (j : Fin E.presentation.count) : Continuous (lowerBoundaryRead E j) := by
  apply (E.disk j).smooth.continuousOn.comp_continuous
    (diskIso.continuous.comp (continuous_subtype_val.comp lowerSemicircle.continuous))
  exact fun t => DGP.diskMap diskIso (lowerSemicircle t).property

private theorem upper_strict_at_tips {B X : Set (W U)} {N : NeatFrontier U X}
    (E : ExchangeGeometry B N) (j : Fin E.presentation.count) (t : unitInterval)
    (ht : t = 0 ∨ t = 1) : N.c < N.ρ ((E.boundary j).upper (longitude t).val) := by
  have he : upperSemicircle t = lowerSemicircle t :=
    (diskQuotient_eq_iff (1,t) (0,t)).mpr ⟨rfl,Or.inr (by simpa using ht)⟩
  rw [← (E.boundary j).upper_exact t,he]
  exact (E.boundary j).lower_strict t

theorem boundary_cut_strictly_between_tips {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) : 0 < C.a ∧ C.d < 1 := by
  have ha := (C.interval ⟨le_rfl,C.ordered.le⟩).1
  have hd := (C.interval ⟨C.ordered.le,le_rfl⟩).2
  constructor
  · apply ha.lt_of_ne'
    intro h
    have hs := upper_strict_at_tips E C.i 0 (Or.inl rfl)
    have hl : ((longitude (0 : unitInterval)).val : ℝ) = 0 := congrArg Subtype.val longitude_zero
    rw [hl,← h,C.a_level] at hs
    exact (lt_irrefl _ hs)
  · apply hd.lt_of_ne
    intro h
    have hs := upper_strict_at_tips E C.i 1 (Or.inr rfl)
    have hl : ((longitude (1 : unitInterval)).val : ℝ) = 1 := congrArg Subtype.val longitude_one
    rw [hl,← h,C.d_level] at hs
    exact (lt_irrefl _ hs)

private theorem half_arc_misses_lower {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) :
    Disjoint ((E.boundary C.i).upper '' Icc C.a C.d) (range (lowerBoundaryRead E C.i)) := by
  rw [Set.disjoint_left]
  rintro _ ⟨t,ht,rfl⟩ ⟨u,hu⟩
  obtain ⟨v,hv⟩ := longitude_surjective (⟨t,C.interval ht⟩ : unitInterval)
  have hUp := (E.boundary C.i).upper_exact v
  rw [show (longitude v).val = t from congrArg Subtype.val hv] at hUp
  have hEq : lowerSemicircle u = upperSemicircle v := by
    apply Subtype.ext
    apply diskIso.injective
    exact (E.disk C.i).injOn (DGP.diskMap diskIso (lowerSemicircle u).property)
      (DGP.diskMap diskIso (upperSemicircle v).property) (hu.trans hUp.symm)
  obtain ⟨he,hTip⟩ := (diskQuotient_eq_iff (0,u) (1,v)).mp hEq
  change u = v at he
  subst u
  have hEnds := boundary_cut_strictly_between_tips C
  rcases hTip with h | h
  · exact zero_ne_one h
  · change v = 0 ∨ v = 1 at h
    rcases h with h | h
    · have h0 : t = 0 := by rw [h,longitude_zero] at hv; exact (congrArg Subtype.val hv).symm
      exact (ne_of_gt (hEnds.1.trans_le ht.1)) h0
    · have h1 : t = 1 := by rw [h,longitude_one] at hv; exact (congrArg Subtype.val hv).symm
      exact (ne_of_lt (ht.2.trans_lt hEnds.2)) h1

/-- The first exchange is at the exact flat arc; it can avoid all untouched
disks and the whole lower edge of the cut disk. -/
theorem isolated_half_exchange {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCut E) (hB : IsOpen B) :
    ∃ M : HalfExchange B N,
      M.side = (E.presentation.mark C.i).side ∧
      M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d ∧
      (∀ j, j ≠ C.i → Disjoint ((E.disk j).read '' cutDisk) (closure M.window)) ∧
      Disjoint (range (lowerBoundaryRead E C.i)) (closure M.window) := by
  classical
  obtain ⟨M,hSide,hFlat⟩ := C.supplies_half_index_one hB
  let J := {j : Fin E.presentation.count // j ≠ C.i}
  let K := (⋃ j : J, (E.disk j.val).read '' cutDisk) ∪ range (lowerBoundaryRead E C.i)
  have hK : IsCompact K := (isCompact_iUnion fun j : J =>
    (isCompact_closedBall (0 : Disk 2) 1).image_of_continuousOn (E.disk j.val).smooth.continuousOn).union
      (isCompact_range (lower_boundary_read_continuous E C.i))
  have hDisk : IsCompact M.site.disk := by
    rw [hFlat]
    exact isCompact_Icc.image (E.boundary C.i).upper_smooth.continuous
  have hFlatOn : M.site.disk ⊆ (E.disk C.i).read '' cutDisk := by
    rintro _ hw
    obtain ⟨t,ht,rfl⟩ := hFlat ▸ hw
    exact ⟨C.edge ⟨t,ht⟩,sphere_subset_closedBall (C.edge_on_circle ⟨t,ht⟩),C.edge_read ⟨t,ht⟩⟩
  have hDisj : Disjoint M.site.disk K := by
    rw [disjoint_left]
    rintro x hx (hxK | hxK)
    · obtain ⟨j,hj⟩ := mem_iUnion.mp hxK
      exact disjoint_left.mp (E.disjoint j.property) hj (hFlatOn hx)
    · exact disjoint_left.mp (half_arc_misses_lower C) (hFlat ▸ hx) hxK
  let : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O,hO,hDO,hOK,_⟩ := exists_open_between_and_isCompact_closure hDisk
    (M.open_window.sdiff hK.isClosed) (fun _ hx => ⟨M.disk_in hx,fun hk => disjoint_left.mp hDisj hx hk⟩)
  let M' : HalfExchange B N := { M with
    window := O
    open_window := hO
    disk_in := hDO
    band_in := subset_closure.trans (hOK.trans (sdiff_subset.trans M.band_in)) }
  refine ⟨M',hSide,hFlat,fun j hj => disjoint_left.mpr ?_,disjoint_left.mpr ?_⟩
  · exact fun x hx ho => (hOK ho).2 (Or.inl (mem_iUnion.mpr ⟨⟨j,hj⟩,hx⟩))
  · exact fun x hx ho => (hOK ho).2 (Or.inr hx)

end Poincare4D.H1.Handle.I3U
