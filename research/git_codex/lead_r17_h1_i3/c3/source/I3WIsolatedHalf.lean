import I3WCarrierCap

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology DifferentialGeometry.Topology.PlanarJordan Schoenflies
open NativeComparisonTransport I3C I3U I3V

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Sign of `BoundaryCutR2` carrier and contour-isolated half exchange -/

private theorem image_mem_closure_inside {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) {z : Disk 2} (hz : z ∈ C.carrier) :
    N.ρ ((E.disk C.i).read z) ∈
      closure ((N.ρ ∘ (E.disk C.i).read) '' Schoenflies.inside (range C.edge ∪ range C.curved)) := by
  let f := (E.disk C.i).read
  let J := range C.edge ∪ range C.curved
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  have hgCont : ContinuousOn (N.ρ ∘ f) C.carrier :=
    N.smooth.continuous.comp_continuousOn ((E.disk C.i).smooth.continuousOn.mono C.carrier_in)
  have hS : Continuous (fun w : C.carrier => N.ρ (f w.val)) :=
    continuousOn_iff_continuous_domRestrict.mp hgCont
  have hMemSub : (⟨z, hz⟩ : C.carrier) ∈ closure {w : C.carrier | w.val ∈ Schoenflies.inside J} := by
    rw [IsInducing.subtypeVal.closure_eq_preimage_closure_image]
    have hEq : Subtype.val '' {w : C.carrier | w.val ∈ Schoenflies.inside J} = Schoenflies.inside J := by
      ext x; constructor
      · rintro ⟨w, hw, rfl⟩; exact hw
      · intro hx; exact ⟨⟨x, hInSub hx⟩, hx, rfl⟩
    rw [hEq]
    exact C.carrier_eq_inside ▸ hz
  refine closure_mono ?_ (image_closure_subset_closure_image hS ⟨⟨z, hz⟩, hMemSub, rfl⟩)
  rintro _ ⟨w, hw, rfl⟩; exact ⟨w.val, hw, rfl⟩

/-- For a `BoundaryCutR2`, `f '' C.carrier` lies wholly in `X` (`.subtract`) or `(interior X)ᶜ` (`.attach`),
and `f '' Schoenflies.inside _` lies strictly in `coreSide X M.mode`. -/
theorem boundaryCutR2_carrier_side {B X : Set (W U)} {N : NeatFrontier U X}
    {E : ExchangeGeometry B N} (C : BoundaryCutR2 E) (M : HalfExchange B N)
    (hDisk : M.site.disk = (E.boundary C.i).upper '' Icc C.a C.d) :
    (M.mode = .subtract →
      (E.disk C.i).read '' C.carrier ⊆ X ∧
      (E.disk C.i).read '' Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ interior X) ∧
    (M.mode = .attach →
      (E.disk C.i).read '' C.carrier ⊆ (interior X)ᶜ ∧
      (E.disk C.i).read '' Schoenflies.inside (range C.edge ∪ range C.curved) ⊆ Xᶜ) := by
  let f := (E.disk C.i).read
  let J := range C.edge ∪ range C.curved
  obtain ⟨F, hFC, hFB, hFD, _, _⟩ := boundaryCutR2_schoenflies C
  have hInsideConn : IsPreconnected (Schoenflies.inside J) := by
    rw [← hFB]; exact (convex_ball (0 : Disk 2) 1).isPreconnected.image F F.continuous.continuousOn
  have hgCont : ContinuousOn (N.ρ ∘ f) C.carrier :=
    N.smooth.continuous.comp_continuousOn ((E.disk C.i).smooth.continuousOn.mono C.carrier_in)
  have hInSub : Schoenflies.inside J ⊆ C.carrier := C.inside_in_carrier.trans interior_subset
  have hSign : (N.ρ ∘ f) '' Schoenflies.inside J ⊆ Iio N.c ∨
      (N.ρ ∘ f) '' Schoenflies.inside J ⊆ Ioi N.c :=
    (hInsideConn.image _ (hgCont.mono hInSub)).subset_or_subset isOpen_Iio isOpen_Ioi
      (disjoint_left.mpr fun a ha hb => lt_asymm (show a < N.c from ha) (show N.c < a from hb))
      (by rintro _ ⟨z, hz, rfl⟩; exact (lt_or_gt_of_ne (C.inside_clear z hz)).elim Or.inl Or.inr)
  let t₀ : ℝ := (C.a + C.d) / 2
  have ht₀ : t₀ ∈ Ioo C.a C.d := ⟨by dsimp [t₀]; linarith [C.ordered], by dsimp [t₀]; linarith [C.ordered]⟩
  let z₀ : Disk 2 := C.edge ⟨t₀, ht₀.1.le, ht₀.2.le⟩
  have hz₀C : z₀ ∈ C.carrier := by
    rw [← hFD]
    exact image_mono sphere_subset_closedBall (hFC.symm ▸ Or.inl (mem_range_self _))
  have hfz₀_eq : f z₀ = (E.boundary C.i).upper t₀ := C.edge_read ⟨t₀, ht₀.1.le, ht₀.2.le⟩
  have hfz₀_core : f z₀ ∈ coreSide X M.mode := by
    have hxD : f z₀ ∈ M.site.disk := hDisk.symm ▸ ⟨t₀, ⟨ht₀.1.le, ht₀.2.le⟩, hfz₀_eq.symm⟩
    obtain ⟨w, hw, he⟩ := hxD
    have hwNotA : w ∉ attachArc M.site.placement M.site.k := fun ha =>
      C.off_level t₀ ht₀ (by
        have hFr : f z₀ ∈ frontier X := he ▸ M.site.attaching ⟨w, ha, rfl⟩
        rw [hfz₀_eq, neat_frontier_eq N] at hFr; exact hFr)
    exact he ▸ M.site.side ⟨w, ⟨hw, hwNotA⟩, rfl⟩
  constructor
  · intro hm
    have hgt : N.c < N.ρ (f z₀) :=
      (neat_interior_eq N).subset (by simpa only [hm, coreSide] using hfz₀_core)
    have hPos : (N.ρ ∘ f) '' Schoenflies.inside J ⊆ Ioi N.c :=
      hSign.resolve_left fun hNeg => not_lt_of_ge
        ((closure_minimal (hNeg.trans Iio_subset_Iic_self) isClosed_Iic) (image_mem_closure_inside C hz₀C)) hgt
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩
      exact (Set.ext_iff.mp N.eq _).mpr
        ((closure_minimal (hPos.trans Ioi_subset_Ici_self) isClosed_Ici) (image_mem_closure_inside C hz))
    · rintro _ ⟨z, hz, rfl⟩
      exact (neat_interior_eq N).symm.subset (hPos ⟨z, hz, rfl⟩)
  · intro hm
    have hOut : f z₀ ∉ X := by simpa only [hm, coreSide, mem_compl_iff] using hfz₀_core
    have hlt : N.ρ (f z₀) < N.c :=
      not_le.mp fun hge => hOut ((Set.ext_iff.mp N.eq _).mpr hge)
    have hNeg : (N.ρ ∘ f) '' Schoenflies.inside J ⊆ Iio N.c :=
      hSign.resolve_right fun hPos => not_lt_of_ge
        ((closure_minimal (hPos.trans Ioi_subset_Ici_self) isClosed_Ici) (image_mem_closure_inside C hz₀C)) hlt
    refine ⟨?_, ?_⟩
    · rintro _ ⟨z, hz, rfl⟩ hInt
      exact not_lt_of_ge
        ((closure_minimal (hNeg.trans Iio_subset_Iic_self) isClosed_Iic) (image_mem_closure_inside C hz))
        (show N.c < N.ρ (f z) from (neat_interior_eq N).subset hInt)
    · rintro _ ⟨z, hz, rfl⟩ hX
      exact not_lt_of_ge ((Set.ext_iff.mp N.eq _).mp hX)
        (show N.ρ (f z) < N.c from hNeg ⟨z, hz, rfl⟩)

/-- Strengthened isolated half exchange: `closure M.window ⊆ B`, disjoint from all other disks,
`lowerBoundaryRead C.i`, AND all OTHER contours `diskFrontierPreimage N f \ range C.curved` of disk `C.i`. -/
theorem isolated_half_exchange_R3 {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry) (hB : IsOpen B) :
    ∃ M : HalfExchange B N,
      M.side = (S.geometry.presentation.mark C.i).side ∧
      M.site.disk = (S.geometry.boundary C.i).upper '' Icc C.a C.d ∧
      closure M.window ⊆ B ∧
      (∀ j, j ≠ C.i → Disjoint ((S.geometry.disk j).read '' cutDisk) (closure M.window)) ∧
      Disjoint (range (lowerBoundaryRead S.geometry C.i)) (closure M.window) ∧
      Disjoint ((S.geometry.disk C.i).read '' (diskFrontierPreimage N (S.geometry.disk C.i).read \ range C.curved))
        (closure M.window) := by
  classical
  obtain ⟨M, hSide, hFlat, hOther, hLower⟩ := isolated_half_exchange C.toBoundaryCut hB
  let f := (S.geometry.disk C.i).read
  let L := diskFrontierPreimage N f
  have hLComp : IsCompact L := by
    let _ : CompactSpace cutDisk := isCompact_iff_compactSpace.mp (isCompact_closedBall (0 : Disk 2) 1)
    let g : cutDisk → ℝ := fun z => N.ρ (f z.val)
    have hg : Continuous g := N.smooth.continuous.comp
      (continuousOn_iff_continuous_domRestrict.mp (S.geometry.disk C.i).smooth.continuousOn)
    have hEq : L = Subtype.val '' (g ⁻¹' {N.c}) := by
      ext z; constructor
      · intro hz; exact ⟨⟨z, hz.1⟩, hz.2, rfl⟩
      · rintro ⟨w, hw, rfl⟩; exact ⟨w.property, hw⟩
    rw [hEq]
    exact ((isClosed_singleton.preimage hg).isCompact).image continuous_subtype_val
  let _ : CompactSpace L := isCompact_iff_compactSpace.mp hLComp
  let T := contourComponents N f
  have : Finite S.geometry.Components := S.finite_contours
  have : Finite T := Finite.of_injective (fun c : T => (⟨C.i, c⟩ : S.geometry.Components))
    (fun _ _ h => by cases h; rfl)
  let c₀ : T := ⟨range C.curved, C.curved 0, C.curved_level 0, boundaryCutR2_curved_is_component C⟩
  have hCompCompact (c : T) : IsCompact c.val := by
    obtain ⟨p, hp, hc⟩ := c.property
    have hEq : c.val = Subtype.val '' connectedComponent (⟨p, hp⟩ : L) := by
      rw [hc, connectedComponentIn_eq_image hp]
    rw [hEq]
    exact isClosed_connectedComponent.isCompact.image continuous_subtype_val
  have hDiffEq : L \ range C.curved = ⋃ c : {c : T // c ≠ c₀}, c.val.val := by
    ext z; constructor
    · rintro ⟨hzL, hzNot⟩
      let c : T := ⟨connectedComponentIn L z, z, hzL, rfl⟩
      have hne : c ≠ c₀ := fun he => hzNot (by
        have h1 : connectedComponentIn L z = range C.curved := congrArg Subtype.val he
        exact h1 ▸ mem_connectedComponentIn hzL)
      exact mem_iUnion.mpr ⟨⟨c, hne⟩, mem_connectedComponentIn hzL⟩
    · intro hz
      obtain ⟨⟨c, hne⟩, hzc⟩ := mem_iUnion.mp hz
      obtain ⟨p, hp, hc⟩ := c.property
      have hzL : z ∈ L := connectedComponentIn_subset L p (hc ▸ hzc)
      refine ⟨hzL, fun hzCurv => hne (Subtype.ext ?_)⟩
      rw [hc, show c₀.val = connectedComponentIn L (C.curved 0) from boundaryCutR2_curved_is_component C]
      exact (connectedComponentIn_eq (hc ▸ hzc)).trans
        (connectedComponentIn_eq (show z ∈ connectedComponentIn L (C.curved 0) from
          boundaryCutR2_curved_is_component C ▸ hzCurv)).symm
  have hRestComp : IsCompact (L \ range C.curved) := by
    rw [hDiffEq]; exact isCompact_iUnion fun c => hCompCompact c.val
  let K_other : Set (W U) := f '' (L \ range C.curved)
  have hKComp : IsCompact K_other :=
    hRestComp.image_of_continuousOn ((S.geometry.disk C.i).smooth.continuousOn.mono (sdiff_subset.trans inter_subset_left))
  have hMDiskComp : IsCompact M.site.disk := by
    rw [hFlat]; exact isCompact_Icc.image (S.geometry.boundary C.i).upper_smooth.continuous
  have hDisjK : Disjoint M.site.disk K_other := by
    rw [disjoint_left]
    rintro x hx ⟨z, ⟨hzL, hzNot⟩, rfl⟩
    obtain ⟨t, ht, hEq⟩ := hFlat ▸ hx
    have hzEdge : z = C.edge ⟨t, ht⟩ := (S.geometry.disk C.i).injOn hzL.1
      (sphere_subset_closedBall (C.edge_on_circle ⟨t, ht⟩))
      (hEq.symm.trans (C.edge_read ⟨t, ht⟩).symm)
    have hzCarr : z ∈ C.carrier := by
      obtain ⟨S', _, _, _, hTrace⟩ := C.other_side
      have hSub : range C.edge ⊆ C.carrier := hTrace ▸ inter_subset_left
      exact hSub (hzEdge ▸ mem_range_self _)
    exact hzNot (C.carrier_inter_level ▸ (show z ∈ C.carrier ∩ L from ⟨hzCarr, hzL⟩))
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O, hO, hDO, hOK, _⟩ := exists_open_between_and_isCompact_closure hMDiskComp
    (M.open_window.sdiff hKComp.isClosed)
    (fun x hx => ⟨M.disk_in hx, fun hk => disjoint_left.mp hDisjK hx hk⟩)
  let M' : HalfExchange B N :=
    { M with window := O, open_window := hO, disk_in := hDO
             band_in := subset_closure.trans (hOK.trans (sdiff_subset.trans M.band_in)) }
  have hClSub : closure M'.window ⊆ closure M.window := hOK.trans (sdiff_subset.trans subset_closure)
  exact ⟨M', hSide, hFlat, hOK.trans (sdiff_subset.trans M.band_in),
    fun j hj => (hOther j hj).mono_right hClSub, hLower.mono_right hClSub,
    disjoint_left.mpr fun _ hx ho => (hOK ho).2 hx⟩

end Poincare4D.H1.Handle.I3W
