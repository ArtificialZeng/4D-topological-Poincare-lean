import I3VRefuteCaseB

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3V

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

/-! ## Compiled refutation of `I3U.LinkedHalfCutUpdateLeaf` -/

private theorem interior_exchange_disk_compact {B Y : Set (W U)} {L : NeatFrontier U Y}
    (M' : InteriorExchange B L) : IsCompact M'.site.disk := by
  obtain ⟨mode, ⟨k, hk1, hk2, p, core, hs, hi, hr, hst, ha, hsd, htr, hft⟩, hk, hp, O, hO, hD, hB⟩ := M'
  dsimp at hk hp
  subst hk hp
  exact (isCompact_closedBall (0 : Disk 2) 1).image hs.continuous

private theorem interior_exchange_attach_avoids_one_component {B Y Y₁ X₂ : Set (W U)}
    {L : NeatFrontier U Y} (M' : InteriorExchange B L) (hm' : M'.mode = .attach)
    (hY : Y = Y₁ ∪ X₂) (hY₁ : IsClosed Y₁) (hX₂ : IsClosed X₂) (hDisj : Disjoint Y₁ X₂) :
    Disjoint M'.site.disk Y₁ ∨ Disjoint M'.site.disk X₂ := by
  obtain ⟨mode, ⟨k, hk1, hk2, p, core, hs, hi, hr, hst, ha, hsd, htr, hft⟩, hk, hp, O, hO, hD, hB⟩ := M'
  dsimp at hm' hk hp
  subst hm' hk hp
  have hSphConn : IsConnected (sphere (0 : Disk 2) 1) := by
    have hPC : IsPathConnected (sphere (0 : Disk 2) 1) := by
      apply isPathConnected_sphere _ _ zero_le_one
      rw [← Module.finrank_eq_rank]
      simp
    exact hPC.isConnected
  have hAttConn : IsConnected (core '' sphere (0 : Disk 2) 1) :=
    hSphConn.image core hs.continuous.continuousOn
  have hYCl : IsClosed Y := hY ▸ hY₁.union hX₂
  have hAttSub : core '' sphere (0 : Disk 2) 1 ⊆ Y₁ ∪ X₂ :=
    hY ▸ ha.trans hYCl.frontier_subset
  obtain ⟨x, hxAtt⟩ := hAttConn.nonempty
  rcases hAttSub hxAtt with hx1 | hx2
  · right
    have hIn1 : core '' sphere (0 : Disk 2) 1 ⊆ Y₁ := by
      by_contra hNot
      obtain ⟨y, hyAtt, hy1⟩ := Set.not_subset.mp hNot
      obtain ⟨z, hzAtt, hz1, hz2⟩ := hAttConn.2 X₂ᶜ Y₁ᶜ hX₂.isOpen_compl hY₁.isOpen_compl
        (fun w hw => (hAttSub hw).elim (fun h1 => Or.inl fun h2 => disjoint_left.mp hDisj h1 h2)
          (fun h2 => Or.inr fun h1 => disjoint_left.mp hDisj h1 h2))
        ⟨x, hxAtt, fun h2 => disjoint_left.mp hDisj hx1 h2⟩ ⟨y, hyAtt, hy1⟩
      exact (hAttSub hzAtt).elim hz2 hz1
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz2
    by_cases hzS : z ∈ sphere (0 : Disk 2) 1
    · exact disjoint_left.mp hDisj (hIn1 ⟨z, hzS, rfl⟩) hz2
    · exact hsd ⟨z, ⟨hz, hzS⟩, rfl⟩ (hY.symm ▸ Or.inr hz2)
  · left
    have hIn2 : core '' sphere (0 : Disk 2) 1 ⊆ X₂ := by
      by_contra hNot
      obtain ⟨y, hyAtt, hy2⟩ := Set.not_subset.mp hNot
      obtain ⟨z, hzAtt, hz1, hz2⟩ := hAttConn.2 Y₁ᶜ X₂ᶜ hY₁.isOpen_compl hX₂.isOpen_compl
        (fun w hw => (hAttSub hw).elim (fun h1 => Or.inr fun h2 => disjoint_left.mp hDisj h1 h2)
          (fun h2 => Or.inl fun h1 => disjoint_left.mp hDisj h1 h2))
        ⟨x, hxAtt, fun h1 => disjoint_left.mp hDisj h1 hx2⟩ ⟨y, hyAtt, hy2⟩
      exact (hAttSub hzAtt).elim hz1 hz2
    rw [disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hz1
    by_cases hzS : z ∈ sphere (0 : Disk 2) 1
    · exact disjoint_left.mp hDisj hz1 (hIn2 ⟨z, hzS, rfl⟩)
    · exact hsd ⟨z, ⟨hz, hzS⟩, rfl⟩ (hY.symm ▸ Or.inl hz1)

/-- Refutation criterion for the frozen `I3U.LinkedHalfCutUpdateLeaf`:
on a split tail `X = X₁ ⊔ X₂` carrying a linked complexity-2 state with an outward
bottom `BoundaryCut` off `X₂` and an outside-`X₂` bottom detector `D` on `X₁`,
no two-move pair `(M, M')` drops the linked complexity below 2. -/
theorem linked_half_cut_update_conflicts_with_split_tail_obstruction
    (R : OriginalRealization U) (m b n : ℕ)
    {X X₁ X₂ : Set (W U)} {N : NeatFrontier U X}
    (hSplit : X = X₁ ∪ X₂) (hX₁ : IsClosed X₁) (hX₂ : IsClosed X₂) (hDisj : Disjoint X₁ X₂)
    [PathConnectedSpace X₁] {T : Type} [TopologicalSpace T]
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (hTwo : S.complexity = 2) (C : BoundaryCut S.geometry)
    (hBot : (S.geometry.presentation.mark C.i).side = .bottom)
    (hOut : ∀ t ∈ Ioo C.a C.d, (S.geometry.boundary C.i).upper t ∉ X)
    (hArcOff : Disjoint ((S.geometry.boundary C.i).upper '' Icc C.a C.d) X₂)
    (D : OutsideComponentDetector X₁ X₂ .bottom T) (q : SidePart .top X₁) :
    ¬ I3U.LinkedHalfCutUpdateLeaf R := by
  intro hLeaf
  obtain ⟨M, hSide, hDisk, hM⟩ := hLeaf m b n X N S hLink C
  obtain ⟨hm, ⟨A⟩⟩ := outward_half_cut_has_attached_arc C hOut M hSide hDisk
  have hMbot : M.side = .bottom := hSide.trans hBot
  have hMDiskCompact : IsCompact M.site.disk := by
    rw [hDisk]
    exact isCompact_Icc.image (S.geometry.boundary C.i).upper_smooth.continuous
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O₁, hO₁, hDO₁, hO₁Sub, _⟩ := exists_open_between_and_isCompact_closure hMDiskCompact
    (M.open_window.sdiff hX₂)
    (fun x hx => ⟨M.disk_in hx, fun hx2 => disjoint_left.mp (hDisk ▸ hArcOff) hx hx2⟩)
  let M₁ : HalfExchange (H1.band R m b) N :=
    { M with
      window := O₁
      open_window := hO₁
      disk_in := hDO₁
      band_in := subset_closure.trans (hO₁Sub.trans (sdiff_subset.trans M.band_in)) }
  obtain ⟨r₁⟩ := M₁.result_nonempty
  let r : M.Result := widenHandleResult (subset_closure.trans (hO₁Sub.trans sdiff_subset)) r₁
  have hrInv : InvUpTo 2 n r.tail := M.invUpTo_two R m b n r S.inv
  have hXY : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
  have hO₁Disj : Disjoint (closure O₁) X₂ :=
    disjoint_left.mpr (fun _ hcl hx2 => (hO₁Sub hcl).2 hx2)
  obtain ⟨hYeq, hY₁, hDisjY, hX₁Y₁, hY₁Sub⟩ :=
    split_tail_attach_off_component hSplit hX₁ hX₂ hDisj r.closed hXY r₁.outside hO₁Disj
  let Y₁ : Set (W U) := r.tail \ X₂
  have hArcClosed : IsClosed M.site.disk := hMDiskCompact.isClosed
  have hArcSubY₁ : M.site.disk ⊆ Y₁ := by
    intro x hx
    have hCore : M.site.disk ⊆ interior r.tail := by simpa only [hm, CoreDone] using r.core_done 0
    exact ⟨interior_subset (hCore hx), fun hx2 => disjoint_left.mp (hDisk ▸ hArcOff) hx hx2⟩
  let A₁ : HalfArcAttachment X₁ M.site.disk .bottom :=
    { chart := A.chart
      side := hMbot ▸ A.side
      endpoints := fun t => by
        rw [← A.endpoints t]
        constructor
        · exact fun h => (Set.ext_iff.mp hSplit (A.chart t).val).mpr (Or.inl h)
        · intro hx
          exact ((Set.ext_iff.mp hSplit (A.chart t).val).mp hx).resolve_right
            (fun hx2 => disjoint_left.mp (hDisk ▸ hArcOff) (A.chart t).property hx2) }
  obtain ⟨F₁, hFix₁, hSide₁⟩ := split_stratified_core_retraction hSplit hX₁ hX₂ hDisj
    hYeq hY₁ hDisjY (by simpa only [trace, hm, iUnion_const] using r.retract_core)
  let hInc₁ : X₁ ∪ M.site.disk ⊆ Y₁ := union_subset hX₁Y₁ hArcSubY₁
  have hF₁fix (x : (X₁ ∪ M.site.disk : Set (W U))) : F₁ (inc _ _ hInc₁ x) = x :=
    Subtype.ext (hFix₁ (inc _ _ hInc₁ x) x.property)
  let D₁ : SideLoopDetector X₁ .bottom T := D.toSideLoopDetector
  obtain ⟨db0⟩ := old_side_detector_on_arc_union D₁ hX₁ hArcClosed A₁.side
  obtain ⟨dt0⟩ := new_opposite_side_detector_on_arc_union (by decide : Side.bottom ≠ Side.top)
    A₁ hX₁ hArcClosed q (D₁.loop.map D₁.map.continuous) D₁.essential
  let db₁ : SideLoopDetector Y₁ .bottom T := db0.alongRetraction hInc₁ F₁ hF₁fix (hSide₁ .bottom)
  let dt₁ : SideLoopDetector Y₁ .top T := dt0.alongRetraction hInc₁ F₁ hF₁fix (hSide₁ .top)
  obtain ⟨_, _, _, M', hMode', _, hM'⟩ := hM r hrInv
  have hm' : M'.mode = .attach := hMode'.trans hm
  have hM'Compact : IsCompact M'.site.disk := interior_exchange_disk_compact M'
  rcases interior_exchange_attach_avoids_one_component M' hm' hYeq hY₁ hX₂ hDisjY with hOffY₁ | hOffX₂
  · -- Case A: attaching circle lies in frontier X₂, so Y₁ is untouched and keeps both obstructions
    obtain ⟨O₂, hO₂, hDO₂, hO₂Sub, _⟩ := exists_open_between_and_isCompact_closure hM'Compact
      (M'.open_window.sdiff hY₁)
      (fun x hx => ⟨M'.disk_in hx, fun hx1 => disjoint_left.mp hOffY₁ hx hx1⟩)
    let M₂' : InteriorExchange (H1.band R m b) r.neat :=
      { M' with
        window := O₂
        open_window := hO₂
        disk_in := hDO₂
        band_in := subset_closure.trans (hO₂Sub.trans (sdiff_subset.trans M'.band_in)) }
    obtain ⟨r₂'⟩ := M₂'.result_nonempty
    let r' : M'.Result := widenHandleResult (subset_closure.trans (hO₂Sub.trans sdiff_subset)) r₂'
    have hr'Inv : InvUpTo 2 n r'.tail := M'.invUpTo_two R m b n r' hrInv
    have hYY' : r.tail ⊆ r'.tail := by simpa only [hm', Nested] using r'.nested
    have hO₂Disj : Disjoint (closure O₂) Y₁ :=
      disjoint_left.mpr (fun _ hcl hx1 => (hO₂Sub hcl).2 hx1)
    obtain ⟨hY'eq, hY₂', hDisjY', _, _⟩ :=
      split_tail_attach_off_component (hYeq.trans (union_comm Y₁ X₂)) hX₂ hY₁ hDisjY.symm
        r'.closed hYY' r₂'.outside hO₂Disj
    obtain ⟨db'⟩ := sideLoopDetector_extend_disjoint_closed (hY'eq.trans (union_comm _ Y₁))
      hY₁ hY₂' hDisjY'.symm db₁
    obtain ⟨dt'⟩ := sideLoopDetector_extend_disjoint_closed (hY'eq.trans (union_comm _ Y₁))
      hY₁ hY₂' hDisjY'.symm dt₁
    obtain ⟨S', hLT, hLink'⟩ := hM' r' hr'Inv
    have hGe := two_side_obstructions_require_two_contours S' hLink' db'.obstructs dt'.obstructs
    omega
  · -- Case B: attaching circle lies in frontier Y₁, so X₂ is untouched and θ detects 2 contours
    obtain ⟨O₂, hO₂, hDO₂, hO₂Sub, _⟩ := exists_open_between_and_isCompact_closure hM'Compact
      (M'.open_window.sdiff hX₂)
      (fun x hx => ⟨M'.disk_in hx, fun hx2 => disjoint_left.mp hOffX₂ hx hx2⟩)
    let M₂' : InteriorExchange (H1.band R m b) r.neat :=
      { M' with
        window := O₂
        open_window := hO₂
        disk_in := hDO₂
        band_in := subset_closure.trans (hO₂Sub.trans (sdiff_subset.trans M'.band_in)) }
    obtain ⟨r₂'⟩ := M₂'.result_nonempty
    let r' : M'.Result := widenHandleResult (subset_closure.trans (hO₂Sub.trans sdiff_subset)) r₂'
    have hr'Inv : InvUpTo 2 n r'.tail := M'.invUpTo_two R m b n r' hrInv
    have hYY' : r.tail ⊆ r'.tail := by simpa only [hm', Nested] using r'.nested
    have hO₂Disj : Disjoint (closure O₂) X₂ :=
      disjoint_left.mpr (fun _ hcl hx2 => (hO₂Sub hcl).2 hx2)
    obtain ⟨hY'eq, hY₁', hDisjY', hY₁Y₁', hY₁'Sub⟩ :=
      split_tail_attach_off_component hYeq hY₁ hX₂ hDisjY r'.closed hYY' r₂'.outside hO₂Disj
    obtain ⟨S', hLT, hLink'⟩ := hM' r' hr'Inv
    have hGe := split_caseB_two_contours hY'eq hY₁' hX₂ hDisjY'
      (hX₁Y₁.trans hY₁Y₁') hY₁'Sub D S' hLink'
    omega

end Poincare4D.H1.Handle.I3V
