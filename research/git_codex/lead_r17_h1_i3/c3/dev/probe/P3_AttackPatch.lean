import I3VHalfPatchLeaf
import I3VHalfSubtractTail
import I3VRefute
import I3UHalfTraceRetraction
import I3UArcSideObstructions
import Mathlib.Topology.Covering.AddCircle

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff ContinuousMap

namespace Poincare4D.H1.Handle.I3W

open Section10Skeleton OriginalCountableMorseDecomposition ProperCobordism
open DifferentialGeometry.Topology NativeComparisonTransport I3C I3U I3V I3DiskSource I3AttachingCircle

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}

attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace

private abbrev S1 := AddCircle (1 : ℝ)
private abbrev piS1 : ℝ → S1 := QuotientAddGroup.mk

private theorem continuous_const_on_fiber {f : unitInterval → ℝ} (hf : Continuous f)
    (hfib : ∀ t, piS1 (f t) = piS1 0) : ∀ t, f t = f 0 := by
  have hmem : ∀ t, f t ∈ (AddSubgroup.zmultiples (1 : ℝ) : Set ℝ) := fun t => by
    have h := QuotientAddGroup.eq.mp (hfib t)
    simpa [sub_zero] using h
  let g : unitInterval → AddSubgroup.zmultiples (1 : ℝ) := fun t => ⟨f t, hmem t⟩
  have hg : Continuous g := hf.subtype_mk _
  intro t
  have hEq : g t = g 0 :=
    (isPreconnected_univ.image g hg.continuousOn).subsingleton
      (mem_image_of_mem g (mem_univ t)) (mem_image_of_mem g (mem_univ 0))
  exact congrArg Subtype.val hEq

/-- The standard degree-1 loop in `AddCircle 1`. -/
def unitCircleLoop : Path (piS1 0) (piS1 0) where
  toFun t := piS1 t.val
  continuous_toFun := continuous_quotient_mk'.comp continuous_subtype_val
  source' := rfl
  target' := by
    change piS1 1 = piS1 0
    apply QuotientAddGroup.eq.mpr
    simp

/-- The standard degree-1 loop in `AddCircle 1` is not null-homotopic. -/
theorem unitCircleLoop_essential : ¬ unitCircleLoop.Homotopic (Path.refl (piS1 0)) := by
  rintro ⟨H⟩
  have hCov : IsCoveringMap piS1 := AddCircle.isCoveringMap_coe (1 : ℝ)
  let f : C(unitInterval, ℝ) := ⟨Subtype.val, continuous_subtype_val⟩
  let L : C(unitInterval × unitInterval, ℝ) :=
    hCov.liftHomotopy H.toContinuousMap f (fun t => H.apply_zero t)
  have hL0 : ∀ t, L (0, t) = t.val := fun t => hCov.liftHomotopy_zero H.toContinuousMap f _ t
  have hLp : ∀ p, piS1 (L p) = H p := fun p =>
    congrFun (hCov.liftHomotopy_lifts H.toContinuousMap f _) p
  have hLeft : L (1, 0) = 0 := by
    have h := continuous_const_on_fiber
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s => (hLp (s, 0)).trans ((H.prop' s 0 (Or.inl rfl)).trans unitCircleLoop.source)) 1
    exact h.trans (hL0 0)
  have hRight : L (1, 1) = 1 := by
    have h := continuous_const_on_fiber
      (L.continuous.comp (continuous_id.prodMk continuous_const))
      (fun s => (hLp (s, 1)).trans ((H.prop' s 1 (Or.inr rfl)).trans unitCircleLoop.target)) 1
    exact h.trans (hL0 1)
  have hTop : L (1, 1) = L (1, 0) :=
    continuous_const_on_fiber
      (L.continuous.comp (continuous_const.prodMk continuous_id))
      (fun t => (hLp (1, t)).trans (H.apply_one t)) 1
  linarith

private theorem halfArc_isClosed {X D : Set (W U)} {s : Side} (A : HalfArcAttachment X D s) :
    IsClosed D := by
  have hEq : range (Subtype.val ∘ A.chart : unitInterval → W U) = D := by
    ext x
    exact ⟨fun ⟨t, ht⟩ => ht ▸ (A.chart t).property,
      fun hx => ⟨A.chart.symm ⟨x, hx⟩, congrArg Subtype.val (A.chart.apply_symm_apply ⟨x, hx⟩)⟩⟩
  rw [← hEq]
  exact (isCompact_range (continuous_subtype_val.comp A.chart.continuous)).isClosed

/-- UNCONDITIONAL emptiness of `I3V.AttachHalfPatch`: for EVERY `.attach` half exchange `M`
and EVERY result `r : M.Result` (standard or wild), `M.site.disk ⊆ interior r.tail` is
disjoint from `P.request.seed '' cutDisk ⊆ frontier r.tail ∪ r.tailᶜ`, so `P.arc_cancelled`
cannot hold inside `(X ∪ M.site.disk) ∪ P.request.seed '' cutDisk`. -/
theorem attachHalfPatch_isEmpty {B X : Set (W U)} {N : NeatFrontier U X} {n : ℕ}
    (S : ExchangeState B n N) (C : BoundaryCutR2 S.geometry)
    (M : HalfExchange B N) (r : M.Result) (hm : M.mode = .attach)
    (A : HalfArcAttachment X M.site.disk M.side) :
    IsEmpty (AttachHalfPatch S C M r A) := by
  refine ⟨fun P => ?_⟩
  let Dq : Set (W U) := P.request.seed '' cutDisk
  have hCoreInt : M.site.disk ⊆ interior r.tail := by
    simpa only [hm, CoreDone] using r.core_done 0
  have hDisj : Disjoint M.site.disk Dq := by
    rw [disjoint_left]
    rintro x hx ⟨u, hu, rfl⟩
    have hxInt : P.request.seed u ∈ interior r.tail := hCoreInt hx
    rcases eq_or_lt_of_le (mem_closedBall_zero_iff.mp hu) with h1 | hlt
    · exact (P.request.attaching (mem_sphere_zero_iff_norm.mpr h1)).2 hxInt
    · exact (P.request.side (mem_ball_zero_iff.mpr hlt)) (interior_subset hxInt)
  have hXCl : IsClosed X := neat_isClosed N
  have hDqCl : IsClosed Dq :=
    ((isCompact_closedBall (0 : Disk 2) 1).image P.request.continuous).isClosed
  have hArcCl : IsClosed M.site.disk := halfArc_isClosed A
  let g : C(M.site.disk, S1) := ⟨fun a => unitCircleLoop (A.chart.symm a),
    unitCircleLoop.continuous.comp A.chart.symm.continuous⟩
  have hAgree : ∀ z (hx : z ∈ X ∪ Dq) (ha : z ∈ M.site.disk),
      (ContinuousMap.const (X ∪ Dq : Set (W U)) (piS1 0)) ⟨z, hx⟩ = g ⟨z, ha⟩ := by
    intro z hx ha
    have hzX : z ∈ X := hx.resolve_right (fun hq => disjoint_left.mp hDisj ha hq)
    have hEnds := (A.endpoints (A.chart.symm ⟨z, ha⟩)).mp
      (by simpa only [A.chart.apply_symm_apply] using hzX)
    rcases hEnds with h0 | h1
    · exact ((congrArg (fun t => unitCircleLoop t) h0).trans unitCircleLoop.source).symm
    · exact ((congrArg (fun t => unitCircleLoop t) h1).trans unitCircleLoop.target).symm
  obtain ⟨F, hOld, hArc⟩ := closed_union_map (hXCl.union hDqCl) hArcCl
    (ContinuousMap.const (X ∪ Dq : Set (W U)) (piS1 0)) g hAgree
  let Z : Set (W U) := (X ∪ M.site.disk) ∪ Dq
  let Z' : Set (W U) := (X ∪ Dq) ∪ M.site.disk
  have hZeq : Z = Z' := by ext x; simp only [Z, Z', mem_union]; tauto
  let eZ : C(Z, Z') := ⟨fun z => ⟨z.val, hZeq ▸ z.property⟩, continuous_subtype_val.subtype_mk _⟩
  let FZ : C(Z, S1) := F.comp eZ
  obtain ⟨γ, ⟨H⟩⟩ := P.arc_cancelled
  apply unitCircleLoop_essential
  have h0 : piS1 0 = FZ (inc X Z (subset_union_left.trans subset_union_left) A.left) :=
    (hOld ⟨A.left.val, Or.inl A.left.property⟩).symm
  have h1 : piS1 0 = FZ (inc X Z (subset_union_left.trans subset_union_left) A.right) :=
    (hOld ⟨A.right.val, Or.inl A.right.property⟩).symm
  have hLHS : ((⟨⟨fun t => ⟨(A.chart t).val, (subset_union_right.trans subset_union_left) (A.chart t).property⟩,
      (continuous_subtype_val.comp A.chart.continuous).subtype_mk _⟩, rfl, rfl⟩ :
      Path (inc X Z _ A.left) (inc X Z _ A.right)).map FZ.continuous).cast h0 h1 = unitCircleLoop := by
    apply Path.ext; funext t
    change F ⟨(A.chart t).val, _⟩ = unitCircleLoop t
    exact (hArc (A.chart t)).trans (congrArg (fun u => unitCircleLoop u) (A.chart.symm_apply_apply t))
  have hRHS : ((γ.map (inc X Z (subset_union_left.trans subset_union_left)).continuous).map FZ.continuous).cast h0 h1 =
      Path.refl (piS1 0) := by
    apply Path.ext; funext t
    exact hOld ⟨(γ t).val, Or.inl (γ t).property⟩
  exact ⟨((H.map FZ).pathCast h0 h1).cast hLHS hRHS⟩

/-- Refutation criterion for `I3V.HalfPatchCircleLeaf`: ANY outward `BoundaryCutR2` refutes it. -/
theorem halfPatchCircleLeaf_conflicts_with_outward_cut
    (R : OriginalRealization U) (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (C : BoundaryCutR2 S.geometry)
    (hOut : ∀ t ∈ Ioo C.a C.d, (S.geometry.boundary C.i).upper t ∉ X) :
    ¬ I3V.HalfPatchCircleLeaf R := by
  intro hLeaf
  obtain ⟨M, hSide, hDisk, hOther, hLower⟩ :=
    isolated_half_exchange C.toBoundaryCut (I5X.isOpen_band R m b)
  obtain ⟨hm, ⟨A⟩⟩ := outward_half_cut_has_attached_arc C.toBoundaryCut hOut M hSide hDisk
  obtain ⟨r⟩ := M.result_nonempty
  have hrInv : InvUpTo 2 n r.tail := M.invUpTo_two R m b n r S.inv
  obtain ⟨P⟩ := (hLeaf m b n X N S hLink C M hSide hDisk hOther hLower r hrInv).2 hm A
  exact (attachHalfPatch_isEmpty S C M r hm A).false P

private theorem side_has_rep_if_no_marks {Y : Set (W U)} (A : Presentation Y) (s₀ : Side)
    (hNone : ∀ k : Fin A.count, (A.mark k).side ≠ s₀) : SideHasRepresentatives Y s₀ := by
  have hW : ∀ {s : Side} {p q : SidePart s Y} {γ : Path (intoTail s Y p) (intoTail s Y q)},
      RelativeWord A.mark s γ → s = s₀ →
      ∃ δ : Path p q, γ.Homotopic (δ.map (intoTail s Y).continuous) := by
    intro s p q γ hγ
    induction hγ with
    | ofSide δ => exact fun _ => ⟨δ, Path.Homotopic.refl _⟩
    | ofMark i => intro hs; exact (hNone i hs).elim
    | hom _ h ih => intro hs; obtain ⟨δ, hδ⟩ := ih hs; exact ⟨δ, h.symm.trans hδ⟩
    | reverse _ ih =>
      intro hs; obtain ⟨δ, hδ⟩ := ih hs
      refine ⟨δ.symm, ?_⟩; rw [← Path.map_symm]; exact hδ.symm₂
    | concat _ _ ih₁ ih₂ =>
      intro hs; obtain ⟨δ, hδ⟩ := ih₁ hs; obtain ⟨η, hη⟩ := ih₂ hs
      refine ⟨δ.trans η, ?_⟩; rw [Path.map_trans]; exact hδ.hcomp hη
  intro p q γ
  exact hW (A.spans s₀ p q γ) rfl

private theorem opposite_side_detector_of_joined {X D : Set (W U)} {s s' : Side} (hne : s ≠ s')
    (A : HalfArcAttachment X D s) (hX : IsClosed X) (hD : IsClosed D)
    (q : SidePart s' X) (hJoinQ : Joined (intoTail s' X q) A.left)
    (hJoinLR : Joined A.right A.left) : Nonempty (SideLoopDetector (X ∪ D) s' S1) := by
  let g : C(D, S1) := ⟨fun a => unitCircleLoop (A.chart.symm a),
    unitCircleLoop.continuous.comp A.chart.symm.continuous⟩
  have hG (a : D) (ha : a.val ∈ X) : g a = piS1 0 := by
    have hEnds := (A.endpoints (A.chart.symm a)).mp (by simpa only [A.chart.apply_symm_apply] using ha)
    rcases hEnds with h0 | h1
    · exact (congrArg (fun t => unitCircleLoop t) h0).trans unitCircleLoop.source
    · exact (congrArg (fun t => unitCircleLoop t) h1).trans unitCircleLoop.target
  obtain ⟨F, hOld, hArc⟩ := closed_union_map hX hD (ContinuousMap.const X (piS1 0)) g
    (fun z hx ha => (hG ⟨z, ha⟩ hx).symm)
  let Z := X ∪ D
  let j := inc X Z subset_union_left
  let p := intoSide s' (show X ⊆ Z from subset_union_left) q
  let α : Path (j A.left) (j A.right) :=
    ⟨⟨fun t => ⟨(A.chart t).val, Or.inr (A.chart t).property⟩,
      (continuous_subtype_val.comp A.chart.continuous).subtype_mk _⟩, rfl, rfl⟩
  let η := hJoinQ.somePath.map j.continuous
  let ξ := hJoinLR.somePath.map j.continuous
  let ζ := ((η.trans α).trans ξ).trans η.symm
  refine ⟨⟨piS1 0, F, ?_, p, ζ, ?_⟩⟩
  · intro x hx
    rcases x.property with h | h
    · exact hOld ⟨x.val, h⟩
    · exact (disjoint_left.mp (I3A.sideSet_disjoint_of_ne hne) (A.side h) hx).elim
  · rintro ⟨H⟩
    apply unitCircleLoop_essential
    have hp : F (intoTail s' Z p) = piS1 0 := hOld (intoTail s' X q)
    have ha (t : unitInterval) : F (α t) = unitCircleLoop t :=
      (hArc (A.chart t)).trans (congrArg (fun u => unitCircleLoop u) (A.chart.symm_apply_apply t))
    have hn (t : unitInterval) : F (η t) = piS1 0 := hOld (hJoinQ.somePath t)
    have hr (t : unitInterval) : F (ξ t) = piS1 0 := hOld (hJoinLR.somePath t)
    have hn' (t : unitInterval) : F (η.symm t) = piS1 0 := by
      change F ((hJoinQ.somePath.map j.continuous).symm t) = piS1 0
      rw [Path.map_symm]; exact hOld (hJoinQ.somePath.symm t)
    let k := (((Path.refl (piS1 0)).trans unitCircleLoop).trans (Path.refl (piS1 0))).trans (Path.refl (piS1 0))
    have hh : (ζ.map F.continuous).cast hp.symm hp.symm = k := by
      apply Path.ext; funext t
      change F (ζ t) = k t
      simp only [ζ, k, Path.trans_apply, Path.refl_apply]
      split_ifs <;> simp only [hn, hn', hr, ha]
    have hRefl : (Path.refl (F (intoTail s' Z p))).cast hp.symm hp.symm = Path.refl (piS1 0) := by
      apply Path.ext; funext t; exact hp
    have hk : k.Homotopic unitCircleLoop :=
      (Path.Homotopic.trans_refl _).trans
        ((Path.Homotopic.trans_refl _).trans (Path.Homotopic.refl_trans _))
    exact hk.symm.trans ⟨(H.pathCast hp.symm hp.symm).cast hh hRefl⟩

/-- Refutation criterion for `I3V.LinkedHalfCutUpdateLeafR2` (at ANY complexity ≥ 1, either side):
if an outward `BoundaryCutR2` occurs on a tail `X` whose opposite physical face `X ∩ sideSet U s'`
is disjoint from `H1.band R m b`, then after Move 1 (`M` shrunk off `sideSet U s'`) NO intermediate
`E' : ExchangeGeometry (H1.band R m b) r.neat` can exist. -/
theorem linkedHalfCutUpdateLeafR2_conflicts_with_missing_opposite_band
    (R : OriginalRealization U) (m b n : ℕ) {X : Set (W U)} {N : NeatFrontier U X}
    (S : ExchangeState (H1.band R m b) n N) (hLink : ExchangeGeometry.MarkedReads S.geometry)
    (C : BoundaryCutR2 S.geometry)
    (hOut : ∀ t ∈ Ioo C.a C.d, (S.geometry.boundary C.i).upper t ∉ X)
    {s' : Side} (hne : (S.geometry.presentation.mark C.i).side ≠ s')
    (hEmpty : Disjoint (X ∩ sideSet U s') (H1.band R m b)) :
    ¬ I3V.LinkedHalfCutUpdateLeafR2 R := by
  intro hLeaf
  obtain ⟨M, hSide, hDisk, hM⟩ := hLeaf m b n X N S hLink C
  obtain ⟨hm, ⟨A⟩⟩ := outward_half_cut_has_attached_arc C.toBoundaryCut hOut M hSide hDisk
  have hMne : M.side ≠ s' := hSide.symm ▸ hne
  have hMDiskCompact : IsCompact M.site.disk := by
    rw [hDisk]; exact isCompact_Icc.image (S.geometry.boundary C.i).upper_smooth.continuous
  have hDisjSide : Disjoint M.site.disk (sideSet U s') :=
    (I3A.sideSet_disjoint_of_ne hMne).mono_left A.side
  let _ : LocallyCompactSpace P := ChartedSpace.locallyCompactSpace Euclidean4 P
  let _ : LocallyCompactSpace (W U) := (CappedBoundary.cappedOpen U).isOpen.locallyCompactSpace
  obtain ⟨O₁, hO₁, hDO₁, hO₁Sub, _⟩ := exists_open_between_and_isCompact_closure hMDiskCompact
    (M.open_window.sdiff (isClosed_sideSet s'))
    (fun x hx => ⟨M.disk_in hx, fun hxs => disjoint_left.mp hDisjSide hx hxs⟩)
  let M₁ : HalfExchange (H1.band R m b) N :=
    { M with
      window := O₁, open_window := hO₁, disk_in := hDO₁
      band_in := subset_closure.trans (hO₁Sub.trans (sdiff_subset.trans M.band_in)) }
  obtain ⟨r₁⟩ := M₁.result_nonempty
  let r : M.Result := widenHandleResult (subset_closure.trans (hO₁Sub.trans sdiff_subset)) r₁
  have hrInv : InvUpTo 2 n r.tail := M.invUpTo_two R m b n r S.inv
  have hSideEq : r.tail ∩ sideSet U s' = X ∩ sideSet U s' := by
    ext x
    constructor
    · rintro ⟨hxR, hxS⟩
      have hxNotO : x ∉ O₁ := fun hO => (hO₁Sub (subset_closure hO)).2 hxS
      exact ⟨(r₁.outside ▸ (show x ∈ r.tail \ O₁ from ⟨hxR, hxNotO⟩)).1, hxS⟩
    · rintro ⟨hxX, hxS⟩
      have hxNotO : x ∉ O₁ := fun hO => (hO₁Sub (subset_closure hO)).2 hxS
      exact ⟨(r₁.outside.symm ▸ (show x ∈ X \ O₁ from ⟨hxX, hxNotO⟩)).1, hxS⟩
  have hEnd : EndComponents (sideSet U s') X := by
    have h2 : Inv2 X := S.inv.2.1 (by omega)
    cases s' with
    | bottom => exact h2.1
    | top => exact h2.2
  obtain ⟨q, hJoinQ⟩ := hEnd.1 A.left
  let qS : SidePart s' X := ⟨q.val.val, q.val.property, q.property⟩
  have hJoinLR : Joined A.right A.left := by
    obtain ⟨a, _, ha⟩ := M.feet hm
    have h1 : JoinedIn X a.val A.left.val := ha A.left.val ⟨(A.chart 0).property, A.left.property⟩
    have h2 : JoinedIn X a.val A.right.val := ha A.right.val ⟨(A.chart 1).property, A.right.property⟩
    exact ((joinedIn_iff_joined A.right.property a.property).mp h2.symm).trans
      ((joinedIn_iff_joined a.property A.left.property).mp h1)
  obtain ⟨dt0⟩ := opposite_side_detector_of_joined hMne A (neat_isClosed N) (halfArc_isClosed A)
    qS hJoinQ hJoinLR
  obtain ⟨F, hFix, hSideF⟩ := half_attach_retracts_to_core_union M r hm
  have hXY : X ⊆ r.tail := by simpa only [hm, Nested] using r.nested
  have hAY : M.site.disk ⊆ r.tail :=
    (by simpa only [hm, CoreDone] using r.core_done 0 : M.site.disk ⊆ interior r.tail).trans interior_subset
  let hInc : X ∪ M.site.disk ⊆ r.tail := union_subset hXY hAY
  have hFfix (x : (X ∪ M.site.disk : Set (W U))) : F (inc _ _ hInc x) = x :=
    Subtype.ext (hFix (inc _ _ hInc x) x.property)
  have hObs : ¬ SideHasRepresentatives r.tail s' :=
    (dt0.alongRetraction hInc F hFfix (hSideF s')).obstructs
  obtain ⟨E', _, _, _, _, _, _⟩ := hM r hrInv
  have hHasMark : ∃ k : Fin E'.presentation.count, (E'.presentation.mark k).side = s' := by
    by_contra! hNone
    exact hObs (side_has_rep_if_no_marks E'.presentation s' hNone)
  obtain ⟨k, hk⟩ := hHasMark
  let z₀ : Disk 2 := Complex.orthonormalBasisOneI.repr (lowerSemicircle 0).val
  let x₀ : W U := (E'.disk k).read z₀
  have hxBand : x₀ ∈ H1.band R m b :=
    (E'.disk k).band (DGP.diskMap Complex.orthonormalBasisOneI.repr (lowerSemicircle 0).property)
  have hxTail : x₀ ∈ r.tail :=
    (Set.ext_iff.mp r.neat.eq x₀).mpr ((E'.boundary k).lower_strict 0).le
  have hxSide : x₀ ∈ sideSet U s' := by
    have he : upperSemicircle (0 : unitInterval) = lowerSemicircle 0 :=
      (diskQuotient_eq_iff (1, 0) (0, 0)).mpr ⟨rfl, Or.inr (Or.inl rfl)⟩
    have hUp := (E'.boundary k).upper_exact 0
    rw [he] at hUp
    have hS := (E'.boundary k).upper_side (longitude (0 : unitInterval)).property
    rw [← hUp, hk] at hS
    exact hS
  exact disjoint_left.mp hEmpty (hSideEq ▸ ⟨hxTail, hxSide⟩) hxBand

end Poincare4D.H1.Handle.I3W
