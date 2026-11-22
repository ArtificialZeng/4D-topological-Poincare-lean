import I3WAttackPatch
import I3VRefute
import I3UHalfTraceRetraction
import I3UArcSideObstructions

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

/-! ## Compiled refutation criterion for `I3V.LinkedHalfCutUpdateLeafR2` -/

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

/-- Refutation criterion for `I3V.LinkedHalfCutUpdateLeafR2` (at ANY complexity ≥ 1, either side,
even on the standard smooth handle result): if an outward `BoundaryCutR2` occurs on a tail `X`
whose opposite physical face `X ∩ sideSet U s'` is disjoint from `H1.band R m b`, then after
Move 1 (`M` shrunk off `sideSet U s'`) NO intermediate `E' : ExchangeGeometry (H1.band R m b) r.neat`
can exist, because `r.tail` acquires a new `s'`-side obstruction requiring an `s'`-marked disk
whose endpoints lie in `r.tail ∩ sideSet U s' ∩ H1.band R m b = ∅`. -/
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
