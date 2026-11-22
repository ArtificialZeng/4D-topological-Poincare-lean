import I3VHalfPatchLeaf
import I3VHalfSubtractTail
import I3UClosedUnionMap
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

/-! ## Compiled refutation of `I3V.AttachHalfPatch` and `I3V.HalfPatchCircleLeaf` -/

abbrev S1 := AddCircle (1 : ℝ)
abbrev piS1 : ℝ → S1 := QuotientAddGroup.mk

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

theorem halfArc_isClosed {X D : Set (W U)} {s : Side} (A : HalfArcAttachment X D s) :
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

end Poincare4D.H1.Handle.I3W
