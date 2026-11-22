import H3MiddleRooms

noncomputable section
open Set Function Metric Topology TopologicalSpace
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open Poincare4D.Thm51Rows34.R2 (IntersectionAmbient)
open Poincare4D.OriginalCountableMorseDecomposition (OriginalRealization)
open Poincare4D.H2R5 (BlueprintCore)
open Poincare4D.H2R5PortBridge (RawMiddle)
open Poincare4D.H3.OriginalSheetPair
open Poincare4D.H3.OriginalCorner

namespace Poincare4D.H3.OriginalMiddleEdge

theorem curve_injOn {χ : NativeChart} {p q : Section10Skeleton.Sphere2} {u v : ℂ}
    (A : ChartArc χ p q u v) : InjOn A.curve (Icc (0 : ℝ) 1) := by
  intro s hs t ht h
  let s' : unitInterval := ⟨s, hs⟩
  let t' : unitInterval := ⟨t, ht⟩
  have he : A.arc s' = A.arc t' := by
    rw [A.param, A.param]
    exact congrArg χ.e.symm h
  exact congrArg Subtype.val (A.embedded.injective he)

theorem reverse_mem (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : 1 - t ∈ Icc (0 : ℝ) 1 :=
  ⟨sub_nonneg.mpr ht.2, sub_le_self _ ht.1⟩

theorem reverse_deriv {f : ℝ → ℂ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    deriv (fun z => f (1-z)) t = -deriv f (1-t) := by
  have h : HasDerivAt (fun z : ℝ => 1-z) (-1) t := (hasDerivAt_id t).const_sub 1
  have h' := ((hf.differentiable (by simp) (1-t)).hasDerivAt).scomp t h
  simpa [Function.comp_def] using h'.deriv

variable {P : Type} [TopologicalSpace P] [T2Space P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] {U : Opens P}
  {R : OriginalRealization U} {E : Section10SkeletonR2.ImprovedEndsR2 R}
  {Bc : BlueprintCore E} {T : RawMiddle Bc} {i : ℕ} {B : BSystem T i}
  {k : Fin (Bc.raw.Bhandles i).three} {j : Fin (Bc.raw.Bhandles i).two}
  {first second : SheetHit B.d B.a k j} {χd χa : NativeChart} {ud vd ua va : ℂ}

abbrev descCurve (C : BPairCertificate B first second χd χa ud vd ua va) := C.descending.curve

/-- Both middle-edge parameters run from the first physical hit to the second. -/
def ascCurve (C : BPairCertificate B first second χd χa ud vd ua va) (t : ℝ) : ℂ :=
  C.ascending.curve (1-t)

theorem ascCurve_smooth (C : BPairCertificate B first second χd χa ud vd ua va) :
    ContDiff ℝ ∞ (ascCurve C) :=
  (curve_smooth C.ascending).comp (contDiff_const.sub contDiff_id)

theorem ascCurve_injOn (C : BPairCertificate B first second χd χa ud vd ua va) :
    InjOn (ascCurve C) (Icc (0 : ℝ) 1) := by
  intro s hs t ht h
  have he := curve_injOn C.ascending (reverse_mem s hs) (reverse_mem t ht) h
  linarith

theorem ascCurve_regular (C : BPairCertificate B first second χd χa ud vd ua va)
    (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : deriv (ascCurve C) t ≠ 0 := by
  rw [show deriv (ascCurve C) t = -deriv C.ascending.curve (1-t) from
    reverse_deriv (curve_smooth C.ascending) t, neg_ne_zero]
  exact curve_regular C.ascending (reverse_mem t ht)

theorem desc_edge_read (C : BPairCertificate B first second χd χa ud vd ua va) (t : unitInterval) :
    sheetRead (B.d k) χd (descCurve C t.val) = B.d k (C.descending.arc t) :=
  congrArg (B.d k) (C.descending.param t).symm

theorem asc_edge_read (C : BPairCertificate B first second χd χa ud vd ua va) (t : unitInterval) :
    sheetRead (B.a j) χa (ascCurve C t.val) = B.a j (C.ascending.arc (unitInterval.symm t)) :=
  congrArg (B.a j) (C.ascending.param (unitInterval.symm t)).symm

private theorem pair_k (C : BPairCertificate B first second χd χa ud vd ua va) : C.pair.k = k :=
  congrArg Sigma.fst C.first_eq

private theorem pair_j (C : BPairCertificate B first second χd χa ud vd ua va) : C.pair.j = j :=
  congrArg (fun h : SheetEvent B.d B.a => h.2.1) C.first_eq

theorem desc_boundary_read (C : BPairCertificate B first second χd χa ud vd ua va) (t : unitInterval) :
    sheetRead (B.d k) χd (descCurve C t.val) =
      physicalCircle C.pair (((descHalf t : unitInterval) : ℝ) : loopCircle) := by
  rw [desc_edge_read C, C.circle.interval_read]
  rw [show physicalLoop C.pair (descHalf t) = B.d C.pair.k (C.pair.dArc t) from C.circle.d_half t]
  rw [pair_k C, C.dArc_eq]

theorem asc_boundary_read (C : BPairCertificate B first second χd χa ud vd ua va) (t : unitInterval) :
    sheetRead (B.a j) χa (ascCurve C t.val) =
      physicalCircle C.pair (((ascHalf (unitInterval.symm t) : unitInterval) : ℝ) : loopCircle) := by
  rw [asc_edge_read C, C.circle.interval_read]
  rw [show physicalLoop C.pair (ascHalf (unitInterval.symm t)) =
    B.a C.pair.j (C.pair.aArc (unitInterval.symm t)) from C.circle.a_half _]
  rw [pair_j C, C.aArc_eq]

theorem desc_trim_clean (C : BPairCertificate B first second χd χa ud vd ua va)
    {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (edgeTrace (B.d k) χd (descCurve C) δ) (sheetFamily B.a) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ h
  obtain ⟨j', y, hy⟩ := mem_iUnion.mp h
  have hb := trim_inside hδ ht
  let s : unitInterval := ⟨t, ⟨hb.1.le, hb.2.le⟩⟩
  have hr := desc_edge_read C s
  have hs := congrArg (fun k' => B.d k' (C.pair.dArc s)) (pair_k C)
  rw [← C.dArc_eq] at hr
  exact C.pair.d_clean s hb.1 hb.2 j' y (hs.trans (hr.symm.trans hy.symm))

theorem asc_trim_clean (C : BPairCertificate B first second χd χa ud vd ua va)
    {δ : ℝ} (hδ : 0 < δ) :
    Disjoint (edgeTrace (B.a j) χa (ascCurve C) δ) (sheetFamily B.d) := by
  apply Set.disjoint_left.mpr
  rintro _ ⟨t, ht, rfl⟩ h
  obtain ⟨k', x, hx⟩ := mem_iUnion.mp h
  have hb := trim_inside hδ ht
  let s : unitInterval := ⟨t, ⟨hb.1.le, hb.2.le⟩⟩
  have hr := asc_edge_read C s
  have hs := congrArg (fun j' => B.a j' (C.pair.aArc (unitInterval.symm s))) (pair_j C)
  rw [← C.aArc_eq] at hr
  have h0 : 0 < (unitInterval.symm s).val := by
    change 0 < 1-t
    linarith [hb.2]
  have h1 : (unitInterval.symm s).val < 1 := by
    change 1-t < 1
    linarith [hb.1]
  exact C.pair.a_clean (unitInterval.symm s) h0 h1 k' x (hs.trans (hr.symm.trans hx.symm))

structure OriginalRooms (C : BPairCertificate B first second χd χa ud vd ua va) (δ : ℝ) where
  rd : ℝ
  ra : ℝ
  U_d : Set (T.N i 7)
  U_a : Set (T.N i 7)
  disjoint_rooms : Disjoint U_d U_a
  d_off : Disjoint U_d (sheetFamily B.a)
  a_off : Disjoint U_a (sheetFamily B.d)
  d_room : SheetRoom (B.d k) χd (descCurve C) δ rd U_d
  a_room : SheetRoom (B.a j) χa (ascCurve C) δ ra U_a

theorem original_rooms_at_radii (C : BPairCertificate B first second χd χa ud vd ua va)
    {δ rd ra : ℝ} (hδ : 0 < δ) (hrd : 0 < rd) (hra : 0 < ra)
    (hRd : descCurve C '' trim δ ⊆ ball (0 : ℂ) rd)
    (hRa : ascCurve C '' trim δ ⊆ ball (0 : ℂ) ra) :
    ∃ V : OriginalRooms C δ, V.rd = rd ∧ V.ra = ra := by
  obtain ⟨Vd, Va, hV, hDa, hAd, hd, ha⟩ :=
    separateSheetRooms (B.d k) (B.a j) χd χa
      (original_descending_embedding B k).injective (original_ascending_embedding B j).injective
      (curve_smooth C.descending).continuous (ascCurve_smooth C).continuous δ hrd hra hRd hRa
      (sheetFamily_closed B.d) (sheetFamily_closed B.a)
      (subset_iUnion (fun j' => range (B.a j')) j) (desc_trim_clean C hδ) (asc_trim_clean C hδ)
  exact ⟨⟨rd, ra, Vd, Va, hV, hDa, hAd, hd, ha⟩, rfl, rfl⟩

theorem original_rooms (C : BPairCertificate B first second χd χa ud vd ua va)
    (δ : ℝ) (hδ : 0 < δ) : Nonempty (OriginalRooms C δ) := by
  obtain ⟨rd, hrd, hRd⟩ := disk_radius (curve_smooth C.descending).continuous δ
  obtain ⟨ra, hra, hRa⟩ := disk_radius (ascCurve_smooth C).continuous δ
  obtain ⟨V, _, _⟩ := original_rooms_at_radii C hδ hrd hra hRd hRa
  exact ⟨V⟩

end Poincare4D.H3.OriginalMiddleEdge
