import TypeIIFirstHeightTarget
import TypeIIOpenRoom
import WhiteheadRotatedRelevel
import WhiteheadPlacedFlat

/-!
# CL-ACTUAL-TYPE-II-FIRST-HEIGHT: proof

* **Source read** (`sourceRead_tube`). If `spanMap p = tubeChart (u, ζ)` with `‖ζ‖ ≤ 2`, then the SAME placement
  reads `toPair (stdPath T (D + 1) w c)`. Here `c = G (diskTwist (u, conj (collarNormal u) · ζ))` and `‖c.2‖ = ‖ζ‖`.
  The proof writes the point in the disk-framed box chart and uses `stagePlacement_diskFramedBox`.
* **Successors are strictly inside** (`succ_strict`). A successor point is `stdPath T (D + 1) w c` with `‖c.2‖ < 2`,
  by `stdPath_succ`, `stdPattern_eq_chart` and `childChart_interior`.
* **The trace.** A source point hitting a successor tube lies in the original tube, by injectivity of the placement
  on the prototype region and the box image of the stage placement. So it lies on the edge or a hatch
  (`truncDisk_inter_preimage`). The edge reads normal norm `2`, which is excluded. On a hatch, the affine source
  coordinate has norm `< 2`, so the point is in the open hatch.
* **The height.** `exists_symmetric_cantor_exits` gives the exits `L ∓ W`. `exists_exitLevels_near` gives injective
  Cantor values near each. `exists_relevel_finset` produces `θ₁` on the nonempty pieces inside the open hatches.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIFirstHeight

open Set Metric
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters parameterGauge)
open Poincare4D.ActualDepthDesign (stdPath stdPath_succ injective_stdPath continuous_stdPath)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIOriginalChild (diskTwist)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox two)
open Poincare4D.ActualTypeIIDiskFramed (diskFramedBox)
open DS045CantorGapIntervals (closedGap)
open Poincare4D.BingShrinking.Whitehead.CantorExit (cantorExitLevels gapCentre gapHalfWidth)

/-! ### Small facts -/

theorem toPair_injective : Function.Injective toPair := fun a b h => by
  have h1 : (toPair a).1 = (toPair b).1 := congrArg Prod.fst h
  have h2 : (toPair a).2 = (toPair b).2 := congrArg Prod.snd h
  exact Prod.ext h1 (Subtype.ext h2)

theorem heightLift_proj (H : ℝ × ℝ → ℝ) (p : ℝ × ℝ) :
    ((heightLift H p).1, (heightLift H p).2.2) = spanMap p := rfl

theorem norm_heightLift_le {H : ℝ × ℝ → ℝ} {p : ℝ × ℝ} (hp : p ∈ spanDomain) :
    ‖(heightLift H p).2.2‖ ≤ 2 := by
  have h2 : (heightLift H p).2.2 = (spanMap p).2 := congrArg Prod.snd (heightLift_proj H p)
  rw [h2]
  linarith [norm_spanMap_snd_le hp.1]

/-! ### The source read -/

theorem sourceRead_tube (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) {p : ℝ × ℝ} {u : Real.Angle}
    {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) (hp : spanMap p = tubeChart (u, ζ)) :
    ∃ c : Parameters, sourceRead T D w L p = toPair (stdPath T (D + 1) w c) ∧ ‖(c.2 : ℂ)‖ = ‖ζ‖ := by
  let b : Parameters := (u, ⟨(starRingEnd ℂ) (collarNormal u) * ζ, by
    rw [mem_closedBall_zero_iff, norm_mul, Complex.norm_conj, norm_collarNormal, one_mul]; exact hζ⟩)
  have hn : collarNormal u * ((starRingEnd ℂ) (collarNormal u) * ζ) = ζ := by
    rw [← mul_assoc, Poincare4D.ActualTypeIIDiskFramed.collarNormal_mul_conj, one_mul]
  have hx : heightLift (fun _ => L) p = diskFramedBox L 1 (b.1, (b.2 : ℂ), 0) := by
    have h1 := heightLift_proj (fun _ => L) p
    rw [hp] at h1
    have e1 : (heightLift (fun _ => L) p).1 = (tubeChart (u, ζ)).1 := congrArg Prod.fst h1
    have e2 : (heightLift (fun _ => L) p).2.2 = (tubeChart (u, ζ)).2 := congrArg Prod.snd h1
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · rw [e1]; show _ = (tubeChart (u, collarNormal u * ((starRingEnd ℂ) (collarNormal u) * ζ))).1; rw [hn]
    · show L = L + 1 * 0; ring
    · rw [e2]; show _ = (tubeChart (u, collarNormal u * ((starRingEnd ℂ) (collarNormal u) * ζ))).2; rw [hn]
  refine ⟨parameterGauge true (T.sign D (T.children D w).1 (T.children D w).2) (diskTwist b), ?_, ?_⟩
  · show ((stagePlacement T D w (heightLift (fun _ => L) p)).1,
      (stagePlacement T D w (heightLift (fun _ => L) p)).2.2) = _
    rw [hx, Poincare4D.ActualTypeIIStagePlacement.stagePlacement_diskFramedBox]
    rfl
  · rw [Poincare4D.ActualTypeIIOriginalChild.norm_gauge_diskTwist]
    show ‖(starRingEnd ℂ) (collarNormal u) * ζ‖ = ‖ζ‖
    rw [norm_mul, Complex.norm_conj, norm_collarNormal, one_mul]

/-! ### Successor tubes are strictly inside the child -/

theorem succ_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (v : Succ T D w) (a : Parameters) :
    ∃ c : Parameters, stdPath T (D + 1 + 1) v.val a = stdPath T (D + 1) w c ∧ ‖(c.2 : ℂ)‖ < 2 := by
  refine ⟨Poincare4D.ActualDepthDesign.stdPattern (T.sign (D + 1) (T.children (D + 1) v.val).1)
    (T.children (D + 1) v.val).2 a, ?_, ?_⟩
  · rw [stdPath_succ, Function.comp_apply]
    exact congrArg (fun w' => stdPath T (D + 1) w' (Poincare4D.ActualDepthDesign.stdPattern
      (T.sign (D + 1) (T.children (D + 1) v.val).1) (T.children (D + 1) v.val).2 a)) v.property
  · rw [Poincare4D.ActualDesignDatum.stdPattern_eq_chart]
    exact Poincare4D.ActualDesignDatum.childChart_interior _ _ _

theorem succ_read_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (v : Succ T D w) {c : Parameters}
    (h : toPair (stdPath T (D + 1) w c) ∈ tubeOf T (D + 1 + 1) v.val) : ‖(c.2 : ℂ)‖ < 2 := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h
  obtain ⟨c', hc', hlt⟩ := succ_strict T D w v a
  rw [hc'] at ha
  have := injective_stdPath T (D + 1) w (toPair_injective ha)
  rw [← this]
  exact hlt

theorem succ_sub_child (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (v : Succ T D w) :
    tubeOf T (D + 1 + 1) v.val ⊆ tubeOf T (D + 1) w := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨c, hc, -⟩ := succ_strict T D w v a
  exact ⟨_, ⟨c, hc.symm⟩, rfl⟩


/-! ### The hatches are affine images of the closed disk -/

/-- The affine map `z ↦ (a + b·Re z, c + d·Im z)` as a homeomorphism. -/
def affHomeo (a b c d : ℝ) (hb : b ≠ 0) (hd : d ≠ 0) : ℂ ≃ₜ ℝ × ℝ where
  toFun z := (a + b * z.re, c + d * z.im)
  invFun q := (((q.1 - a) / b : ℝ) : ℂ) + (((q.2 - c) / d : ℝ) : ℂ) * Complex.I
  left_inv z := by
    apply Complex.ext <;> simp <;> field_simp
  right_inv q := by
    ext <;> simp <;> field_simp <;> ring
  continuous_toFun := by
    exact (continuous_const.add (continuous_const.mul Complex.continuous_re)).prodMk
      (continuous_const.add (continuous_const.mul Complex.continuous_im))
  continuous_invFun := by
    exact (Complex.continuous_ofReal.comp ((continuous_fst.sub continuous_const).div_const _)).add
      ((Complex.continuous_ofReal.comp ((continuous_snd.sub continuous_const).div_const _)).mul continuous_const)

theorem wtεwtr_ne : wtε * wtr ≠ 0 := by norm_num [wtε, wtr]
theorem fourwtr_ne : 4 * wtr ≠ 0 := by norm_num [wtr]

/-- The affine source coordinate of the lower hatch. -/
def lowMap (z : ℂ) : ℝ × ℝ := ((1 / 8 : ℝ) + wtε * wtr * z.re, 4 * wtr * z.im)

/-- The affine source coordinate of the upper hatch. -/
def highMap (z : ℂ) : ℝ × ℝ := (2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re, -(4 * wtr * z.im))

theorem isOpenMap_lowMap : IsOpenMap lowMap := by
  have : lowMap = affHomeo (1 / 8) (wtε * wtr) 0 (4 * wtr) wtεwtr_ne fourwtr_ne := by
    funext z; simp [lowMap, affHomeo]
  rw [this]; exact (affHomeo _ _ _ _ _ _).isOpenMap

theorem isOpenMap_highMap : IsOpenMap highMap := by
  have : highMap = affHomeo (2 * Real.pi - 1 / 8) (-(wtε * wtr)) 0 (-(4 * wtr)) (neg_ne_zero.2 wtεwtr_ne)
      (neg_ne_zero.2 fourwtr_ne) := by
    funext z
    refine Prod.ext ?_ ?_
    · show 2 * Real.pi - 1 / 8 - wtε * wtr * z.re = (2 * Real.pi - 1 / 8) + -(wtε * wtr) * z.re
      ring
    · show -(4 * wtr * z.im) = 0 + -(4 * wtr) * z.im
      ring
  rw [this]; exact (affHomeo _ _ _ _ _ _).isOpenMap

theorem hatch_false : hatch false = spanHatchLow 2 := rfl
theorem hatch_true : hatch true = spanHatchHigh 2 := rfl

theorem hatch_subset_truncDisk (h : Bool) : hatch h ⊆ truncDisk 2 := by
  cases h
  · exact spanHatchLow_subset_truncDisk le_rfl
  · exact spanHatchHigh_subset_truncDisk le_rfl

theorem hatch_subset_spanDomain (h : Bool) : hatch h ⊆ spanDomain := fun _ hp => (hatch_subset_truncDisk h hp).1

theorem isCompact_hatch (h : Bool) : IsCompact (hatch h) := by
  cases h
  · exact isCompact_spanHatchLow 2
  · exact isCompact_spanHatchHigh 2

/-! ### Strict room in the hatches -/

theorem lowRead_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (v : Succ T D w) {z : ℂ}
    (hz : ‖z‖ ≤ 2) (h : sourceRead T D w L (lowMap z) ∈ tubeOf T (D + 1 + 1) v.val) : ‖z‖ < 2 := by
  obtain ⟨c, hc, hn⟩ := sourceRead_tube T D w L hz (spanMap_hatchLow_apply hz)
  have hc' : sourceRead T D w L (lowMap z) = toPair (stdPath T (D + 1) w c) := hc
  rw [hc'] at h
  have := succ_read_strict T D w v h
  rwa [hn] at this

theorem highRead_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (v : Succ T D w) {z : ℂ}
    (hz : ‖z‖ ≤ 2) (h : sourceRead T D w L (highMap z) ∈ tubeOf T (D + 1 + 1) v.val) : ‖z‖ < 2 := by
  obtain ⟨c, hc, hn⟩ := sourceRead_tube T D w L hz (spanMap_hatchHigh_apply hz)
  have hc' : sourceRead T D w L (highMap z) = toPair (stdPath T (D + 1) w c) := hc
  rw [hc'] at h
  have := succ_read_strict T D w v h
  rwa [hn] at this

theorem successorPiece_subset_interior (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ)
    (i : Bool × Succ T D w) : successorPiece T D w L i ⊆ interior (hatch i.1) := by
  obtain ⟨h, v⟩ := i
  rintro p ⟨hp, hread⟩
  cases h
  · rw [hatch_false] at hp ⊢
    obtain ⟨z, hz, rfl⟩ := hp
    have hz2 := lowRead_strict T D w L v (mem_closedBall_zero_iff.1 hz) hread
    exact interior_maximal (image_mono ball_subset_closedBall) (isOpenMap_lowMap _ isOpen_ball)
      ⟨z, mem_ball_zero_iff.2 hz2, rfl⟩
  · rw [hatch_true] at hp ⊢
    obtain ⟨z, hz, rfl⟩ := hp
    have hz2 := highRead_strict T D w L v (mem_closedBall_zero_iff.1 hz) hread
    exact interior_maximal (image_mono ball_subset_closedBall) (isOpenMap_highMap _ isOpen_ball)
      ⟨z, mem_ball_zero_iff.2 hz2, rfl⟩

/-! ### The exhaustive trace -/

theorem truncEdge_eq_range : truncEdge 2 = range (innerCircleMap 2) := by
  rw [truncEdge_eq (by norm_num) le_rfl, range_innerCircleMap]

theorem trace_iff (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (v : Succ T D w) {p : ℝ × ℝ}
    (hp : p ∈ truncDisk 2) :
    sourceRead T D w L p ∈ tubeOf T (D + 1 + 1) v.val ↔ ∃ h : Bool, p ∈ successorPiece T D w L (h, v) := by
  constructor
  · intro hread
    have hxr : ‖(heightLift (fun _ => L) p).2.2‖ ≤ 2 := norm_heightLift_le hp.1
    obtain ⟨J, Fdisk, -, -, hinj, hbox, -, -, -⟩ :=
      Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds T D w (W := 2) (w₀ := 1) one_pos one_lt_two L
    have hPx : stagePlacement T D w (heightLift (fun _ => L) p) ∈ stageBox T D w L 1 := by
      refine ⟨succ_sub_child T D w v hread, ?_⟩
      rw [Poincare4D.ActualTypeIIStagePlacement.stagePlacement_of_le T D w hxr]
      show L ∈ Icc (L - 1) (L + 1)
      constructor <;> linarith
    rw [← hbox] at hPx
    obtain ⟨y, hy, hyx⟩ := hPx
    have hyx' : y = heightLift (fun _ => L) p :=
      hinj (Poincare4D.ActualTypeIIStagePlacement.spanBox_subset_region L 1 hy) hxr hyx
    have htube : spanMap p ∈ spanClosedTube 2 := by
      have h1 := hy.1
      rw [hyx'] at h1
      exact h1
    have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, htube⟩
    rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
    rcases hmem with (hedge | hlow) | hhigh
    · exfalso
      rw [truncEdge_eq_range] at hedge
      obtain ⟨u, rfl⟩ := hedge
      have hζ : ‖((2 : ℝ) : ℂ) * collarNormal u‖ ≤ 2 := by
        rw [norm_mul, norm_collarNormal, mul_one]; simp
      obtain ⟨c, hc, hn⟩ := sourceRead_tube T D w L hζ (spanMap_innerCircleMap (by norm_num) le_rfl u)
      rw [hc] at hread
      have h2 := succ_read_strict T D w v hread
      rw [hn, norm_mul, norm_collarNormal, mul_one] at h2
      norm_num at h2
    · exact ⟨false, hlow, hread⟩
    · exact ⟨true, hhigh, hread⟩
  · rintro ⟨h, -, hread⟩
    exact hread

/-! ### Compactness and disjointness of the pieces -/

theorem continuous_heightLift_const (L : ℝ) : Continuous (heightLift (fun _ => L)) :=
  (Real.Angle.continuous_coe.comp continuous_fst).prodMk (continuous_const.prodMk
    ((Complex.continuous_ofReal.comp continuous_snd).mul (continuous_WI.comp continuous_fst)))

theorem continuousOn_sourceRead (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) :
    ContinuousOn (sourceRead T D w L) spanDomain := by
  obtain ⟨E, hreg, -, -, heq, -⟩ := Poincare4D.ActualTypeIIOpenRoom.stageOpenRoom_holds T D w
  have hmaps : MapsTo (heightLift (fun _ => L)) spanDomain E.source := fun p hp => hreg (norm_heightLift_le hp)
  have hcE : ContinuousOn (fun p => E (heightLift (fun _ => L) p)) spanDomain :=
    E.continuousOn.comp (continuous_heightLift_const L).continuousOn hmaps
  have hc2 : ContinuousOn (fun p => ((E (heightLift (fun _ => L) p)).1, (E (heightLift (fun _ => L) p)).2.2))
      spanDomain :=
    (continuous_fst.comp_continuousOn hcE).prodMk ((continuous_snd.comp continuous_snd).comp_continuousOn hcE)
  refine hc2.congr fun p hp => ?_
  show ((stagePlacement T D w (heightLift (fun _ => L) p)).1, (stagePlacement T D w (heightLift (fun _ => L) p)).2.2) =
    ((E (heightLift (fun _ => L) p)).1, (E (heightLift (fun _ => L) p)).2.2)
  rw [heq _ (norm_heightLift_le hp)]

theorem continuous_toPair : Continuous toPair := continuous_fst.prodMk (continuous_subtype_val.comp continuous_snd)

theorem isClosed_tubeOf (T : LevelTree) (n : ℕ) (v : Vertex T n) : IsClosed (tubeOf T n v) := by
  have : tubeOf T n v = range (toPair ∘ stdPath T n v) := by rw [range_comp]; rfl
  rw [this]
  exact (isCompact_range (continuous_toPair.comp (continuous_stdPath T n v))).isClosed

theorem isCompact_successorPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (i : Bool × Succ T D w) :
    IsCompact (successorPiece T D w L i) :=
  (isCompact_hatch i.1).of_isClosed_subset
    (((continuousOn_sourceRead T D w L).mono (hatch_subset_spanDomain i.1)).preimage_isClosed_of_isClosed
      (isCompact_hatch i.1).isClosed (isClosed_tubeOf T _ _)) inter_subset_left

theorem disjoint_hatch {h h' : Bool} (hh : h ≠ h') : Disjoint (hatch h) (hatch h') := by
  cases h <;> cases h'
  · exact absurd rfl hh
  · exact disjoint_spanHatchLow_spanHatchHigh le_rfl
  · exact (disjoint_spanHatchLow_spanHatchHigh le_rfl).symm
  · exact absurd rfl hh

theorem disjoint_successorPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) {i j : Bool × Succ T D w}
    (hij : i ≠ j) : Disjoint (successorPiece T D w L i) (successorPiece T D w L j) := by
  by_cases h1 : i.1 = j.1
  · have h2 : i.2.val ≠ j.2.val := fun h => hij (Prod.ext h1 (Subtype.ext h))
    have hd := Poincare4D.ActualDepthDesign.disjoint_stdPath T (D + 1 + 1) h2
    have ht : Disjoint (tubeOf T (D + 1 + 1) i.2.val) (tubeOf T (D + 1 + 1) j.2.val) :=
      (Set.disjoint_image_iff toPair_injective).2 hd
    exact (ht.preimage _).mono inter_subset_right inter_subset_right
  · exact (disjoint_hatch h1).mono inter_subset_left inter_subset_left


/-! ### Height facts on the original disk -/

theorem hatch_subset_truncInner (h : Bool) : hatch h ⊆ truncInner 2 := by
  cases h
  · exact spanHatchLow_subset_truncInner le_rfl
  · exact spanHatchHigh_subset_truncInner le_rfl

theorem not_mem_hatch_of_truncEdge {p : ℝ × ℝ} (hp : p ∈ truncEdge 2) (h : Bool) : p ∉ hatch h := fun hh =>
  Set.disjoint_left.1 (disjoint_truncInner_truncEdge 2) (hatch_subset_truncInner h hh) hp

theorem clasp_not_mem_high {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) : ((r, 0) : ℝ × ℝ) ∉ hatch true := by
  rw [hatch_true]
  rintro ⟨z, hz, heq⟩
  have h1 : 2 * Real.pi - (1 / 8 : ℝ) - wtε * wtr * z.re = r := congrArg Prod.fst heq
  have hre := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  have hπ := pi_gt'
  have hc : wtε * wtr = 1 / 8192 := by norm_num [wtε, wtr]
  rw [hc] at h1
  have := abs_le.1 hre
  linarith [hr.2]

theorem clasp_shift_not_mem_low {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    ((r + 2 * Real.pi, 0) : ℝ × ℝ) ∉ hatch false := by
  rw [hatch_false]
  rintro ⟨z, hz, heq⟩
  have h1 : (1 / 8 : ℝ) + wtε * wtr * z.re = r + 2 * Real.pi := congrArg Prod.fst heq
  have hre := (Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz)
  have hπ := pi_gt'
  have hc : wtε * wtr = 1 / 8192 := by norm_num [wtε, wtr]
  rw [hc] at h1
  have := abs_le.1 hre
  linarith [hr.1]

theorem boxHeight_clasp_nonpos {W : ℝ} (hW : 0 ≤ W) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    boxHeight W (r, 0) ≤ 0 := by
  show boxPhi W (spanHeight 1 (r, 0)) ≤ 0
  rw [boxPhi_of_nonpos (spanHeight_clasp_nonpos hr)]
  exact neg_nonpos.2 (mul_nonneg hW (clamp01_nonneg _))

theorem boxHeight_clasp_shift_nonneg {W : ℝ} (hW : 0 ≤ W) {r : ℝ} (hr : r ∈ Icc (-(1 / 8) : ℝ) (1 / 8)) :
    0 ≤ boxHeight W (r + 2 * Real.pi, 0) := by
  show 0 ≤ boxPhi W (spanHeight 1 (r + 2 * Real.pi, 0))
  rw [boxPhi_of_nonneg (spanHeight_clasp_shift_nonneg hr)]
  exact mul_nonneg hW (clamp01_nonneg _)

/-! ### The main theorem -/

noncomputable instance (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Fintype (Succ T D w) := by
  classical
  unfold Succ
  exact Subtype.fintype _

/-- **The first Cantor-height refinement on the SAME original signed child** (frozen
`firstHeightRefinementTarget`). -/
theorem firstHeightRefinement_holds : firstHeightRefinementTarget := by
  classical
  intro T D w e ε hε
  have hw₀ : 0 < gapHalfWidth e := CantorExit.gapHalfWidth_pos e
  refine ⟨fun i => ⟨isCompact_successorPiece T D w _ i, successorPiece_subset_interior T D w _ i⟩,
    fun i j hij => disjoint_successorPiece T D w _ hij, fun v p hp => trace_iff T D w _ v hp, ?_⟩
  set L := gapCentre e with hL
  set w₀ := gapHalfWidth e with hw₀def
  have hgap : Icc (L - w₀) (L + w₀) = closedGap e := by
    rw [hL, hw₀def, CantorExit.gapCentre_sub, CantorExit.gapCentre_add]
    rfl
  -- the two symmetric exits
  obtain ⟨η, hη, hηε, -, hlow, hhigh⟩ := CantorExit.exists_symmetric_cantor_exits e ε hε
  set W := w₀ + η with hWdef
  have hLW : L - W = DS045CantorGapIntervals.leftEndpoint e - η := by
    rw [hWdef, ← CantorExit.gapCentre_sub]; ring
  have hLW' : L + W = DS045CantorGapIntervals.rightEndpoint e + η := by
    rw [hWdef, ← CantorExit.gapCentre_add]; ring
  have hWpos : 0 < W := by linarith
  set κ := η / 2 with hκdef
  have hκ : 0 < κ := by linarith
  have hκη : κ < W - w₀ := by linarith
  have hκW : κ < W := by linarith
  -- injective Cantor exit values near each base exit
  obtain ⟨yL, hyLi, hyL⟩ := CantorExit.exists_exitLevels_near (x := L - W) (by rw [hLW]; exact hlow.1.1) hκ ∅
  obtain ⟨yH, hyHi, hyH⟩ := CantorExit.exists_exitLevels_near (x := L + W) (by rw [hLW']; exact hhigh.1.1) hκ ∅
  let code : Succ T D w → ℕ := fun v => ((v.val : Fin _) : ℕ)
  have hcode : Function.Injective code := fun v v' h => Subtype.ext (Fin.ext h)
  let a : Bool × Succ T D w → ℝ := fun i => if i.1 then yH (code i.2) else yL (code i.2)
  let c : Bool × Succ T D w → ℝ := fun i => if i.1 then L + W else L - W
  have ha_near : ∀ i, |a i - c i| < κ := by
    rintro ⟨h, v⟩
    cases h
    · exact (hyL _).2.1
    · exact (hyH _).2.1
  have ha_exit : ∀ i, a i ∈ cantorExitLevels := by
    rintro ⟨h, v⟩
    cases h
    · exact (hyL _).1
    · exact (hyH _).1
  have ha_inj : Function.Injective a := by
    rintro ⟨h, v⟩ ⟨h', v'⟩ heq
    have n1 := ha_near (h, v)
    have n2 := ha_near (h', v')
    cases h <;> cases h'
    · exact Prod.ext rfl (hcode (hyLi heq))
    · simp only [a, c, Bool.false_eq_true, ↓reduceIte] at heq n1 n2
      rw [heq] at n1
      have := abs_lt.1 n1; have := abs_lt.1 n2
      linarith
    · simp only [a, c, Bool.false_eq_true, ↓reduceIte] at heq n1 n2
      rw [heq] at n1
      have := abs_lt.1 n1; have := abs_lt.1 n2
      linarith
    · exact Prod.ext rfl (hcode (hyHi heq))
  -- the finite releveling on the nonempty pieces, inside the open hatches
  let K := successorPiece T D w L
  let s : Finset (Bool × Succ T D w) := Finset.univ.filter (fun i => (K i).Nonempty)
  let θ : ℝ × ℝ → ℝ := fun p => L + boxHeight W p
  have hθ : Continuous θ := continuous_const.add (continuous_boxHeight W)
  have hθc : ∀ i ∈ s, ∀ x ∈ interior (hatch i.1), θ x = c i := by
    rintro ⟨h, v⟩ - x hx
    have hx' := interior_subset hx
    cases h
    · rw [hatch_false] at hx'
      show L + boxHeight W x = L - W
      rw [boxHeight_of_hatchLow W le_rfl hx']
      ring
    · rw [hatch_true] at hx'
      show L + boxHeight W x = L + W
      rw [boxHeight_of_hatchHigh W le_rfl hx']
  obtain ⟨r, hr, hrU, θ₁, hθ₁c, hθ₁K, hθ₁out, hθ₁M⟩ :=
    exists_relevel_finset (θ := θ) hθ s (K := K) (U := fun i => interior (hatch i.1)) (c := c) (v := a)
      (fun i _ => isCompact_successorPiece T D w L i) (fun i hi => (Finset.mem_filter.1 hi).2)
      (fun _ _ => isOpen_interior) (fun i _ => successorPiece_subset_interior T D w L i) hθc
      (fun i _ j _ hij => disjoint_successorPiece T D w L hij) hκ.le (fun i _ => (ha_near i).le)
  -- derived facts about θ₁
  have hpiece : ∀ i, ∀ p ∈ K i, θ₁ p = a i := by
    intro i p hp
    exact hθ₁K i (Finset.mem_filter.2 ⟨Finset.mem_univ _, ⟨p, hp⟩⟩) p hp
  have hout : ∀ p, p ∉ interior (hatch true) → p ∉ interior (hatch false) → θ₁ p = θ p := by
    intro p h1 h2
    refine hθ₁out p fun i hi hpi => ?_
    have := hrU i hi hpi
    cases hb : i.1
    · rw [hb] at this; exact h2 this
    · rw [hb] at this; exact h1 this
  have hnot : ∀ p, p ∉ hatch true → p ∉ hatch false → θ₁ p = θ p := fun p h1 h2 =>
    hout p (fun h => h1 (interior_subset h)) (fun h => h2 (interior_subset h))
  have hlowb : ∀ p ∈ hatch false, θ₁ p ≤ L - W + κ := by
    intro p hp
    have h1 := (abs_le.1 (hθ₁M p)).2
    have h2 : θ p = L - W := by
      show L + boxHeight W p = L - W
      rw [hatch_false] at hp
      rw [boxHeight_of_hatchLow W le_rfl hp]
      ring
    linarith
  have hhighb : ∀ p ∈ hatch true, L + W - κ ≤ θ₁ p := by
    intro p hp
    have h1 := (abs_le.1 (hθ₁M p)).1
    have h2 : θ p = L + W := by
      show L + boxHeight W p = L + W
      rw [hatch_true] at hp
      rw [boxHeight_of_hatchHigh W le_rfl hp]
    linarith
  have hedge : ∀ p ∈ truncEdge 2, θ₁ p = L := by
    intro p hp
    rw [hnot p (not_mem_hatch_of_truncEdge hp true) (not_mem_hatch_of_truncEdge hp false)]
    show L + boxHeight W p = L
    rw [boxHeight_of_truncEdge W (by norm_num) le_rfl hp, add_zero]
  have hsep : ∀ r ∈ Icc (-(1 / 8) : ℝ) (1 / 8), θ₁ (r, 0) ≠ θ₁ (r + 2 * Real.pi, 0) := by
    intro r hr
    have hb1 := boxHeight_clasp_nonpos hWpos.le hr
    have hb2 := boxHeight_clasp_shift_nonneg hWpos.le hr
    have hb3 := boxHeight_clasp_lt hWpos hr
    apply ne_of_lt
    by_cases h1 : ((r, 0) : ℝ × ℝ) ∈ hatch false
    · have e1 := hlowb _ h1
      by_cases h2 : ((r + 2 * Real.pi, 0) : ℝ × ℝ) ∈ hatch true
      · have e2 := hhighb _ h2
        linarith
      · have e2 := hnot _ h2 (clasp_shift_not_mem_low hr)
        have : θ (r + 2 * Real.pi, 0) = L + boxHeight W (r + 2 * Real.pi, 0) := rfl
        linarith
    · have e1 := hnot _ (clasp_not_mem_high hr) h1
      have : θ (r, 0) = L + boxHeight W (r, 0) := rfl
      by_cases h2 : ((r + 2 * Real.pi, 0) : ℝ × ℝ) ∈ hatch true
      · have e2 := hhighb _ h2
        linarith
      · have e2 := hnot _ h2 (clasp_shift_not_mem_low hr)
        have : θ (r + 2 * Real.pi, 0) = L + boxHeight W (r + 2 * Real.pi, 0) := rfl
        linarith
  have hgapiff : ∀ p ∈ truncDisk 2, (spanMap p ∈ spanClosedTube 2 ∧ θ₁ p ∈ closedGap e) ↔ p ∈ truncEdge 2 := by
    intro p hp
    constructor
    · rintro ⟨htube, hg⟩
      rw [← hgap] at hg
      have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := ⟨hp, htube⟩
      rw [truncDisk_inter_preimage (by norm_num) le_rfl] at hmem
      rcases hmem with (he | hl) | hh
      · exact he
      · have := hlowb p hl; linarith [hg.1]
      · have := hhighb p hh; linarith [hg.2]
    · intro he
      have hmem : p ∈ truncDisk 2 ∩ spanMap ⁻¹' spanClosedTube 2 := by
        rw [truncDisk_inter_preimage (by norm_num) le_rfl]; exact Or.inl (Or.inl he)
      refine ⟨hmem.2, ?_⟩
      rw [hedge p he]
      exact CantorExit.gapCentre_mem_closedGap e
  -- the actual box, room and marks
  obtain ⟨J, Fdisk, hJ, hF, hinj, hbox, -, hcirc, -⟩ :=
    Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds T D w (W := W) (w₀ := w₀) hw₀ (by linarith) L
  obtain ⟨E, hreg, hcap, hspan, heq, hh⟩ := Poincare4D.ActualTypeIIOpenRoom.stageOpenRoom_holds T D w
  have hstage : stageBox T D w L w₀ = {x : Ambient | (x.1, x.2.2) ∈ tubeOf T (D + 1) w ∧ x.2.1 ∈ closedGap e} := by
    ext x
    show _ ∧ _ ↔ _ ∧ _
    rw [hgap]
    rfl
  have hmark : ∀ u : Real.Angle, stagePlacement T D w (heightLift θ₁ (innerCircleMap 2 u)) =
      ((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) := by
    intro u
    have hu : innerCircleMap 2 u ∈ truncEdge 2 := truncEdge_eq_range ▸ mem_range_self u
    have e1 : heightLift θ₁ (innerCircleMap 2 u) = boxLift W L (innerCircleMap 2 u) := by
      refine Prod.ext rfl (Prod.ext ?_ rfl)
      show θ₁ (innerCircleMap 2 u) = L + boxHeight W (innerCircleMap 2 u)
      rw [hedge _ hu, boxHeight_of_truncEdge W (by norm_num) le_rfl hu, add_zero]
    rw [e1, hcirc]
  have hdisk_region : heightLift θ₁ '' truncDisk 2 ⊆ {x : Ambient | ‖x.2.2‖ ≤ 2} := by
    rintro _ ⟨p, hp, rfl⟩
    exact norm_heightLift_le hp.1
  have hflat : Poincare4D.BingShrinking.IsFlatTwoCell (stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2)) := by
    have h0 := isFlatTwoCell_heightLift_truncDisk (R := 2) (by norm_num) le_rfl hθ₁c hsep
    have h1 := Poincare4D.BingShrinking.Whitehead.IsFlatTwoCell.image_of_openOn h0 E.open_source
      (hdisk_region.trans hreg) E.continuousOn E.injOn (fun V hV hVs => E.isOpen_image_of_subset_source hV hVs)
    have himg : E '' (heightLift θ₁ '' truncDisk 2) = stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2) :=
      Set.image_congr fun x hx => heq x (hdisk_region hx)
    rwa [himg] at h1
  have hinter : stagePlacement T D w '' (heightLift θ₁ '' truncDisk 2) ∩ stageBox T D w L w₀ =
      range (fun u : Real.Angle => (((Fdisk (u, two)).1, L, ((Fdisk (u, two)).2 : ℂ)) : Ambient)) := by
    rw [← hbox, ← hinj.image_inter hdisk_region (Poincare4D.ActualTypeIIStagePlacement.spanBox_subset_region L w₀)]
    have hcut : heightLift θ₁ '' truncDisk 2 ∩ spanBox 2 L w₀ = heightLift θ₁ '' truncEdge 2 := by
      ext x
      constructor
      · rintro ⟨⟨p, hp, rfl⟩, hbx⟩
        have hpe : p ∈ truncEdge 2 := by
          refine (hgapiff p hp).1 ⟨hbx.1, ?_⟩
          rw [← hgap]
          exact hbx.2
        exact ⟨p, hpe, rfl⟩
      · rintro ⟨p, hpe, rfl⟩
        have hp := truncEdge_subset_truncDisk (R := 2) (by norm_num) le_rfl hpe
        obtain ⟨h1, h2⟩ := (hgapiff p hp).2 hpe
        refine ⟨⟨p, hp, rfl⟩, h1, ?_⟩
        rw [hgap]
        exact h2
    rw [hcut, truncEdge_eq_range, ← Set.range_comp, ← Set.range_comp]
    exact congrArg Set.range (funext fun u => hmark u)
  refine ⟨W, κ, θ₁, a, by linarith, by linarith, by rw [hLW]; exact hlow, by rw [hLW']; exact hhigh, hκ, hκη,
    hθ₁c, ha_inj, ha_exit, ha_near, hpiece, hθ₁M, hout, hsep, hedge, hgapiff, hstage, hbox,
    J, Fdisk, E, hJ, hF, fun b => ?_, hreg, hcap, hspan, heq, hh, ?_, hmark, hflat, hinter⟩
  · rw [hF, J.apply_symm_apply]
  · rintro _ ⟨p, hp, rfl⟩
    exact hreg (norm_heightLift_le hp)

end Poincare4D.ActualTypeIIFirstHeight
