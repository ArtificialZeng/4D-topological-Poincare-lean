import TypeIIDescendantTraceTarget
import TypeIIFirstHeight

/-!
# CL-ACTUAL-TYPE-II-DESCENDANT-TRACE: proof

* **Strictness at every depth** (`desc_strict`). By `stdPath_ancestor` and the ancestor proof, a depth-`(j + 1)`
  descendant point is `stdPath T (D + 1) w c` with `c = relStd …`, and `‖c.2‖ < 2` by `relStd_succ_interior`.
* **Pieces, trace, compactness, disjointness.** These are the first-height arguments with this strictness.
  - The disk-framed read of `tubeChart (u, ζ)` has old norm `‖ζ‖` (`sourceRead_tube`). So the edge (`‖ζ‖ = 2`) is
    excluded, and hatch points have `‖z‖ < 2`.
  - A truncated-disk point read into the child tube lies over the ORIGINAL tube (`stagePlacement_holds`).
  - Disjointness at depth `D + 1 + (j + 1)` is `disjoint_stdPath`.
* **Nesting** (`desc_nested`).
  - The parent open set `U = toPair '' (stdPath (par v) '' interiorP)` is open, by invariance of domain in `S¹ × ℂ`
    (`isOpen_image_openTorus`, `DepthTubes`).
  - `U` lies in the parent tube, and it contains the child's read by `stdPath_succ` and `stdPattern_interior`.
  - `sourceRead` is continuous at points of the open hatch interior (`continuousOn_sourceRead` on `spanDomain`).
    So the child point has an open source neighbourhood inside the parent piece.
  - Global continuity of `stagePlacement` is never used.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDescendantTrace

open Set Metric Topology Filter
open Poincare4D.ActualSignedRamifiedDesignBridge (Parameters)
open Poincare4D.ActualDepthDesign (stdPath stdPath_succ injective_stdPath continuous_stdPath stdPath_ancestor
  relStd_succ_interior interiorP)
open Poincare4D.FiniteBranchingPlumbingTower (LevelTree Vertex)
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualDesignOpenCharts (toPair)
open Poincare4D.ActualTypeIIStagePlacement (stagePlacement stageBox)
open Poincare4D.ActualTypeIIFirstHeight (Succ tubeOf hatch sourceRead successorPiece lowMap highMap
  toPair_injective sourceRead_tube hatch_false hatch_true isOpenMap_lowMap isOpenMap_highMap hatch_subset_spanDomain
  isCompact_hatch isClosed_tubeOf continuousOn_sourceRead disjoint_hatch truncEdge_eq_range norm_heightLift_le)

/-! ### Strictness at every depth -/

theorem desc_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) (v : Desc T D w j) (a : Parameters) :
    ∃ c : Parameters, stdPath T (D + 1 + (j + 1)) v.val a = stdPath T (D + 1) w c ∧ ‖(c.2 : ℂ)‖ < 2 := by
  refine ⟨Poincare4D.ActualDepthDesign.relStd T (D + 1) (j + 1) v.val a, ?_, relStd_succ_interior T (D + 1) j v.val a⟩
  rw [stdPath_ancestor T (D + 1) (j + 1) v.val, Function.comp_apply, v.property]

theorem desc_read_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) (v : Desc T D w j)
    {c : Parameters} (h : toPair (stdPath T (D + 1) w c) ∈ tubeOf T (D + 1 + (j + 1)) v.val) : ‖(c.2 : ℂ)‖ < 2 := by
  obtain ⟨_, ⟨a, rfl⟩, ha⟩ := h
  obtain ⟨c', hc', hlt⟩ := desc_strict T D w j v a
  rw [hc'] at ha
  have := injective_stdPath T (D + 1) w (toPair_injective ha)
  rw [← this]
  exact hlt

theorem desc_sub_child (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (j : ℕ) (v : Desc T D w j) :
    tubeOf T (D + 1 + (j + 1)) v.val ⊆ tubeOf T (D + 1) w := by
  rintro _ ⟨_, ⟨a, rfl⟩, rfl⟩
  obtain ⟨c, hc, -⟩ := desc_strict T D w j v a
  exact ⟨_, ⟨c, hc.symm⟩, rfl⟩

/-! ### The pieces lie in the open hatches -/

theorem lowRead_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) (v : Desc T D w j) {z : ℂ}
    (hz : ‖z‖ ≤ 2) (h : sourceRead T D w L (lowMap z) ∈ tubeOf T (D + 1 + (j + 1)) v.val) : ‖z‖ < 2 := by
  obtain ⟨c, hc, hn⟩ := sourceRead_tube T D w L hz (spanMap_hatchLow_apply hz)
  have hc' : sourceRead T D w L (lowMap z) = toPair (stdPath T (D + 1) w c) := hc
  rw [hc'] at h
  have := desc_read_strict T D w j v h
  rwa [hn] at this

theorem highRead_strict (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) (v : Desc T D w j) {z : ℂ}
    (hz : ‖z‖ ≤ 2) (h : sourceRead T D w L (highMap z) ∈ tubeOf T (D + 1 + (j + 1)) v.val) : ‖z‖ < 2 := by
  obtain ⟨c, hc, hn⟩ := sourceRead_tube T D w L hz (spanMap_hatchHigh_apply hz)
  have hc' : sourceRead T D w L (highMap z) = toPair (stdPath T (D + 1) w c) := hc
  rw [hc'] at h
  have := desc_read_strict T D w j v h
  rwa [hn] at this

theorem descPiece_subset_interior (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ)
    (i : Bool × Desc T D w j) : descPiece T D w L j i ⊆ interior (hatch i.1) := by
  obtain ⟨h, v⟩ := i
  rintro p ⟨hp, hread⟩
  cases h
  · rw [hatch_false] at hp ⊢
    obtain ⟨z, hz, rfl⟩ := hp
    have hz2 := lowRead_strict T D w L j v (mem_closedBall_zero_iff.1 hz) hread
    exact interior_maximal (image_mono ball_subset_closedBall) (isOpenMap_lowMap _ isOpen_ball)
      ⟨z, mem_ball_zero_iff.2 hz2, rfl⟩
  · rw [hatch_true] at hp ⊢
    obtain ⟨z, hz, rfl⟩ := hp
    have hz2 := highRead_strict T D w L j v (mem_closedBall_zero_iff.1 hz) hread
    exact interior_maximal (image_mono ball_subset_closedBall) (isOpenMap_highMap _ isOpen_ball)
      ⟨z, mem_ball_zero_iff.2 hz2, rfl⟩

/-! ### The exact trace -/

theorem desc_trace_iff (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) (v : Desc T D w j)
    {p : ℝ × ℝ} (hp : p ∈ truncDisk 2) :
    sourceRead T D w L p ∈ tubeOf T (D + 1 + (j + 1)) v.val ↔ ∃ h : Bool, p ∈ descPiece T D w L j (h, v) := by
  constructor
  · intro hread
    have hxr : ‖(heightLift (fun _ => L) p).2.2‖ ≤ 2 := norm_heightLift_le hp.1
    obtain ⟨J, Fdisk, -, -, hinj, hbox, -, -, -⟩ :=
      Poincare4D.ActualTypeIIStagePlacement.stagePlacement_holds T D w (W := 2) (w₀ := 1) one_pos one_lt_two L
    have hPx : stagePlacement T D w (heightLift (fun _ => L) p) ∈ stageBox T D w L 1 := by
      refine ⟨desc_sub_child T D w j v hread, ?_⟩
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
      have h2 := desc_read_strict T D w j v hread
      rw [hn, norm_mul, norm_collarNormal, mul_one] at h2
      norm_num at h2
    · exact ⟨false, hlow, hread⟩
    · exact ⟨true, hhigh, hread⟩
  · rintro ⟨h, -, hread⟩
    exact hread

/-! ### Compactness and disjointness -/

theorem isCompact_descPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ)
    (i : Bool × Desc T D w j) : IsCompact (descPiece T D w L j i) :=
  (isCompact_hatch i.1).of_isClosed_subset
    (((continuousOn_sourceRead T D w L).mono (hatch_subset_spanDomain i.1)).preimage_isClosed_of_isClosed
      (isCompact_hatch i.1).isClosed (isClosed_tubeOf T _ _)) inter_subset_left

theorem disjoint_descPiece (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ)
    {i i' : Bool × Desc T D w j} (hii : i ≠ i') : Disjoint (descPiece T D w L j i) (descPiece T D w L j i') := by
  by_cases h1 : i.1 = i'.1
  · have h2 : i.2.val ≠ i'.2.val := fun h => hii (Prod.ext h1 (Subtype.ext h))
    have hd := Poincare4D.ActualDepthDesign.disjoint_stdPath T (D + 1 + (j + 1)) h2
    have ht : Disjoint (tubeOf T (D + 1 + (j + 1)) i.2.val) (tubeOf T (D + 1 + (j + 1)) i'.2.val) :=
      (Set.disjoint_image_iff toPair_injective).2 hd
    exact (ht.preimage _).mono inter_subset_right inter_subset_right
  · exact (disjoint_hatch h1).mono inter_subset_left inter_subset_left

/-! ### Nesting -/

/-- **Invariance of domain, read in `S¹ × ℂ`.** -/
theorem isOpen_toPair_image {f : Parameters → Parameters} (hf : Continuous f) (hinj : Function.Injective f)
    (hint : ∀ a, ‖((f a).2 : ℂ)‖ < 2) : IsOpen (toPair '' (f '' interiorP)) := by
  let F : Real.Angle × ℂ → Real.Angle × ℂ := fun p => toPair (f (Poincare4D.ActualDepthDesign.fromAC p))
  have hFc : ContinuousOn F Poincare4D.ActualDepthDesign.openTorus :=
    (Poincare4D.ActualTypeIIFirstHeight.continuous_toPair.comp
      (hf.comp Poincare4D.ActualDepthDesign.continuous_fromAC)).continuousOn
  have hback : ∀ p ∈ Poincare4D.ActualDepthDesign.openTorus,
      Poincare4D.ActualDepthDesign.toAC (Poincare4D.ActualDepthDesign.fromAC p) = p :=
    fun p hp => Poincare4D.ActualDepthDesign.toAC_fromAC p (le_of_lt hp)
  have hFi : InjOn F Poincare4D.ActualDepthDesign.openTorus := by
    intro p hp p' hp' he
    have h1 := hinj (toPair_injective he)
    rw [← hback p hp, ← hback p' hp', h1]
  have hFm : MapsTo F Poincare4D.ActualDepthDesign.openTorus Poincare4D.ActualDepthDesign.openTorus :=
    fun p _ => hint _
  have hopen := Poincare4D.ActualDepthDesign.isOpen_image_openTorus hFc hFi hFm
  have heq : F '' Poincare4D.ActualDepthDesign.openTorus = toPair '' (f '' interiorP) := by
    ext y
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨f (Poincare4D.ActualDepthDesign.fromAC p), ⟨_, ?_, rfl⟩, rfl⟩
      have h2 : ((Poincare4D.ActualDepthDesign.fromAC p).2 : ℂ) = p.2 := congrArg Prod.snd (hback p hp)
      show ‖((Poincare4D.ActualDepthDesign.fromAC p).2 : ℂ)‖ < 2
      rw [h2]
      exact hp
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩
      refine ⟨Poincare4D.ActualDepthDesign.toAC a, ha, ?_⟩
      show toPair (f (Poincare4D.ActualDepthDesign.fromAC (Poincare4D.ActualDepthDesign.toAC a))) = _
      rw [Poincare4D.ActualDepthDesign.fromAC_toAC]
  rw [← heq]
  exact hopen

theorem stdPath_deep_interior (T : LevelTree) (D : ℕ) (j : ℕ) (u : Vertex T (D + 1 + (j + 1))) (a : Parameters) :
    ‖((stdPath T (D + 1 + (j + 1)) u a).2 : ℂ)‖ < 2 := by
  rw [stdPath_ancestor T (D + 1) (j + 1) u, Function.comp_apply]
  exact Poincare4D.ActualDepthDesign.stdPath_succ_interior T D _ _

theorem desc_nested (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) (L : ℝ) (j : ℕ) (h : Bool)
    (v : Desc T D w (j + 1)) :
    descPiece T D w L (j + 1) (h, v) ⊆ interior (descPiece T D w L j (h, par T D w j v)) := by
  intro p hpK
  have hpi : p ∈ interior (hatch h) := descPiece_subset_interior T D w L (j + 1) (h, v) hpK
  obtain ⟨_, hread⟩ := hpK
  let U := toPair '' (stdPath T (D + 1 + (j + 1)) (par T D w j v).val '' interiorP)
  have hU : IsOpen U := isOpen_toPair_image (continuous_stdPath T _ _) (injective_stdPath T _ _)
    (stdPath_deep_interior T D j _)
  have hUsub : U ⊆ tubeOf T (D + 1 + (j + 1)) (par T D w j v).val := image_mono (image_subset_range _ _)
  have hreadU : sourceRead T D w L p ∈ U := by
    obtain ⟨_, ⟨a, rfl⟩, ha⟩ := hread
    refine ⟨stdPath T (D + 1 + (j + 1)) (par T D w j v).val
      (Poincare4D.ActualDepthDesign.stdPattern (T.sign (D + 1 + (j + 1)) (T.children (D + 1 + (j + 1)) v.val).1)
        (T.children (D + 1 + (j + 1)) v.val).2 a), ⟨_, Poincare4D.ActualDepthDesign.stdPattern_interior _ _ a, rfl⟩,
      ?_⟩
    rw [← ha]
    rfl
  have hcont : ContinuousAt (sourceRead T D w L) p :=
    (continuousOn_sourceRead T D w L).continuousAt
      (mem_nhds_iff.2 ⟨interior (hatch h), interior_subset.trans (hatch_subset_spanDomain h), isOpen_interior, hpi⟩)
  have hnb : sourceRead T D w L ⁻¹' U ∈ 𝓝 p := hcont.preimage_mem_nhds (hU.mem_nhds hreadU)
  rw [mem_interior_iff_mem_nhds]
  filter_upwards [hnb, isOpen_interior.mem_nhds hpi] with q hq1 hq2
  exact ⟨interior_subset hq2, hUsub hq1⟩

/-! ### Depth zero -/

/-- The canonical identification of the depth-one descendants with the immediate successors. -/
def eqDesc0 (T : LevelTree) (D : ℕ) (w : Vertex T (D + 1)) : Desc T D w 0 ≃ Succ T D w where
  toFun v := ⟨v.val, v.property⟩
  invFun v := ⟨v.val, v.property⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **The exact original descendant trace at every finite depth** (frozen `descendantTraceTarget`). -/
theorem descendantTrace_holds : descendantTraceTarget := by
  intro T D w L
  exact ⟨fun j i => ⟨isCompact_descPiece T D w L j i, descPiece_subset_interior T D w L j i⟩,
    fun j i i' hii => disjoint_descPiece T D w L j hii,
    fun j v p hp => desc_trace_iff T D w L j v hp,
    fun j h v => desc_nested T D w L j h v,
    eqDesc0 T D w, fun _ => rfl, fun _ _ => rfl⟩

end Poincare4D.ActualTypeIIDescendantTrace
