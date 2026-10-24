import C3LocalChartTarget

/-! # CL-ACTUAL-C3-LOCAL-SOURCE-CHART: proof

The genuine local chart of the ORIGINAL compact source `TruncatedC3Source T w t₁` at the retained hit.
- `U = (0, 1/4) × (1/8, 1/4)`, as a product of two open intervals, is the chart source.
- The time factor is the inclusion `(0, 1/4) → I`.
- The circle factor is the ORIGINAL `radialSource m s`. On `(1/8, 1/4)` it is the affine increasing `radialLocalTime / 2`
  (values in `[0, 1/2] ⊆ [0, 1)` by root's `radialLocalTime_mem`), then the open quotient map onto `loopCircle`, then
  the homeomorphism `(circleCoordinate m).symm`. So it is an open embedding.
- Their product lands in `{p // p.1 ≤ t₁}` and is an open embedding there, followed by `Sum.inr`.
- `χ` is the inverse of the open-subset inclusion, then this open embedding as a partial homeomorphism.
The hit uses root's `radialSource_at_crossing`. The consumer is `truncC3Map_inr` (`5f3988c1a`).

NOT claimed: native differentiability or transversality (root `0c00acd6e`), or that the whole `Sum` is a manifold. -/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096
set_option backward.isDefEq.respectTransparency false
namespace Poincare4D.ActualC3LocalSourceChart
open Set Metric Function Topology unitInterval
open FiniteBranchingPlumbingTower (LevelTree Vertex)
open ThreeStageSmoothAtlas.Incoming (fVal)
open ActualTruncatedThirdCoreIncidence (ThirdCircle TruncatedC3Source truncC3Map t₁ truncC3Map_inr)
open ActualThirdCoreTrack (radialSource radialLocalTime radialLongitudinal)

/-- A map into a subtype is an open embedding once its composite with `val` is continuous, injective and open. -/
theorem isOpenEmbedding_of_val {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {S : Set Y} (f : X → S)
    (hc : Continuous f) (hinj : Injective (Subtype.val ∘ f)) (ho : IsOpenMap (Subtype.val ∘ f)) :
    IsOpenEmbedding f := by
  refine .of_continuous_injective_isOpenMap hc hinj.of_comp fun W hW => ?_
  have he : f '' W = Subtype.val ⁻¹' ((Subtype.val ∘ f) '' W) := by
    ext x
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact ⟨w, hw, rfl⟩
    · rintro ⟨w, hw, hx⟩
      exact ⟨w, hw, Subtype.ext hx⟩
  rw [he]
  exact (ho W hW).preimage continuous_subtype_val

/-- The time interval of the chart. -/
def timeOpen : TopologicalSpace.Opens ℝ := ⟨Ioo 0 (1 / 4), isOpen_Ioo⟩

/-- The radial interval of the chart. -/
def radialOpen : TopologicalSpace.Opens ℝ := ⟨Ioo (1 / 8) (1 / 4), isOpen_Ioo⟩

theorem mem_timeOpen {t : ℝ} : t ∈ timeOpen ↔ 0 < t ∧ t < 1 / 4 := Iff.rfl

theorem mem_radialOpen {r : ℝ} : r ∈ radialOpen ↔ 1 / 8 < r ∧ r < 1 / 4 := Iff.rfl

theorem timeOpen_nonempty : Nonempty timeOpen := ⟨⟨1 / 8, mem_timeOpen.2 ⟨by norm_num, by norm_num⟩⟩⟩

theorem radialOpen_nonempty : Nonempty radialOpen := ⟨⟨7 / 36, mem_radialOpen.2 ⟨by norm_num, by norm_num⟩⟩⟩

theorem timeOpen_mem_I (a : timeOpen) : (a : ℝ) ∈ I :=
  ⟨(mem_timeOpen.1 a.2).1.le, (mem_timeOpen.1 a.2).2.le.trans (by norm_num)⟩

theorem timeOpen_le (a : timeOpen) : ((⟨(a : ℝ), timeOpen_mem_I a⟩ : I) : ℝ) ≤ t₁ := by
  show (a : ℝ) ≤ 1 / 4
  exact (mem_timeOpen.1 a.2).2.le

/-- The time factor: the inclusion `(0, 1/4) → I`. -/
def timeIncl (a : timeOpen) : I := ⟨a, timeOpen_mem_I a⟩

theorem timeIncl_isOpenEmbedding : IsOpenEmbedding timeIncl :=
  isOpenEmbedding_of_val timeIncl (continuous_subtype_val.subtype_mk _) Subtype.val_injective
    timeOpen.2.isOpenMap_subtype_val

/-- The affine increasing time `radialLocalTime / 2`. -/
def halfTime (s : Bool) (r : ℝ) : ℝ := radialLocalTime s r / 2

theorem halfTime_gap (s : Bool) :
    BoundaryPeriodicLocal.rightParameter s - BoundaryPeriodicLocal.leftParameter s ≠ 0 :=
  (sub_pos.mpr (BoundaryPeriodicLocal.left_lt_right s)).ne'

/-- `halfTime` is an affine homeomorphism of `ℝ`. -/
def halfTimeHomeo (s : Bool) : ℝ ≃ₜ ℝ :=
  (Homeomorph.addRight ((if s then 3 * Real.pi / 2 else 0) - 1 / 8 - BoundaryPeriodicLocal.leftParameter s)).trans
    (Homeomorph.mulRight₀ (1 / (2 * (BoundaryPeriodicLocal.rightParameter s -
      BoundaryPeriodicLocal.leftParameter s))) (by simpa using halfTime_gap s))

theorem halfTimeHomeo_apply (s : Bool) (r : ℝ) : halfTimeHomeo s r = halfTime s r := by
  have h := halfTime_gap s
  simp only [halfTimeHomeo, Homeomorph.trans_apply, Homeomorph.coe_addRight, Homeomorph.coe_mulRight₀, halfTime,
    radialLocalTime, radialLongitudinal]
  field_simp
  ring

theorem halfTime_mem (s : Bool) {r : ℝ} (hr : r ∈ radialOpen) : halfTime s r ∈ Ico (0 : ℝ) (0 + 1) := by
  obtain ⟨h0, h1⟩ := ActualThirdCoreTrack.radialLocalTime_mem s r (mem_radialOpen.1 hr).1 (mem_radialOpen.1 hr).2
  exact ⟨by unfold halfTime; linarith, by unfold halfTime; linarith⟩

/-- The circle factor: the ORIGINAL `radialSource`, restricted to `(1/8, 1/4)`. -/
def radialIncl (T : LevelTree) (w : Vertex T 2) (s : Bool) (b : radialOpen) : ThirdCircle T w :=
  radialSource (T.kinkCount 2 w) s b

theorem radialIncl_isOpenEmbedding (T : LevelTree) (w : Vertex T 2) (s : Bool) :
    IsOpenEmbedding (radialIncl T w s) := by
  have hq : IsOpenMap (fun x : ℝ => (x : DifferentialGeometry.Topology.loopCircle)) :=
    QuotientAddGroup.isOpenMap_coe
  have hφ : IsOpenMap (halfTime s) := by
    rw [show halfTime s = halfTimeHomeo s from (funext (halfTimeHomeo_apply s)).symm]
    exact (halfTimeHomeo s).isOpenMap
  refine .of_continuous_injective_isOpenMap ?_ ?_ ?_
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.continuous.comp
      (continuous_quotient_mk'.comp
        (((funext (halfTimeHomeo_apply s)) ▸ (halfTimeHomeo s).continuous).comp continuous_subtype_val))
  · intro b b' h
    have h1 := (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.injective h
    have h2 := (AddCircle.coe_eq_coe_iff_of_mem_Ico (halfTime_mem s b.2) (halfTime_mem s b'.2)).1 h1
    rw [← halfTimeHomeo_apply, ← halfTimeHomeo_apply] at h2
    exact Subtype.ext ((halfTimeHomeo s).injective h2)
  · exact (FiniteOuterCoordinates.circleCoordinate (T.kinkCount 2 w)).symm.isOpenMap.comp
      (hq.comp (hφ.comp radialOpen.2.isOpenMap_subtype_val))

/-- The product chart map into the truncated track source. -/
def trackIncl (T : LevelTree) (w : Vertex T 2) (s : Bool) (q : timeOpen × radialOpen) :
    {p : I × ThirdCircle T w // (p.1 : ℝ) ≤ t₁} :=
  ⟨(timeIncl q.1, radialIncl T w s q.2), timeOpen_le q.1⟩

theorem trackIncl_isOpenEmbedding (T : LevelTree) (w : Vertex T 2) (s : Bool) :
    IsOpenEmbedding (trackIncl T w s) := by
  have hρ := radialIncl_isOpenEmbedding T w s
  refine isOpenEmbedding_of_val _ ?_ ?_ ?_
  · exact ((timeIncl_isOpenEmbedding.continuous.comp continuous_fst).prodMk
      (hρ.continuous.comp continuous_snd)).subtype_mk _
  · exact timeIncl_isOpenEmbedding.injective.prodMap hρ.injective
  · exact timeIncl_isOpenEmbedding.isOpenMap.prodMap hρ.isOpenMap

/-- The chart map into the WHOLE compact `Sum` source. -/
def sourceIncl (T : LevelTree) (w : Vertex T 2) (s : Bool) (q : timeOpen × radialOpen) :
    TruncatedC3Source T w t₁ :=
  Sum.inr (trackIncl T w s q)

theorem sourceIncl_isOpenEmbedding (T : LevelTree) (w : Vertex T 2) (s : Bool) :
    IsOpenEmbedding (sourceIncl T w s) :=
  IsOpenEmbedding.inr.comp (trackIncl_isOpenEmbedding T w s)

theorem sourceIncl_eq (T : LevelTree) (w : Vertex T 2) (s : Bool) (q : timeOpen × radialOpen) (t r : ℝ)
    (z : ThirdCircle T w) (h0 : t ∈ I) (h1 : ((⟨t, h0⟩ : I) : ℝ) ≤ t₁) (ht : (q.1 : ℝ) = t)
    (hz : radialSource (T.kinkCount 2 w) s q.2 = z) :
    sourceIncl T w s q = Sum.inr ⟨(⟨t, h0⟩, z), h1⟩ :=
  congrArg Sum.inr (Subtype.ext (Prod.ext (Subtype.ext ht) hz))

/-- The open-subset coordinates `ℝ × ℝ ⇀ (0, 1/4) × (1/8, 1/4)`. -/
def boxCoords : OpenPartialHomeomorph (ℝ × ℝ) (timeOpen × radialOpen) :=
  (timeOpen.openPartialHomeomorphSubtypeCoe timeOpen_nonempty).symm.prod
    (radialOpen.openPartialHomeomorphSubtypeCoe radialOpen_nonempty).symm

theorem boxCoords_source : boxCoords.source = timeOpen ×ˢ radialOpen := by
  simp [boxCoords, OpenPartialHomeomorph.prod_source]

theorem boxCoords_val {x : ℝ × ℝ} (hx : x ∈ boxCoords.source) :
    ((boxCoords x).1 : ℝ) = x.1 ∧ ((boxCoords x).2 : ℝ) = x.2 := by
  rw [boxCoords_source] at hx
  constructor
  · exact (timeOpen.openPartialHomeomorphSubtypeCoe timeOpen_nonempty).right_inv (by simpa using hx.1)
  · exact (radialOpen.openPartialHomeomorphSubtypeCoe radialOpen_nonempty).right_inv (by simpa using hx.2)

/-- **The chart.** -/
def c3LocalChart (T : LevelTree) (w : Vertex T 2) (s : Bool) :
    OpenPartialHomeomorph (ℝ × ℝ) (TruncatedC3Source T w t₁) :=
  haveI : Nonempty timeOpen := timeOpen_nonempty
  haveI : Nonempty radialOpen := radialOpen_nonempty
  boxCoords.trans ((sourceIncl_isOpenEmbedding T w s).toOpenPartialHomeomorph (sourceIncl T w s))

theorem c3LocalChart_source (T : LevelTree) (w : Vertex T 2) (s : Bool) :
    (c3LocalChart T w s).source = timeOpen ×ˢ radialOpen := by
  simp [c3LocalChart, OpenPartialHomeomorph.trans_source, boxCoords_source]

theorem c3LocalChart_apply (T : LevelTree) (w : Vertex T 2) (s : Bool) (x : ℝ × ℝ) :
    c3LocalChart T w s x = sourceIncl T w s (boxCoords x) := by
  simp [c3LocalChart, OpenPartialHomeomorph.coe_trans]

/-- **The frozen target holds.** -/
theorem c3LocalSourceChartTarget_holds : c3LocalSourceChartTarget := by
  intro T _hT w
  set s := T.sign 1 (T.children 1 w).1 (T.children 1 w).2
  have hsrc := c3LocalChart_source T w s
  have hmem : ∀ x ∈ (c3LocalChart T w s).source, x ∈ boxCoords.source := fun x hx => by
    rw [boxCoords_source, ← hsrc]
    exact hx
  have hform : ∀ x ∈ (c3LocalChart T w s).source, 0 < x.1 ∧ x.1 < 1 / 4 ∧ 1 / 8 < x.2 ∧ x.2 < 1 / 4 ∧
      ∃ (h0 : x.1 ∈ I) (h1 : ((⟨x.1, h0⟩ : I) : ℝ) ≤ t₁),
        c3LocalChart T w s x = Sum.inr ⟨(⟨x.1, h0⟩, radialSource (T.kinkCount 2 w) s x.2), h1⟩ := by
    intro x hx
    have hb := boxCoords_val (hmem x hx)
    rw [hsrc] at hx
    obtain ⟨⟨ht0, ht1⟩, ⟨hr0, hr1⟩⟩ := hx
    refine ⟨ht0, ht1, hr0, hr1, ⟨ht0.le, ht1.le.trans (by norm_num)⟩, by show x.1 ≤ 1 / 4; exact ht1.le, ?_⟩
    rw [c3LocalChart_apply]
    exact sourceIncl_eq T w s _ x.1 x.2 _ _ _ hb.1 (congrArg _ hb.2)
  have hx₀ : ((1 / 8 : ℝ), (7 / 36 : ℝ)) ∈ (c3LocalChart T w s).source := by
    rw [hsrc]
    exact ⟨mem_timeOpen.2 ⟨by norm_num, by norm_num⟩, mem_radialOpen.2 ⟨by norm_num, by norm_num⟩⟩
  refine ⟨c3LocalChart T w s, hx₀, ?_, hform, ?_⟩
  · have hb := boxCoords_val (hmem _ hx₀)
    rw [c3LocalChart_apply]
    exact sourceIncl_eq T w s _ _ _ _ _ _ hb.1
      ((congrArg _ hb.2).trans (ActualThirdCoreTrack.radialSource_at_crossing _ _))
  · intro x hx
    obtain ⟨-, -, -, -, h0, h1, hx'⟩ := hform x hx
    exact ⟨h0, by rw [hx', truncC3Map_inr]⟩

/-- The frozen literal raw consumer, applied to the real producer. -/
theorem c3LocalSourceChart_exact : c3LocalSourceChartTarget :=
  c3LocalSourceChartExactRaw c3LocalSourceChartTarget_holds

end Poincare4D.ActualC3LocalSourceChart

#print axioms Poincare4D.ActualC3LocalSourceChart.c3LocalSourceChartTarget_holds
