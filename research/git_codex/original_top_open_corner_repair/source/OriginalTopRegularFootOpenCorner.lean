import TopOpenCorner
import ActualRegularFootOpenCornerChart

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Function Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.OriginalTopRegularFootOpenCorner
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularFootHalfcorner
  ActualTopRegularFootHalfcorner ActualTopOpenCorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ, Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Genuine composition of DS's native top chart, the same regular-foot
coordinates, and the proved height shear, restricted to the original top germ. -/
def regularTopFootOpenChart (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) :
    OpenPartialHomeomorph (CappedCylinder (U : Set P)) TopOpenModel :=
  (((nativeTopChart p).trans
    (χ.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl NonnegativeNormal))).trans
      (ActualRegularFootOpenCornerChart.heightCompensation (R.inputs.level n)).toOpenPartialHomeomorph).restrOpen
        R.data.top_neighborhood R.data.top_open

theorem regularTopFootOpenChart_source (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (w : CappedCylinder (U : Set P)) :
    w ∈ (regularTopFootOpenChart R n p χ).source ↔
      w ∈ R.data.top_neighborhood ∧ ∃ hU : w.val.1 ∈ U,
        (1/2 : ℝ) < (w.val.2 : ℝ) ∧ (⟨w.val.1, hU⟩ : U) ∈ χ.source := by
  change ((((w.val.1 ∈ U ∧ (1/2 : ℝ) < (w.val.2 : ℝ)) ∧
    ((nativeTopForward p w).1 ∈ χ.source ∧ True)) ∧ True) ∧
    w ∈ R.data.top_neighborhood) ↔ _
  constructor
  · rintro ⟨⟨⟨⟨hU, ht⟩, hχ, _⟩, _⟩, hN⟩
    refine ⟨hN, hU, ht, ?_⟩
    simpa only [nativeTopForward, dite_eq_left hU] using hχ
  · rintro ⟨hN, hU, ht, hχ⟩
    refine ⟨⟨⟨⟨hU, ht⟩, ?_, trivial⟩, trivial⟩, hN⟩
    simpa only [nativeTopForward, dite_eq_left hU] using hχ

theorem regularTopFootOpenChart_target (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (q : TopOpenModel) :
    q ∈ (regularTopFootOpenChart R n p χ).target ↔
      (R.inputs.level n + q.1.1 - (q.2 : ℝ), q.1.2) ∈ χ.target ∧
      (q.2 : ℝ) < 1/2 ∧ (regularTopFootOpenChart R n p χ).symm q ∈ R.data.top_neighborhood := by
  change (True ∧ (((R.inputs.level n + q.1.1 - (q.2 : ℝ), q.1.2) ∈ χ.target ∧ True) ∧
    (q.2 : ℝ) < 1/2)) ∧ (regularTopFootOpenChart R n p χ).symm q ∈ R.data.top_neighborhood ↔ _
  tauto

/-- The forward normal law is asserted ONLY on the real chart source. -/
theorem regularTopFootOpenChart_normal (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (w : CappedCylinder (U : Set P))
    (hw : w ∈ (regularTopFootOpenChart R n p χ).source) :
    ((regularTopFootOpenChart R n p χ w).2 : ℝ) = 1 - (w.val.2 : ℝ) := by
  obtain ⟨_, hU, _, _⟩ := (regularTopFootOpenChart_source R n p χ w).mp hw
  change ((nativeTopForward p w).2 : ℝ) = _
  simp only [nativeTopForward, dite_eq_left hU]

theorem regularTopFootOpenChart_readout (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (hχ : ∀ y ∈ χ.source, (χ y).1 = R.top_function y)
    (w : CappedCylinder (U : Set P)) (hw : w ∈ (regularTopFootOpenChart R n p χ).source) :
    regularTopFootOpenChart R n p χ w =
      ((R.function w - R.inputs.level n, (χ ((nativeTopChart p) w).1).2),
        ⟨1 - (w.val.2 : ℝ), sub_nonneg.mpr w.val.2.property.2⟩) := by
  obtain ⟨hN, hU, _, hs⟩ := (regularTopFootOpenChart_source R n p χ w).mp hw
  have hg := R.data.top_form hN
  have hc := hχ ⟨w.val.1, hU⟩ hs
  change R.function w = (if hU : w.val.1 ∈ U then
    R.top_function ⟨w.val.1, hU⟩ + (1 - (w.val.2 : ℝ)) else 0) at hg
  rw [dite_eq_left hU] at hg
  apply Prod.ext
  · apply Prod.ext
    · change (χ (nativeTopForward p w).1).1 - R.inputs.level n +
        ((nativeTopForward p w).2 : ℝ) = R.function w - R.inputs.level n
      simp only [nativeTopForward, dite_eq_left hU]
      linarith
    · rfl
  · apply Subtype.ext
    exact regularTopFootOpenChart_normal R n p χ w hw

theorem regularTopFootOpenChart_inverse_formula (R : OriginalRealization U) (n : ℕ)
    (p : U) (χ : FootCoordinates U) (q : TopOpenModel) :
    (regularTopFootOpenChart R n p χ).symm q =
      nativeTopInverse (χ.symm (R.inputs.level n + q.1.1 - (q.2 : ℝ), q.1.2), q.2) := rfl

theorem regularTopFootOpenChart_inverse_normal (R : OriginalRealization U) (n : ℕ)
    (p : U) (χ : FootCoordinates U) (q : TopOpenModel)
    (hq : q ∈ (regularTopFootOpenChart R n p χ).target) :
    (((regularTopFootOpenChart R n p χ).symm q).val.2 : ℝ) = 1 - (q.2 : ℝ) := by
  have hν := ((regularTopFootOpenChart_target R n p χ q).mp hq).2.1
  change 1 - min (q.2 : ℝ) (1/2) = 1 - (q.2 : ℝ)
  rw [min_eq_left hν.le]

theorem regularTopFootOpenChart_top_iff (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (w : CappedCylinder (U : Set P))
    (hw : w ∈ (regularTopFootOpenChart R n p χ).source) :
    w ∈ range (top (U : Set P)) ↔ ((regularTopFootOpenChart R n p χ w).2 : ℝ) = 0 := by
  rw [regularTopFootOpenChart_normal R n p χ w hw]
  constructor
  · rintro ⟨u, rfl⟩
    change 1 - (1 : ℝ) = 0
    ring
  · intro ht
    obtain ⟨_, hU, _, _⟩ := (regularTopFootOpenChart_source R n p χ w).mp hw
    refine ⟨⟨w.val.1, hU⟩, ?_⟩
    apply Subtype.ext
    refine Prod.ext rfl ?_
    apply Subtype.ext
    change (1 : ℝ) = (w.val.2 : ℝ)
    linarith

structure OriginalTopFootOpenCornerData (R : OriginalRealization U) (n : ℕ) (p : U) where
  base_chart : FootCoordinates U
  base_source : p ∈ base_chart.source
  base_height : ∀ y ∈ base_chart.source, (base_chart y).1 = R.top_function y
  chart : OpenPartialHomeomorph (CappedCylinder (U : Set P)) TopOpenModel
  formula : chart = regularTopFootOpenChart R n p base_chart
  point_source : top (U : Set P) p ∈ chart.source
  source_iff : ∀ w, w ∈ chart.source ↔ w ∈ R.data.top_neighborhood ∧
    ∃ hU : w.val.1 ∈ U, (1/2 : ℝ) < (w.val.2 : ℝ) ∧ (⟨w.val.1, hU⟩ : U) ∈ base_chart.source
  target_iff : ∀ q, q ∈ chart.target ↔
    (R.inputs.level n + q.1.1 - (q.2 : ℝ), q.1.2) ∈ base_chart.target ∧
    (q.2 : ℝ) < 1/2 ∧ chart.symm q ∈ R.data.top_neighborhood
  readout : ∀ w ∈ chart.source, chart w =
    ((R.function w - R.inputs.level n, (base_chart ((nativeTopChart p) w).1).2),
      ⟨1 - (w.val.2 : ℝ), sub_nonneg.mpr w.val.2.property.2⟩)
  normal : ∀ w ∈ chart.source, ((chart w).2 : ℝ) = 1 - (w.val.2 : ℝ)
  inverse_formula : ∀ q, chart.symm q = nativeTopInverse
    (base_chart.symm (R.inputs.level n + q.1.1 - (q.2 : ℝ), q.1.2), q.2)
  inverse_normal : ∀ q ∈ chart.target, ((chart.symm q).val.2 : ℝ) = 1 - (q.2 : ℝ)
  top_iff : ∀ w ∈ chart.source,
    w ∈ range (top (U : Set P)) ↔ ((chart w).2 : ℝ) = 0
  point : chart (top (U : Set P) p) = ((0, (base_chart p).2), ⟨(0 : ℝ), show 0 ≤ (0 : ℝ) from le_rfl⟩)

theorem original_top_point_source (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (hpχ : p ∈ χ.source) :
    top (U : Set P) p ∈ (regularTopFootOpenChart R n p χ).source := by
  apply (regularTopFootOpenChart_source R n p χ _).mpr
  refine ⟨R.data.top_in ⟨p, rfl⟩, p.property, ?_, hpχ⟩
  change (1/2 : ℝ) < 1
  norm_num

theorem original_top_point_readout (R : OriginalRealization U) (n : ℕ) (p : U)
    (χ : FootCoordinates U) (hχp : (χ p).1 = R.inputs.level n) :
    regularTopFootOpenChart R n p χ (top (U : Set P) p) = ((0, (χ p).2), ⟨(0 : ℝ), show 0 ≤ (0 : ℝ) from le_rfl⟩) := by
  have hU : (top (U : Set P) p).val.1 ∈ U := p.property
  change (((χ (nativeTopForward p (top (U : Set P) p)).1).1 - R.inputs.level n +
      ((nativeTopForward p (top (U : Set P) p)).2 : ℝ),
      (χ (nativeTopForward p (top (U : Set P) p)).1).2),
      (nativeTopForward p (top (U : Set P) p)).2) = _
  simp only [nativeTopForward, dite_eq_left hU]
  apply Prod.ext
  · apply Prod.ext
    · change (χ p).1 - R.inputs.level n + (1 - 1) = 0
      rw [hχp]
      ring
    · rfl
  · apply Subtype.ext
    change (1 : ℝ) - 1 = 0
    ring

/-- Full regular-foot open chart produced using the prescribed actual top chart. -/
theorem original_top_open_corner_of_coordinates (R : OriginalRealization U) (n : ℕ)
    (p : U) (χ : FootCoordinates U) (hpχ : p ∈ χ.source)
    (hχp : (χ p).1 = R.inputs.level n)
    (hχ : ∀ y ∈ χ.source, (χ y).1 = R.top_function y) :
    ∃ C : OriginalTopFootOpenCornerData R n p, C.base_chart = χ := by
  exact ⟨{
    base_chart := χ
    base_source := hpχ
    base_height := hχ
    chart := regularTopFootOpenChart R n p χ
    formula := rfl
    point_source := original_top_point_source R n p χ hpχ
    source_iff := regularTopFootOpenChart_source R n p χ
    target_iff := regularTopFootOpenChart_target R n p χ
    readout := regularTopFootOpenChart_readout R n p χ hχ
    normal := regularTopFootOpenChart_normal R n p χ
    inverse_formula := regularTopFootOpenChart_inverse_formula R n p χ
    inverse_normal := regularTopFootOpenChart_inverse_normal R n p χ
    top_iff := regularTopFootOpenChart_top_iff R n p χ
    point := original_top_point_readout R n p χ hχp }, rfl⟩

theorem exists_original_top_regular_foot_open_corner_chart (R : OriginalRealization U)
    (n : ℕ) (p : U) (hp : R.top_function p = R.inputs.level n) :
    Nonempty (OriginalTopFootOpenCornerData R n p) := by
  obtain ⟨χ, hpχ, hχp, hχ⟩ := exists_original_top_regular_foot_coordinates R n p hp
  obtain ⟨C, _⟩ := original_top_open_corner_of_coordinates R n p χ hpχ hχp hχ
  exact ⟨C⟩

/-- Coordinates of the SAME DS126 complete closed top halfcorner. -/
def topHalfcornerCoordinatePoint {R : OriginalRealization U} {n : ℕ} {p : U}
    (D : OriginalTopFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) : TopOpenModel :=
  ((q.1.1.val, q.1.2.val), ⟨(D.thickness : ℝ) * (q.2 : ℝ) / 2,
    div_nonneg (mul_nonneg D.thickness.property.1 q.2.property.1) (by norm_num)⟩)

theorem top_halfcorner_map_mem_open_chart {R : OriginalRealization U} {n : ℕ} {p : U}
    (D : OriginalTopFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) :
    D.map q ∈ (regularTopFootOpenChart R n p D.chart).source := by
  apply (regularTopFootOpenChart_source R n p D.chart _).mpr
  have hU : (D.map q).val.1 ∈ U := by
    rw [D.base q]
    exact (D.chart.symm (R.inputs.level n + q.1.1.val -
      (D.thickness : ℝ) * (q.2 : ℝ) / 2, q.1.2.val)).property
  refine ⟨D.in_top_neighborhood q, hU, ?_, ?_⟩
  · rw [D.nativeTime q]
    have hle := mul_le_of_le_one_right D.thickness.property.1 q.2.property.2
    linarith [D.thickness_lt_one]
  · have heq : (⟨(D.map q).val.1, hU⟩ : U) =
        D.chart.symm (R.inputs.level n + q.1.1.val -
          (D.thickness : ℝ) * (q.2 : ℝ) / 2, q.1.2.val) := Subtype.ext (D.base q)
    rw [heq]
    exact D.base_in_source q

theorem top_halfcorner_open_chart_readout {R : OriginalRealization U} {n : ℕ} {p : U}
    (D : OriginalTopFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) :
    regularTopFootOpenChart R n p D.chart (D.map q) = topHalfcornerCoordinatePoint D q := by
  have hmem := top_halfcorner_map_mem_open_chart D q
  have hread := regularTopFootOpenChart_readout R n p D.chart D.chart_height (D.map q) hmem
  have hU : (D.map q).val.1 ∈ U := by
    rw [D.base q]
    exact (D.chart.symm (R.inputs.level n + q.1.1.val -
      (D.thickness : ℝ) * (q.2 : ℝ) / 2, q.1.2.val)).property
  have hbase : ((nativeTopChart p) (D.map q)).1 =
      D.chart.symm (R.inputs.level n + q.1.1.val -
        (D.thickness : ℝ) * (q.2 : ℝ) / 2, q.1.2.val) := by
    change (nativeTopForward p (D.map q)).1 = _
    simp only [nativeTopForward, dite_eq_left hU]
    exact Subtype.ext (D.base q)
  have hz : (D.chart ((nativeTopChart p) (D.map q)).1).2 = q.1.2.val := by
    rw [hbase]
    exact congrArg Prod.snd (D.chart.right_inv
      (D.wide_target (compensatedFootParameters (R.inputs.level n) (D.chart p).2
        D.radius D.radius_pos D.thickness D.thickness_le_radius q).1))
  rw [hread]
  apply Prod.ext
  · apply Prod.ext
    · change R.function (D.map q) - R.inputs.level n = q.1.1.val
      rw [D.height q]
      ring
    · exact hz
  · apply Subtype.ext
    change 1 - ((D.map q).val.2 : ℝ) = (D.thickness : ℝ) * (q.2 : ℝ) / 2
    rw [D.nativeTime q]
    ring

/-- For EVERY supplied actual D, produce the full chart record with D's SAME
base coordinates and whole-map compatibility, without reselecting D. -/
theorem top_open_corner_compatible_with_every_halfcorner
    {R : OriginalRealization U} {n : ℕ} {p : U}
    (D : OriginalTopFootHalfcornerData R n p) :
    ∃ C : OriginalTopFootOpenCornerData R n p, C.base_chart = D.chart ∧
      (∀ q, D.map q ∈ C.chart.source) ∧
      (∀ q, C.chart (D.map q) = topHalfcornerCoordinatePoint D q) := by
  obtain ⟨C, hC⟩ := original_top_open_corner_of_coordinates R n p D.chart
    D.point_source D.point_height D.chart_height
  refine ⟨C, hC, ?_, ?_⟩
  · intro q
    rw [C.formula, hC]
    exact top_halfcorner_map_mem_open_chart D q
  · intro q
    rw [C.formula, hC]
    exact top_halfcorner_open_chart_readout D q

/-- Select original D exactly once, then produce its compatible genuine open
chart and retain both whole SAME-D source and exact coordinate laws. -/
theorem exists_original_top_open_chart_compatible_with_halfcorner
    (R : OriginalRealization U) (n : ℕ) (p : U)
    (hp : R.top_function p = R.inputs.level n) :
    ∃ D : OriginalTopFootHalfcornerData R n p,
      ∃ C : OriginalTopFootOpenCornerData R n p, C.base_chart = D.chart ∧
        (∀ q, D.map q ∈ C.chart.source) ∧
        (∀ q, C.chart (D.map q) = topHalfcornerCoordinatePoint D q) := by
  obtain ⟨D⟩ := exists_original_top_regular_foot_halfcorner R n p hp
  obtain ⟨C, hC⟩ := top_open_corner_compatible_with_every_halfcorner D
  exact ⟨D, C, hC⟩

end Poincare4D.OriginalTopRegularFootOpenCorner
