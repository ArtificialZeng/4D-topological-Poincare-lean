import NativeBottomHalfspaceChart
import ActualRegularFootHalfcorner

noncomputable section
set_option autoImplicit false
open Set Topology TopologicalSpace
open scoped Manifold ContDiff

namespace Poincare4D.ActualRegularFootOpenCornerChart
open ProperCobordism OriginalCountableMorseDecomposition ActualRegularFootHalfcorner

variable {P : Type} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
attribute [local instance] CappedBoundary.cappedChartedSpace CappedBoundary.isManifold_capped
  TopologicalSpace.Opens.instChartedSpace
variable {U : Opens P}

/-- Genuine open chart composition, restricted to the SAME original bottom
germ. Openness of the target is produced by open-partial-homeomorphism
restriction, with no inverse-chart neighborhood premise. -/
def regularFootOpenChart (R : OriginalRealization U) (n : ℕ) (χ : FootCoordinates P) :
    OpenPartialHomeomorph (CappedCylinder (U:Set P)) OpenFootModel :=
  (((bottomHalfspaceChart U).trans
    (χ.toOpenPartialHomeomorph.prod (OpenPartialHomeomorph.refl NonnegativeNormal))).trans
      (heightCompensation (R.inputs.level n)).toOpenPartialHomeomorph).restrOpen
        R.data.bottom_neighborhood R.data.bottom_open

theorem regularFootOpenChart_source (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (w : CappedCylinder (U:Set P)) :
    w∈(regularFootOpenChart R n χ).source ↔
      w∈R.data.bottom_neighborhood ∧ w.val.1∈χ.source ∧ (w.val.2:ℝ)<1/2 := by
  change (((w.val.2:ℝ)<1/2 ∧ (w.val.1∈χ.source ∧ True)) ∧ True) ∧
    w∈R.data.bottom_neighborhood ↔ _
  tauto

theorem regularFootOpenChart_target (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (q : OpenFootModel) :
    q∈(regularFootOpenChart R n χ).target ↔
      (R.inputs.level n+q.1.1-(q.2:ℝ),q.1.2)∈χ.target ∧
      (q.2:ℝ)<1/2 ∧ (regularFootOpenChart R n χ).symm q∈R.data.bottom_neighborhood := by
  change (True ∧ (((R.inputs.level n+q.1.1-(q.2:ℝ),q.1.2)∈χ.target ∧ True) ∧
    (q.2:ℝ)<1/2)) ∧ (regularFootOpenChart R n χ).symm q∈R.data.bottom_neighborhood ↔ _
  tauto

theorem regularFootOpenChart_normal (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (w : CappedCylinder (U:Set P)) :
    ((regularFootOpenChart R n χ w).2:ℝ)=(w.val.2:ℝ) := rfl

theorem regularFootOpenChart_readout (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (hχ : ∀y∈χ.source,(χ y).1=R.bottom_function y)
    (w : CappedCylinder (U:Set P)) (hw : w∈(regularFootOpenChart R n χ).source) :
    regularFootOpenChart R n χ w =
      ((R.function w-R.inputs.level n,(χ w.val.1).2),
        ⟨(w.val.2:ℝ),w.val.2.property.1⟩) := by
  have hs := (regularFootOpenChart_source R n χ w).mp hw
  have hg := R.data.bottom_form hs.1
  have hc := hχ w.val.1 hs.2.1
  apply Prod.ext
  · apply Prod.ext
    · change (χ w.val.1).1-R.inputs.level n+(w.val.2:ℝ)=R.function w-R.inputs.level n
      change R.function w=R.bottom_function w.val.1+(w.val.2:ℝ) at hg
      linarith
    · rfl
  · rfl

theorem regularFootOpenChart_inverse_formula (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (q : OpenFootModel) :
    (regularFootOpenChart R n χ).symm q =
      bottomHalfspaceInverse U
        (χ.symm (R.inputs.level n+q.1.1-(q.2:ℝ),q.1.2),q.2) := rfl

theorem regularFootOpenChart_inverse_normal (R : OriginalRealization U) (n : ℕ)
    (χ : FootCoordinates P) (q : OpenFootModel)
    (hq : q∈(regularFootOpenChart R n χ).target) :
    (((regularFootOpenChart R n χ).symm q).val.2:ℝ)=(q.2:ℝ) := by
  exact (regularFootOpenChart_normal R n χ _).symm.trans
    (congrArg (fun v:OpenFootModel=>(v.2:ℝ))
      ((regularFootOpenChart R n χ).right_inv hq))

/-- An actual original-foot open corner chart, preserving the original
function height and the literal native normal coordinate. -/
structure OriginalFootOpenCornerData (R : OriginalRealization U) (n : ℕ) (p : P) where
  base_chart : FootCoordinates P
  base_source : p∈base_chart.source
  base_height : ∀y∈base_chart.source,(base_chart y).1=R.bottom_function y
  chart : OpenPartialHomeomorph (CappedCylinder (U:Set P)) OpenFootModel
  formula : chart=regularFootOpenChart R n base_chart
  point_source : bottom (U:Set P) p∈chart.source
  source_iff : ∀w,w∈chart.source ↔
    w∈R.data.bottom_neighborhood ∧ w.val.1∈base_chart.source ∧ (w.val.2:ℝ)<1/2
  target_iff : ∀q,q∈chart.target ↔
    (R.inputs.level n+q.1.1-(q.2:ℝ),q.1.2)∈base_chart.target ∧
    (q.2:ℝ)<1/2 ∧ chart.symm q∈R.data.bottom_neighborhood
  readout : ∀w∈chart.source,chart w=
    ((R.function w-R.inputs.level n,(base_chart w.val.1).2),
      ⟨(w.val.2:ℝ),w.val.2.property.1⟩)
  normal : ∀w,((chart w).2:ℝ)=(w.val.2:ℝ)
  inverse_formula : ∀q,chart.symm q=bottomHalfspaceInverse U
    (base_chart.symm (R.inputs.level n+q.1.1-(q.2:ℝ),q.1.2),q.2)
  inverse_normal : ∀q∈chart.target,((chart.symm q).val.2:ℝ)=(q.2:ℝ)
  bottom_iff : ∀w,w∈range (bottom (U:Set P)) ↔ ((chart w).2:ℝ)=0
  point : chart (bottom (U:Set P) p)=
    ((0,(base_chart p).2),⟨(0:ℝ),show 0≤(0:ℝ) from le_rfl⟩)

/-- The chart is produced from SAME original R and the prescribed original
regular foot. No chart, local-flatness, or inverse certificate is an input. -/
theorem exists_original_regular_foot_open_corner_chart (R : OriginalRealization U)
    (n : ℕ) (p : P) (hp : R.bottom_function p=R.inputs.level n) :
    Nonempty (OriginalFootOpenCornerData R n p) := by
  obtain ⟨χ,hpχ,hχp,hχ⟩ := exists_original_regular_foot_coordinates R n p hp
  let C := regularFootOpenChart R n χ
  have hpC : bottom (U:Set P) p∈C.source := by
    apply (regularFootOpenChart_source R n χ _).mpr
    refine ⟨R.data.bottom_in ⟨p,rfl⟩,hpχ,?_⟩
    change (0:ℝ)<1/2
    norm_num
  refine ⟨{
    base_chart := χ
    base_source := hpχ
    base_height := hχ
    chart := C
    formula := rfl
    point_source := hpC
    source_iff := regularFootOpenChart_source R n χ
    target_iff := regularFootOpenChart_target R n χ
    readout := regularFootOpenChart_readout R n χ hχ
    normal := regularFootOpenChart_normal R n χ
    inverse_formula := regularFootOpenChart_inverse_formula R n χ
    inverse_normal := regularFootOpenChart_inverse_normal R n χ
    bottom_iff := ?_
    point := ?_ }⟩
  · intro w
    change w∈range (bottom (U:Set P)) ↔ (w.val.2:ℝ)=0
    exact native_mem_bottom_iff U w
  · apply Prod.ext
    · apply Prod.ext
      · change (χ p).1-R.inputs.level n+0=0
        rw [hχp]
        ring
      · rfl
    · rfl

/-- Coordinates of the SAME previously produced closed halfcorner, without
changing its chart, radius, normal thickness or embedded map. -/
def halfcornerCoordinatePoint {R : OriginalRealization U} {n : ℕ} {p : P}
    (D : OriginalFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) : OpenFootModel :=
  ((q.1.1.val,q.1.2.val),⟨(D.thickness:ℝ)*(q.2:ℝ)/2,
    div_nonneg (mul_nonneg D.thickness.property.1 q.2.property.1) (by norm_num)⟩)

theorem halfcorner_map_mem_open_chart {R : OriginalRealization U} {n : ℕ} {p : P}
    (D : OriginalFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) :
    D.map q∈(regularFootOpenChart R n D.chart).source := by
  apply (regularFootOpenChart_source R n D.chart _).mpr
  refine ⟨D.in_bottom_neighborhood q,?_,?_⟩
  · rw [D.formula q]
    exact D.base_in_source q
  · rw [D.formula q]
    change (D.thickness:ℝ)*(q.2:ℝ)/2<1/2
    have hle := mul_le_of_le_one_right D.thickness.property.1 q.2.property.2
    linarith [D.thickness_lt_one]

theorem halfcorner_open_chart_readout {R : OriginalRealization U} {n : ℕ} {p : P}
    (D : OriginalFootHalfcornerData R n p)
    (q : FootCornerBox (D.chart p).2 D.radius × unitInterval) :
    regularFootOpenChart R n D.chart (D.map q)=halfcornerCoordinatePoint D q := by
  have hread := regularFootOpenChart_readout R n D.chart D.chart_height (D.map q)
    (halfcorner_map_mem_open_chart D q)
  have hz : (D.chart (D.map q).val.1).2=q.1.2.val := by
    rw [D.formula q]
    exact congrArg Prod.snd (D.chart.right_inv
      (D.wide_target (compensatedFootParameters (R.inputs.level n) (D.chart p).2
        D.radius D.radius_pos D.thickness D.thickness_le_radius q).1))
  apply Prod.ext
  · apply Prod.ext
    · have hs := congrArg (fun v:OpenFootModel=>v.1.1) hread
      change (regularFootOpenChart R n D.chart (D.map q)).1.1=q.1.1.val
      calc
        (regularFootOpenChart R n D.chart (D.map q)).1.1=
            R.function (D.map q)-R.inputs.level n := hs
        _ = q.1.1.val := by rw [D.height q];ring
    · exact hz
  · apply Subtype.ext
    rw [regularFootOpenChart_normal,D.formula q]
    rfl

/-- Original R alone produces an open chart compatible with the SAME complete
closed halfcorner selected by the original closed-box producer. -/
theorem exists_original_open_chart_compatible_with_halfcorner (R : OriginalRealization U)
    (n : ℕ) (p : P) (hp : R.bottom_function p=R.inputs.level n) :
    ∃D:OriginalFootHalfcornerData R n p,
      ∃C:OpenPartialHomeomorph (CappedCylinder (U:Set P)) OpenFootModel,
        C=regularFootOpenChart R n D.chart ∧ bottom (U:Set P) p∈C.source ∧
        (∀q,D.map q∈C.source) ∧ (∀q,C (D.map q)=halfcornerCoordinatePoint D q) := by
  obtain ⟨D⟩ := exists_original_regular_foot_halfcorner R n p hp
  refine ⟨D,regularFootOpenChart R n D.chart,rfl,?_,
    halfcorner_map_mem_open_chart D,halfcorner_open_chart_readout D⟩
  apply (regularFootOpenChart_source R n D.chart _).mpr
  refine ⟨R.data.bottom_in ⟨p,rfl⟩,D.point_source,?_⟩
  change (0:ℝ)<1/2
  norm_num

end Poincare4D.ActualRegularFootOpenCornerChart
