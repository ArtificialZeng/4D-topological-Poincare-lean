import NativeEndNeighborhoods

noncomputable section
set_option autoImplicit false
open Set Function Filter Topology TopologicalSpace
open scoped Manifold ContDiff Classical

namespace Poincare4D.ActualEndRoundingPatch
open DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Handle
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ProperMorseSlabCrossing ProperCobordism
open CappedEndRounding

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
  {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

theorem handleRadius_sq (D : MorseChart n k hk c I f) :
    handleRadius D ^ 2 = handleHeight D := by
  simp only [handleRadius, handleHeight]
  ring

theorem handleRadius_positive (D : MorseChart n k hk c I f) :
    0 < handleRadius D :=
  div_pos (lt_min D.radius_pos D.smoothRadius_pos) (by norm_num)

/-- A small original coordinate point really belongs to the original complete
closed handle. No replacement parameterization or range premise is used. -/
theorem small_model_mem_closedHandle (D : MorseChart n k hk c I f)
    (y : MorseModel n) (hy : morseNorm n y ≤ handleRadius D) :
    D.χ y ∈ range (closedHandle D) := by
  have hr := handleRadius_positive D
  have hh : 0 < handleHeight D := by rw [← handleRadius_sq D]; positivity
  have hneg := negPart_norm_le_morseNorm hk y
  have hpos := posPart_norm_le_morseNorm hk y
  have hyn : 0 ≤ morseNorm n y := norm_nonneg _
  have hneg0 : 0 ≤ ‖negPart hk y‖ := norm_nonneg _
  have hpos0 : 0 ≤ ‖posPart hk y‖ := norm_nonneg _
  have hm : y ∈ modelHandle hk (handleHeight D) (handleRadius D) := by
    constructor
    · nlinarith
    · have hrh := handleRadius_sq D
      nlinarith [sq_nonneg ‖posPart hk y‖]
  rw [← modelHandleMap_range hk (handleHeight D) (handleRadius D) hh hr] at hm
  obtain ⟨q, rfl⟩ := hm
  exact ⟨q, rfl⟩

variable {P : Type*} [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  (U : Opens P)
attribute [local instance] CappedBoundary.cappedChartedSpace TopologicalSpace.Opens.instChartedSpace

/-- A genuine open core of the original bottom box, including its native time
zero face. The core uses the original Morse chart and physical interval. -/
def bottomBoxCore {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) :
    Set (CappedCylinder (U : Set P)) :=
  {z | z.val.1 ∈ D.χ '' {y | morseNorm 4 y < handleRadius D} ∧
    (z.val.2 : ℝ) < (e : ℝ) / 2}

theorem bottomBoxCore_isOpen {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) :
    IsOpen (bottomBoxCore U D e) := by
  have hρ : Continuous (morseNorm 4) :=
    continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin 4 => ℝ))
  have hR : handleRadius D ≤ D.R := by
    have hp := lt_min D.radius_pos D.smoothRadius_pos
    dsimp [handleRadius]
    exact (by linarith : min D.R D.smoothRadius / 4 ≤ min D.R D.smoothRadius).trans
      (min_le_left _ _)
  have hbase : IsOpen (D.χ '' {y | morseNorm 4 y < handleRadius D}) :=
    D.χ.isOpen_image_of_subset_source (isOpen_lt hρ continuous_const)
      (fun y hy => D.closedBall_subset_source y (hy.le.trans hR))
  exact (hbase.preimage (smooth_base U).continuous).inter
    (isOpen_lt (smooth_height U).continuous continuous_const)

theorem bottomBoxCore_subset_original_box {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : P → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (he : 0 < (e : ℝ)) :
    bottomBoxCore U D e ⊆ range (bottomHalf U (closedHandle D) e) := by
  rintro z ⟨⟨y, hy, hbase⟩, ht⟩
  obtain ⟨q, hq⟩ := small_model_mem_closedHandle D y hy.le
  let t : unitInterval := ⟨2 * (z.val.2 : ℝ) / (e : ℝ), by
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num) z.val.2.property.1) he.le
    · apply (div_le_one he).mpr
      linarith⟩
  refine ⟨(q, t), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact hq.trans hbase
  · apply Subtype.ext
    change (e : ℝ) * (2 * (z.val.2 : ℝ) / (e : ℝ)) / 2 = (z.val.2 : ℝ)
    field_simp

def topBoxCore {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) :
    Set (CappedCylinder (U : Set P)) :=
  {z | z.val.1 ∈ Subtype.val '' (D.χ '' {y | morseNorm 4 y < handleRadius D}) ∧
    1 - (z.val.2 : ℝ) < (e : ℝ) / 2}

theorem topBoxCore_isOpen {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) :
    IsOpen (topBoxCore U D e) := by
  have hρ : Continuous (morseNorm 4) :=
    continuous_norm.comp (PiLp.continuous_toLp (p := (2 : ENNReal)) (β := fun _ : Fin 4 => ℝ))
  have hR : handleRadius D ≤ D.R := by
    have hp := lt_min D.radius_pos D.smoothRadius_pos
    dsimp [handleRadius]
    exact (by linarith : min D.R D.smoothRadius / 4 ≤ min D.R D.smoothRadius).trans
      (min_le_left _ _)
  have hbase : IsOpen (D.χ '' {y | morseNorm 4 y < handleRadius D}) :=
    D.χ.isOpen_image_of_subset_source (isOpen_lt hρ continuous_const)
      (fun y hy => D.closedBall_subset_source y (hy.le.trans hR))
  exact ((U.isOpen.isOpenMap_subtype_val _ hbase).preimage (smooth_base U).continuous).inter
    (isOpen_lt (continuous_const.sub (smooth_height U).continuous) continuous_const)

theorem topBoxCore_subset_original_box {k : ℕ} {hk : k ≤ 4} {c : ℝ} {f : U → ℝ}
    (D : MorseChart 4 k hk c fourModel f) (e : unitInterval) (he : 0 < (e : ℝ)) :
    topBoxCore U D e ⊆ range (topHalf U (closedHandle D) e) := by
  rintro z ⟨⟨x, ⟨y, hy, hbase⟩, hx⟩, ht⟩
  obtain ⟨q, hq⟩ := small_model_mem_closedHandle D y hy.le
  let t : unitInterval := ⟨2 * (1 - (z.val.2 : ℝ)) / (e : ℝ), by
    constructor
    · exact div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr z.val.2.property.2)) he.le
    · apply (div_le_one he).mpr
      linarith⟩
  refine ⟨(q, t), ?_⟩
  apply Subtype.ext
  apply Prod.ext
  · exact (congrArg Subtype.val (hq.trans hbase)).trans hx
  · apply Subtype.ext
    change 1 - (e : ℝ) * (2 * (1 - (z.val.2 : ℝ)) / (e : ℝ)) / 2 = (z.val.2 : ℝ)
    field_simp
    ring

end Poincare4D.ActualEndRoundingPatch
