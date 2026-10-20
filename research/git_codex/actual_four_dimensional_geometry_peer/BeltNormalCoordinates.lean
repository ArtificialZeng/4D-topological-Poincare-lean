import ActualLevelSpheres

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualMorseLevelSpheres
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment

variable {n k : ℕ} (hk : k≤n)

/-- Explicit normal-coordinate tube of a positive Morse-level sphere. -/
def beltModelPoint (r : ℝ) (x : EuclideanSpace ℝ (Fin k)) (v : CellBoundary (n-k)) :
    MorseModel n := recombine hk x ((Real.sqrt (r^2+‖x‖^2)) • v.val)

/-- The inverse coordinate expression is global and has no pole when r>0. -/
def beltModelCoordinates (r : ℝ) (y : MorseModel n) :
    EuclideanSpace ℝ (Fin k) × EuclideanSpace ℝ (Fin (n-k)) :=
  (negPart hk y,(Real.sqrt (r^2+‖negPart hk y‖^2))⁻¹ • posPart hk y)

theorem beltModelPoint_negative (r : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : CellBoundary (n-k)) : negPart hk (beltModelPoint hk r x v)=x := by
  exact negPart_recombine hk _ _

theorem beltModelPoint_positive (r : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : CellBoundary (n-k)) : posPart hk (beltModelPoint hk r x v)=
      (Real.sqrt (r^2+‖x‖^2)) • v.val := by
  exact posPart_recombine hk _ _

theorem beltModelPoint_positive_norm_sq (r : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : CellBoundary (n-k)) : ‖posPart hk (beltModelPoint hk r x v)‖^2=r^2+‖x‖^2 := by
  rw [beltModelPoint_positive,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),v.property,mul_one,Real.sq_sqrt (by positivity)]

theorem beltModelPoint_norm_sq (r : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : CellBoundary (n-k)) : morseNorm n (beltModelPoint hk r x v)^2=r^2+2*‖x‖^2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk,beltModelPoint_negative,
    beltModelPoint_positive_norm_sq]
  ring

theorem beltModelPoint_value (c r : ℝ) (x : EuclideanSpace ℝ (Fin k))
    (v : CellBoundary (n-k)) : morseNormalForm hk c (beltModelPoint hk r x v)=c+r^2/2 := by
  rw [morseNormalForm_split,beltModelPoint_negative,beltModelPoint_positive_norm_sq]
  ring

theorem beltModelCoordinates_point {r : ℝ} (hr : 0<r)
    (x : EuclideanSpace ℝ (Fin k)) (v : CellBoundary (n-k)) :
    beltModelCoordinates hk r (beltModelPoint hk r x v)=(x,v.val) := by
  have hpos : 0<Real.sqrt (r^2+‖x‖^2) := by positivity
  simp only [beltModelCoordinates,beltModelPoint_negative,beltModelPoint_positive,
    smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]

theorem continuous_beltModelPoint (r : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin k) × CellBoundary (n-k) =>
      beltModelPoint hk r p.1 p.2) := by
  exact (continuous_recombine hk).comp (continuous_fst.prodMk
    (((continuous_const.add (continuous_fst.norm.pow 2)).sqrt).smul
      (continuous_subtype_val.comp continuous_snd)))

theorem continuous_beltModelCoordinates {r : ℝ} (hr : 0<r) :
    Continuous (beltModelCoordinates hk r) := by
  have hpos (y : MorseModel n) : 0<Real.sqrt (r^2+‖negPart hk y‖^2) := by positivity
  exact (continuous_negPart hk).prodMk
    ((((continuous_const.add ((continuous_negPart hk).norm.pow 2)).sqrt).inv₀
      (fun y => (hpos y).ne')).smul (continuous_posPart hk))

variable {hk} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- The chosen normal radius is genuinely positive and depends only on D. -/
theorem beltNormalRadius_pos (D : MorseChart n k hk c I f) : 0<handleRadius D :=
  div_pos (lt_min D.radius_pos D.smoothRadius_pos) (by norm_num)

/-- Every explicit tube point for ‖x‖<r lies well inside BOTH chart radii. -/
theorem beltModelPoint_inside (D : MorseChart n k hk c I f)
    (x : EuclideanSpace ℝ (Fin k)) (hx : ‖x‖<handleRadius D) (v : CellBoundary (n-k)) :
    morseNorm n (beltModelPoint hk (handleRadius D) x v)<min D.R D.smoothRadius/2 := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  have hr := beltNormalRadius_pos D
  have hn := norm_nonneg x
  have hsq := beltModelPoint_norm_sq hk (handleRadius D) x v
  have hx2 : ‖x‖^2<(handleRadius D)^2 := by nlinarith
  dsimp [handleRadius] at hsq hx2 ⊢
  have hnorm : 0≤morseNorm n (beltModelPoint hk (handleRadius D) x v) := norm_nonneg _
  nlinarith [sq_nonneg (min D.R D.smoothRadius)]

end Poincare4D.ActualMorseLevelSpheres
