import BeltNormalCoordinates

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

/-- Negative-level normal tube, with the original positive normal coordinate. -/
def attachingModelPoint (t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k))) (u : CellBoundary k) :
    MorseModel n := recombine hk ((Real.sqrt (t^2+‖y‖^2)) • u.val) y

def attachingModelCoordinates (t : ℝ) (q : MorseModel n) :
    EuclideanSpace ℝ (Fin (n-k)) × EuclideanSpace ℝ (Fin k) :=
  (posPart hk q,(Real.sqrt (t^2+‖posPart hk q‖^2))⁻¹ • negPart hk q)

theorem attachingModelPoint_positive (t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k)))
    (u : CellBoundary k) : posPart hk (attachingModelPoint hk t y u)=y :=
  posPart_recombine hk _ _

theorem attachingModelPoint_negative (t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k)))
    (u : CellBoundary k) : negPart hk (attachingModelPoint hk t y u)=
      (Real.sqrt (t^2+‖y‖^2)) • u.val := negPart_recombine hk _ _

theorem attachingModelPoint_negative_norm_sq (t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k)))
    (u : CellBoundary k) : ‖negPart hk (attachingModelPoint hk t y u)‖^2=t^2+‖y‖^2 := by
  rw [attachingModelPoint_negative,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg _),u.property,mul_one,Real.sq_sqrt (by positivity)]

theorem attachingModelPoint_norm_sq (t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k)))
    (u : CellBoundary k) : morseNorm n (attachingModelPoint hk t y u)^2=t^2+2*‖y‖^2 := by
  rw [morseNorm_sq_eq_negPart_add_posPart hk,attachingModelPoint_positive,
    attachingModelPoint_negative_norm_sq]
  ring

theorem attachingModelPoint_value (c t : ℝ) (y : EuclideanSpace ℝ (Fin (n-k)))
    (u : CellBoundary k) : morseNormalForm hk c (attachingModelPoint hk t y u)=c-t^2/2 := by
  rw [morseNormalForm_split,attachingModelPoint_positive,attachingModelPoint_negative_norm_sq]
  ring

theorem attachingModelCoordinates_point {t : ℝ} (ht : 0<t)
    (y : EuclideanSpace ℝ (Fin (n-k))) (u : CellBoundary k) :
    attachingModelCoordinates hk t (attachingModelPoint hk t y u)=(y,u.val) := by
  have hpos : 0<Real.sqrt (t^2+‖y‖^2) := by positivity
  simp only [attachingModelCoordinates,attachingModelPoint_positive,attachingModelPoint_negative,
    smul_smul,inv_mul_cancel₀ hpos.ne',one_smul]

theorem continuous_attachingModelPoint (t : ℝ) :
    Continuous (fun p : EuclideanSpace ℝ (Fin (n-k)) × CellBoundary k =>
      attachingModelPoint hk t p.1 p.2) := by
  exact (continuous_recombine hk).comp
    ((((continuous_const.add (continuous_fst.norm.pow 2)).sqrt).smul
      (continuous_subtype_val.comp continuous_snd)).prodMk continuous_fst)

theorem continuous_attachingModelCoordinates {t : ℝ} (ht : 0<t) :
    Continuous (attachingModelCoordinates hk t) := by
  have hpos (q : MorseModel n) : 0<Real.sqrt (t^2+‖posPart hk q‖^2) := by positivity
  exact (continuous_posPart hk).prodMk
    ((((continuous_const.add ((continuous_posPart hk).norm.pow 2)).sqrt).inv₀
      (fun q => (hpos q).ne')).smul (continuous_negPart hk))

variable {hk} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
variable {I : ModelWithCorners ℝ (MorseModel n) H} {f : X→ℝ}

/-- The radial size of the ORIGINAL lower attaching sphere. -/
def attachingNormalScale (D : MorseChart n k hk c I f) : ℝ :=
  Real.sqrt (2*handleHeight D)

theorem attachingHeight_pos (D : MorseChart n k hk c I f) : 0<handleHeight D := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  dsimp [handleHeight]
  positivity

theorem attachingNormalScale_pos (D : MorseChart n k hk c I f) : 0<attachingNormalScale D :=
  Real.sqrt_pos.mpr (mul_pos (by norm_num) (attachingHeight_pos D))

theorem attachingNormalScale_sq (D : MorseChart n k hk c I f) :
    (attachingNormalScale D)^2=2*handleHeight D :=
  Real.sq_sqrt (mul_nonneg (by norm_num) (attachingHeight_pos D).le)

/-- The same genuine small normal radius as CP2 lies within BOTH chart radii. -/
theorem attachingModelPoint_inside (D : MorseChart n k hk c I f)
    (y : EuclideanSpace ℝ (Fin (n-k))) (hy : ‖y‖<handleRadius D) (u : CellBoundary k) :
    morseNorm n (attachingModelPoint hk (attachingNormalScale D) y u)<
      min D.R D.smoothRadius/2 := by
  have hR := lt_min D.radius_pos D.smoothRadius_pos
  have hr := beltNormalRadius_pos D
  have hn := norm_nonneg y
  have hsq := attachingModelPoint_norm_sq hk (attachingNormalScale D) y u
  rw [attachingNormalScale_sq] at hsq
  have hy2 : ‖y‖^2<(handleRadius D)^2 := by nlinarith
  dsimp [handleRadius,handleHeight] at hsq hy2 ⊢
  have hnorm : 0≤morseNorm n (attachingModelPoint hk (attachingNormalScale D) y u) := norm_nonneg _
  nlinarith [sq_nonneg (min D.R D.smoothRadius)]

end Poincare4D.ActualMorseLevelSpheres
