import ActualMorseComplementChart

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff

namespace Poincare4D.ActualCriticalSurgeryComplement
open DifferentialGeometry.Topology DifferentialGeometry.Topology.Morse
open DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open ProperMorseHandleAttachment ActualMorseLevelSpheres

variable {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A genuine local path through the original critical height, keeping both
angular directions and total radius. No ODE flow is postulated. -/
def splitCrossingTrack (h τ : ℝ) (p : E × F) : E × F :=
  (Real.sqrt (‖p.1‖^2-3*h*τ/2) • direction p.1,
   Real.sqrt (‖p.2‖^2+3*h*τ/2) • direction p.2)

omit [NormedSpace ℝ E] [NormedSpace ℝ F] in
theorem splitCrossingTrack_args_pos {h ρ L τ : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) (ht : τ ∈ Icc (0:ℝ) 1) :
    0 < ‖p.1‖^2-3*h*τ/2 ∧ 0 < ‖p.2‖^2+3*h*τ/2 := by
  constructor <;> nlinarith [hp.1,hp.2.1,ht.1,ht.2,sq_nonneg ρ]

theorem splitCrossingTrack_norms_sq {h ρ L τ : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) (ht : τ ∈ Icc (0:ℝ) 1) :
    ‖(splitCrossingTrack h τ p).1‖^2 = ‖p.1‖^2-3*h*τ/2 ∧
    ‖(splitCrossingTrack h τ p).2‖^2 = ‖p.2‖^2+3*h*τ/2 := by
  have hpos := incoming_norms_pos hh hp
  have ha := splitCrossingTrack_args_pos hh hp ht
  constructor
  · rw [show (splitCrossingTrack h τ p).1 =
        Real.sqrt (‖p.1‖^2-3*h*τ/2) • direction p.1 from rfl,
      norm_smul_direction hpos.1 (Real.sqrt_nonneg _),Real.sq_sqrt ha.1.le]
  · rw [show (splitCrossingTrack h τ p).2 =
        Real.sqrt (‖p.2‖^2+3*h*τ/2) • direction p.2 from rfl,
      norm_smul_direction hpos.2 (Real.sqrt_nonneg _),Real.sq_sqrt ha.2.le]

theorem splitCrossingTrack_zero {h ρ L : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : splitCrossingTrack h 0 p = p := by
  have hpos := incoming_norms_pos hh hp
  apply Prod.ext <;>
    simp only [splitCrossingTrack,mul_zero,zero_div,sub_zero,add_zero,
      Real.sqrt_sq (norm_nonneg _)]
  · exact norm_smul_direction_self hpos.1
  · exact norm_smul_direction_self hpos.2

theorem splitCrossingTrack_one {h ρ L : ℝ} (_hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) : splitCrossingTrack h 1 p = forward h p := by
  have heq : ‖p.1‖^2-3*h/2 = ‖p.2‖^2+h/2 := by linarith [hp.1]
  simp only [splitCrossingTrack,forward,mul_one,heq]

theorem splitCrossingTrack_total_norm_sq {h ρ L τ : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) (ht : τ ∈ Icc (0:ℝ) 1) :
    ‖(splitCrossingTrack h τ p).1‖^2+‖(splitCrossingTrack h τ p).2‖^2 =
      ‖p.1‖^2+‖p.2‖^2 := by
  rw [(splitCrossingTrack_norms_sq hh hp ht).1,(splitCrossingTrack_norms_sq hh hp ht).2]
  ring

theorem splitCrossingTrack_avoids_axes {h ρ L τ : ℝ} (hh : 0 < h)
    {p : E × F} (hp : p ∈ incomingSet h ρ L) (ht : τ ∈ Icc (0:ℝ) 1) :
    (splitCrossingTrack h τ p).1 ≠ 0 ∧ (splitCrossingTrack h τ p).2 ≠ 0 := by
  have hn := splitCrossingTrack_norms_sq hh hp ht
  have ha := splitCrossingTrack_args_pos hh hp ht
  constructor
  · intro hz
    rw [hz,norm_zero] at hn
    nlinarith [hn.1]
  · intro hz
    rw [hz,norm_zero] at hn
    nlinarith [hn.2]

theorem continuous_splitCrossingTrack {h ρ L : ℝ} (hh : 0 < h) :
    Continuous (fun z : incomingSet (E:=E) (F:=F) h ρ L × Icc (0:ℝ) 1 =>
      splitCrossingTrack h z.2.val z.1.val) := by
  have hu : Continuous (fun z : incomingSet (E:=E) (F:=F) h ρ L × Icc (0:ℝ) 1 => z.1.val.1) :=
    continuous_fst.comp (continuous_subtype_val.comp continuous_fst)
  have hv : Continuous (fun z : incomingSet (E:=E) (F:=F) h ρ L × Icc (0:ℝ) 1 => z.1.val.2) :=
    continuous_snd.comp (continuous_subtype_val.comp continuous_fst)
  have ht : Continuous (fun z : incomingSet (E:=E) (F:=F) h ρ L × Icc (0:ℝ) 1 => z.2.val) :=
    continuous_subtype_val.comp continuous_snd
  have hdu := (hu.norm.inv₀ (fun z => (incoming_norms_pos hh z.1.property).1.ne')).smul hu
  have hdv := (hv.norm.inv₀ (fun z => (incoming_norms_pos hh z.1.property).2.ne')).smul hv
  exact (((hu.norm.pow 2).sub ((continuous_const.mul ht).div_const 2)).sqrt.smul hdu).prodMk
    (((hv.norm.pow 2).add ((continuous_const.mul ht).div_const 2)).sqrt.smul hdv)

variable {n k : ℕ} {hk : k ≤ n} {c : ℝ}
variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel n) H} {f : X → ℝ}

/-- The ACTUAL SAME original chart track, as an ambient point of X. -/
def actualChartCrossingTrack (D : MorseChart n k hk c I f) (ρ : ℝ)
    (x : incomingActualRegion D ρ) (τ : ℝ) : X :=
  D.χ (splitRecombine hk (splitCrossingTrack (handleHeight D) τ
    (splitCoordinates hk (D.χ.symm x.val.val))))

theorem actualChartCrossingTrack_in_source (D : MorseChart n k hk c I f) (ρ : ℝ)
    (x : incomingActualRegion D ρ) {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    splitRecombine hk (splitCrossingTrack (handleHeight D) τ
      (splitCoordinates hk (D.χ.symm x.val.val))) ∈ D.χ.source := by
  apply D.closedBall_subset_source
  apply norm_le_chartRadius_of_sq_lt D
  rw [morseNorm_splitRecombine_sq,
    splitCrossingTrack_total_norm_sq (attachingHeight_pos D) x.property.2 ht]
  exact x.property.2.2.2

theorem actualChartCrossingTrack_value (D : MorseChart n k hk c I f) (ρ : ℝ)
    (x : incomingActualRegion D ρ) {τ : ℝ} (ht : τ ∈ Icc (0:ℝ) 1) :
    f (actualChartCrossingTrack D ρ x τ) = c-handleHeight D+3*handleHeight D*τ/2 := by
  have hnorm : morseNorm n (splitRecombine hk (splitCrossingTrack (handleHeight D) τ
      (splitCoordinates hk (D.χ.symm x.val.val)))) ≤ D.R := by
    apply norm_le_chartRadius_of_sq_lt D
    rw [morseNorm_splitRecombine_sq,
      splitCrossingTrack_total_norm_sq (attachingHeight_pos D) x.property.2 ht]
    exact x.property.2.2.2
  rw [actualChartCrossingTrack,D.normalForm_on _ hnorm,morseNormalForm_split]
  simp only [splitRecombine,negPart_recombine,posPart_recombine]
  rw [(splitCrossingTrack_norms_sq (attachingHeight_pos D) x.property.2 ht).1,
    (splitCrossingTrack_norms_sq (attachingHeight_pos D) x.property.2 ht).2]
  linarith [x.property.2.1]

theorem actualChartCrossingTrack_zero (D : MorseChart n k hk c I f) (ρ : ℝ)
    (x : incomingActualRegion D ρ) : actualChartCrossingTrack D ρ x 0 = x.val.val := by
  rw [actualChartCrossingTrack,splitCrossingTrack_zero (attachingHeight_pos D) x.property.2,
    splitRecombine_coordinates,D.χ.right_inv x.property.1]

theorem actualChartCrossingTrack_one (D : MorseChart n k hk c I f) (ρ : ℝ)
    (x : incomingActualRegion D ρ) : actualChartCrossingTrack D ρ x 1 =
      (actualMorseComplementHomeomorph D ρ x).val.val := by
  rw [actualChartCrossingTrack,splitCrossingTrack_one (attachingHeight_pos D) x.property.2,
    actualMorseComplementHomeomorph_apply_val]

theorem continuous_actualChartCrossingTrack (D : MorseChart n k hk c I f) (ρ : ℝ) :
    Continuous (fun z : incomingActualRegion D ρ × Icc (0:ℝ) 1 =>
      actualChartCrossingTrack D ρ z.1 z.2.val) := by
  have hcoords : Continuous (fun x : incomingActualRegion D ρ =>
      (actualToCoordinates D x : incomingSet (handleHeight D) ρ (chartComplementRadius D))) :=
    continuous_actualToCoordinates D
  have hpre : Continuous (fun z : incomingActualRegion D ρ × Icc (0:ℝ) 1 =>
      (actualToCoordinates D z.1,z.2)) :=
    (hcoords.comp continuous_fst).prodMk continuous_snd
  have hmodel := (continuous_splitRecombine hk).comp
    ((continuous_splitCrossingTrack (E:=EuclideanSpace ℝ (Fin k))
      (F:=EuclideanSpace ℝ (Fin (n-k))) (attachingHeight_pos D)).comp hpre)
  apply continuousOn_univ.mp
  exact D.χ.continuousOn_toFun.comp hmodel.continuousOn
    (fun z _ => actualChartCrossingTrack_in_source D ρ z.1 z.2.property)

end Poincare4D.ActualCriticalSurgeryComplement
