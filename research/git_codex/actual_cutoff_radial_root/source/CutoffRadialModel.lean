import CutoffRadialScalar

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff Classical
namespace Poincare4D.ActualCutoffRadialRoot
open DifferentialGeometry.Topology.Morse DifferentialGeometry.Topology.Morse.CellAttachment
open DifferentialGeometry.Topology.Morse.ManifoldCellAttachment
open NativeCriticalAttachment ActualJointRoundingContract

variable {H X : Type*} [TopologicalSpace H] [TopologicalSpace X] [ChartedSpace H X]
  {I : ModelWithCorners ℝ (MorseModel 5) H} {f : X → ℝ} {c η : ℝ}
  {D : MorseChart 5 2 (by decide) c I f}

theorem radialPoint_neg (u : Neg) (y : Pos) (w : ℝ) :
    negPart (by decide : 2≤5) (radialPoint u y w)=u :=
  negPart_recombine _ _ _

theorem radialPoint_pos_sq (u : Neg) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    ‖posPart (by decide : 2≤5) (radialPoint u y w)‖^2=w := by
  simp only [radialPoint,posPart_recombine,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg (Real.sqrt_nonneg w),hy,mul_one,Real.sq_sqrt hw]

theorem radialPoint_norm_sq (u : Neg) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    morseNorm 5 (radialPoint u y w)^2=‖u‖^2+w := by
  rw [morseNorm_sq_split (by decide : 2≤5),radialPoint_pos_sq u y hy hw,radialPoint_neg]
  ring

theorem actual_model_eq_scalar (q : RoundingData D η) (t : ℝ)
    (u : Neg) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t
      (radialPoint u y w)=scalar q t (‖u‖^2) w := by
  unfold modelSublevelFamily modelRoundedFunction modelAttachedFunction
  rw [morseNormalForm_split,radialPoint_neg,radialPoint_pos_sq u y hy hw,
    radialPoint_norm_sq u y hy hw]
  dsimp [scalar,cutoff,cap]
  ring

theorem actual_radial_derivative (q : RoundingData D η) (t : ℝ)
    (u : Neg) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    fderiv ℝ (modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t)
      (radialPoint u y w)
      (recombine (by decide : 2≤5) (0 : Neg) (posPart (by decide : 2≤5) (radialPoint u y w))) =
    w*(1+(1-t)*(cap q (‖u‖^2)-‖u‖^2+2*q.ε)*
      (deriv Real.smoothTransition ((‖u‖^2+w-q.R₀^2)/(q.R₁^2-q.R₀^2))/(q.R₁^2-q.R₀^2))) := by
  rw [fderiv_modelSublevelFamily_direction_pos _ _ _ _ _ _ _ _ q.R₀_R₁ q.R₀_nonneg,
    morseNormalForm_split]
  unfold modelAttachedFunction
  rw [radialPoint_neg,radialPoint_pos_sq u y hy hw,radialPoint_norm_sq u y hy hw]
  dsimp [cap]
  ring

theorem actual_radial_derivative_ge (q : RoundingData D η) {b : ℝ}
    (hb : 0<b) (hq : Ratios q b) {t : ℝ} (ht : t≤1)
    (u : Neg) (hu : ‖u‖^2≤3*b/4) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    w ≤ fderiv ℝ (modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ t)
      (radialPoint u y w)
      (recombine (by decide : 2≤5) (0 : Neg) (posPart (by decide : 2≤5) (radialPoint u y w))) := by
  rw [actual_radial_derivative q t u y hy hw]
  have hprod := mul_nonneg
    (mul_nonneg (sub_nonneg.mpr ht) (beta_nonneg q hb hq hu))
    (div_nonneg (smoothTransition_deriv_nonneg ((‖u‖^2+w-q.R₀^2)/(q.R₁^2-q.R₀^2))) (gap_pos q).le)
  nlinarith only [mul_nonneg hw hprod]

theorem actual_time_derivative_le (q : RoundingData D η) {b : ℝ}
    (hb : 0<b) (hq : Ratios q b) (t : ℝ)
    (u : Neg) (hu : ‖u‖^2≤3*b/4) (y : Pos) (hy : ‖y‖=1) {w : ℝ} (hw : 0≤w) :
    deriv (fun s : ℝ => modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ s
      (radialPoint u y w)) t ≤ -b/8 := by
  have heq : (fun s : ℝ => modelSublevelFamily (by decide : 2≤5) c q.ε q.r q.δ q.R₀ q.R₁ s
      (radialPoint u y w)) = fun s => scalar q s (‖u‖^2) w :=
    funext fun s => actual_model_eq_scalar q s u y hy hw
  rw [heq]
  exact scalar_time_deriv_le q hb hq hu (sq_nonneg _) t w

end Poincare4D.ActualCutoffRadialRoot
