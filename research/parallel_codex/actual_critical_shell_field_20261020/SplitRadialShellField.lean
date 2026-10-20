import SameChartSmoothConjugation
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
open Set Function Topology
open scoped Manifold ContDiff RealInnerProductSpace

namespace Poincare4D.ActualCriticalShellField

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F]

/-- The two split axes are genuinely excluded. -/
def splitRegular : Set (E × F) := {p | p.1 ≠ 0 ∧ p.2 ≠ 0}

def radialField (p : E × F) : E × F :=
  (-(2 * ‖p.1‖^2)⁻¹ • p.1, (2 * ‖p.2‖^2)⁻¹ • p.2)

def splitHeight (c : ℝ) (p : E × F) : ℝ := c + (‖p.2‖^2-‖p.1‖^2)/2

def splitTotal (p : E × F) : ℝ := ‖p.1‖^2+‖p.2‖^2

omit [InnerProductSpace ℝ E] [InnerProductSpace ℝ F] in
theorem isOpen_splitRegular : IsOpen (splitRegular (E:=E) (F:=F)) :=
  (isOpen_ne_fun continuous_fst continuous_const).inter
    (isOpen_ne_fun continuous_snd continuous_const)

theorem contDiffAt_radialField {p : E × F} (hp : p ∈ splitRegular) :
    ContDiffAt ℝ ∞ radialField p := by
  have hu : (2:ℝ)*‖p.1‖^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp.1))
  have hv : (2:ℝ)*‖p.2‖^2 ≠ 0 := mul_ne_zero (by norm_num) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hp.2))
  exact ((((contDiffAt_const.mul (contDiffAt_fst.norm_sq ℝ)).inv hu).neg).smul
    contDiffAt_fst).prodMk
    (((contDiffAt_const.mul (contDiffAt_snd.norm_sq ℝ)).inv hv).smul contDiffAt_snd)

theorem contDiffOn_radialField :
    ContDiffOn ℝ ∞ (radialField (E:=E) (F:=F)) splitRegular :=
  fun _ hp => (contDiffAt_radialField hp).contDiffWithinAt

theorem hasFDerivAt_splitHeight (c : ℝ) (p : E × F) :
    HasFDerivAt (splitHeight c)
      ((2:ℝ)⁻¹ • ((2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ E F)) -
        (2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E F)))) p := by
  change HasFDerivAt (fun x:E×F => c+(‖x.2‖^2-‖x.1‖^2)/2) _ p
  have h := (((hasFDerivAt_snd (𝕜:=ℝ) (E:=E) (F:=F) (p:=p)).norm_sq).sub
    ((hasFDerivAt_fst (𝕜:=ℝ) (E:=E) (F:=F) (p:=p)).norm_sq)).const_smul ((2:ℝ)⁻¹) |>.const_add c
  simpa only [Pi.smul_apply, Pi.sub_apply, smul_eq_mul, div_eq_mul_inv,
    mul_comm] using h

theorem hasFDerivAt_splitTotal (p : E × F) :
    HasFDerivAt splitTotal
      ((2 • (innerSL ℝ p.1).comp (ContinuousLinearMap.fst ℝ E F)) +
        (2 • (innerSL ℝ p.2).comp (ContinuousLinearMap.snd ℝ E F))) p := by
  exact ((hasFDerivAt_fst (𝕜:=ℝ) (E:=E) (F:=F) (p:=p)).norm_sq).add
    ((hasFDerivAt_snd (𝕜:=ℝ) (E:=E) (F:=F) (p:=p)).norm_sq)

theorem fderiv_splitHeight_radialField (c : ℝ) {p : E × F} (hp : p ∈ splitRegular) :
    fderiv ℝ (splitHeight c) p (radialField p) = 1 := by
  rw [(hasFDerivAt_splitHeight c p).fderiv]
  simp only [radialField, smul_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq, smul_eq_mul]
  field_simp [norm_ne_zero_iff.mpr hp.1,norm_ne_zero_iff.mpr hp.2]
  ring

theorem fderiv_splitTotal_radialField {p : E × F} (hp : p ∈ splitRegular) :
    fderiv ℝ splitTotal p (radialField p) = 0 := by
  rw [(hasFDerivAt_splitTotal p).fderiv]
  simp only [radialField, smul_apply, add_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd',
    innerSL_apply_apply, inner_smul_right, real_inner_self_eq_norm_sq ]
  field_simp [norm_ne_zero_iff.mpr hp.1,norm_ne_zero_iff.mpr hp.2]
  ring

end Poincare4D.ActualCriticalShellField
