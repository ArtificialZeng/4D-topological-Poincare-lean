import TwoLiftNormalTransverseTarget
import Mathlib.Analysis.InnerProductSpace.Calculus

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualPhaseLiftCompression
open Set Metric Function Filter Topology
open scoped Manifold ContDiff
open ActualSmoothMorseNormalProducts DifferentialGeometry.Topology
open ManifoldRelativeImmersion (IPlane JFour ICoord)
open ActualIncomingJointCollar

def radialSq (z : ℂ × ℂ) : ℝ × ℝ := (‖z.1‖^2,‖z.2‖^2)

theorem radialSq_smooth : ContDiff ℝ ∞ radialSq := by
  exact (contDiff_fst.norm_sq ℂ).prodMk (contDiff_snd.norm_sq ℂ)

theorem radialNormalDisk_smooth (u β : Circle) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ=>radialNormalDisk u β z.1 z.2) := by
  exact ((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_fst)).mul contDiff_const).prodMk
    (((Complex.ofRealCLM.contDiff.comp (contDiff_const.add contDiff_snd)).mul contDiff_const).neg)

theorem radialSq_disk (u β : Circle) (z : ℝ × ℝ) :
    radialSq (radialNormalDisk u β z.1 z.2)=((1+z.1)^2,(1+z.2)^2) := by
  simp only [radialSq,radialNormalDisk,norm_neg,norm_mul,Circle.norm_coe,mul_one,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem radialPolynomial_deriv : HasFDerivAt
    (fun z : ℝ × ℝ=>((1+z.1)^2,(1+z.2)^2))
    ((2:ℝ) • ContinuousLinearMap.id ℝ (ℝ × ℝ)) 0 := by
  have hf:=((hasFDerivAt_fst (𝕜:=ℝ) (p:=(0:ℝ × ℝ))).const_add 1).pow 2
  have hg:=((hasFDerivAt_snd (𝕜:=ℝ) (p:=(0:ℝ × ℝ))).const_add 1).pow 2
  convert hf.prodMk hg using 1
  simp
  ext <;> rfl

theorem radialSq_central (u β : Circle) (t : ℝ) :
    radialSq ((u:ℂ),(β:ℂ)*phase t)=(1,1) := by
  simp [radialSq,Circle.norm_coe,phase_norm]
end Poincare4D.ActualPhaseLiftCompression
