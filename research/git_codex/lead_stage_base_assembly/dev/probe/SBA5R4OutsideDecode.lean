import SBA5R4CaseOutside
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set
open scoped ContDiff
namespace Poincare4D.SBA5.R4
open SmoothStageLead ThreeStageSmoothAtlas ParentCollarLead
open GlobalSelfPlumbing (Ambient normalRadius)
variable {n : ℕ} {sign : Fin n → Bool} {k : Fin n}

def outsideEncode (k : Fin n) (p : ℝ × ℂ × ℝ) : Ambient :=
  (FiniteKinkGeneratorTubes.blockCenter k + p.2.1, (normalRadius - p.1) • expI p.2.2)
def outsideDecode (k : Fin n) (θ : ℝ) (z : Ambient) : ℝ × ℂ × ℝ :=
  (normalRadius - ‖z.2‖, z.1 - FiniteKinkGeneratorTubes.blockCenter k, argNear θ z.2)

theorem outsideEncode_model (q : Ambient) :
    outsideEncode k (outsideModel (sign k) q) = parentCoord sign k q := by
  simp [outsideEncode,outsideModel,parentCoord,expI]

theorem contDiff_outsideEncode (k : Fin n) : ContDiff ℝ ∞ (outsideEncode k) := by
  have he := contDiff_expI
  unfold outsideEncode
  fun_prop

theorem outsideDecode_model (q : Ambient) (θ : ℝ)
    (hr : 0 < normalRadius + q.1.im)
    (ha : |(outsideModel (sign k) q).2.2 - θ| < Real.pi) :
    outsideDecode k θ (parentCoord sign k q) = outsideModel (sign k) q := by
  have hn : ‖(parentCoord sign k q).2‖ = normalRadius + q.1.im := by
    rw [parentCoord,norm_smul,show ‖(Circle.exp _ : ℂ)‖ = 1 from Circle.norm_coe _,mul_one,
      Real.norm_of_nonneg hr.le]
  have ha' : argNear θ (parentCoord sign k q).2 = (outsideModel (sign k) q).2.2 :=
    argAt_polar hr ha
  apply Prod.ext
  · change normalRadius - ‖(parentCoord sign k q).2‖ = -q.1.im
    rw [hn]
    ring
  · apply Prod.ext
    · change FiniteKinkGeneratorTubes.blockCenter k + _ - FiniteKinkGeneratorTubes.blockCenter k = _
      abel
    · exact ha'

theorem contDiffAt_outsideDecode (q : Ambient) (θ : ℝ)
    (hr : 0 < normalRadius + q.1.im)
    (ha : |(outsideModel (sign k) q).2.2 - θ| < Real.pi) :
    ContDiffAt ℝ ∞ (outsideDecode k θ) (parentCoord sign k q) := by
  have hn : (parentCoord sign k q).2 ≠ 0 :=
    smul_ne_zero hr.ne' (Circle.coe_ne_zero _)
  have hs : (parentCoord sign k q).2 * (Circle.exp (-θ) : ℂ) ∈ Complex.slitPlane :=
    SBase.polar_slit hr ha
  have hnorm : ContDiffAt ℝ ∞ (fun z : Ambient => ‖z.2‖) (parentCoord sign k q) :=
    (contDiffAt_norm ℝ hn).comp _ contDiffAt_snd
  have harg : ContDiffAt ℝ ∞ (fun z : Ambient => argNear θ z.2) (parentCoord sign k q) :=
    (cda_argAt θ hs).comp _ contDiffAt_snd
  exact (contDiffAt_const.sub hnorm).prodMk
    ((contDiffAt_fst.sub contDiffAt_const).prodMk harg)
end Poincare4D.SBA5.R4
