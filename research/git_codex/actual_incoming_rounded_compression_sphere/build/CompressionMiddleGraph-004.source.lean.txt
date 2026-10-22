import CompressionSourceCoordinates

noncomputable section
set_option autoImplicit false
namespace Poincare4D.ActualRoundedCompressionMiddle
open Set Function
open scoped Manifold ContDiff
open ManifoldRelativeImmersion (IPlane ICoord)
open CoreReembedding.WhitneyGeneralPosition (Ambient)
open ActualIncomingJointCollar

/-- Actual ambient map underlying the middle/transition part of the sphere. -/
def profileGraph (β:Circle) (θ ell:ℝ→ℝ) (q:ℂ × ℝ) : Ambient :=
  (ell q.2 • q.1,(β:ℂ)*phase (θ q.2))

theorem profileGraph_smooth (β:Circle) {θ ell:ℝ→ℝ}
    (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell) :
    ContDiff ℝ ∞ (profileGraph β θ ell) := by
  have ha:=hl.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd:ℂ × ℝ→ℝ))
  have hb:=phase_smooth.comp (hθ.comp (contDiff_snd : ContDiff ℝ ∞ (Prod.snd:ℂ × ℝ→ℝ)))
  exact (ha.smul contDiff_fst).prodMk (contDiff_const.mul hb)

/-- The 3D coordinate graph has full injective derivative wherever the phase
clock derivative is nonzero and the radial multiplier is positive. No spherical
rank conclusion or local embedding is assumed. -/
theorem profileGraph_rank (β:Circle) {θ ell:ℝ→ℝ}
    (hθ:ContDiff ℝ ∞ θ) (hl:ContDiff ℝ ∞ ell) (q:ℂ × ℝ)
    (ht:deriv θ q.2≠0) (hp:ell q.2≠0) :
    Injective (fderiv ℝ (profileGraph β θ ell) q) := by
  have hdθ:HasDerivAt θ (deriv θ q.2) q.2:=hθ.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
  have hdl:HasDerivAt ell (deriv ell q.2) q.2:=hl.contDiffAt.differentiableAt (by simp) |>.hasDerivAt
  have hdphase:=((hdθ.ofReal_comp.mul_const Complex.I).cexp).const_mul (β:ℂ)
  let κ:ℂ:=(β:ℂ)*(phase (θ q.2)*((deriv θ q.2:ℝ):ℂ)*Complex.I)
  have hk:κ≠0 := by
    dsimp [κ,phase]
    exact mul_ne_zero β.coe_ne_zero (mul_ne_zero (mul_ne_zero
      (Complex.exp_ne_zero _) (Complex.ofReal_ne_zero.mpr ht)) Complex.I_ne_zero)
  have hS:HasFDerivAt (Prod.snd:ℂ × ℝ→ℝ) (ContinuousLinearMap.snd ℝ ℂ ℝ) q:=hasFDerivAt_snd
  have hF:HasFDerivAt (Prod.fst:ℂ × ℝ→ℂ) (ContinuousLinearMap.fst ℝ ℂ ℝ) q:=hasFDerivAt_fst
  have hlp:=hdl.comp_hasFDerivAt q hS
  have hfirst:=hlp.smul hF
  have hsecond:=hdphase.hasFDerivAt.comp q hS
  have hprod:=hfirst.prodMk hsecond
  change HasFDerivAt (profileGraph β θ ell) _ q at hprod
  rw [hprod.fderiv]
  intro a b hab
  have hh:=congrArg Prod.snd hab
  have hs:a.2 • κ=b.2 • κ := by
    simpa [κ,phase,mul_assoc] using hh
  have hd:(a.2-b.2) • κ=0 := by rw [sub_smul,hs,sub_self]
  have he2:a.2=b.2 := by
    rcases smul_eq_zero.mp hd with he|he
    · exact sub_eq_zero.mp he
    · exact False.elim (hk he)
  have hfst:=congrArg Prod.fst hab
  have he1:ell q.2 • a.1=ell q.2 • b.1 := by
    simpa [he2] using hfst
  exact Prod.ext ((smul_right_injective ℂ hp) he1) he2
end Poincare4D.ActualRoundedCompressionMiddle
