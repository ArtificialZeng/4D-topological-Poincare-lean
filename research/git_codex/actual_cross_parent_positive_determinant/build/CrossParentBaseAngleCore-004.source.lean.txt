import CrossParentJacobianTools

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000
namespace Poincare4D.ActualCrossParentPositiveDeterminant
open ThreeStageSmoothAtlas
open BoundaryPeriodicLocal (epsilon phaseConstant)

def baseStage (negative : Bool) (p : V) : V :=
  (⟨(collarBase negative p.2.im (p.1.re,p.1.im)).1,
     (collarBase negative p.2.im (p.1.re,p.1.im)).2⟩, p.2)

theorem base_stage_det (negative : Bool) (p : V) (hd : p.2.im ≠ 0) :
    DifferentiableAt ℝ (baseStage negative) p ∧
    LinearMap.det (fderiv ℝ (baseStage negative) p).toLinearMap = -(1/2:ℝ) := by
  have h0 := c0.hasFDerivAt (x := p)
  have h1 := c1.hasFDerivAt (x := p)
  have h3 := c3.hasFDerivAt (x := p)
  cases negative
  · have h := (hmk h0.neg ((hdiv h1 2).const_add (Real.pi/2))).prodMk
      (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt (x := p)
    have hf : HasFDerivAt (baseStage false)
        ((mkD (-c0) ((2:ℝ)⁻¹ • c1)).prod (ContinuousLinearMap.snd ℝ ℂ ℂ)) p := by
      convert h using 1
      funext q
      rfl
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.fderiv, ← LinearMap.det_toMatrix basis4, real_matrix]
    norm_num [Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply]
  · let G : (ℝ × ℝ) → ℝ := fun r => smoothGraph r.1 r.2
    let g := fderiv ℝ G (p.2.im, p.1.re+p.1.im/2)
    have hg : HasFDerivAt G g (p.2.im, p.1.re+p.1.im/2) :=
      (cda_smoothGraph contDiffAt_fst contDiffAt_snd hd).differentiableAt (by simp) |>.hasFDerivAt
    let dg : D := g.comp (c3.prod (c0 + (2:ℝ)⁻¹ • c1))
    have hG : HasFDerivAt (fun q : V => smoothGraph q.2.im (q.1.re+q.1.im/2)) dg p :=
      by convert hg.comp p (h3.prodMk (h0.add (hdiv h1 2))) using 1
         rfl
    have h := (hmk (hdiv ((hG.sub h0).add (hdiv h1 2)) 2)
      (hdiv ((hG.add h0).add (hdiv (h1.const_mul 3) 2)) 2)).prodMk
        (ContinuousLinearMap.snd ℝ ℂ ℂ).hasFDerivAt (x := p)
    have hf : HasFDerivAt (baseStage true)
        ((mkD ((2:ℝ)⁻¹ • (dg-c0+(2:ℝ)⁻¹ • c1))
          ((2:ℝ)⁻¹ • (dg+c0+(2:ℝ)⁻¹ • ((3:ℝ) • c1)))).prod
            (ContinuousLinearMap.snd ℝ ℂ ℂ)) p := by
      convert h using 1
      rfl
    refine ⟨hf.differentiableAt, ?_⟩
    rw [hf.fderiv, ← LinearMap.det_toMatrix basis4, real_matrix]
    have hgHalf : g (0,(2:ℝ)⁻¹) = (2:ℝ)⁻¹ * g (0,1) := by
      simpa using g.map_smul ((2:ℝ)⁻¹) ((0:ℝ),1)
    simp [dg, hgHalf, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
      show (1:Fin 4).succAbove (2:Fin 3) = 3 from rfl]
    ring

def angleStage (negative : Bool) (p : V) : V :=
  (⟨p.1.re, p.1.im+epsilon negative*smoothWeight p.2.im p.1.re*p.2.re⟩,
   ⟨-epsilon negative*p.1.im+phaseConstant negative+(1-smoothWeight p.2.im p.1.re)*p.2.re,
     p.2.im⟩)

theorem angle_stage_det (negative : Bool) (p : V) (hd : p.2.im ≠ 0) :
    DifferentiableAt ℝ (angleStage negative) p ∧
    LinearMap.det (fderiv ℝ (angleStage negative) p).toLinearMap = 1 := by
  have h0 := c0.hasFDerivAt (x := p)
  have h1 := c1.hasFDerivAt (x := p)
  have h2 := c2.hasFDerivAt (x := p)
  have h3 := c3.hasFDerivAt (x := p)
  let W : (ℝ × ℝ) → ℝ := fun r => smoothWeight r.1 r.2
  let w := fderiv ℝ W (p.2.im,p.1.re)
  have hw : HasFDerivAt W w (p.2.im,p.1.re) :=
    (cda_smoothWeight contDiffAt_fst contDiffAt_snd hd).differentiableAt (by simp) |>.hasFDerivAt
  let dw : D := w.comp (c3.prod c0)
  have hW : HasFDerivAt (fun q : V => smoothWeight q.2.im q.1.re) dw p := by
    convert hw.comp p (h3.prodMk h0) using 1
    rfl
  let v := p.2.re
  let a := smoothWeight p.2.im p.1.re
  let e := epsilon negative
  have hA := h1.add ((hW.const_mul e).mul h2)
  have hB := ((h1.const_mul (-e)).const_add (phaseConstant negative)).add
    (((hW.const_sub 1)).mul h2)
  have hf := (hmk h0 hA).prodMk (hmk hB h3)
  have hFF : HasFDerivAt (angleStage negative)
      ((mkD c0 (c1+((e*a) • c2+v • (e • dw)))).prod
        (mkD ((-e) • c1+((1-a) • c2+v • (-dw))) c3)) p := by
    convert hf using 1
    · funext q
      apply Prod.ext
      · rfl
      · apply Complex.ext
        · change -e*q.1.im+phaseConstant negative+(1-smoothWeight q.2.im q.1.re)*q.2.re =
            phaseConstant negative + -e*q.1.im+(1-smoothWeight q.2.im q.1.re)*q.2.re
          ring
        · rfl
    · rfl
  refine ⟨hFF.differentiableAt, ?_⟩
  rw [hFF.fderiv, ← LinearMap.det_toMatrix basis4, real_matrix]
  have hwzero : w ((0:ℝ),0) = 0 := w.map_zero
  simp [dw, hwzero, Matrix.det_succ_row_zero, Fin.sum_univ_succ, Matrix.submatrix_apply,
    show (1:Fin 4).succAbove (2:Fin 3) = 3 from rfl]
  cases negative <;> norm_num [e, BoundaryPeriodicLocal.epsilon]

end Poincare4D.ActualCrossParentPositiveDeterminant
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.base_stage_det
#print axioms Poincare4D.ActualCrossParentPositiveDeterminant.angle_stage_det
