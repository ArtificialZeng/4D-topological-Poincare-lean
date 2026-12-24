import Submission.P4D.Port436
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_NeckModelRegularity5D
import Submission.P4D.Poincare4DModern.Outer.BKKPR20_Step3_A6_EuclideanNeckPrimitives5D

set_option maxSynthPendingDepth 3

noncomputable section


/-! Control of the whole source neck and overlap strips in the cylinder of
the Euclidean ambient blend. These are width-uniform, so the normal radius
may still be decreased after constructing the ambient blend. -/

set_option autoImplicit false

noncomputable section

namespace Poincare4DModern.Outer
open Set Metric Topology Filter Function
open Poincare4DModern.Core Poincare4DModern.DiffTop
open scoped NNReal Topology ContDiff Manifold RealInnerProductSpace

private lemma neckSourceSphereSq (w : SphereS2) :
    w.1 0^2+w.1 1^2+w.1 2^2=1 := by
  have h := congrArg (fun t : ℝ => t^2) (mem_sphere_zero_iff_norm.mp w.2)
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three] at h
  simpa [Real.norm_eq_abs, sq_abs] using h

private lemma neckSourceRhoPos (w : SphereS2) (hw : |w.1 2| < 1) :
    0 < w.1 0^2+w.1 1^2 := by
  have h := neckSourceSphereSq w
  have hb := abs_lt.mp hw
  nlinarith [mul_pos (show 0<1-w.1 2 by linarith) (show 0<1+w.1 2 by linarith)]

/-- Unthickened horizontal component, shared by the two end strips and the
cap equations. -/
def neckSourceHorizontal (c : ℝ) (w : Euc 3) : Euc 2 :=
  let r := neckR (2*(w 2-c))
  let ρ := Real.sqrt (w 0^2+w 1^2)
  WithLp.toLp 2 ![r*(w 0/ρ),r*(w 1/ρ)]

private lemma neckSourceN_bounds (s : ℝ) :
    |-(deriv neckH s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)| ≤ 1 ∧
    |(32*s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)| ≤ 1 := by
  let d := Real.sqrt ((32*s)^2+(deriv neckH s)^2)
  have hd : 0<d := Real.sqrt_pos.mpr (neckProfile_speed_pos s)
  have hdsq : d^2 = (32*s)^2+(deriv neckH s)^2 :=
    Real.sq_sqrt (by positivity)
  have hH : |deriv neckH s| ≤ d := by
    nlinarith [abs_nonneg (deriv neckH s), sq_abs (deriv neckH s), sq_nonneg (32*s)]
  have hR : |32*s| ≤ d := by
    nlinarith [abs_nonneg (32*s), sq_abs (32*s), sq_nonneg (deriv neckH s)]
  change |-(deriv neckH s)/d| ≤ 1 ∧ |(32*s)/d| ≤ 1
  rw [abs_div, abs_div, abs_neg, abs_of_pos hd]
  exact ⟨(div_le_iff₀ hd).mpr (by simpa using hH),
    (div_le_iff₀ hd).mpr (by simpa using hR)⟩

/-- The entire source neck and the four prescribed overlap strips, including
all off-disk normals allowed in the smooth witness, lie strictly inside the
blend cylinder. The shaft is separated from its axis by 1/2. -/
theorem neckModelMapZ_blendCylinder
    {c ε : ℝ} (hc : c = 1/2 ∨ c = -1/2)
    (hε : 0 < ε) (hεle : ε ≤ 1/16)
    (w : SphereS2) (v : Euc 2) (hw : |w.1 2-c| ≤ 9/64) (hv : ‖v‖ ≤ 3/2) :
    let z := neckModelMapZ c ε (w.1,v)
    1/2 < ‖(euc4ToEuc2Prod z).1‖ ∧ ‖(euc4ToEuc2Prod z).1‖ < 5/2 ∧
      |z 2| < 2*ε ∧ |z 3| < 1+2*ε := by
  intro z
  let s := 2*(w.1 2-c)
  let d := Real.sqrt ((32*s)^2+(deriv neckH s)^2)
  let nr := -(deriv neckH s)/d
  let nh := (32*s)/d
  let ρ := Real.sqrt (w.1 0^2+w.1 1^2)
  let R := neckR s+ε*v 1*nr
  have hw' : |w.1 2| < 1 := by
    have h := abs_le.mp hw
    rcases hc with h0|h0 <;> rw [h0] at h <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hρ : 0 < ρ := Real.sqrt_pos.mpr (neckSourceRhoPos w hw')
  have hρsq : ρ^2 = w.1 0^2+w.1 1^2 := Real.sq_sqrt (by positivity)
  have hn : |nr| ≤ 1 ∧ |nh| ≤ 1 := neckSourceN_bounds s
  have hs : |s| ≤ 9/32 := by
    change |2*(w.1 2-c)| ≤ 9/32
    rw [abs_mul,abs_of_nonneg (by norm_num : (0:ℝ)≤2)]
    linarith
  have hRsq : s^2 ≤ (9/32:ℝ)^2 := by
    nlinarith [sq_abs s, abs_nonneg s]
  have hRhi : neckR s ≤ 3/4+16*(9/32:ℝ)^2 := by
    unfold neckR; linarith
  have hv1 : |v 1| ≤ 3/2 := (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (1:Fin 2) :
      |v 1| ≤ ‖v‖).trans hv
  have hv0 : |v 0| ≤ 3/2 := (by
    simpa [Real.norm_eq_abs] using PiLp.norm_apply_le v (0:Fin 2) :
      |v 0| ≤ ‖v‖).trans hv
  have hrad : |ε*v 1*nr| ≤ ε*(3/2) := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc ε* |v 1| * |nr| ≤ ε* |v 1| *1 :=
          mul_le_mul_of_nonneg_left hn.1 (mul_nonneg hε.le (abs_nonneg (v 1)))
         _ ≤ ε*(3/2) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hv1 hε.le
  have hheight : |ε*v 1*nh| ≤ ε*(3/2) := by
    rw [abs_mul, abs_mul, abs_of_pos hε]
    calc ε* |v 1| * |nh| ≤ ε* |v 1| *1 :=
          mul_le_mul_of_nonneg_left hn.2 (mul_nonneg hε.le (abs_nonneg (v 1)))
         _ ≤ ε*(3/2) := by rw [mul_one]; exact mul_le_mul_of_nonneg_left hv1 hε.le
  have hH : |neckH s| ≤ 1 := by
    apply abs_le.mpr
    unfold neckH
    constructor <;> linarith [Real.smoothTransition.nonneg (4*(1/8-s)),
      Real.smoothTransition.le_one (4*(1/8-s))]
  have hRlower : 1/2 < R := by
    have h := (abs_le.mp hrad).1
    dsimp only [R]
    linarith [neckR_ge s]
  have hRupper : R < 5/2 := by
    dsimp only [R]
    linarith [(abs_le.mp hrad).2]
  have hnorm : ‖(euc4ToEuc2Prod z).1‖ = R := by
    have hxy : (euc4ToEuc2Prod z).1 = R • (WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2) := by
      ext i; fin_cases i <;> rfl
    have hd_unit : ‖(WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)‖ = 1 := by
      have hh : ‖(WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)‖^2=1 := by
        rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
        simp only [WithLp.ofLp_toLp,Matrix.cons_val_zero,Matrix.cons_val_one,Real.norm_eq_abs,sq_abs]
        field_simp [hρ.ne']
        nlinarith [hρsq]
      nlinarith [norm_nonneg (WithLp.toLp 2 ![w.1 0/ρ,w.1 1/ρ] : Euc 2)]
    rw [hxy,norm_smul,Real.norm_eq_abs,abs_of_pos (by linarith : 0<R),hd_unit,mul_one]
  refine ⟨hnorm.symm ▸ hRlower, hnorm.symm ▸ hRupper, ?_, ?_⟩
  · change |ε*v 0| < 2*ε
    rw [abs_mul, abs_of_pos hε]
    linarith [mul_lt_mul_of_pos_left (hv0.trans_lt (by norm_num : (3/2:ℝ)<2)) hε]
  · change |neckH s+ε*v 1*nh| < 1+2*ε
    exact (abs_add_le _ _).trans_lt (by linarith)

private lemma neckSourceHderiv_zero_left {s : ℝ} (hs : s < -1/8) :
    deriv neckH s = 0 := by
  have hev : neckH =ᶠ[𝓝 s] (fun _ : ℝ => (1:ℝ)) := by
    filter_upwards [Iio_mem_nhds hs] with s' hs'
    exact neckH_of_le hs'.le
  rw [hev.deriv_eq,deriv_const]

private lemma neckSourceHderiv_zero_right {s : ℝ} (hs : 1/8 < s) :
    deriv neckH s = 0 := by
  have hev : neckH =ᶠ[𝓝 s] (fun _ : ℝ => (-1:ℝ)) := by
    filter_upwards [Ioi_mem_nhds hs] with s' hs'
    exact neckH_of_ge hs'.le
  rw [hev.deriv_eq,deriv_const]

/-- In the lower-height end strip the model normal offsets are exactly
(ε v₀, ε v₁), with no radial perturbation. -/
theorem neckModelMapZ_flat_lower
    {c ε : ℝ} (w : Euc 3) (v : Euc 2) (hw : 1/8 < 2*(w 2-c)) :
    neckModelMapZ c ε (w,v) =
      euc2ProdToEuc4 (neckSourceHorizontal c w, WithLp.toLp 2 ![ε*v 0,-1+ε*v 1]) := by
  let s := 2*(w 2-c)
  have hd : deriv neckH s = 0 := neckSourceHderiv_zero_right hw
  have hH : neckH s = -1 := neckH_of_ge hw.le
  have hsp : Real.sqrt ((32*s)^2+(deriv neckH s)^2) = 32*s := by
    rw [show deriv neckH s=0 from hd,zero_pow (by decide : 2 ≠ 0),add_zero]
    exact Real.sqrt_sq (by dsimp only [s]; linarith)
  have hs : 32*s ≠ 0 := by dsimp only [s]; linarith
  ext i; fin_cases i
  · change (neckR s+ε*v 1*(-(deriv neckH s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)))*
      (w 0/Real.sqrt (w 0^2+w 1^2)) = neckR s*(w 0/Real.sqrt (w 0^2+w 1^2))
    rw [hd]; simp
  · change (neckR s+ε*v 1*(-(deriv neckH s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)))*
      (w 1/Real.sqrt (w 0^2+w 1^2)) = neckR s*(w 1/Real.sqrt (w 0^2+w 1^2))
    rw [hd]; simp
  · rfl
  · change neckH s+ε*v 1*((32*s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)) = -1+ε*v 1
    rw [hH,hsp,div_self hs,mul_one]

/-- The other end strip has height 1 and the opposite v₁ sign in the
height normal coordinate. -/
theorem neckModelMapZ_flat_upper
    {c ε : ℝ} (w : Euc 3) (v : Euc 2) (hw : 2*(w 2-c) < -1/8) :
    neckModelMapZ c ε (w,v) =
      euc2ProdToEuc4 (neckSourceHorizontal c w, WithLp.toLp 2 ![ε*v 0,1-ε*v 1]) := by
  let s := 2*(w 2-c)
  have hd : deriv neckH s = 0 := neckSourceHderiv_zero_left hw
  have hH : neckH s = 1 := neckH_of_le hw.le
  have hsp : Real.sqrt ((32*s)^2+(deriv neckH s)^2) = -(32*s) := by
    rw [show deriv neckH s=0 from hd,zero_pow (by decide : 2 ≠ 0),add_zero,Real.sqrt_sq_eq_abs]
    exact abs_of_neg (by dsimp only [s];linarith)
  have hs : 32*s ≠ 0 := by dsimp only [s];linarith
  ext i; fin_cases i
  · change (neckR s+ε*v 1*(-(deriv neckH s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)))*
      (w 0/Real.sqrt (w 0^2+w 1^2)) = neckR s*(w 0/Real.sqrt (w 0^2+w 1^2))
    rw [hd]; simp
  · change (neckR s+ε*v 1*(-(deriv neckH s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)))*
      (w 1/Real.sqrt (w 0^2+w 1^2)) = neckR s*(w 1/Real.sqrt (w 0^2+w 1^2))
    rw [hd]; simp
  · rfl
  · change neckH s+ε*v 1*((32*s)/Real.sqrt ((32*s)^2+(deriv neckH s)^2)) = 1-ε*v 1
    rw [hH,hsp,div_neg,div_self hs]
    ring

/-- The source neck width can be made arbitrarily small, uniformly on both
bands, without losing regularity. -/
theorem exists_neckModelMapZ_uniform_width :
    ∃ η > (0:ℝ), ∀ ε, 0 < ε → ε ≤ η →
      ∀ (c : ℝ), (c = 1/2 ∨ c = -1/2) → ∀ (p : SphereS2 × ClosedD2),
      |p.1.1 2-c| ≤ 1/8 →
        Function.Bijective (fderiv ℝ (fun z : Euc4 =>
          neckModelMapZ c ε (sphereLocalParam4D p.1 (euc4ToEuc2Prod z).1,(euc4ToEuc2Prod z).2))
          (euc2ProdToEuc4 (sphereLocalCoord4D p.1,p.2.1))) := by
  obtain ⟨η,hη,hwidth⟩ := exists_neckFramedProfile_regular_width (a := -1/4) (b := 1/4)
  refine ⟨η/2,by linarith, ?_⟩
  intro ε hε hεle c hc p hp
  have hw : |p.1.1 2| < 1 := by
    have hb := abs_le.mp hp
    rcases hc with hc | hc <;> rw [hc] at hb <;> exact abs_lt.mpr ⟨by linarith,by linarith⟩
  have hs : 2*(p.1.1 2-c) ∈ Icc (-1/4 : ℝ) (1/4) := by
    have hb := abs_le.mp hp
    exact ⟨by linarith,by linarith⟩
  have hv : |p.2.1 1| ≤ 1 := by
    have h := PiLp.norm_apply_le p.2.1 (1:Fin 2)
    rw [Real.norm_eq_abs] at h
    exact h.trans (mem_closedBall_zero_iff.mp p.2.2)
  have hn : |ε*p.2.1 1| < η := by
    rw [abs_mul,abs_of_pos hε]
    have hle := mul_le_mul_of_nonneg_left hv hε.le
    rw [mul_one] at hle
    linarith
  obtain ⟨hr,hbij⟩ := hwidth _ hs _ hn
  exact neckModelMapZ_bijective_fderiv_of_profile hε p.1 p.2.1 hw hr hbij

#print axioms neckModelMapZ_blendCylinder
#print axioms neckModelMapZ_flat_lower
#print axioms neckModelMapZ_flat_upper
#print axioms exists_neckModelMapZ_uniform_width

end Poincare4DModern.Outer
