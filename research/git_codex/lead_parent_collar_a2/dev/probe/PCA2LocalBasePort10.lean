import PCA2ConeOrder
import PCA2CasesRemaining9

noncomputable section
set_option autoImplicit false
open Set
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)
open BoundaryPeriodicLocal (gap leftParameter rightParameter)

def portSpeed (negative : Bool) : ℝ := 2*(rightParameter negative-leftParameter negative)

theorem portSpeed_lower (negative : Bool) : 1/2 ≤ portSpeed negative := by
  cases negative <;> norm_num [portSpeed,leftParameter,rightParameter,gap,normalRadius,portRadius]
  linarith [Real.pi_pos]

theorem sigma_depth_lip (negative : Bool) (d u v : ℝ) (hd : 0 ≤ d) :
    |(collarBase negative d (u,v)).1-(collarBase negative 0 (u,v)).1| ≤ d/2 := by
  have he : (collarBase negative d (u,v)).1-(collarBase negative 0 (u,v)).1 =
      (collarBase negative d (u,v)).2-(collarBase negative 0 (u,v)).2 := by
    cases negative <;> simp [collarBase] <;> ring
  rw [he]
  exact base_phase_depth_lip negative d u v hd

theorem radius_upper_shift {D : ℝ} (hD : 0 ≤ D) (σ : ℝ) :
    collarRadius1 D σ ≤ normalRadius+|σ|-D/2 ∧ collarRadius2 D σ ≤ normalRadius+|σ|-D/2 := by
  have hh := (sqrt_sum_bounds σ D).2.2
  rw [abs_of_nonneg hD] at hh
  unfold collarRadius1 collarRadius2
  constructor <;> linarith [le_abs_self σ,neg_abs_le σ]

theorem zero_sigma_port {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : ParentCond T q)
    (hs : ConeCond T j q) :
    normalRadius+|(collarBase (sign k) 0
      (AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re),q.2.re)).1| =
      portRadius-portSpeed (sign k)*(jSide j*(q.1.re-jTau j)) := by
  let u := AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re)
  let σ := (collarBase (sign k) 0 (u,q.2.re)).1
  have hx : |q.1.re-jTau j| < T.coordinates.η := by
    cases j <;> simp [ConeCond,jSide,jTau] at hs ⊢
    · rw [abs_of_nonneg hs.1]; exact hs.2
    · rw [abs_of_nonpos (by linarith [hs.1])]; linarith [hs.2]
  have hp : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ < controlRadius (sign k) := by
    have he : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ = |q.1.re-jTau j| := by simp [Prod.norm_def,Real.norm_eq_abs]
    rw [he]
    exact hx.trans_le (T.small.eta_bound.trans (by linarith [controlRadius_pos (sign k)]))
  have hζ : ‖q.2‖ ≤ 1/16 := hq.1.2.1.le.trans T.coordinates.small
  have hB := (controlRadius_spec (sign k) j (0,0,q.1.re-jTau j) q.2 hp hζ).1
  have he : jTau j+(q.1.re-jTau j) = q.1.re := by ring
  have hb : 3/16 < (if j then collarRadius2 0 σ else collarRadius1 0 σ) := by
    have hl := (abs_lt.mp hB).1
    cases j <;> simp [localBaseParam,jLocalR,regDepth,he,u,σ] at hl ⊢ <;>
      norm_num [portRadius] at hl <;> linarith only [hl]
  have hsg := zero_radius_sign j σ hb
  have hphase := base_zero_phase T j q hq hs.1 hs.2
  change (collarBase (sign k) 0 (u,q.2.re)).2 = phaseRef (sign k) j+q.2.re/2 at hphase
  have hσ : σ = (if j then -gap else gap)-portSpeed (sign k)*(q.1.re-jTau j) := by
    cases hn : sign k with
    | false => cases j <;> simp [σ,u,hn,collarBase,lineMap_real,leftParameter,rightParameter,jSide,jTau,portSpeed] <;> ring
    | true =>
      have hh : (collarBase true 0 (u,q.2.re)).2-(collarBase true 0 (u,q.2.re)).1 = u+q.2.re/2 := by
        simp [collarBase]; ring
      rw [hn] at hphase
      rw [hphase] at hh
      have hh' : phaseRef true j+q.2.re/2-σ = u+q.2.re/2 := by simpa only [σ,hn] using hh
      cases j <;> simp [phaseRef,σ,u,hn,lineMap_real,leftParameter,rightParameter,jSide,jTau,portSpeed] at hh' ⊢ <;> linarith only [hh']
  change normalRadius+|σ| = _
  cases j <;> simp only [ite_true,Bool.false_eq_true,↓reduceIte] at hsg hσ
  · rw [abs_of_pos (by linarith : 0 < σ),hσ]
    simp [jSide,jTau,gap]; ring
  · rw [abs_of_neg (by linarith : σ < 0),hσ]
    simp [jSide,jTau,gap]; ring

theorem localR_base_upper {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ) (hq : ParentCond T q) (hs : ConeCond T j q) :
    (jLocalR (sign k) j T.coordinates.lam q).1.re ≤ portRadius-
      (jSide j*(q.1.re-jTau j))/2+(regDepth T.coordinates.lam (-q.1.im) q.2-(-q.1.im))/2 := by
  let u := AffineMap.lineMap (leftParameter (sign k)) (rightParameter (sign k)) (2*q.1.re)
  let d := regDepth T.coordinates.lam (-q.1.im) q.2
  let σ := (collarBase (sign k) d (u,q.2.re)).1
  let σ₀ := (collarBase (sign k) 0 (u,q.2.re)).1
  have hlip := (abs_sub_abs_le_abs_sub σ σ₀).trans (sigma_depth_lip (sign k) d u q.2.re (Real.sqrt_nonneg _))
  have hr := radius_upper_shift (neg_nonneg.mpr hq.2) σ
  have hz := zero_sigma_port T j q hq hs
  change normalRadius+|σ₀| = _ at hz
  have hv := mul_le_mul_of_nonneg_right (portSpeed_lower (sign k)) hs.1
  have hb : (jLocalR (sign k) j T.coordinates.lam q).1.re ≤ normalRadius+|σ|-(-q.1.im)/2 := by
    cases j
    · exact hr.1
    · exact hr.2
  calc (jLocalR (sign k) j T.coordinates.lam q).1.re ≤ normalRadius+|σ|-(-q.1.im)/2 := hb
    _ ≤ (normalRadius+|σ₀|)+(d-(-q.1.im))/2 := by linarith only [hlip]
    _ = portRadius-portSpeed (sign k)*(jSide j*(q.1.re-jTau j))+(d-(-q.1.im))/2 := by rw [hz]
    _ ≤ portRadius-(jSide j*(q.1.re-jTau j))/2+(d-(-q.1.im))/2 := by linarith only [hv]

end Poincare4D.ParentCollarLead.PCA2
