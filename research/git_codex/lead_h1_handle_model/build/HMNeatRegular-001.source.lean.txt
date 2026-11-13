import HMNeatClosed

noncomputable section
set_option autoImplicit false
open Set Topology
open scoped ContDiff
namespace Poincare4D.H1.Handle.HM

def radialCurveX {k : ℕ} (w : MS k) (t : ℝ) : MS k := (t • w.1,w.2)
def radialCurveZ {k : ℕ} (w : MS k) (t : ℝ) : MS k := (w.1,t • w.2)

theorem norm_sq_smul_hasDeriv {n : ℕ} (x : Disk n) :
    HasDerivAt (fun t : ℝ => ‖t • x‖^2) (2*‖x‖^2) 1 := by
  have h : HasDerivAt (fun t : ℝ => t • x) x 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const x
  simpa [real_inner_self_eq_norm_sq, two_mul] using h.inner ℝ h

theorem mu1_curveX_hasDeriv {k : ℕ} (w : MS k) :
    HasDerivAt (fun t => mu1 (radialCurveX w t))
      (2*‖w.1‖^2*(1+2*deriv beta (‖w.1‖^2+2*‖w.2‖^2))) 1 := by
  have ha := norm_sq_smul_hasDeriv w.1
  have hb := (beta_hasDeriv (‖((1:ℝ) • w.1)‖^2+2*‖w.2‖^2)).comp 1
    (ha.add_const (2*‖w.2‖^2))
  have h := ((ha.sub_const (‖w.2‖^2)).sub_const 1).add (hb.const_mul 2)
  convert h using 1 <;> (try funext t) <;>
    simp [mu1, mu0, radialCurveX, Pi.add_apply, Function.comp_apply] <;> ring

theorem mu1_curveZ_hasDeriv {k : ℕ} (w : MS k) :
    HasDerivAt (fun t => mu1 (radialCurveZ w t))
      (2*‖w.2‖^2*(-1+4*deriv beta (‖w.1‖^2+2*‖w.2‖^2))) 1 := by
  have hb := norm_sq_smul_hasDeriv w.2
  have hs := (hb.const_mul 2).const_add (‖w.1‖^2)
  have hbeta := (beta_hasDeriv (‖w.1‖^2+2*‖((1:ℝ) • w.2)‖^2)).comp 1 hs
  have h := ((hb.const_sub (‖w.1‖^2)).sub_const 1).add (hbeta.const_mul 2)
  convert h using 1 <;> (try funext t) <;>
    simp [mu1, mu0, radialCurveZ, Pi.add_apply, Function.comp_apply] <;> ring

theorem curveX_hasDeriv {k : ℕ} (w : MS k) :
    HasDerivAt (radialCurveX w) (w.1,0) 1 := by
  have hx : HasDerivAt (fun t : ℝ => t • w.1) w.1 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const w.1
  exact hx.prodMk (hasDerivAt_const 1 w.2)

theorem curveZ_hasDeriv {k : ℕ} (w : MS k) :
    HasDerivAt (radialCurveZ w) (0,w.2) 1 := by
  have hz : HasDerivAt (fun t : ℝ => t • w.2) w.2 1 := by
    simpa using (hasDerivAt_id (1:ℝ)).smul_const w.2
  exact (hasDerivAt_const 1 w.1).prodMk hz

theorem mu1_fderiv_x {k : ℕ} (w : MS k) :
    fderiv ℝ mu1 w (w.1,0) =
      2*‖w.1‖^2*(1+2*deriv beta (‖w.1‖^2+2*‖w.2‖^2)) := by
  have hf := (mu1_contDiff.differentiable (by norm_num) (radialCurveX w 1)).hasFDerivAt
  have h := hf.comp_hasDerivAt 1 (curveX_hasDeriv w)
  have he := h.unique (mu1_curveX_hasDeriv w)
  simpa [radialCurveX] using he

theorem mu1_fderiv_z {k : ℕ} (w : MS k) :
    fderiv ℝ mu1 w (0,w.2) =
      2*‖w.2‖^2*(-1+4*deriv beta (‖w.1‖^2+2*‖w.2‖^2)) := by
  have hf := (mu1_contDiff.differentiable (by norm_num) (radialCurveZ w 1)).hasFDerivAt
  have h := hf.comp_hasDerivAt 1 (curveZ_hasDeriv w)
  have he := h.unique (mu1_curveZ_hasDeriv w)
  simpa [radialCurveZ] using he

theorem mu1_origin {k : ℕ} : mu1 (0 : MS k) = 1 := by
  have hb : beta 0 = 1 := beta_eq_one (by norm_num)
  norm_num [mu1, mu0, hb]

theorem mu1_zero_radial_regular {k : ℕ} (w : MS k) (hw : mu1 w = 0) :
    fderiv ℝ mu1 w (w.1,0) ≠ 0 ∨ fderiv ℝ mu1 w (0,w.2) ≠ 0 := by
  have hs := RevHHSlope.mu1_partials (‖w.1‖^2+2*‖w.2‖^2)
  by_cases hx : w.1 = 0
  · have hz : w.2 ≠ 0 := by
      intro hz
      have he : w = 0 := Prod.ext hx hz
      rw [he, mu1_origin] at hw
      norm_num at hw
    apply Or.inr
    rw [mu1_fderiv_z]
    exact (mul_neg_of_pos_of_neg (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hz))) hs.2).ne
  · apply Or.inl
    rw [mu1_fderiv_x]
    exact (mul_pos (mul_pos (by norm_num) (sq_pos_of_pos (norm_pos_iff.mpr hx))) hs.1).ne'

/-- Zero is a regular value of the Euclidean model defining function. -/
theorem mu1_regular {k : ℕ} (w : MS k) (hw : mu1 w = 0) : fderiv ℝ mu1 w ≠ 0 := by
  intro h
  rcases mu1_zero_radial_regular w hw with hx | hz
  · exact hx (by rw [h]; rfl)
  · exact hz (by rw [h]; rfl)

theorem radialCurves_preserve_face {k : ℕ} (p : Placement) (w : MS k)
    (hw : w ∈ modelFace p k) :
    (∀ t, radialCurveX w t ∈ modelFace p k) ∧ (∀ t, radialCurveZ w t ∈ modelFace p k) := by
  cases p with
  | interior => exact hw.elim
  | half s =>
    constructor
    · intro t; exact hw
    · intro t
      change fc (t • w.2) = 0
      rw [fc_smul, show fc w.2 = 0 from hw, mul_zero]
  | mixed s =>
    constructor
    · intro t
      change fc (t • w.1) = 0
      rw [fc_smul, show fc w.1 = 0 from hw, mul_zero]
    · intro t; exact hw

/-- At every zero on a model face, a radial curve within that face has nonzero derivative. -/
theorem mu1_face_regular {k : ℕ} (p : Placement) (w : MS k)
    (hf : w ∈ modelFace p k) (hw : mu1 w = 0) :
    ∃ (c : ℝ → MS k) (d : ℝ), c 1 = w ∧ (∀ t, c t ∈ modelFace p k) ∧
      HasDerivAt (fun t => mu1 (c t)) d 1 ∧ d ≠ 0 := by
  have hface := radialCurves_preserve_face p w hf
  rcases mu1_zero_radial_regular w hw with hx | hz
  · refine ⟨radialCurveX w, _, ?_, hface.1, mu1_curveX_hasDeriv w, ?_⟩
    · simp [radialCurveX]
    · rwa [mu1_fderiv_x] at hx
  · refine ⟨radialCurveZ w, _, ?_, hface.2, mu1_curveZ_hasDeriv w, ?_⟩
    · simp [radialCurveZ]
    · rwa [mu1_fderiv_z] at hz

end Poincare4D.H1.Handle.HM
