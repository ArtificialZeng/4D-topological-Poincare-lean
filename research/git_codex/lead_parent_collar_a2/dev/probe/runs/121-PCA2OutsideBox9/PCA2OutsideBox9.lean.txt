import PCA2ReadoutOutside

noncomputable section
set_option autoImplicit false
open Set Metric
namespace Poincare4D.ParentCollarLead.PCA2
open ThreeStageSmoothAtlas
open GlobalSelfPlumbing (normalRadius portRadius)

/-- The outside half of the produced junction box has admissible port-polar angles and radii. -/
theorem gammaY_positive_outside {t u : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (hu : |u| ≤ 1/16) :
    0 < BoundaryPeriodicOutside.gammaY t u := by
  let h := BoundaryPeriodicOutside.hump t
  have hh0 : 0 ≤ h := by dsimp [h,BoundaryPeriodicOutside.hump]; nlinarith [ht.1,ht.2]
  have hh1 : h ≤ 1/4 := by dsimp [h,BoundaryPeriodicOutside.hump]; nlinarith [sq_nonneg (t-1/2)]
  have hsq : h^2 ≤ 1/16 := by nlinarith
  have hcos : 1/2 ≤ Real.cos (u/2) := by
    have hu' := abs_le.mp hu
    have hsq := mul_nonneg (show 0 ≤ u+1/16 by linarith) (show 0 ≤ 1/16-u by linarith)
    nlinarith [Real.one_sub_sq_div_two_le_cos (x := u/2)]
  have ha : 1/4 ≤ portRadius+3*portRadius*h := by norm_num [portRadius]; linarith
  have hp := mul_nonneg (show (0 : ℝ) ≤ portRadius+3*portRadius*h from (by norm_num : (0 : ℝ) ≤ 1/4).trans ha) (sub_nonneg.mpr hcos)
  have hb : 4*u*h^2 ≤ 1/64 := by
    have hu' := (abs_le.mp hu).2
    nlinarith [mul_le_mul_of_nonneg_right (show 4*u ≤ 1/4 by linarith) (sq_nonneg h)]
  unfold BoundaryPeriodicOutside.gammaY
  change 0 < (portRadius+3*portRadius*h)*Real.cos (u/2)-4*u*h^2
  nlinarith only [ha,hp,hb]

theorem outside_box_polarOK {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (habs : |q.1.re-jTau j| < T.coordinates.η)
    (hs : jSide j*(q.1.re-jTau j) ≤ 0) : jPolarOK (sign k) (jOut (sign k) j q) := by
  have hζ : ‖q.2‖ ≤ 1/16 := hq.1.2.1.le.trans T.coordinates.small
  have hp : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ < controlRadius (sign k) := by
    have hh : ‖((0,0,q.1.re-jTau j) : RadialParam)‖ = |q.1.re-jTau j| := by simp [Prod.norm_def,Real.norm_eq_abs]
    rw [hh]
    have hη : T.coordinates.η ≤ controlRadius (sign k)/2 := T.small.eta_bound
    linarith [controlRadius_pos (sign k)]
  have hbase := (controlRadius_spec (sign k) j (0,0,q.1.re-jTau j) q.2 hp hζ).2
  have hx : jTau j+(q.1.re-jTau j) = q.1.re := by ring
  have he : outsideBaseParam j (0,0,q.1.re-jTau j) q.2 = (jOut (sign k) j q).1.re := by
    simp [outsideBaseParam,jOut,jOutT,hx]
  rw [he] at hbase
  have ht : jOutT j q ∈ Icc (0 : ℝ) 1 := by
    have hη : T.coordinates.η ≤ 1/32 := T.coordinates.η_small
    obtain ⟨hl,hu⟩ := abs_lt.mp habs
    cases j <;> simp [jOutT,jSide,jTau] at hs hl hu ⊢ <;> constructor <;> linarith
  have hu : |q.2.re| ≤ 1/16 := (Complex.abs_re_le_norm _).trans hζ
  have hv : |q.2.im| ≤ 1/16 := (Complex.abs_im_le_norm _).trans hζ
  have hy := gammaY_positive_outside ht hu
  have harg : 0 < (BoundaryPeriodicOutside.gamma (jOutT j q) q.2.re-jShift j).im := by
    cases j <;> simpa [jShift,BoundaryPeriodicOutside.gamma_im] using hy
  have hθ := normalAngle_window (sign k) (t := jOutT j q) (by linarith [ht.1]) (by linarith [ht.2]) hu hv
  have hn : 0 < normalRadius+q.1.im := by
    have hd := (neg_le_abs q.1.im).trans_lt hq.1.1
    have hε : T.coordinates.ε ≤ T.coordinates.η/16 := T.small.epsilon_bound
    norm_num [normalRadius]
    linarith [T.coordinates.η_small]
  have hb := abs_lt.mp hbase
  refine ⟨?_,?_,hn,centered_arg_window _ harg,?_⟩
  · norm_num [normalRadius,portRadius] at *; linarith
  · norm_num [portRadius] at hb; linarith
  · have heθ : jTheta (sign k) (jOut (sign k) j q) =
        BoundaryPeriodicFamily.normalAngle (sign k) (jOutT j q) q.2.re q.2.im := by
      simp [jTheta,jOut]; ring
    rw [heθ]; exact hθ

theorem outside_box_disk_mem {n : ℕ} {sign : Fin n → Bool} {k : Fin n} {ε₀ : ℝ}
    (T : PreparedTube sign k ε₀) (j : Bool) (q : ℂ × ℂ)
    (hq : q ∈ parentSide (ExplicitFiniteGeneratorTubes.radius sign k) T.coordinates.ε)
    (habs : |q.1.re-jTau j| < T.coordinates.η)
    (hs : jSide j*(q.1.re-jTau j) ≤ 0) :
    jDisk (sign k) (FiniteKinkPorts.center (k,j)) (jOut (sign k) j q) ∈ cReg (k,j) := by
  have h := outside_box_polarOK T j q hq habs hs
  apply disk_mem_of_polar (sign k) j k _ h.1 h.2.1
  rw [abs_of_pos h.2.2.1]
  change normalRadius+q.1.im ≤ normalRadius
  exact add_le_of_nonpos_right hq.2

end Poincare4D.ParentCollarLead.PCA2
