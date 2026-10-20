import ActualTargetWindowEndpoints

/-! Exact scaled profile of the actual A hook. The inverse parameters are
constructed from the radial polar coordinates, then untwisted into Parameters. -/
noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TargetWindowCell
open Complex Set Metric Topology
open Poincare4D.ActualBoundaryPsi.TorusCore
open Poincare4D.ActualBoundaryPsi.TargetWindowProduct
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.BingShrinking.Whitehead

/-- Original A hook with its real height unwrapped into the actual window. -/
def hookAPoint (c : Bool) (σ : ℝ) (ζ : ℂ) : ℝ × ℂ :=
  (2 * Real.pi + θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)),
    4 * bconj c (((((1 / 4 + wtr * ζ.re) * Real.sin (φA σ) : ℝ) : ℂ)) +
      ((wtr * ζ.im : ℝ) : ℂ) * I))

/-- Actual strict hook image, in its original tube parameters. -/
def hookAInterior (c : Bool) : Set (ℝ × ℂ) :=
  {x | ∃ σ ζ, sW1 ≤ σ ∧ σ ≤ sW2 ∧ ‖ζ‖ < 2 ∧ hookAPoint c σ ζ = x}

/-- Elliptic radius: 128 is exactly 4 / wtε; transverse radius is 4*wtr*2. -/
def hookARadius (x : ℝ × ℂ) : ℝ :=
  Real.sqrt (x.2.re ^ 2 + (128 * (x.1 - (2 * Real.pi + θA))) ^ 2)

def hookAProfile (x : ℝ × ℂ) : Prop :=
  2 * Real.pi + θA ≤ x.1 ∧
    (hookARadius x - 1) ^ 2 + x.2.im ^ 2 < (1 / 32 : ℝ) ^ 2

/-- The literal strict coface deletion used in targetWindowCoord. -/
def actualDeleted (s : Bool) : Set (ℝ × ℂ) :=
  {x | ∃ a : Parameters, ‖(a.2 : ℂ)‖ < 2 ∧
    ((target s true false a).1 : ℂ) = x.2 ∧
    ((target s true false a).2 : ℂ) =
      GlobalSelfPlumbing.normalRadius • ((Circle.exp x.1 : Circle) : ℂ)}

theorem hookAPoint_re (c : Bool) (σ : ℝ) (ζ : ℂ) :
    (hookAPoint c σ ζ).2.re = 4 * (1 / 4 + wtr * ζ.re) * Real.sin (φA σ) := by
  cases c <;>
    simp only [hookAPoint, bconj, Bool.false_eq_true, ite_false, ite_true,
      Complex.conj_re, Complex.mul_re, Complex.add_re, Complex.ofReal_re,
      Complex.ofReal_im, Complex.I_re, Complex.I_im] <;> norm_num <;> ring

theorem hookAPoint_im (c : Bool) (σ : ℝ) (ζ : ℂ) :
    (hookAPoint c σ ζ).2.im = sgn c * (ζ.im / 64) := by
  cases c <;> simp [hookAPoint, bconj, sgn, wtr, Complex.mul_im] <;> ring

theorem hookAPoint_height (c : Bool) (σ : ℝ) (ζ : ℂ) :
    128 * ((hookAPoint c σ ζ).1 - (2 * Real.pi + θA)) =
      4 * (1 / 4 + wtr * ζ.re) * Real.cos (φA σ) := by
  dsimp [hookAPoint, wtε]; ring

theorem hookAPoint_radius (c : Bool) (σ : ℝ) {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    hookARadius (hookAPoint c σ ζ) = 1 + ζ.re / 64 := by
  have hr : -2 < ζ.re := by
    have := Complex.abs_re_le_norm ζ
    have := (abs_le.mp this).1
    linarith
  have hd : 0 ≤ 4 * (1 / 4 + wtr * ζ.re) := by unfold wtr; linarith
  unfold hookARadius
  rw [hookAPoint_re, hookAPoint_height]
  rw [show (4 * (1 / 4 + wtr * ζ.re) * Real.sin (φA σ)) ^ 2 +
      (4 * (1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) ^ 2 =
      (4 * (1 / 4 + wtr * ζ.re)) ^ 2 by
    nlinarith [Real.sin_sq_add_cos_sq (φA σ)]]
  rw [Real.sqrt_sq hd]
  unfold wtr; ring

theorem hookAPoint_profile (c : Bool) {σ : ℝ} (hσ1 : sW1 ≤ σ) (hσ2 : σ ≤ sW2)
    {ζ : ℂ} (hζ : ‖ζ‖ < 2) : hookAProfile (hookAPoint c σ ζ) := by
  constructor
  · have hc := cos_φA_nonneg hσ1 hσ2
    have hr : -2 < ζ.re := by
      have := (abs_le.mp (Complex.abs_re_le_norm ζ)).1; linarith
    have hd : 0 ≤ 1 / 4 + wtr * ζ.re := by unfold wtr; linarith
    dsimp [hookAPoint]
    exact le_add_of_nonneg_right (mul_nonneg (by norm_num [wtε]) (mul_nonneg hd hc))
  · rw [hookAPoint_radius c _ hζ, hookAPoint_im]
    have hn := nsq ζ
    have hs := sgn_sq c
    nlinarith [norm_nonneg ζ]

/-- Explicit inverse construction: choose the polar angle of the displayed
half-plane point, then use σ=cA−φ/κH and ζ=64(ρ−1)+64*sgn(c)*Im(q)*i. -/
theorem hookAProfile_parameters (c : Bool) {x : ℝ × ℂ} (hx : hookAProfile x) :
    ∃ ρ φ : ℝ, 31 / 32 ≤ ρ ∧ -(Real.pi / 2) ≤ φ ∧ φ ≤ Real.pi / 2 ∧
      ρ * Real.cos φ = 128 * (x.1 - (2 * Real.pi + θA)) ∧
      ρ * Real.sin φ = x.2.re ∧
      let ζ : ℂ := ((64 * (ρ - 1) : ℝ) : ℂ) + ((64 * sgn c * x.2.im : ℝ) : ℂ) * I
      sW1 ≤ cA - φ / κH ∧ cA - φ / κH ≤ sW2 ∧ ‖ζ‖ < 2 ∧
        hookAPoint c (cA - φ / κH) ζ = x := by
  have hR0 := Real.sqrt_nonneg (x.2.re ^ 2 + (128 * (x.1 - (2 * Real.pi + θA))) ^ 2)
  have hR : 31 / 32 ≤ hookARadius x := by
    have hsq := sq_nonneg x.2.im
    dsimp [hookAProfile] at hx
    nlinarith
  have hrad : (31 / 32 : ℝ) ^ 2 ≤
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 + x.2.re ^ 2 := by
    have hs := Real.sq_sqrt (show 0 ≤ x.2.re ^ 2 +
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 by positivity)
    change hookARadius x ^ 2 = _ at hs
    nlinarith
  obtain ⟨ρ, φ, hρ, hρsq, hφ1, hφ2, hcos, hsin⟩ :=
    exists_hook_polar (by linarith [hx.1]) (by norm_num : (0 : ℝ) < 31 / 32) hrad
  have hρR : ρ = hookARadius x := by
    have hs := Real.sq_sqrt (show 0 ≤ x.2.re ^ 2 +
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 by positivity)
    change hookARadius x ^ 2 = _ at hs
    nlinarith
  let ζ : ℂ := ((64 * (ρ - 1) : ℝ) : ℂ) + ((64 * sgn c * x.2.im : ℝ) : ℂ) * I
  have hζre : ζ.re = 64 * (ρ - 1) := by simp [ζ]
  have hζim : ζ.im = 64 * sgn c * x.2.im := by simp [ζ]
  have hn : ‖ζ‖ < 2 := by
    have hs := nsq ζ
    rw [hζre, hζim] at hs
    have hc := sgn_sq c
    have hp := hx.2
    rw [← hρR] at hp
    nlinarith [norm_nonneg ζ]
  obtain ⟨hσ1, hσ2, hφ⟩ := hookA_param hφ1 hφ2
  refine ⟨ρ, φ, hρ, hφ1, hφ2, hcos, hsin, hσ1, hσ2, hn, ?_⟩
  apply Prod.ext
  · have he := hookAPoint_height c (cA - φ / κH) ζ
    rw [hφ, hζre] at he
    unfold wtr at he
    nlinarith
  · apply Complex.ext
    · rw [hookAPoint_re, hφ, hζre]
      unfold wtr
      nlinarith
    · rw [hookAPoint_im, hζim]
      cases c <;> norm_num [sgn]
      ring

theorem hookAInterior_iff_profile (c : Bool) (x : ℝ × ℂ) :
    x ∈ hookAInterior c ↔ hookAProfile x := by
  constructor
  · rintro ⟨σ, ζ, hσ1, hσ2, hζ, rfl⟩
    exact hookAPoint_profile c hσ1 hσ2 hζ
  · intro hx
    obtain ⟨ρ, φ, _, _, _, _, _, h1, h2, hn, he⟩ := hookAProfile_parameters c hx
    exact ⟨_, _, h1, h2, hn, he⟩

/-- Exact original-target coordinates for the constructed hook inverse. -/
theorem hookAPoint_target_coordinates (s : Bool) {σ : ℝ}
    (hσ1 : sW1 ≤ σ) (hσ2 : σ ≤ sW2) {ζ : ℂ} (hζ : ‖ζ‖ ≤ 2) :
    let a := tubeBoundaryParam (σ : Real.Angle) ζ hζ
    ((target s true false a).1 : ℂ) = (hookAPoint (xor s true) σ ζ).2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp (hookAPoint (xor s true) σ ζ).1 : Circle) : ℂ) := by
  obtain ⟨hq, hn⟩ := target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ
  have ht := tubeChart_hookA hσ1 hσ2 ζ
  constructor
  · rw [hq, ht]
    rfl
  · have he : (((θA : Real.Angle) +
        ((wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) : ℝ) : Real.Angle)).toCircle) =
        Circle.exp (hookAPoint (xor s true) σ ζ).1 := by
      change _ = Circle.exp (2 * Real.pi + θA +
        wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)))
      rw [← Real.Angle.coe_add, Real.Angle.toCircle_coe]
      rw [show 2 * Real.pi + θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ)) =
        2 * Real.pi + (θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ))) by ring,
        Circle.exp_add (2 * Real.pi) (θA + wtε * ((1 / 4 + wtr * ζ.re) * Real.cos (φA σ))),
        Circle.exp_two_pi, one_mul]
    rw [hn, ht]
    exact congrArg (fun u : Circle => GlobalSelfPlumbing.normalRadius • (u : ℂ)) he

/-- This actual hook branch lies in the literal coface deletion, with an
original Parameters witness obtained by the proved untwistDisk inverse. -/
theorem hookAPoint_mem_actualDeleted (s : Bool) {σ : ℝ} (hσ1 : sW1 ≤ σ) (hσ2 : σ ≤ sW2)
    {ζ : ℂ} (hζ : ‖ζ‖ < 2) :
    hookAPoint (xor s true) σ ζ ∈ actualDeleted s := by
  exact ⟨tubeBoundaryParam (σ : Real.Angle) ζ hζ.le,
    (norm_untwistDisk (σ : Real.Angle) ζ hζ.le).trans_lt hζ,
    hookAPoint_target_coordinates s hσ1 hσ2 hζ.le⟩

theorem hookAProfile_mem_actualDeleted (s : Bool) {x : ℝ × ℂ} (hx : hookAProfile x) :
    x ∈ actualDeleted s := by
  obtain ⟨σ, ζ, h1, h2, hn, he⟩ := (hookAInterior_iff_profile (xor s true) x).mpr hx
  rw [← he]
  exact hookAPoint_mem_actualDeleted s h1 h2 hn

theorem hookAProfile_not_mem_targetWindowCoord (s : Bool) {x : ℝ × ℂ}
    (hx : hookAProfile x) : x ∉ targetWindowCoord s := by
  exact fun hw => hw.2.2 (hookAProfile_mem_actualDeleted s hx)

/-- The scaled hook profile automatically lies in the original short window. -/
theorem hookAProfile_window {x : ℝ × ℂ} (hx : hookAProfile x) :
    x.1 ∈ windowInterval := by
  have hR0 : 0 ≤ hookARadius x := Real.sqrt_nonneg _
  have hR1 : hookARadius x < 33 / 32 := by nlinarith [sq_nonneg x.2.im, hx.2]
  have hs := Real.sq_sqrt (show 0 ≤ x.2.re ^ 2 +
      (128 * (x.1 - (2 * Real.pi + θA))) ^ 2 by positivity)
  change hookARadius x ^ 2 = _ at hs
  change thF' ≤ x.1 ∧ x.1 ≤ 2 * Real.pi + 1 / 4
  have hθ := hx.1
  unfold θA thF' at *
  constructor <;> nlinarith [sq_nonneg x.2.re]

/-- The original Parameters description of the A-hook branch of the strict
deletion. The branch condition is the original longitude interval, not a
profile or desired geometric certificate. -/
def actualHookADeleted (s : Bool) : Set (ℝ × ℂ) :=
  {x | x.1 ∈ windowInterval ∧ ∃ (a : Parameters) (σ : ℝ),
    sW1 ≤ σ ∧ σ ≤ sW2 ∧ a.1 = -(σ : Real.Angle) ∧ ‖(a.2 : ℂ)‖ < 2 ∧
    ((target s true false a).1 : ℂ) = x.2 ∧
    ((target s true false a).2 : ℂ) = GlobalSelfPlumbing.normalRadius •
      ((Circle.exp x.1 : Circle) : ℂ)}

/-- Both directions now start/end in the actual original coface parameters. -/
theorem actualHookADeleted_iff_profile (s : Bool) (x : ℝ × ℂ) :
    x ∈ actualHookADeleted s ↔ hookAProfile x := by
  constructor
  · rintro ⟨hxw, a, σ, hσ1, hσ2, haσ, han, haq, hah⟩
    let g := parameterGauge true false a
    let ζ : ℂ := (g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)
    have hg : g.1 = (σ : Real.Angle) := by
      change -a.1 = (σ : Real.Angle)
      rw [haσ, neg_neg]
    have hζ : ‖ζ‖ < 2 := by
      change ‖(g.1.toCircle : ℂ) ^ 2 * (g.2 : ℂ)‖ < 2
      rw [norm_twist]
      exact han
    let z := hookAPoint (xor s true) σ ζ
    let b := tubeBoundaryParam (σ : Real.Angle) ζ hζ.le
    have hbase : ((target s true false a).1 : ℂ) = ((target s true false b).1 : ℂ) := by
      rw [target_base_baseConj]
      change 4 * bconj (xor s true) (tubeChart (g.1, ζ)).2 = _
      rw [hg]
      exact (target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ.le).1.symm
    have hnormal : ((target s true false a).2 : ℂ) = ((target s true false b).2 : ℂ) := by
      rw [target_normal]
      change GlobalSelfPlumbing.normalRadius • ((tubeChart (g.1, ζ)).1.toCircle : ℂ) = _
      rw [hg]
      exact (target_tubeBoundaryParam s (σ : Real.Angle) ζ hζ.le).2.symm
    obtain ⟨hbq, hbh⟩ := hookAPoint_target_coordinates s hσ1 hσ2 hζ.le
    have hprof : hookAProfile z := hookAPoint_profile (xor s true) hσ1 hσ2 hζ
    have hexp : Circle.exp z.1 = Circle.exp x.1 := by
      apply Subtype.ext
      have hnr : GlobalSelfPlumbing.normalRadius ≠ 0 := by norm_num [GlobalSelfPlumbing.normalRadius]
      exact smul_right_injective ℂ hnr (hbh.symm.trans (hnormal.symm.trans hah))
    have he : z = x := Prod.ext
      (circle_exp_injective_window (hookAProfile_window hprof) hxw hexp)
      (hbq.symm.trans (hbase.symm.trans haq))
    exact he ▸ hprof
  · intro hx
    obtain ⟨ρ, φ, _, _, _, _, _, h1, h2, hn, he⟩ := hookAProfile_parameters (xor s true) hx
    refine ⟨hookAProfile_window hx,
      tubeBoundaryParam ((cA - φ / κH : ℝ) : Real.Angle) _ hn.le,
      cA - φ / κH, h1, h2, rfl, ?_, ?_⟩
    · exact (norm_untwistDisk _ _ hn.le).trans_lt hn
    · have hh := hookAPoint_target_coordinates s h1 h2 hn.le
      rw [he] at hh
      exact hh

end Poincare4D.ActualBoundaryPsi.TargetWindowCell
