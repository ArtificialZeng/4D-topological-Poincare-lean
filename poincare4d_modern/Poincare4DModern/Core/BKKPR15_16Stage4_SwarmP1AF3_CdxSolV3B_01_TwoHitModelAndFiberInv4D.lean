import Poincare4DModern.Core.TwoScaleProp16Interface4D

/-!
# Two-sided exact wall framing

A common-sign rotation on both flanks can reverse the normal orientation
on the negative flank. The sine-strip frame below is regular on the
entire strip, including the negative and positive flanks. At either
unit-wall endpoint it is exactly a rotation, with opposite signs.

This is a local coordinate construction, not an ambient Stage-2
transfer theorem. The first coordinate is the radial wall coordinate,
the second the tangential wall coordinate, and the last two are the
full normal disk coordinates in the wall model.
-/

set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section

namespace Poincare4DModern.Core

open Set Metric Function
open Poincare4DModern.DiffTop
open scoped Manifold ContDiff

/-- The core is `(r, θ₀, w, sin θ)`. At normal parameter `n₂` the
horizontal coordinate is multiplied by `cos (θ + e*n₂)/cos θ`;
the vertical coordinate is `sin (θ + e*n₂)`. Unlike a common-sign
blended rotation, this parametrization has no orientation reversal
between the two flanks. -/
def cdxSolV3B_signedWallFrame (θ θ₀ e : ℝ) (z : Euc4) : Euc4 :=
  WithLp.toLp 2 ![z 0, θ₀ + e * z 2,
    z 1 * (Real.cos (θ + e * z 3) / Real.cos θ),
    Real.sin (θ + e * z 3)]

def cdxSolV3B_fullWall : Set Euc4 :=
  {z | z 0 = 1 ∧ z 2 ^ 2 + z 3 ^ 2 ≤ 1}

private theorem angle_cos_pos {a : ℝ} (ha : |a| < Real.pi / 2) :
    0 < Real.cos a := by
  rcases abs_lt.mp ha with ⟨h₀,h₁⟩
  exact Real.cos_pos_of_mem_Ioo ⟨h₀,h₁⟩

theorem cdxSolV3B_signedWallFrame_smooth (θ θ₀ e : ℝ) :
    ContDiff ℝ ∞ (cdxSolV3B_signedWallFrame θ θ₀ e) := by
  have h (i : Fin 4) : ContDiff ℝ ∞ (fun z : Euc4 => z i) :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).contDiff
  have ha : ContDiff ℝ ∞ (fun z : Euc4 => θ + e * z 3) :=
    contDiff_const.add (contDiff_const.mul (h 3))
  refine (EuclideanSpace.equiv (Fin 4) ℝ).symm.toContinuousLinearEquiv.contDiff.comp
    (contDiff_pi.mpr fun i => ?_)
  fin_cases i
  · exact h 0
  · exact contDiff_const.add (contDiff_const.mul (h 2))
  · exact (h 1).mul ((Real.contDiff_cos.comp ha).div_const _)
  · exact Real.contDiff_sin.comp ha

/-- Identity of the signed squared radial excess, not just a one-sided
bound. It handles the full closed wall, without shrinking its width. -/
theorem cdxSolV3B_signedWallFrame_excess
    {θ θ₀ e : ℝ} (hθ : |θ| < Real.pi / 2) (z : Euc4) :
    let p := cdxSolV3B_signedWallFrame θ θ₀ e z
    p 2 ^ 2 + p 3 ^ 2 - 1 =
      (Real.cos (θ + e * z 3) / Real.cos θ)^2 *
        (z 1 ^ 2 + Real.sin θ ^ 2 - 1) := by
  dsimp only
  have hc := (angle_cos_pos hθ).ne'
  have h1 := Real.cos_sq_add_sin_sq θ
  have h2 := Real.cos_sq_add_sin_sq (θ + e * z 3)
  change (z 1 * (Real.cos (θ + e * z 3) / Real.cos θ)) ^ 2 +
    Real.sin (θ + e * z 3) ^ 2 - 1 =
      (Real.cos (θ + e * z 3) / Real.cos θ)^2 *
        (z 1^2 + Real.sin θ^2 - 1)
  have he : (Real.cos (θ + e * z 3) / Real.cos θ)^2 * (Real.cos θ)^2 =
      (Real.cos (θ + e * z 3))^2 := by field_simp
  linear_combination h2 + he - (Real.cos (θ + e * z 3) / Real.cos θ)^2 * h1

/-- Exact membership in the full radial wall, throughout the open
nondegenerate strip. -/
theorem cdxSolV3B_signedWallFrame_mem_iff
    {θ θ₀ e : ℝ} (hθ : |θ| < Real.pi / 2) (z : Euc4)
    (hz : |θ + e * z 3| < Real.pi / 2) :
    cdxSolV3B_signedWallFrame θ θ₀ e z ∈ cdxSolV3B_fullWall ↔
      z 0 = 1 ∧ z 1 ^ 2 + Real.sin θ ^ 2 ≤ 1 := by
  have hpos : 0 < (Real.cos (θ + e * z 3) / Real.cos θ)^2 :=
    sq_pos_of_pos (div_pos (angle_cos_pos hz) (angle_cos_pos hθ))
  have he := cdxSolV3B_signedWallFrame_excess (θ₀ := θ₀) (e := e) hθ z
  change (z 0 = 1 ∧ (cdxSolV3B_signedWallFrame θ θ₀ e z) 2 ^ 2 +
    (cdxSolV3B_signedWallFrame θ θ₀ e z) 3 ^ 2 ≤ 1) ↔ _
  constructor
  · rintro ⟨h0,h⟩
    refine ⟨h0,?_⟩
    by_contra! hn
    have hp := mul_pos hpos (sub_pos.mpr hn)
    linarith
  · rintro ⟨h0,h⟩
    refine ⟨h0,?_⟩
    have hp := mul_nonpos_of_nonneg_of_nonpos hpos.le (sub_nonpos.mpr h)
    linarith

/-- The entire closed normal disk satisfies the same wall membership as
its centre. This requires no infinitesimal interpretation of the
normal disk. -/
theorem cdxSolV3B_signedWallFrame_fiber_iff
    {θ θ₀ e r w : ℝ} (hθ : |θ| + |e| < Real.pi / 2) (n : ClosedD2) :
    cdxSolV3B_signedWallFrame θ θ₀ e (WithLp.toLp 2 ![r,w,n.1 0,n.1 1]) ∈
      cdxSolV3B_fullWall ↔
    cdxSolV3B_signedWallFrame θ θ₀ e (WithLp.toLp 2 ![r,w,(0:ℝ),0]) ∈
      cdxSolV3B_fullWall := by
  have ht : |θ| < Real.pi / 2 := by linarith [abs_nonneg e]
  have hn : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans
      (mem_closedBall_zero_iff.mp n.2)
  have ha : |θ + e * n.1 1| < Real.pi / 2 := by
    calc
      _ ≤ |θ| + |e * n.1 1| := abs_add_le _ _
      _ ≤ |θ| + |e| := by rw [abs_mul]; nlinarith [abs_nonneg e]
      _ < _ := hθ
  rw [cdxSolV3B_signedWallFrame_mem_iff ht _ (by simpa using ha),
    cdxSolV3B_signedWallFrame_mem_iff ht _ (by simpa using ht)]
  rfl

/-- At the two edge points of the full wall the normal frames are
literal rotations, with compatible (opposite) signs. -/
theorem cdxSolV3B_signedWallFrame_edge_rotations
    {θ θ₀ e r n₁ n₂ : ℝ} (hθ : |θ| < Real.pi / 2) :
    let a := Real.cos θ
    let f := fun w => cdxSolV3B_signedWallFrame θ θ₀ e (WithLp.toLp 2 ![r,w,n₁,n₂])
    (WithLp.toLp 2 ![(f a) 2,(f a) 3] : Euc 2) =
        rotAngle2D (e*n₂) (WithLp.toLp 2 ![a,Real.sin θ]) ∧
    (WithLp.toLp 2 ![(f (-a)) 2,(f (-a)) 3] : Euc 2) =
        rotAngle2D (-(e*n₂)) (WithLp.toLp 2 ![-a,Real.sin θ]) := by
  intro a f
  have hc : Real.cos θ ≠ 0 := (angle_cos_pos hθ).ne'
  have hp : Real.cos θ * (Real.cos (θ+e*n₂)/Real.cos θ) =
      Real.cos (θ+e*n₂) := by field_simp
  constructor
  · ext i
    fin_cases i
    · change Real.cos θ * (Real.cos (θ+e*n₂)/Real.cos θ) =
        Real.cos (e*n₂)*Real.cos θ - Real.sin (e*n₂)*Real.sin θ
      rw [hp,Real.cos_add]
      ring
    · change Real.sin (θ+e*n₂) =
        Real.sin (e*n₂)*Real.cos θ + Real.cos (e*n₂)*Real.sin θ
      rw [Real.sin_add]
      ring
  · ext i
    fin_cases i
    · change -Real.cos θ * (Real.cos (θ+e*n₂)/Real.cos θ) =
        Real.cos (-(e*n₂))*(-Real.cos θ) - Real.sin (-(e*n₂))*Real.sin θ
      rw [neg_mul,hp,Real.cos_neg,Real.sin_neg,Real.cos_add]
      ring
    · change Real.sin (θ+e*n₂) =
        Real.sin (-(e*n₂))*(-Real.cos θ) + Real.cos (-(e*n₂))*Real.sin θ
      rw [Real.sin_neg,Real.cos_neg,Real.sin_add]
      ring

/-- Both exterior flanks of the full-width wall remain exterior for
every closed normal parameter. -/
theorem cdxSolV3B_signedWallFrame_exterior
    {θ θ₀ e r w : ℝ} (hθ : |θ| + |e| < Real.pi / 2) (hw : 1 < |w|)
    (n : ClosedD2) :
    let p := cdxSolV3B_signedWallFrame θ θ₀ e (WithLp.toLp 2 ![r,w,n.1 0,n.1 1])
    1 < p 2 ^ 2 + p 3 ^ 2 := by
  intro p
  have ht : |θ| < Real.pi / 2 := by linarith [abs_nonneg e]
  have hn : |n.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le n.1 1).trans
      (mem_closedBall_zero_iff.mp n.2)
  have ha : |θ + e * n.1 1| < Real.pi / 2 := by
    calc
      _ ≤ |θ| + |e * n.1 1| := abs_add_le _ _
      _ ≤ |θ| + |e| := by rw [abs_mul]; nlinarith [abs_nonneg e]
      _ < _ := hθ
  have he := cdxSolV3B_signedWallFrame_excess (θ₀ := θ₀) (e := e) ht
    (WithLp.toLp 2 ![r,w,n.1 0,n.1 1] : Euc4)
  change p 2 ^ 2 + p 3 ^ 2 - 1 =
    (Real.cos (θ + e * n.1 1) / Real.cos θ)^2 *
      (w^2 + Real.sin θ^2 - 1) at he
  have hpos := sq_pos_of_pos (div_pos (angle_cos_pos ha) (angle_cos_pos ht))
  have hw2 : 0 < w ^ 2 + Real.sin θ ^ 2 - 1 := by
    nlinarith [sq_abs w, sq_nonneg (Real.sin θ)]
  linarith [mul_pos hpos hw2]

/-- The strip framing is embedded on the whole open strip. -/
theorem cdxSolV3B_signedWallFrame_injOn
    {θ θ₀ e : ℝ} (hθ : |θ| < Real.pi / 2) (he : e ≠ 0) :
    InjOn (cdxSolV3B_signedWallFrame θ θ₀ e)
      {z : Euc4 | |θ + e * z 3| < Real.pi / 2} := by
  intro x hx y hy hxy
  have h03 := congrArg (fun z : Euc4 => z 3) hxy
  change Real.sin (θ + e * x 3) = Real.sin (θ + e * y 3) at h03
  have harg : θ + e*x 3 = θ + e*y 3 :=
    Real.strictMonoOn_sin.injOn
      ⟨(abs_lt.mp hx).1.le,(abs_lt.mp hx).2.le⟩
      ⟨(abs_lt.mp hy).1.le,(abs_lt.mp hy).2.le⟩ h03
  have h3 : x 3 = y 3 := mul_left_cancel₀ he (add_left_cancel harg)
  have h0 := congrArg (fun z : Euc4 => z 0) hxy
  change x 0 = y 0 at h0
  have h2 := congrArg (fun z : Euc4 => z 1) hxy
  change θ₀ + e*x 2 = θ₀ + e*y 2 at h2
  have h2' : x 2 = y 2 := mul_left_cancel₀ he (add_left_cancel h2)
  have h1 := congrArg (fun z : Euc4 => z 2) hxy
  change x 1 * (Real.cos (θ + e*x 3)/Real.cos θ) =
    y 1 * (Real.cos (θ + e*y 3)/Real.cos θ) at h1
  rw [h3] at h1
  have h1' : x 1 = y 1 :=
    mul_right_cancel₀ (div_pos (angle_cos_pos hy) (angle_cos_pos hθ)).ne' h1
  ext i
  fin_cases i
  · exact h0
  · exact h1'
  · exact h2'
  · exact h3

/-- Regularity on the entire open strip: the directional derivative is
triangular after exchanging the coordinates 1 and 2, with its two
trigonometric factors strictly positive. No restriction to one flank
or the zero normal section is necessary. -/
theorem cdxSolV3B_signedWallFrame_bij_fderiv
    {θ θ₀ e : ℝ} (hθ : |θ| < Real.pi / 2) (he : e ≠ 0)
    (z : Euc4) (hz : |θ + e * z 3| < Real.pi / 2) :
    Bijective (fderiv ℝ (cdxSolV3B_signedWallFrame θ θ₀ e) z) := by
  let F := cdxSolV3B_signedWallFrame θ θ₀ e
  have hF := (cdxSolV3B_signedWallFrame_smooth θ θ₀ e).differentiable (by simp) z
  have hinj : Injective (fderiv ℝ F z) := by
    rw [injective_iff_map_eq_zero]
    intro v hv
    let γ : ℝ → Euc4 := fun t => z + t • v
    have hγ : HasDerivAt γ v 0 := by
      simpa [γ] using (hasDerivAt_const (0:ℝ) z).add ((hasDerivAt_id 0).smul_const v)
    have hg0 : γ 0 = z := by simp [γ]
    have hFγ : HasDerivAt (fun t => F (γ t)) 0 0 := by
      have h := hF.hasFDerivAt.comp_hasDerivAt 0 (by simpa only [hg0] using hγ)
      change HasDerivAt (fun t => F (γ t)) (fderiv ℝ F z v) 0 at h
      simpa only [hv] using h
    have hd (i : Fin 4) : HasDerivAt (fun t : ℝ => (F (γ t)) i) 0 0 := by
      simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp_hasDerivAt 0 hFγ
    have hlin (i : Fin 4) :
        HasDerivAt (fun t : ℝ => z i + t * v i) (v i) 0 := by
      simpa using (hasDerivAt_const (0:ℝ) (z i)).add ((hasDerivAt_id 0).mul_const (v i))
    have har : HasDerivAt (fun t : ℝ => θ + e*(z 3+t*v 3)) (e*v 3) 0 :=
      ((hlin 3).const_mul e).const_add θ
    have hs : HasDerivAt (fun t : ℝ => Real.sin (θ + e*(z 3+t*v 3)))
        (Real.cos (θ+e*z 3)*(e*v 3)) 0 := by
      simpa using (Real.hasDerivAt_sin (θ+e*(z 3+0*v 3))).comp 0 har
    have hs' : HasDerivAt (fun t => (F (γ t)) 3)
        (Real.cos (θ+e*z 3)*(e*v 3)) 0 := by
      convert hs using 1
      funext t
      simp [F,γ,cdxSolV3B_signedWallFrame]
    have h3 : v 3 = 0 := by
      have h := (hd 3).unique hs'
      exact (mul_eq_zero.mp ((mul_eq_zero.mp h.symm).resolve_left
        (angle_cos_pos hz).ne')).resolve_left he
    have h0' : HasDerivAt (fun t => (F (γ t)) 0) (v 0) 0 := by
      convert hlin 0 using 1
      funext t
      simp [F,γ,cdxSolV3B_signedWallFrame]
    have h0 : v 0 = 0 := h0'.unique (hd 0)
    have h2' : HasDerivAt (fun t => (F (γ t)) 1) (e*v 2) 0 := by
      have hh := ((hlin 2).const_mul e).const_add θ₀
      convert hh using 1
      funext t
      simp [F,γ,cdxSolV3B_signedWallFrame]
    have h2 : v 2 = 0 := (mul_eq_zero.mp (h2'.unique (hd 1))).resolve_left he
    have h1' : HasDerivAt (fun t => (F (γ t)) 2)
        (v 1*(Real.cos (θ+e*z 3)/Real.cos θ)) 0 := by
      have hh := (hlin 1).mul_const (Real.cos (θ+e*z 3)/Real.cos θ)
      convert hh using 1
      funext t
      simp [F,γ,cdxSolV3B_signedWallFrame,h3]
    have h1 : v 1 = 0 := (mul_eq_zero.mp (h1'.unique (hd 2))).resolve_right
      (div_pos (angle_cos_pos hz) (angle_cos_pos hθ)).ne'
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simpa using h2
    · simpa using h3
  exact ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank rfl).mp hinj⟩

/-- A normalized model base whose full-width bad set projects to a
literal short segment strictly inside the base. -/
def cdxSolV3B_smallPatchFrame (d θ₀ e : ℝ) (u v : Euc 2) : Euc4 :=
  cdxSolV3B_signedWallFrame 0 θ₀ e
    (WithLp.toLp 2 ![1+u 0,u 1/d,v 0,v 1])

theorem cdxSolV3B_smallPatchFrame_exact
    {d θ₀ e : ℝ} (hd : 0 < d) (he : |e| < Real.pi / 2)
    (u : Euc 2) (v : ClosedD2) :
    cdxSolV3B_smallPatchFrame d θ₀ e u v.1 ∈ cdxSolV3B_fullWall ↔
      u 0 = 0 ∧ |u 1| ≤ d := by
  have hzero : |(0:ℝ)| < Real.pi/2 := by simpa using half_pos Real.pi_pos
  have hn : |v.1 1| ≤ 1 :=
    (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v.1 1).trans
      (mem_closedBall_zero_iff.mp v.2)
  have harg : |(0:ℝ) + e*v.1 1| < Real.pi/2 := by
    rw [zero_add,abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg e) hn).trans_lt he
  unfold cdxSolV3B_smallPatchFrame
  rw [cdxSolV3B_signedWallFrame_mem_iff hzero _ (by simpa using harg)]
  change (1+u 0 = 1 ∧ (u 1/d)^2 + Real.sin 0 ^ 2 ≤ 1) ↔ _
  rw [Real.sin_zero]
  constructor
  · rintro ⟨h0,h1⟩
    refine ⟨by linarith,?_⟩
    have h : |u 1/d| ≤ 1 := by nlinarith [sq_abs (u 1/d),abs_nonneg (u 1/d)]
    rw [abs_div,abs_of_pos hd] at h
    exact (div_le_one hd).mp h
  · rintro ⟨h0,h1⟩
    refine ⟨by linarith,?_⟩
    have h : |u 1/d| ≤ 1 := by
      rw [abs_div,abs_of_pos hd]
      exact (div_le_one hd).mpr h1
    nlinarith [sq_abs (u 1/d),abs_nonneg (u 1/d)]

/-- The exact bad segment can be arbitrarily small, in particular
strictly inside the quarter-width band; no point of the outer annulus
is bad. -/
theorem cdxSolV3B_smallPatchFrame_clear_outer
    {d θ₀ e : ℝ} (hd : 0 < d) (hd' : d < 1/4)
    (he : |e| < Real.pi/2) (u : Euc 2) (v : ClosedD2)
    (hu : 1/4 ≤ ‖u‖) :
    cdxSolV3B_smallPatchFrame d θ₀ e u v.1 ∉ cdxSolV3B_fullWall := by
  intro h
  obtain ⟨h0,h1⟩ := (cdxSolV3B_smallPatchFrame_exact hd he u v).mp h
  have hsq : ‖u‖^2 = u 1^2 := by
    rw [EuclideanSpace.norm_sq_eq,Fin.sum_univ_two]
    simp [Real.norm_eq_abs,sq_abs,h0]
  nlinarith [sq_abs (u 1),abs_nonneg (u 1),norm_nonneg u]


end Poincare4DModern.Core

#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_smooth
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_excess
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_mem_iff
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_fiber_iff
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_edge_rotations
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_exterior

#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_injOn
#print axioms Poincare4DModern.Core.cdxSolV3B_signedWallFrame_bij_fderiv
#print axioms Poincare4DModern.Core.cdxSolV3B_smallPatchFrame_exact
#print axioms Poincare4DModern.Core.cdxSolV3B_smallPatchFrame_clear_outer
