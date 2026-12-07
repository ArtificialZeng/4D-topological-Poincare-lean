import Poincare4DModern.Core.OAI_SwarmL4WallInterior_StarDisk4D
import Poincare4DModern.Core.OAI_SwarmL4WallInterior_WreathAndZeroFramed4D
import Poincare4DModern.Core.OAI_SwarmL4HeightRaise_LocalDuals4D

/-!
# Frontier #5 Wall/Interior Route — Module 3: Resolved-Kink Teardrop Outlet Disks (`OAI_SwarmL4WallInterior_MultiKinkOutlets4D`)

Self-contained, `< 900L`, instance-free module delivering the complete Item-1 planar/4D teardrop
`.second` model outlet disk construction for resolved kinks `OAIBridge.kinkCoreRaw σ` (`σ : Bool`),
directly atop AGY #17's compiled `OAI_SwarmTower_FinalSeal_TeardropChart4D`, AGY #27's compiled
`OAI_SwarmL4BodyPush_SymSlit4D`, AGY #37's `OAI_SwarmL4HeightRaise_LocalDuals4D`, and Modules 1–2:

1. **Section 1 — Pure-Algebra Star-Convexity of `fsKinkTeardropInt` about `(3/4, 0)`**:
   `l4WI_teardropInt_starConvex_combo` (exact polynomial `(1 - c)` factorization `Q(c, u) > 0`,
   zero calculus), `l4WI_teardrop_dist_ge_eighth`, `l4WI_teardrop_eq_curve`.
2. **Section 2 — Convex-Smoothed Rounded Teardrop Boundary Curve (`l4WI_roundedTeardropCurve`)**:
   explicit `C^∞` single-`if` stitching of `fsBridgeX/Y` (with `l4BodyPush_convexAbs t`) on the
   neck `|arg(-1/2) v| < 3t/2` and `fsTeardropX/Y` (pulled back along `fs_exists_teardropSlit`'s
   Möbius radial profile `r`) outside, proving global smoothness, uniform distance `> 1/10` from
   `3/4`, strict positive angular velocity `0 < l4WI_windingDeriv` everywhere, and unique
   `radialDirection (γ v - 3/4) = 1` crossing.
3. **Section 3 — Unconditional Embedded Framed Teardrop Outlet Disk (`l4WI_exists_resolvedKink_teardropOutletDisk`)**:
   applies Module 2's `l4WI_teardropPlane_starDisk_exists` to construct `(l, r, t, d_pl, d₂, w₂)`
   matching `fsKinkSymChart σ (l4WI_convexCylinder t (1, s))` across `|s| ≤ t` and
   `OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v))` on `v ≠ 1, |arg(-1/2) v| ≥ t`, with `d₂ '' ball 0 1 ⊆
   fsKinkTeardropInt` and **3-way simultaneous disjointness** from `range (OAIBridge.kinkCoreRaw σ)`,
   `fsKinkSymChart σ '' (l4WI_convexCap t '' closedUnitDisk)`, and
   `fsKinkSymChart σ '' (l4WI_convexCylinder t '' closedStrip (2 * t))`.
4. **Section 4 — Normal-Frame Nullhomotopy, Multi-Site `TowerStage .partiallyCapped` Bridge & Zero-Framed Stage-Box Compatibility**:
   `l4WI_kink_ext_tangent_re_pos`, `l4WI_exists_towerStage_with_starOutletDisks`, and
   `l4WI_exists_zeroFramed_stageBox_with_dualDisks` (linking AGY #37's
   `l4HR_exists_std_partiallyCapped_stage_box_ST` with Module 1's `l4WI_exists_concentric_zeroFramedDualDisks`).

Zero `sorry`, zero `admit`, zero custom `axiom`, zero `instance`.
-/

set_option autoImplicit false
noncomputable section

namespace Poincare4DModern.Core

open Set Function Filter Topology Metric Module
open Poincare4DModern.DiffTop
open OAI.DifferentialTopology OAI.DifferentialTopology.Handles
open scoped Topology ContDiff Manifold Real

/-! ## Section 1 — Pure-Algebra Star-Convexity & Uniform Clearance of `fsKinkTeardropInt` -/

section TeardropAlgebra

/-- Every point `(fsTeardropX b, fsTeardropY b)` satisfies the exact algebraic teardrop equation
`y² = (1 - x) * (2 * x - 1)² / x`. -/
lemma l4WI_teardrop_eq_curve (b : ℝ) :
    fsTeardropY b ^ 2 =
      (1 - fsTeardropX b) * (2 * fsTeardropX b - 1) ^ 2 / fsTeardropX b := by
  unfold fsTeardropX fsTeardropY
  have hd : b ^ 2 + 1 ≠ 0 := by positivity
  field_simp [hd]; ring

lemma l4WI_teardropX_even (b : ℝ) : fsTeardropX (-b) = fsTeardropX b := by
  unfold fsTeardropX; ring

lemma l4WI_teardropY_odd (b : ℝ) : fsTeardropY (-b) = -fsTeardropY b := by
  unfold fsTeardropY; ring

lemma l4WI_teardropX_bounds {b : ℝ} (hb : |b| < 1) :
    1 / 2 < fsTeardropX b ∧ fsTeardropX b ≤ 1 := by
  unfold fsTeardropX
  have hsq : b ^ 2 < 1 := by nlinarith [(abs_lt.mp hb).1, (abs_lt.mp hb).2]
  have hd : 0 < b ^ 2 + 1 := by positivity
  exact ⟨by rw [lt_div_iff₀ hd]; linarith, (div_le_one hd).mpr (by linarith [sq_nonneg b])⟩

/-- Uniform clearance of the exterior teardrop curve `|b| ≤ 1` from `c₀ = 3/4`:
`(x(b) - 3/4)² + y(b)² ≥ 1/64`, so `‖toComplex (x b) (y b) - 3/4‖ ≥ 1/8 > 1/10`. -/
lemma l4WI_teardrop_dist_gt {b : ℝ} (hb : |b| ≤ 1) :
    (1 / 10 : ℝ) < ‖toComplex (fsTeardropX b) (fsTeardropY b) - (3 / 4 : ℂ)‖ := by
  have hsq_le : b ^ 2 ≤ 1 := by nlinarith [(abs_le.mp hb).1, (abs_le.mp hb).2]
  have hd : 0 < b ^ 2 + 1 := by positivity
  have hpoly :
      16 * (b ^ 2 + 1) ^ 2 * ((fsTeardropX b - 3 / 4) ^ 2 + fsTeardropY b ^ 2) =
        b ^ 2 * (4 * b ^ 2 - 3) ^ 2 + b ^ 4 + b ^ 2 + 1 := by
    unfold fsTeardropX fsTeardropY; field_simp [hd.ne']; ring
  have hge1 : (1 : ℝ) ≤ 16 * (b ^ 2 + 1) ^ 2 * ((fsTeardropX b - 3 / 4) ^ 2 + fsTeardropY b ^ 2) := by
    rw [hpoly]; nlinarith [sq_nonneg b, sq_nonneg (4 * b ^ 2 - 3), sq_nonneg (b ^ 2)]
  have hden_le : 16 * (b ^ 2 + 1) ^ 2 ≤ 64 := by nlinarith
  have hns_ge : (1 / 64 : ℝ) ≤ (fsTeardropX b - 3 / 4) ^ 2 + fsTeardropY b ^ 2 := by
    nlinarith [sq_nonneg (fsTeardropX b - 3 / 4), sq_nonneg (fsTeardropY b)]
  have hnorm_sq : ‖toComplex (fsTeardropX b) (fsTeardropY b) - (3 / 4 : ℂ)‖ ^ 2 =
      (fsTeardropX b - 3 / 4) ^ 2 + fsTeardropY b ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.sub_im, toComplex_re, toComplex_im,
      show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num, show ((3 / 4 : ℂ)).im = 0 by norm_num, sub_zero]
    ring
  nlinarith [norm_nonneg (toComplex (fsTeardropX b) (fsTeardropY b) - (3 / 4 : ℂ))]

/-- **Pure-Algebra Star-Convexity of `fsKinkTeardropInt` about `(3/4, 0)`**:
For ANY point `(x, y)` in the closed teardrop (`1/2 < x ≤ 1` and `y² ≤ (1 - x)(2x - 1)² / x`)
and ANY `c ∈ [0, 1)`, the interpolated point `3/4 + c • ((x, y) - (3/4, 0))` lies **strictly inside**
`fsKinkTeardropInt`! Uses the exact `(1 - c)` factorization `Q(c, u) > 0` with zero calculus. -/
theorem l4WI_teardropInt_starConvex_combo {x y c : ℝ}
    (hx_gt : 1 / 2 < x) (hx_le : x ≤ 1)
    (hy_le : y ^ 2 ≤ (1 - x) * (2 * x - 1) ^ 2 / x)
    (hc0 : 0 ≤ c) (hc1 : c < 1) :
    let xc := 3 / 4 + c * (x - 3 / 4)
    let yc := c * y
    (toComplex 0 yc, toComplex xc 0) ∈ fsKinkTeardropInt := by
  intro xc yc
  have hx_pos : 0 < x := by linarith
  have hxc_gt : 1 / 2 < xc := by dsimp only [xc]; nlinarith
  have hxc_lt : xc < 1 := by dsimp only [xc]; nlinarith
  have hxc_pos : 0 < xc := by linarith
  refine ⟨⟨by simp, by simp⟩, by simpa using hxc_gt, by simpa using hxc_lt, ?_⟩
  simp only [toComplex_re, toComplex_im]
  rw [lt_div_iff₀ hxc_pos]
  have hy_mul : x * y ^ 2 ≤ (1 - x) * (2 * x - 1) ^ 2 := by
    have := (le_div_iff₀ hx_pos).mp hy_le; linarith
  have hbound : x * (yc ^ 2 * xc) ≤ c ^ 2 * xc * ((1 - x) * (2 * x - 1) ^ 2) := by
    have h1 : x * (yc ^ 2 * xc) = c ^ 2 * xc * (x * y ^ 2) := by dsimp only [yc]; ring
    rw [h1]; exact mul_le_mul_of_nonneg_left hy_mul (by positivity)
  set u : ℝ := 4 * x - 3
  have hu_gt : -1 < u := by dsimp only [u]; linarith
  have hu_le : u ≤ 1 := by dsimp only [u]; linarith
  have hQ_pos : 0 < (3 + u) + c * ((1 + u) * (3 + u)) + c ^ 2 * (u * (1 + u + 2 * u ^ 2)) := by
    by_cases hu0 : 0 ≤ u
    · have h1 : 0 ≤ c * ((1 + u) * (3 + u)) := by nlinarith
      have h2 : 0 ≤ c ^ 2 * (u * (1 + u + 2 * u ^ 2)) := by positivity
      linarith
    · push Not at hu0
      set v : ℝ := -u
      have hv0 : 0 < v := by linarith
      have hv1 : v < 1 := by linarith
      have hc2_le : c ^ 2 ≤ 1 := by nlinarith
      have hmid : 0 < 1 - v + 2 * v ^ 2 := by nlinarith [sq_nonneg v]
      have hterm1 : 0 ≤ c * ((1 + u) * (3 + u)) := by nlinarith
      have hterm2 : -(v * (1 - v + 2 * v ^ 2)) ≤ c ^ 2 * (u * (1 + u + 2 * u ^ 2)) := by
        rw [show u * (1 + u + 2 * u ^ 2) = -(v * (1 - v + 2 * v ^ 2)) by dsimp only [v]; ring]
        nlinarith [mul_pos hv0 hmid]
      have hfac : (3 - v) - v * (1 - v + 2 * v ^ 2) = (1 - v) * (3 + v + 2 * v ^ 2) := by ring
      have hstrict : 0 < (3 - v) - v * (1 - v + 2 * v ^ 2) := by
        rw [hfac]; exact mul_pos (by linarith) (by nlinarith [sq_nonneg v])
      have hu_v : 3 + u = 3 - v := by dsimp only [v]; ring
      linarith
  have hpoly_id :
      64 * (x * ((1 - xc) * (2 * xc - 1) ^ 2) - c ^ 2 * xc * ((1 - x) * (2 * x - 1) ^ 2)) =
        (1 - c) * ((3 + u) + c * ((1 + u) * (3 + u)) + c ^ 2 * (u * (1 + u + 2 * u ^ 2))) := by
    dsimp only [xc, u]; ring
  have hdiff_pos : 0 < x * ((1 - xc) * (2 * xc - 1) ^ 2) - c ^ 2 * xc * ((1 - x) * (2 * x - 1) ^ 2) := by
    have := mul_pos (sub_pos.mpr hc1) hQ_pos; linarith
  have hstrict_mul : x * (yc ^ 2 * xc) < x * ((1 - xc) * (2 * xc - 1) ^ 2) := by linarith
  exact lt_of_mul_lt_mul_left hstrict_mul hx_pos.le

end TeardropAlgebra

/-! ## Section 2 — Convex-Smoothed Rounded Teardrop Boundary Curve -/

section RoundedTeardropCurve

/-- Auxiliary `φ(u) = u / (1 + u²)` appearing in `fsBridgeX`. -/
private def l4WI_phi (u : ℝ) : ℝ := u / (1 + u ^ 2)

/-- Auxiliary `ψ(u) = 2 u (1 - u) / ((1 + u)(1 + u²))` appearing in `fsBridgeY`. -/
private def l4WI_psi (u : ℝ) : ℝ := 2 * u * (1 - u) / ((1 + u) * (1 + u ^ 2))

private lemma l4WI_hasDerivAt_phi (u : ℝ) :
    HasDerivAt l4WI_phi ((1 - u ^ 2) / (1 + u ^ 2) ^ 2) u := by
  have hd : 1 + u ^ 2 ≠ 0 := by positivity
  have hden : HasDerivAt (fun x : ℝ => 1 + x ^ 2) (2 * u) u := by
    simpa using (hasDerivAt_pow 2 u).const_add (1 : ℝ)
  exact ((hasDerivAt_id' u).div hden hd).congr_deriv (by ring)

private lemma l4WI_hasDerivAt_psi {u : ℝ} (hu : 1 + u ≠ 0) :
    HasDerivAt l4WI_psi
      (2 * (1 - 2 * u - 2 * u ^ 2 - 2 * u ^ 3 + u ^ 4) / ((1 + u) ^ 2 * (1 + u ^ 2) ^ 2)) u := by
  have hd2 : 1 + u ^ 2 ≠ 0 := by positivity
  have hnum : HasDerivAt (fun x : ℝ => 2 * x * (1 - x)) (2 - 4 * u) u :=
    (((hasDerivAt_id' u).const_mul (2 : ℝ)).fun_mul
      ((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id' u))).congr_deriv (by ring)
  have hden : HasDerivAt (fun x : ℝ => (1 + x) * (1 + x ^ 2)) (1 + 2 * u + 3 * u ^ 2) u :=
    (((hasDerivAt_id' u).const_add (1 : ℝ)).fun_mul
      ((hasDerivAt_pow 2 u).const_add (1 : ℝ))).congr_deriv (by ring)
  exact (hnum.div hden (mul_ne_zero hu hd2)).congr_deriv (by field_simp [hu, hd2]; ring)

private lemma l4WI_psi_strictMonoOn : StrictMonoOn l4WI_psi (Icc (0 : ℝ) (3 / 32)) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc _ _) ?_ ?_
  · refine ContinuousOn.div (by fun_prop) (by fun_prop) fun u hu => ?_
    exact mul_ne_zero (by linarith [hu.1]) (by positivity)
  · intro u hu
    rw [interior_Icc] at hu
    have hd := l4WI_hasDerivAt_psi (u := u) (by linarith [hu.1])
    rw [hd.deriv]
    refine div_pos ?_ (mul_pos (pow_pos (by linarith [hu.1]) 2) (pow_pos (by positivity) 2))
    have hu2 : u ^ 2 ≤ (3 / 32 : ℝ) ^ 2 := by nlinarith [hu.1, hu.2]
    have hu3 : u ^ 3 ≤ (3 / 32 : ℝ) ^ 3 := by nlinarith [hu.1, hu.2, hu2]
    nlinarith [hu.1, hu.2, hu2, hu3, sq_nonneg (u ^ 2)]

/-- Convex-smoothed local resolution cylinder `(ρ_t(s) • u, s)`. -/
def l4WI_convexCylinder (t : ℝ) (q : unitCircle × ℝ) : complexTwoSpace :=
  (l4BodyPush_convexAbs t q.2 • q.1.val, (q.2 : ℂ))

/-- Convex-smoothed local `.first` thimble cap `((c₀ * t) • z, 0) = capParam (c₀ * t) z`. -/
def l4WI_convexCap (t : ℝ) (z : ℂ) : complexTwoSpace :=
  capParam (l4BodyPush_c0 * t) z

/-- Planar bridge neck curve `s ↦ (fsBridgeX a b, fsBridgeY a b)` using `l4BodyPush_convexAbs t`. -/
def l4WI_neckCurve (t s : ℝ) : ℂ :=
  let ρ := l4BodyPush_convexAbs t s
  toComplex (fsBridgeX ((ρ + s) / 2) ((ρ - s) / 2)) (fsBridgeY ((ρ + s) / 2) ((ρ - s) / 2))

/-- Planar exterior teardrop curve pulled back by the Möbius radial blowup profile `r`. -/
def l4WI_extCurve (r : ℝ → ℝ) (v : unitCircle) : ℂ :=
  let b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
  toComplex (fsTeardropX b) (fsTeardropY b)

/-- Single-`if` globally `C^∞` rounded teardrop boundary curve `γ_t : unitCircle → ℂ`. -/
def l4WI_roundedTeardropCurve (r : ℝ → ℝ) (t : ℝ) (v : unitCircle) : ℂ :=
  if |argumentLift (-1 / 2) v| < 3 / 2 * t then
    l4WI_neckCurve t (argumentLift (-1 / 2) v)
  else
    l4WI_extCurve r v

private lemma l4WI_neck_eq_ext_pos {t s : ℝ} (ht0 : 0 < t) (hts : t ≤ s) :
    l4WI_neckCurve t s =
      toComplex (fsTeardropX ((1 - s) / (1 + s))) (fsTeardropY ((1 - s) / (1 + s))) := by
  have hs0 : 0 ≤ s := by linarith
  have hρ : l4BodyPush_convexAbs t s = s := by
    rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rwa [abs_of_nonneg hs0]), abs_of_nonneg hs0]
  have h1s : 1 + s ≠ 0 := by linarith
  unfold l4WI_neckCurve
  rw [hρ, show (s + s) / 2 = s by ring, show (s - s) / 2 = 0 by ring,
    l4BodyPush_fsTeardropX_mobius h1s, l4BodyPush_fsTeardropY_mobius h1s]
  apply Complex.ext <;> simp [fsBridgeX, fsBridgeY]

private lemma l4WI_neck_eq_ext_neg {t s : ℝ} (ht0 : 0 < t) (hts : s ≤ -t) :
    l4WI_neckCurve t s =
      toComplex (fsTeardropX ((1 - (-s)⁻¹) / (1 + (-s)⁻¹)))
        (fsTeardropY ((1 - (-s)⁻¹) / (1 + (-s)⁻¹))) := by
  have hns : 0 < -s := by linarith
  have hρ : l4BodyPush_convexAbs t s = -s := by
    rw [l4BodyPush_convexAbs_agreesOutside ht0 (by rw [abs_of_neg (by linarith)]; linarith),
      abs_of_neg (by linarith)]
  have h1ns : 1 + -s ≠ 0 := by linarith
  have hfrac : (1 - (-s)⁻¹) / (1 + (-s)⁻¹) = -((1 - -s) / (1 + -s)) := by
    have hinv : 1 + (-s)⁻¹ ≠ 0 := by positivity
    field_simp [hns.ne', h1ns, hinv]; ring
  rw [hfrac, l4WI_teardropX_even, l4WI_teardropY_odd,
    l4BodyPush_fsTeardropX_mobius h1ns, l4BodyPush_fsTeardropY_mobius h1ns]
  unfold l4WI_neckCurve
  rw [hρ, show (-s + s) / 2 = 0 by ring, show (-s - s) / 2 = -s by ring]
  apply Complex.ext <;> simp [fsBridgeX, fsBridgeY]

private lemma l4WI_argLift_zero_of_negHalf_pos {v : unitCircle} {x : ℝ}
    (hx : argumentLift (-1 / 2) v = x) (hpos : 0 < x) (hlt : x < 1 / 2) :
    argumentLift 0 v = x := by
  rw [← circleParam_argumentLift (-1 / 2) v, hx]
  exact argumentLift_circleParam ⟨hpos.le, by linarith⟩

private lemma l4WI_argLift_zero_of_negHalf_neg {v : unitCircle} {x : ℝ}
    (hx : argumentLift (-1 / 2) v = x) (hgt : -1 / 2 ≤ x) (hneg : x < 0) :
    argumentLift 0 v = 1 + x := by
  have hv : v = circleParam (1 + x) := by
    rw [circleParam_add, circleParam_one, one_mul, ← hx, circleParam_argumentLift]
  rw [hv]; exact argumentLift_circleParam ⟨by linarith, by linarith⟩

private lemma l4WI_neckCurve_smoothAt {t s : ℝ} (ht0 : 0 < t) :
    SmoothAt (l4WI_neckCurve t) s := by
  have hρ_cd : ContDiff ℝ ∞ (l4BodyPush_convexAbs t) := l4BodyPush_contDiff_convexAbs ht0
  have ha_cd : ContDiff ℝ ∞ (fun x => (l4BodyPush_convexAbs t x + x) / 2) :=
    (hρ_cd.add contDiff_id).div_const 2
  have hb_cd : ContDiff ℝ ∞ (fun x => (l4BodyPush_convexAbs t x - x) / 2) :=
    (hρ_cd.sub contDiff_id).div_const 2
  have ha_ge : ∀ x, 0 ≤ (l4BodyPush_convexAbs t x + x) / 2 := fun x => by
    linarith [(l4BodyPush_convexAbs_ge_abs ht0 x).1, neg_le_abs x]
  have hb_ge : ∀ x, 0 ≤ (l4BodyPush_convexAbs t x - x) / 2 := fun x => by
    linarith [(l4BodyPush_convexAbs_ge_abs ht0 x).1, le_abs_self x]
  have hX_cd : ContDiff ℝ ∞ (fun x =>
      fsBridgeX ((l4BodyPush_convexAbs t x + x) / 2) ((l4BodyPush_convexAbs t x - x) / 2)) := by
    unfold fsBridgeX
    exact (contDiff_const.add (ha_cd.div (contDiff_const.add (ha_cd.pow 2)) (fun _ => by positivity))).add
      (hb_cd.div (contDiff_const.add (hb_cd.pow 2)) (fun _ => by positivity))
  have hY_cd : ContDiff ℝ ∞ (fun x =>
      fsBridgeY ((l4BodyPush_convexAbs t x + x) / 2) ((l4BodyPush_convexAbs t x - x) / 2)) := by
    unfold fsBridgeY
    exact (((contDiff_const.mul hb_cd).mul (contDiff_const.sub hb_cd)).div
      ((contDiff_const.add hb_cd).mul (contDiff_const.add (hb_cd.pow 2)))
      (fun x => mul_ne_zero (by linarith [hb_ge x]) (by positivity))).sub
      (((contDiff_const.mul ha_cd).mul (contDiff_const.sub ha_cd)).div
      ((contDiff_const.add ha_cd).mul (contDiff_const.add (ha_cd.pow 2)))
      (fun x => mul_ne_zero (by linarith [ha_ge x]) (by positivity)))
  have hC_cd : ContDiff ℝ ∞ (l4WI_neckCurve t) :=
    Complex.equivRealProdCLM.symm.contDiff.comp (hX_cd.prodMk hY_cd)
  exact SmoothAt.of_contDiff hC_cd

private lemma l4WI_neckCurve_mem_closedTeardrop {t s : ℝ} (ht0 : 0 < t) (ht16 : t ≤ 1 / 16)
    (hs : |s| ≤ t) :
    let z := l4WI_neckCurve t s
    1 / 2 < z.re ∧ z.re ≤ 5 / 8 ∧
    z.im ^ 2 ≤ (1 - z.re) * (2 * z.re - 1) ^ 2 / z.re := by
  intro z
  set ρ := l4BodyPush_convexAbs t s
  set a := (ρ + s) / 2
  set b := (ρ - s) / 2
  have hc0 := l4BodyPush_c0_bounds
  have hge := l4BodyPush_convexAbs_ge_abs ht0 s
  have hup := l4BodyPush_convexAbs_upperBound ht0 s
  have ha0 : 0 ≤ a := by dsimp only [a]; linarith [neg_le_abs s, hge.1]
  have hb0 : 0 ≤ b := by dsimp only [b]; linarith [le_abs_self s, hge.1]
  have hsum : a + b = ρ := by dsimp only [a, b]; ring
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (mul_pos hc0.1 ht0) hge.2
  have hρ_le : ρ ≤ 2 * t := by
    have : l4BodyPush_c0 * t ≤ t := by nlinarith
    linarith
  have ha_lt : a < 1 / 8 := by linarith
  have hb_lt : b < 1 / 8 := by linarith
  have hda : 0 < 1 + a ^ 2 := by positivity
  have hdb : 0 < 1 + b ^ 2 := by positivity
  have hre_eq : z.re = fsBridgeX a b := by simp [z, l4WI_neckCurve, a, b, ρ]
  have him_eq : z.im = fsBridgeY a b := by simp [z, l4WI_neckCurve, a, b, ρ]
  have hre_gt : 1 / 2 < z.re := by
    rw [hre_eq]; unfold fsBridgeX
    rcases ha0.eq_or_lt with ha_z | ha_p
    · have hb_p : 0 < b := by linarith
      linarith [div_nonneg ha0 hda.le, div_pos hb_p hdb]
    · linarith [div_pos ha_p hda, div_nonneg hb0 hdb.le]
  have hre_le : z.re ≤ 5 / 8 := by
    rw [hre_eq]; unfold fsBridgeX
    have h1 : a / (1 + a ^ 2) ≤ a := (div_le_iff₀ hda).mpr (by nlinarith)
    have h2 : b / (1 + b ^ 2) ≤ b := (div_le_iff₀ hdb).mpr (by nlinarith)
    linarith
  refine ⟨hre_gt, hre_le, ?_⟩
  rw [hre_eq, him_eq]
  rcases ha0.eq_or_lt with ha_z | ha_p
  · rw [← ha_z]
    have h1b : 1 + b ≠ 0 := by linarith
    have hx : fsBridgeX 0 b = fsTeardropX ((1 - b) / (1 + b)) := by
      rw [l4BodyPush_fsTeardropX_mobius h1b]; unfold fsBridgeX; simp
    have hy : fsBridgeY 0 b = -fsTeardropY ((1 - b) / (1 + b)) := by
      rw [l4BodyPush_fsTeardropY_mobius h1b]; unfold fsBridgeY; simp
    rw [hx, hy, neg_sq, l4WI_teardrop_eq_curve]
  · rcases hb0.eq_or_lt with hb_z | hb_p
    · rw [← hb_z]
      have h1a : 1 + a ≠ 0 := by linarith
      have hx : fsBridgeX a 0 = fsTeardropX ((1 - a) / (1 + a)) := by
        rw [l4BodyPush_fsTeardropX_mobius h1a]; unfold fsBridgeX; simp
      have hy : fsBridgeY a 0 = fsTeardropY ((1 - a) / (1 + a)) := by
        rw [l4BodyPush_fsTeardropY_mobius h1a]; unfold fsBridgeY; simp
      rw [hx, hy, l4WI_teardrop_eq_curve]
    · exact (fsBridge_mem_teardropInt ha_p ha_lt hb_p hb_lt).2.2.2.le

/-- Helper extracting `0 < deriv f x` from OAI's `IncreasingAt f x`. -/
private lemma l4WI_deriv_pos_of_increasingAt {f : ℝ → ℝ} {x : ℝ} (h : IncreasingAt f x) :
    0 < deriv f x := by
  have hd := h.positiveDerivative
  rw [differential_eq_fderiv, fderiv_deriv] at hd
  simpa [smul_eq_mul] using hd

/-- Main analytic package for `l4WI_roundedTeardropCurve r t`: smoothness, uniform distance `> 1/10`
from `3/4`, strict positive angular velocity everywhere, unique `radialDirection = 1` crossing,
and closed-teardrop membership. -/
theorem l4WI_roundedTeardropCurve_props
    {r : ℝ → ℝ} {t δ₀ δ₁ : ℝ}
    (hr_inc : ∀ x ∈ Ioo (0 : ℝ) 1, IncreasingAt r x ∧ 0 < r x)
    (hδ₀ : 0 < δ₀) (hr0 : ∀ x, |x| < δ₀ → r x = x)
    (hδ₁ : 0 < δ₁) (hr1 : ∀ x, |x - 1| < δ₁ → r x = (1 - x)⁻¹)
    (ht0 : 0 < t) (ht16 : t ≤ 1 / 16) (htδ₀ : 2 * t < δ₀) (htδ₁ : 2 * t < δ₁) :
    let γ := l4WI_roundedTeardropCurve r t
    (∀ v, SmoothAt γ v) ∧
    (∀ v, (1 / 10 : ℝ) < ‖γ v - (3 / 4 : ℂ)‖) ∧
    (∀ s : ℝ, 0 < l4WI_windingDeriv (fun v => γ v - (3 / 4 : ℂ)) s) ∧
    (∃ v₀ : unitCircle, radialDirection (γ v₀ - (3 / 4 : ℂ)) = 1 ∧
      ∀ v : unitCircle, radialDirection (γ v - (3 / 4 : ℂ)) = 1 → v = v₀) ∧
    (∀ v : unitCircle, 1 / 2 < (γ v).re ∧ (γ v).re ≤ 1 ∧
      (γ v).im ^ 2 ≤ (1 - (γ v).re) * (2 * (γ v).re - 1) ^ 2 / (γ v).re) ∧
    (∀ v : unitCircle, v ≠ 1 → t ≤ |argumentLift (-1 / 2) v| → γ v = l4WI_extCurve r v) ∧
    (∀ s : ℝ, |s| ≤ t → γ (circleParam s) = l4WI_neckCurve t s) := by
  intro γ
  have harg_bounds : ∀ v : unitCircle, argumentLift (-1 / 2) v ∈ Ico (-1 / 2 : ℝ) (1 / 2) := fun v => by
    simpa [show (-1 / 2 : ℝ) + 1 = 1 / 2 by norm_num] using argumentLift_mem (-1 / 2) v
  have harg0_Ioo : ∀ {v : unitCircle}, v ≠ 1 → argumentLift 0 v ∈ Ioo (0 : ℝ) 1 := fun hv => by
    have hv' : v ≠ circleParam 0 := by simpa using hv
    simpa using argumentLift_gt hv'
  have hagree_ext : ∀ v : unitCircle, v ≠ 1 → t ≤ |argumentLift (-1 / 2) v| → γ v = l4WI_extCurve r v := by
    intro v hv hge
    unfold γ l4WI_roundedTeardropCurve
    by_cases hlt : |argumentLift (-1 / 2) v| < 3 / 2 * t
    · rw [ite_eq_left hlt]
      set x := argumentLift (-1 / 2) v
      have hxb := harg_bounds v
      by_cases hx0 : 0 ≤ x
      · have htx : t ≤ x := by rwa [abs_of_nonneg hx0] at hge
        have hxlt : x < 3 / 2 * t := by rwa [abs_of_nonneg hx0] at hlt
        have ha0 : argumentLift 0 v = x :=
          l4WI_argLift_zero_of_negHalf_pos rfl (by linarith) (by linarith)
        have hrx : r x = x := hr0 x (by rw [abs_of_nonneg hx0]; linarith)
        rw [l4WI_neck_eq_ext_pos ht0 htx]; unfold l4WI_extCurve; rw [ha0, hrx]
      · push Not at hx0
        have htx : x ≤ -t := by rw [abs_of_neg hx0] at hge; linarith
        have hxgt : -(3 / 2 * t) < x := by rw [abs_of_neg hx0] at hlt; linarith
        have ha0 : argumentLift 0 v = 1 + x := l4WI_argLift_zero_of_negHalf_neg rfl hxb.1 hx0
        have hrx : r (1 + x) = (-x)⁻¹ := by
          have := hr1 (1 + x) (by rw [show 1 + x - 1 = x by ring, abs_of_neg hx0]; linarith)
          simpa [show 1 - (1 + x) = -x by ring] using this
        rw [l4WI_neck_eq_ext_neg ht0 htx]; unfold l4WI_extCurve; rw [ha0, hrx]
    · exact ite_eq_right hlt
  have hagree_neck : ∀ s : ℝ, |s| ≤ t → γ (circleParam s) = l4WI_neckCurve t s := fun s hs => by
    have hxs : argumentLift (-1 / 2) (circleParam s) = s :=
      argumentLift_circleParam ⟨by linarith [(abs_le.mp hs).1], by linarith [(abs_le.mp hs).2]⟩
    unfold γ l4WI_roundedTeardropCurve
    rw [hxs, ite_eq_left (by linarith)]
  have hne_negHalf_of_small : ∀ {v : unitCircle}, |argumentLift (-1 / 2) v| < 1 / 4 →
      v ≠ circleParam (-1 / 2) := fun hv h => by
    subst h
    rw [argumentLift_circleParam (by norm_num : (-1 / 2 : ℝ) ∈ Ico (-1 / 2) (-1 / 2 + 1))] at hv
    norm_num at hv
  have hext_sm : ∀ {v : unitCircle}, v ≠ 1 → SmoothAt (l4WI_extCurve r) v := fun {v} hv => by
    have hy := harg0_Ioo hv
    have hr_sm : SmoothAt r (argumentLift 0 v) := (hr_inc _ hy).1.smoothAt
    have hr_pos : 0 < r (argumentLift 0 v) := (hr_inc _ hy).2
    have hv' : v ≠ circleParam 0 := by simpa using hv
    have hsm_r : SmoothAt (fun w => r (argumentLift 0 w)) v :=
      (smoothAt_argumentLift hv').thenComp hr_sm
    have hmob_cd : ContDiffOn ℝ ∞ (fun u : ℝ => (1 - u) / (1 + u)) {u | 0 < u} :=
      (contDiffOn_const.sub contDiffOn_id).div (contDiffOn_const.add contDiffOn_id)
        (fun u hu => by linarith [show (0 : ℝ) < u from hu])
    have htd_cd : ContDiff ℝ ∞ (fun b : ℝ => toComplex (fsTeardropX b) (fsTeardropY b)) := by
      refine Complex.equivRealProdCLM.symm.contDiff.comp (ContDiff.prodMk ?_ ?_)
      · exact contDiff_const.div ((contDiff_id.pow 2).add contDiff_const) (fun _ => by positivity)
      · exact (contDiff_id.mul ((contDiff_id.pow 2).sub contDiff_const)).div
          ((contDiff_id.pow 2).add contDiff_const) (fun _ => by positivity)
    exact (hsm_r.thenComp (SmoothAt.of_contDiffOn hmob_cd (isOpen_Ioi.mem_nhds hr_pos))).thenComp
      (SmoothAt.of_contDiff htd_cd)
  have hγ_sm : ∀ v, SmoothAt γ v := fun v => by
    by_cases hlt : |argumentLift (-1 / 2) v| < 3 / 2 * t
    · have hnh := hne_negHalf_of_small (by linarith)
      have harg_sm := smoothAt_argumentLift hnh
      have hopen : ∀ᶠ w in 𝓝 v, |argumentLift (-1 / 2) w| < 3 / 2 * t :=
        (continuous_abs.continuousAt.comp harg_sm.continuousAt).eventually
          (isOpen_Iio.mem_nhds hlt)
      refine (harg_sm.thenComp (l4WI_neckCurve_smoothAt ht0)).congrOfEqOnNhd ?_
      filter_upwards [hopen] with w hw
      exact ite_eq_left hw
    · push Not at hlt
      have hv1 : v ≠ 1 := fun h => by
        subst h
        have h0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
          rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
        rw [h0, abs_zero] at hlt; linarith
      have hnh_ev : ∀ᶠ w in 𝓝 v, w ≠ 1 ∧ t ≤ |argumentLift (-1 / 2) w| := by
        by_cases hanti : v = circleParam (-1 / 2)
        · have hdisj : Disjoint (Ioo (-3 / 2 * t : ℝ) (3 / 2 * t)) {x | |x - (-1 / 2)| < 1 / 4} := by
            rw [disjoint_left]; intro x hx1 hx2; rw [mem_setOf_eq, abs_lt] at hx2; linarith [hx1.1, hx1.2]
          have hball := (smoothAt_argumentLift (show v ≠ circleParam 0 by simpa using hv1)).continuousAt.eventually
            (Metric.ball_mem_nhds (argumentLift 0 v) (by norm_num : (0 : ℝ) < 1 / 4))
          filter_upwards [isOpen_ne.mem_nhds hv1, hball] with w hw1 hwb
          refine ⟨hw1, ?_⟩
          have hv0 : argumentLift 0 v = 1 / 2 := by
            rw [hanti, show circleParam (-1 / 2 : ℝ) = circleParam (1 / 2 : ℝ) by
              rw [show (1 / 2 : ℝ) = -1 / 2 + (1 : ℝ) by ring, circleParam_add, circleParam_one, mul_one]]
            exact argumentLift_circleParam (by norm_num)
          rw [hv0, Metric.mem_ball, Real.dist_eq] at hwb
          have hwb' := abs_lt.mp hwb
          by_contra hsm; push Not at hsm
          by_cases hwx : 0 ≤ argumentLift (-1 / 2) w
          · have h0 := l4WI_argLift_zero_of_negHalf_pos rfl
              (lt_of_le_of_ne hwx (fun hz => hw1 (by
                rw [← circleParam_argumentLift (-1 / 2) w, ← hz, circleParam_zero])))
              (by rw [abs_of_nonneg hwx] at hsm; linarith)
            rw [abs_of_nonneg hwx] at hsm; linarith
          · push Not at hwx
            have h0 := l4WI_argLift_zero_of_negHalf_neg rfl (harg_bounds w).1 hwx
            rw [abs_of_neg hwx] at hsm; linarith
        · have harg_c := (smoothAt_argumentLift hanti).continuousAt
          filter_upwards [isOpen_ne.mem_nhds hv1,
            (continuous_abs.continuousAt.comp harg_c).eventually (isOpen_Ioi.mem_nhds (by linarith : t < |argumentLift (-1 / 2) v|))]
            with w hw1 hgt
          exact ⟨hw1, hgt.le⟩
      refine (hext_sm hv1).congrOfEqOnNhd ?_
      filter_upwards [hnh_ev] with w ⟨hw1, hge⟩
      exact hagree_ext w hw1 hge
  have hγ_closed_and_rad : ∀ v : unitCircle,
      (1 / 10 : ℝ) < ‖γ v - (3 / 4 : ℂ)‖ ∧
      1 / 2 < (γ v).re ∧ (γ v).re ≤ 1 ∧
      (γ v).im ^ 2 ≤ (1 - (γ v).re) * (2 * (γ v).re - 1) ^ 2 / (γ v).re := fun v => by
    by_cases hle : |argumentLift (-1 / 2) v| ≤ t
    · have hv_eq : γ v = l4WI_neckCurve t (argumentLift (-1 / 2) v) := by
        unfold γ l4WI_roundedTeardropCurve; exact ite_eq_left (by linarith)
      rw [hv_eq]
      have hcl := l4WI_neckCurve_mem_closedTeardrop ht0 ht16 hle
      have hdist : (1 / 10 : ℝ) < ‖l4WI_neckCurve t (argumentLift (-1 / 2) v) - (3 / 4 : ℂ)‖ := by
        have hre : (1 / 8 : ℝ) ≤ |((l4WI_neckCurve t (argumentLift (-1 / 2) v) - (3 / 4 : ℂ))).re| := by
          rw [Complex.sub_re, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num, abs_of_nonpos (by linarith)]
          linarith
        exact lt_of_lt_of_le (by norm_num) (hre.trans (Complex.abs_re_le_norm _))
      exact ⟨hdist, hcl.1, by linarith [hcl.2.1], hcl.2.2⟩
    · push Not at hle
      have hv1 : v ≠ 1 := fun h => by
        subst h
        have h0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
          rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
        rw [h0, abs_zero] at hle; linarith
      rw [hagree_ext v hv1 hle.le]
      set b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
      have hrp : 0 < r (argumentLift 0 v) := (hr_inc _ (harg0_Ioo hv1)).2
      have hb_abs : |b| < 1 := abs_lt.mpr
        ⟨by dsimp only [b]; rw [lt_div_iff₀ (by linarith)]; linarith,
         by dsimp only [b]; rw [div_lt_iff₀ (by linarith)]; linarith⟩
      have hxb := l4WI_teardropX_bounds hb_abs
      refine ⟨l4WI_teardrop_dist_gt hb_abs.le, ?_, ?_, ?_⟩ <;>
        simp only [l4WI_extCurve, toComplex_re, toComplex_im]
      · exact hxb.1
      · exact hxb.2
      · exact (l4WI_teardrop_eq_curve b).le
  have hγ_star : ∀ s : ℝ, 0 < l4WI_windingDeriv (fun v => γ v - (3 / 4 : ℂ)) s := fun s => by
    set x := argumentLift (-1 / 2) (circleParam s)
    by_cases hle : |x| ≤ t
    · have hnh : ∀ᶠ u in 𝓝 s, γ (circleParam u) = l4WI_neckCurve t (x + (u - s)) := by
        have hball := Metric.ball_mem_nhds s (show (0 : ℝ) < t / 4 by linarith)
        filter_upwards [hball] with u hu
        rw [Metric.mem_ball, Real.dist_eq] at hu
        have hcp : circleParam u = circleParam (x + (u - s)) := by
          rw [circleParam_add, show circleParam x = circleParam s from circleParam_argumentLift _ _,
            ← circleParam_add, add_sub_cancel]
        have hxs : |x + (u - s)| < 3 / 2 * t := by
          have := abs_le.mp hle; have := abs_lt.mp hu; rw [abs_lt]; constructor <;> linarith
        have ha : argumentLift (-1 / 2) (circleParam (x + (u - s))) = x + (u - s) :=
          argumentLift_circleParam ⟨by linarith [(abs_lt.mp hxs).1], by linarith [(abs_lt.mp hxs).2]⟩
        rw [hcp]; unfold γ l4WI_roundedTeardropCurve; rw [ha, ite_eq_left hxs]
      set ρ := l4BodyPush_convexAbs t x
      set ρ' := l4BodyPush_slope t x
      set a := (ρ + x) / 2
      set b := (ρ - x) / 2
      have ha_d : HasDerivAt (fun y => (l4BodyPush_convexAbs t y + y) / 2) ((ρ' + 1) / 2) x :=
        ((l4BodyPush_hasDerivAt_convexAbs ht0 x).fun_add (hasDerivAt_id' x)).div_const 2
      have hb_d : HasDerivAt (fun y => (l4BodyPush_convexAbs t y - y) / 2) ((ρ' - 1) / 2) x :=
        ((l4BodyPush_hasDerivAt_convexAbs ht0 x).fun_sub (hasDerivAt_id' x)).div_const 2
      have ha0 : 0 ≤ a := by dsimp only [a, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 x).1, neg_le_abs x]
      have hb0 : 0 ≤ b := by dsimp only [b, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 x).1, le_abs_self x]
      have hX_d : HasDerivAt (fun y => (l4WI_neckCurve t y).re)
          ((1 - a ^ 2) / (1 + a ^ 2) ^ 2 * ((ρ' + 1) / 2) +
            (1 - b ^ 2) / (1 + b ^ 2) ^ 2 * ((ρ' - 1) / 2)) x := by
        have hc1 := (l4WI_hasDerivAt_phi a).comp x ha_d
        have hc2 := (l4WI_hasDerivAt_phi b).comp x hb_d
        exact ((hc1.const_add (1 / 2 : ℝ)).fun_add hc2).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [l4WI_neckCurve, fsBridgeX, l4WI_phi])
      have hY_d : HasDerivAt (fun y => (l4WI_neckCurve t y).im)
          (-(2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2)) *
              ((ρ' + 1) / 2) +
            2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2) *
              ((ρ' - 1) / 2)) x := by
        have hc1 := (l4WI_hasDerivAt_psi (u := a) (by linarith)).comp x ha_d
        have hc2 := (l4WI_hasDerivAt_psi (u := b) (by linarith)).comp x hb_d
        exact ((hc2.fun_sub hc1).congr_of_eventuallyEq
          (Eventually.of_forall fun y => by simp [l4WI_neckCurve, fsBridgeY, l4WI_psi])).congr_deriv (by ring)
      have hsh : HasDerivAt (fun u : ℝ => x + (u - s)) 1 s := by
        simpa using ((hasDerivAt_id' s).sub_const s).const_add x
      have hsh0 : x + (s - s) = x := by ring
      have hX_s : HasDerivAt (fun u => (γ (circleParam u) - (3 / 4 : ℂ)).re)
          ((1 - a ^ 2) / (1 + a ^ 2) ^ 2 * ((ρ' + 1) / 2) +
            (1 - b ^ 2) / (1 + b ^ 2) ^ 2 * ((ρ' - 1) / 2)) s := by
        have hcomp := (hsh0.symm ▸ hX_d).comp s hsh
        refine ((hcomp.sub_const (3 / 4 : ℝ)).congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with u hu
        simp [hu, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num]
      have hY_s : HasDerivAt (fun u => (γ (circleParam u) - (3 / 4 : ℂ)).im)
          (-(2 * (1 - 2 * a - 2 * a ^ 2 - 2 * a ^ 3 + a ^ 4) / ((1 + a) ^ 2 * (1 + a ^ 2) ^ 2)) *
              ((ρ' + 1) / 2) +
            2 * (1 - 2 * b - 2 * b ^ 2 - 2 * b ^ 3 + b ^ 4) / ((1 + b) ^ 2 * (1 + b ^ 2) ^ 2) *
              ((ρ' - 1) / 2)) s := by
        have hcomp := (hsh0.symm ▸ hY_d).comp s hsh
        refine (hcomp.congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with u hu
        simp [hu, show ((3 / 4 : ℂ)).im = 0 by norm_num]
      have hγs : γ (circleParam s) = l4WI_neckCurve t x := by
        simpa [hsh0] using hnh.self_of_nhds
      unfold l4WI_windingDeriv
      rw [hX_s.deriv, hY_s.deriv, Complex.sub_re, Complex.sub_im, hγs,
        show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num, show ((3 / 4 : ℂ)).im = 0 by norm_num, sub_zero]
      have hbd := l4BodyPush_roundedNeck_starShaped_pos ht0 ht16 hle
      have hre_n : (l4WI_neckCurve t x).re = 1 / 2 + a / (1 + a ^ 2) + b / (1 + b ^ 2) := by
        simp [l4WI_neckCurve, fsBridgeX, a, b, ρ]
      have him_n : (l4WI_neckCurve t x).im =
          -(2 * a * (1 - a) / ((1 + a) * (1 + a ^ 2))) +
            2 * b * (1 - b) / ((1 + b) * (1 + b ^ 2)) := by
        simp [l4WI_neckCurve, fsBridgeY, a, b, ρ]; ring
      rw [hre_n, him_n]
      linarith [hbd]
    · push Not at hle
      have hv1 : circleParam s ≠ 1 := fun h => by
        have h0 : x = 0 := by
          dsimp only [x]; rw [h, ← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
        rw [h0, abs_zero] at hle; linarith
      set y := argumentLift 0 (circleParam s)
      have hy : y ∈ Ioo (0 : ℝ) 1 := harg0_Ioo hv1
      have hδ_pos : 0 < min (min y (1 - y)) (|x| - t) := by
        exact lt_min (lt_min hy.1 (by linarith [hy.2])) (by linarith)
      have hnh : ∀ᶠ u in 𝓝 s, γ (circleParam u) =
          toComplex (fsTeardropX ((1 - r (y + (u - s))) / (1 + r (y + (u - s)))))
            (fsTeardropY ((1 - r (y + (u - s))) / (1 + r (y + (u - s))))) := by
        have hv1_ev : ∀ᶠ u in 𝓝 s, circleParam u ≠ 1 :=
          (smoothAt_circleParam s).continuousAt.eventually (isOpen_ne.mem_nhds hv1)
        have hge_ev : ∀ᶠ u in 𝓝 s, t ≤ |argumentLift (-1 / 2) (circleParam u)| := by
          by_cases hanti : circleParam s = circleParam (-1 / 2)
          · have hball := Metric.ball_mem_nhds s (show (0 : ℝ) < 1 / 4 by norm_num)
            filter_upwards [hball] with u hu
            rw [Metric.mem_ball, Real.dist_eq] at hu
            have ha : circleParam u = circleParam (1 / 2 + (u - s)) := by
              rw [circleParam_add, show circleParam (1 / 2 : ℝ) = circleParam (-1 / 2 : ℝ) by
                rw [show (1 / 2 : ℝ) = -1 / 2 + (1 : ℝ) by ring, circleParam_add, circleParam_one, mul_one],
                ← hanti, ← circleParam_add, add_sub_cancel]
            have h12 : argumentLift 0 (circleParam u) = 1 / 2 + (u - s) := by
              rw [ha]; exact argumentLift_circleParam ⟨by linarith [(abs_lt.mp hu).1], by linarith [(abs_lt.mp hu).2]⟩
            by_contra hsm; push Not at hsm
            by_cases hwx : 0 ≤ argumentLift (-1 / 2) (circleParam u)
            · by_cases hwz : argumentLift (-1 / 2) (circleParam u) = 0
              · have := l4WI_argLift_zero_of_negHalf_pos hwz; exfalso
                have hc1 : circleParam u = circleParam 0 := by
                  rw [← circleParam_argumentLift (-1 / 2) (circleParam u), hwz]
                rw [hc1, argumentLift_circleParam (by norm_num : (0 : ℝ) ∈ Ico 0 (0 + 1))] at h12
                linarith [(abs_lt.mp hu).1]
              · have h0 := l4WI_argLift_zero_of_negHalf_pos rfl
                  (lt_of_le_of_ne hwx (Ne.symm hwz)) (by rw [abs_of_nonneg hwx] at hsm; linarith)
                rw [abs_of_nonneg hwx] at hsm; linarith [(abs_lt.mp hu).1]
            · push Not at hwx
              have h0 := l4WI_argLift_zero_of_negHalf_neg rfl (harg_bounds _).1 hwx
              rw [abs_of_neg hwx] at hsm; linarith [(abs_lt.mp hu).2]
          · exact ((continuous_abs.continuousAt.comp ((smoothAt_argumentLift hanti).continuousAt.comp
              (smoothAt_circleParam s).continuousAt)).eventually (isOpen_Ioi.mem_nhds hle)).mono
              fun _ h => h.le
        have hball := Metric.ball_mem_nhds s (show (0 : ℝ) < min y (1 - y) by exact lt_min hy.1 (by linarith [hy.2]))
        filter_upwards [hv1_ev, hge_ev, hball] with u hu1 huge hub
        rw [Metric.mem_ball, Real.dist_eq] at hub
        have hya : argumentLift 0 (circleParam u) = y + (u - s) := by
          have hcp : circleParam u = circleParam (y + (u - s)) := by
            rw [circleParam_add, show circleParam y = circleParam s from circleParam_argumentLift _ _,
              ← circleParam_add, add_sub_cancel]
          rw [hcp]
          exact argumentLift_circleParam
            ⟨by linarith [(abs_lt.mp hub).1, min_le_left y (1 - y)],
             by linarith [(abs_lt.mp hub).2, min_le_right y (1 - y)]⟩
        rw [hagree_ext _ hu1 huge]; unfold l4WI_extCurve; rw [hya]
      have hinc := (hr_inc y hy).1
      have hrp : 0 < r y := (hr_inc y hy).2
      have hr'p : 0 < deriv r y := l4WI_deriv_pos_of_increasingAt hinc
      have hr_d : HasDerivAt r (deriv r y) y := (hinc.smoothAt.contDiffAt.differentiableAt (by simp)).hasDerivAt
      set b := (1 - r y) / (1 + r y)
      set b' := -2 * deriv r y / (1 + r y) ^ 2
      have h1r : 1 + r y ≠ 0 := by linarith
      have hb_d : HasDerivAt (fun w => (1 - r w) / (1 + r w)) b' y :=
        (((hasDerivAt_const y (1 : ℝ)).fun_sub hr_d).div
          ((hasDerivAt_const y (1 : ℝ)).fun_add hr_d) h1r).congr_deriv (by dsimp only [b']; ring)
      have hsh : HasDerivAt (fun u : ℝ => y + (u - s)) 1 s := by
        simpa using ((hasDerivAt_id' s).sub_const s).const_add y
      have hsh0 : y + (s - s) = y := by ring
      have hX_s : HasDerivAt (fun u => (γ (circleParam u) - (3 / 4 : ℂ)).re)
          ((-2 * b / (b ^ 2 + 1) ^ 2) * b') s := by
        have h1 := (hasDerivAt_fsTeardropX b).comp y hb_d
        have h2 := (hsh0.symm ▸ h1).comp s hsh
        refine ((h2.sub_const (3 / 4 : ℝ)).congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with u hu; simp [hu, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num]
      have hY_s : HasDerivAt (fun u => (γ (circleParam u) - (3 / 4 : ℂ)).im)
          (((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) * b') s := by
        have h1 := (hasDerivAt_fsTeardropY b).comp y hb_d
        have h2 := (hsh0.symm ▸ h1).comp s hsh
        refine (h2.congr_deriv (mul_one _)).congr_of_eventuallyEq ?_
        filter_upwards [hnh] with u hu; simp [hu, show ((3 / 4 : ℂ)).im = 0 by norm_num]
      have hγs : γ (circleParam s) = toComplex (fsTeardropX b) (fsTeardropY b) := by
        simpa [hsh0] using hnh.self_of_nhds
      unfold l4WI_windingDeriv
      rw [hX_s.deriv, hY_s.deriv, Complex.sub_re, Complex.sub_im, hγs, toComplex_re, toComplex_im,
        show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num, show ((3 / 4 : ℂ)).im = 0 by norm_num, sub_zero]
      have hfac : (fsTeardropX b - 3 / 4) * (((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) * b') -
          fsTeardropY b * ((-2 * b / (b ^ 2 + 1) ^ 2) * b') =
          b' * ((fsTeardropX b - 3 / 4) * ((b ^ 4 + 4 * b ^ 2 - 1) / (b ^ 2 + 1) ^ 2) -
            fsTeardropY b * (-2 * b / (b ^ 2 + 1) ^ 2)) := by ring
      rw [hfac]
      exact mul_pos_of_neg_of_neg (div_neg_of_neg_of_pos (by linarith) (by positivity))
        (fsTeardrop_starShaped_neg b)
  -- Unique crossing `radialDirection (γ v - 3/4) = 1` at the unique `y₀ ∈ (t, 1 - t)` with `r y₀ = 1`!
  have hr_mono : StrictMonoOn r (Ioo (0 : ℝ) 1) :=
    strictMonoOn_of_deriv_pos (convex_Ioo 0 1)
      (fun x hx => (hr_inc x hx).1.smoothAt.continuousAt.continuousWithinAt)
      (fun x hx => l4WI_deriv_pos_of_increasingAt (hr_inc x (interior_subset hx)).1)
  have hrt : r t = t := hr0 t (by rw [abs_of_pos ht0]; linarith)
  have hr1t : r (1 - t) = t⁻¹ := by
    simpa [show 1 - (1 - t) = t by ring] using
      hr1 (1 - t) (by rw [show 1 - t - 1 = -t by ring, abs_neg, abs_of_pos ht0]; linarith)
  have ht_inv_gt : (1 : ℝ) < t⁻¹ := (one_lt_inv₀ ht0).mpr (by linarith)
  have hsub_Ioo : Icc t (1 - t) ⊆ Ioo (0 : ℝ) 1 := fun x hx => ⟨by linarith [hx.1], by linarith [hx.2]⟩
  obtain ⟨y₀, hy₀_cc, hry₀⟩ := intermediate_value_Icc (show t ≤ 1 - t by linarith)
    (fun x hx => (hr_inc x (hsub_Ioo hx)).1.smoothAt.continuousAt.continuousWithinAt)
    ⟨by rw [hrt]; linarith, by rw [hr1t]; linarith⟩
  have hy₀_oo : y₀ ∈ Ioo t (1 - t) :=
    ⟨lt_of_le_of_ne hy₀_cc.1 fun h => by rw [← h, hrt] at hry₀; linarith,
     lt_of_le_of_ne hy₀_cc.2 fun h => by rw [h, hr1t] at hry₀; linarith⟩
  set v₀ : unitCircle := circleParam y₀
  have hv₀_ne1 : v₀ ≠ 1 := fun h => by
    rw [← circleParam_zero] at h
    have := (circleParam_eq_of_close (by rw [sub_zero, abs_of_pos (by linarith [hy₀_oo.1])]; linarith [hy₀_oo.2])).mp h
    linarith [hy₀_oo.1]
  have hv₀_arg0 : argumentLift 0 v₀ = y₀ :=
    argumentLift_circleParam ⟨by linarith [hy₀_oo.1], by linarith [hy₀_oo.2]⟩
  have hv₀_ge : t ≤ |argumentLift (-1 / 2) v₀| := by
    by_cases hyh : y₀ < 1 / 2
    · have ha : argumentLift (-1 / 2) v₀ = y₀ := argumentLift_circleParam ⟨by linarith [hy₀_oo.1], hyh⟩
      rw [ha, abs_of_pos (by linarith [hy₀_oo.1])]; exact hy₀_oo.1.le
    · push Not at hyh
      have ha : argumentLift (-1 / 2) v₀ = y₀ - 1 := by
        have hcp : v₀ = circleParam (y₀ - 1) := by
          dsimp only [v₀]; rw [show y₀ = (y₀ - 1) + (1 : ℝ) by ring, circleParam_add, circleParam_one, mul_one]
        rw [hcp]; exact argumentLift_circleParam ⟨by linarith, by linarith [hy₀_oo.2]⟩
      rw [ha, abs_of_neg (by linarith [hy₀_oo.2])]; linarith [hy₀_oo.2]
  have hv₀_val : γ v₀ = 1 := by
    rw [hagree_ext v₀ hv₀_ne1 hv₀_ge]; unfold l4WI_extCurve
    rw [hv₀_arg0, hry₀, sub_self, zero_div]; apply Complex.ext <;> simp [fsTeardropX, fsTeardropY]
  have hv₀_rad : radialDirection (γ v₀ - (3 / 4 : ℂ)) = 1 := by
    rw [hv₀_val, show (1 : ℂ) - 3 / 4 = ((1 / 4 : ℝ) : ℂ) • (1 : unitCircle).val by
      simp [Complex.real_smul]; norm_num,
      show ((1 / 4 : ℝ) : ℂ) • (1 : unitCircle).val = (1 / 4 : ℝ) • (1 : unitCircle).val by
        simp [Complex.real_smul],
      radialDirection_smul (by norm_num : (0 : ℝ) < 1 / 4) _, radialDirection_at]
  have hv₀_uniq : ∀ v : unitCircle, radialDirection (γ v - (3 / 4 : ℂ)) = 1 → v = v₀ := fun v hv => by
    have hne : γ v - (3 / 4 : ℂ) ≠ 0 := norm_pos_iff.mp (by linarith [(hγ_closed_and_rad v).1])
    have hsc := scale_radialDirection (γ v - (3 / 4 : ℂ))
    rw [hv] at hsc
    have hre_pos : 0 < (γ v - (3 / 4 : ℂ)).re := by
      rw [← hsc]; simp [Complex.real_smul, norm_pos_iff.mpr hne]
    have him_zero : (γ v - (3 / 4 : ℂ)).im = 0 := by
      rw [← hsc]; simp [Complex.real_smul]
    have hre_gt : 3 / 4 < (γ v).re := by
      rw [Complex.sub_re, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num] at hre_pos; linarith
    have him_z : (γ v).im = 0 := by
      rw [Complex.sub_im, show ((3 / 4 : ℂ)).im = 0 by norm_num, sub_zero] at him_zero; exact him_zero
    have hgt : t < |argumentLift (-1 / 2) v| := by
      by_contra hle; push Not at hle
      have heq : γ v = l4WI_neckCurve t (argumentLift (-1 / 2) v) := ite_eq_left (by linarith)
      rw [heq] at hre_gt
      linarith [(l4WI_neckCurve_mem_closedTeardrop ht0 ht16 hle).2.1]
    have hv1 : v ≠ 1 := fun h => by
      subst h
      have h0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
        rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
      rw [h0, abs_zero] at hgt; linarith
    rw [hagree_ext v hv1 hgt.le] at him_z
    set y := argumentLift 0 v
    have hy : y ∈ Ioo (0 : ℝ) 1 := harg0_Ioo hv1
    have hrp : 0 < r y := (hr_inc y hy).2
    set b := (1 - r y) / (1 + r y)
    have hb_abs : |b| < 1 := abs_lt.mpr
      ⟨by dsimp only [b]; rw [lt_div_iff₀ (by linarith)]; linarith,
       by dsimp only [b]; rw [div_lt_iff₀ (by linarith)]; linarith⟩
    have hby : fsTeardropY b = 0 := by simpa [l4WI_extCurve, b, y] using him_z
    unfold fsTeardropY at hby
    have hmul0 : b * (b ^ 2 - 1) = 0 := (div_eq_zero_iff.mp hby).resolve_right (by positivity)
    have hb0 : b = 0 := (mul_eq_zero.mp hmul0).resolve_right (by
      have := abs_lt.mp hb_abs; nlinarith)
    have hry : r y = 1 := by
      have := (div_eq_zero_iff.mp hb0).resolve_right (by linarith); linarith
    have hy_eq : y = y₀ := hr_mono.injOn hy (hsub_Ioo hy₀_cc) (hry.trans hry₀.symm)
    rw [← circleParam_argumentLift 0 v]; exact congrArg circleParam hy_eq
  exact ⟨hγ_sm, fun v => (hγ_closed_and_rad v).1, hγ_star, ⟨v₀, hv₀_rad, hv₀_uniq⟩,
    fun v => (hγ_closed_and_rad v).2, hagree_ext, hagree_neck⟩

end RoundedTeardropCurve

/-! ## Section 3 — Unconditional Resolved-Kink Embedded Framed Teardrop Outlet Disk -/

section ResolvedKinkOutletDisk

/-- Helper: for `u = -1`, `l4WI_convexCylinder t (-1, s)` maps into `{Re z₂ < 1/2}`. -/
private lemma l4WI_convexCylinder_neg_x_lt_half {t s : ℝ} (ht0 : 0 < t)
    (hα : |-(l4BodyPush_convexAbs t s + s) / 2| ≤ 1 / 4)
    (hβ : |-(l4BodyPush_convexAbs t s - s) / 2| ≤ 1 / 4) :
    fsBridgeX (-(l4BodyPush_convexAbs t s + s) / 2) (-(l4BodyPush_convexAbs t s - s) / 2) < 1 / 2 := by
  have hc0 := l4BodyPush_c0_bounds
  have hpos : 0 < l4BodyPush_convexAbs t s :=
    lt_of_lt_of_le (mul_pos hc0.1 ht0) (l4BodyPush_convexAbs_ge_abs ht0 s).2
  set α := -(l4BodyPush_convexAbs t s + s) / 2
  set β := -(l4BodyPush_convexAbs t s - s) / 2
  have hsum : α + β < 0 := by dsimp only [α, β]; linarith
  have h1αβ : 0 < 1 + α * β := by
    have := abs_le.mp hα; have := abs_le.mp hβ; nlinarith
  have hd1 : 0 < 1 + α ^ 2 := by positivity
  have hd2 : 0 < 1 + β ^ 2 := by positivity
  have hid : α / (1 + α ^ 2) + β / (1 + β ^ 2) =
      (α + β) * (1 + α * β) / ((1 + α ^ 2) * (1 + β ^ 2)) := by
    field_simp [hd1.ne', hd2.ne']; ring
  unfold fsBridgeX; rw [add_assoc, hid]
  linarith [div_neg_of_neg_of_pos (mul_neg_of_neg_of_pos hsum h1αβ) (mul_pos hd1 hd2)]

/-- **Unconditional Resolved-Kink Teardrop `.second` Outlet Disk Theorem
(`l4WI_exists_resolvedKink_teardropOutletDisk`)**:
For BOTH kink signs `σ : Bool` (`true` and `false`), constructs:
- AGY #17's teardrop-aligned `SlitCompactification` `l` with radial blowup profile `r`,
- a neck smoothing scale `t ∈ (0, 1/16)` inside the injectivity ball `ball 0 r_inj` of
  `fsKinkSymChart σ`,
- a smooth planar diffeomorphism `d_pl : ℂ → ℂ` on `closedUnitDisk` with core embedding
  `d₂ = l4WI_flatTeardropCore d_pl` into `fsKinkTeardropPlane` and flat orthogonal framed
  thickening `w₂ = l4WI_flatTeardropThickening d_pl` (`HasNullFrameLoop w₂`),
such that:
1. **Exact boundary on the rounded neck**: for all `|s| ≤ t`,
   `d₂ (circleParam s) = fsKinkSymChart σ (l4WI_convexCylinder t (1, s))`,
2. **Exact boundary on the outer kink slit**: for all `v ≠ 1` with `t ≤ |argumentLift (-1/2) v|`,
   `d₂ v = OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v))`,
3. **Strict interior containment**: `d₂ '' ball 0 1 ⊆ fsKinkTeardropInt`,
4. **3-way simultaneous disjointness** of `d₂ '' ball 0 1` from:
   - `range (OAIBridge.kinkCoreRaw σ)` (the ENTIRE outer 1-kink immersion!),
   - `fsKinkSymChart σ '' (l4WI_convexCap t '' closedUnitDisk)` (the ENTIRE `.first` thimble cap!),
   - `fsKinkSymChart σ '' (l4WI_convexCylinder t '' closedStrip (2 * t))` (the ENTIRE resolution cylinder!). -/
theorem l4WI_exists_resolvedKink_teardropOutletDisk (σ : Bool) :
    ∃ (l : SlitCompactification) (r : ℝ → ℝ) (t r_inj : ℝ) (d_pl : ℂ → ℂ),
      let d₂ := l4WI_flatTeardropCore d_pl
      let w₂ := l4WI_flatTeardropThickening d_pl
      0 < t ∧ t < 1 / 16 ∧ 4 * t < r_inj ∧
      InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r_inj) ∧
      DiffeoOn d_pl closedUnitDisk ∧
      EmbeddingOn d₂ closedUnitDisk ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ d₂ z) ∧
      HasNullFrameLoop w₂ ∧
      (∀ s : ℝ, |s| ≤ t → d₂ (circleParam s).val = fsKinkSymChart σ (l4WI_convexCylinder t (1, s))) ∧
      (∀ v : unitCircle, v ≠ 1 → t ≤ |argumentLift (-1 / 2) v| →
        d₂ v.val = OAIBridge.kinkCoreRaw σ (3 * l.chart (1, v))) ∧
      (d₂ '' ball (0 : ℂ) 1 ⊆ fsKinkTeardropInt) ∧
      Disjoint (d₂ '' ball (0 : ℂ) 1) (range (OAIBridge.kinkCoreRaw σ)) ∧
      Disjoint (d₂ '' ball (0 : ℂ) 1) (fsKinkSymChart σ '' (l4WI_convexCap t '' closedUnitDisk)) ∧
      Disjoint (d₂ '' ball (0 : ℂ) 1)
        (fsKinkSymChart σ '' (l4WI_convexCylinder t '' closedStrip (2 * t))) := by
  obtain ⟨l, r, hr_inc, hr0_ev, hr1_ev, _, _, hl_chart, _⟩ := fs_exists_teardropSlit
  obtain ⟨δ₀, hδ₀, hr0'⟩ := Metric.eventually_nhds_iff.mp hr0_ev
  obtain ⟨δ₁, hδ₁, hr1'⟩ := Metric.eventually_nhds_iff.mp hr1_ev
  have hr0 : ∀ x, |x| < δ₀ → r x = x := fun x hx => hr0' (by rwa [Real.dist_eq, sub_zero])
  have hr1 : ∀ x, |x - 1| < δ₁ → r x = (1 - x)⁻¹ := fun x hx => hr1' (by rwa [Real.dist_eq])
  obtain ⟨χ_inv, hχ_inv⟩ := (localDiffeoAt_fsKinkSymChart σ).inverseGerms
  obtain ⟨r_inj, hr_inj, hχ_left⟩ := Metric.eventually_nhds_iff.mp hχ_inv.leftInverseNear
  have hInj : InjOn (fsKinkSymChart σ) (ball (0 : complexTwoSpace) r_inj) := fun p hp q hq heq => by
    have h1 : χ_inv (fsKinkSymChart σ p) = p := hχ_left hp
    have h2 : χ_inv (fsKinkSymChart σ q) = q := hχ_left hq
    rw [← h1, ← h2, heq]
  set t : ℝ := min (min (1 / 32) (r_inj / 8)) (min (δ₀ / 4) (δ₁ / 4))
  have ht0 : 0 < t := by positivity
  have ht16 : t < 1 / 16 := lt_of_le_of_lt (le_trans (min_le_left _ _) (min_le_left _ _)) (by norm_num)
  have htr : 4 * t < r_inj := by
    have : t ≤ r_inj / 8 := le_trans (min_le_left _ _) (min_le_right _ _); linarith
  have htδ₀ : 2 * t < δ₀ := by
    have : t ≤ δ₀ / 4 := le_trans (min_le_right _ _) (min_le_left _ _); linarith
  have htδ₁ : 2 * t < δ₁ := by
    have : t ≤ δ₁ / 4 := le_trans (min_le_right _ _) (min_le_right _ _); linarith
  set γ := l4WI_roundedTeardropCurve r t
  obtain ⟨hγ_sm, hγ_rad, hγ_star, ⟨v₀, hv₀, huniq⟩, hγ_cl, hγ_ext, hγ_neck⟩ :=
    l4WI_roundedTeardropCurve_props hr_inc hδ₀ hr0 hδ₁ hr1 ht0 ht16.le htδ₀ htδ₁
  have hγ_ne : ∀ v, γ v - (3 / 4 : ℂ) ≠ 0 := fun v => norm_pos_iff.mp (by linarith [hγ_rad v])
  obtain ⟨θ_inv, _, _, hθ_l, _, _, _, _, _⟩ :=
    l4WI_starCurve_angleLift (fun v => γ v - (3 / 4 : ℂ))
      (fun v => (hγ_sm v).thenComp (SmoothAt.of_contDiff (contDiff_id.sub contDiff_const)))
      hγ_ne hγ_star v₀ hv₀ huniq
  have hθ_inj : Injective (fun v : unitCircle => radialDirection (γ v - (3 / 4 : ℂ))) :=
    fun v₁ v₂ h => by rw [← hθ_l v₁, ← hθ_l v₂, h]
  obtain ⟨d_pl, hd_dif, hd2_emb, hw2_th, hw2_null, hd_bdy, _, hd_int, _⟩ :=
    l4WI_teardropPlane_starDisk_exists (3 / 4 : ℂ) γ hγ_sm (by norm_num : (0 : ℝ) < 1 / 10)
      hγ_rad hγ_star v₀ hv₀ huniq
  set d₂ := l4WI_flatTeardropCore d_pl
  set w₂ := l4WI_flatTeardropThickening d_pl
  have hc0 := l4BodyPush_c0_bounds
  have hneck_sym : ∀ s : ℝ, |s| ≤ t →
      l4WI_flatTeardropCore id (l4WI_neckCurve t s) =
        fsKinkSymChart σ (l4WI_convexCylinder t (1, s)) := fun s hs => by
    set ρ := l4BodyPush_convexAbs t s
    set a := (ρ + s) / 2
    set b := (ρ - s) / 2
    have hρ_le : ρ ≤ 2 * t := by nlinarith [l4BodyPush_convexAbs_upperBound ht0 s]
    have ha0 : 0 ≤ a := by dsimp only [a, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s]
    have hb0 : 0 ≤ b := by dsimp only [b, ρ]; linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s]
    have ha_le : |a| ≤ 1 / 4 := by rw [abs_of_nonneg ha0]; linarith [show a + b = ρ by dsimp only [a, b]; ring]
    have hb_le : |b| ≤ 1 / 4 := by rw [abs_of_nonneg hb0]; linarith [show a + b = ρ by dsimp only [a, b]; ring]
    have hcyl : l4WI_convexCylinder t (1, s) =
        (((a + b : ℝ) : ℂ), ((a - b : ℝ) : ℂ)) := by
      unfold l4WI_convexCylinder
      apply Prod.ext <;> simp [Complex.real_smul, a, b, ρ]
      ring
    rw [hcyl, fsKinkSymChart_bridge_formula σ ha_le hb_le]
    simp [l4WI_flatTeardropCore, l4WI_neckCurve, a, b, ρ]
  have hd_sub_int : d₂ '' ball (0 : ℂ) 1 ⊆ fsKinkTeardropInt := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨c, v, hc0', hc1', hdz⟩ := hd_int z hz
    have hcl := hγ_cl v
    have hmem := l4WI_teardropInt_starConvex_combo hcl.1 hcl.2.1 hcl.2.2 hc0' hc1'
    have heq : d₂ z = (toComplex 0 (c * (γ v).im), toComplex (3 / 4 + c * ((γ v).re - 3 / 4)) 0) := by
      dsimp only [d₂, l4WI_flatTeardropCore]; rw [hdz]
      apply Prod.ext <;> apply Complex.ext <;>
        simp [Complex.real_smul, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num,
          show ((3 / 4 : ℂ)).im = 0 by norm_num]
    rwa [heq]
  have hSym : ∀ x y : ℂ, (x, y) ∈ ball (0 : complexTwoSpace) r_inj →
      (starRingEnd ℂ x, starRingEnd ℂ y) ∈ ball (0 : complexTwoSpace) r_inj := fun x y hxy => by
    rw [mem_ball_zero_iff] at hxy ⊢
    change max ‖starRingEnd ℂ x‖ ‖starRingEnd ℂ y‖ < r_inj
    simpa [Complex.norm_conj] using hxy
  refine ⟨l, r, t, r_inj, d_pl, ht0, ht16, htr, hInj, hd_dif, hd2_emb, hw2_th, hw2_null,
    ?_, ?_, hd_sub_int, (fs_kinkTeardropInt_disjoint_core σ).mono_left hd_sub_int, ?_, ?_⟩
  · intro s hs
    change l4WI_flatTeardropCore d_pl (circleParam s).val = _
    rw [show l4WI_flatTeardropCore d_pl (circleParam s).val =
      l4WI_flatTeardropCore id (d_pl (circleParam s).val) from rfl,
      hd_bdy, hγ_neck s hs, hneck_sym s hs]
  · intro v hv1 hge
    have h3 : 3 * l.chart (1, v) =
        toComplex 0 ((1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))) := by
      rw [hl_chart v hv1]
      apply Complex.ext <;> simp [show (3 : ℝ) ≠ 0 by norm_num]; ring
    have hrp : 0 < r (argumentLift 0 v) := (hr_inc _ (by
      have hv' : v ≠ circleParam 0 := by simpa using hv1
      simpa using argumentLift_gt hv')).2
    set b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
    have hb2 : b ^ 2 ≤ 4 := by
      have h1 : |b| < 1 := abs_lt.mpr
        ⟨by dsimp only [b]; rw [lt_div_iff₀ (by linarith)]; linarith,
         by dsimp only [b]; rw [div_lt_iff₀ (by linarith)]; linarith⟩
      nlinarith [(abs_lt.mp h1).1, (abs_lt.mp h1).2]
    rw [h3, fsTeardrop_eq_kinkCoreRaw σ hb2]
    dsimp only [d₂, l4WI_flatTeardropCore]; rw [hd_bdy, hγ_ext v hv1 hge]
    simp [l4WI_extCurve, b]
  · -- Disjointness from `fsKinkSymChart σ '' (l4WI_convexCap t '' closedUnitDisk)`
    rw [disjoint_left]
    rintro p hp_d ⟨_, ⟨w, hw, rfl⟩, rfl⟩
    have hp_int : fsKinkSymChart σ (l4WI_convexCap t w) ∈ fsKinkTeardropInt := hd_sub_int hp_d
    obtain ⟨z, hz, hdz_eq⟩ := hp_d
    obtain ⟨c, v, hc_nn, hc_lt, hdz⟩ := hd_int z hz
    have hct_pos : 0 < l4BodyPush_c0 * t := mul_pos hc0.1 ht0
    have hct_lt : l4BodyPush_c0 * t < t := by nlinarith
    have hmem_ball : l4WI_convexCap t w ∈ ball (0 : complexTwoSpace) r_inj := by
      rw [mem_ball_zero_iff]
      exact (norm_capParam_le hct_pos hw).trans_lt (by linarith)
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hmem_ball).mp hp_int.1
    have hwim : w.im = 0 := by
      have h1 : ((l4BodyPush_c0 * t) • w).im = 0 := hreal.1
      simp [Complex.real_smul] at h1; exact h1.resolve_left hct_pos.ne'
    have hw_eq : w = (w.re : ℂ) := Complex.ext rfl (by simp [hwim])
    have hw_abs : |w.re| ≤ 1 := (Complex.abs_re_le_norm w).trans (mem_closedUnitDisk_iff.mp hw)
    have hcap_eq : l4WI_convexCap t w =
        (((l4BodyPush_c0 * t * w.re / 2 + l4BodyPush_c0 * t * w.re / 2 : ℝ) : ℂ),
         ((l4BodyPush_c0 * t * w.re / 2 - l4BodyPush_c0 * t * w.re / 2 : ℝ) : ℂ)) := by
      unfold l4WI_convexCap capParam; rw [hw_eq]
      apply Prod.ext <;> simp [Complex.real_smul]
    have hctw_le : |l4BodyPush_c0 * t * w.re / 2| ≤ 1 / 4 := by
      rw [abs_div, abs_mul, abs_of_pos hct_pos, abs_of_pos (by norm_num : (0 : ℝ) < 2)]; nlinarith
    have hval := hcap_eq ▸ fsKinkSymChart_bridge_formula σ hctw_le hctw_le
    have hy0 : (d_pl z).im = 0 := by
      have h := congrArg (fun q : complexTwoSpace => q.1.im) hdz_eq
      simp only [d₂, l4WI_flatTeardropCore, toComplex_im] at h
      rw [h, hval, toComplex_im]; unfold fsBridgeY; ring
    have hx_le : (d_pl z).re ≤ fsBridgeX (l4BodyPush_c0 * t / 2) (l4BodyPush_c0 * t / 2) := by
      have h := congrArg (fun q : complexTwoSpace => q.2.re) hdz_eq
      simp only [d₂, l4WI_flatTeardropCore, toComplex_re] at h
      rw [h, hval, toComplex_re]
      rcases (abs_le.mp hw_abs).2.eq_or_lt with hw1 | hwlt
      · rw [hw1, mul_one]
      · exact (fsCapParam_real_x_lt_bridge hct_pos (by linarith) (abs_le.mp hw_abs).1 hwlt).le
    have hx0_lt : fsBridgeX (l4BodyPush_c0 * t / 2) (l4BodyPush_c0 * t / 2) ≤ 5 / 8 := by
      have := (l4WI_neckCurve_mem_closedTeardrop ht0 ht16.le (s := 0) (by simp [ht0.le])).2.1
      simpa [l4WI_neckCurve, l4BodyPush_convexAbs_zero] using this
    have hre_dz : (d_pl z).re = 3 / 4 + c * ((γ v).re - 3 / 4) := by
      rw [hdz]; simp [Complex.real_smul, show ((3 / 4 : ℂ)).re = 3 / 4 by norm_num]
    have him_dz : (d_pl z).im = c * (γ v).im := by
      rw [hdz]; simp [Complex.real_smul, show ((3 / 4 : ℂ)).im = 0 by norm_num]
    have hc_pos : 0 < c := by
      by_contra h0; have hcz : c = 0 := le_antisymm (not_lt.mp h0) hc_nn
      rw [hcz, zero_mul, add_zero] at hre_dz; linarith
    have hγv_im : (γ v).im = 0 := (mul_eq_zero.mp (him_dz.symm.trans hy0)).resolve_left hc_pos.ne'
    have hγv_re : (γ v).re < 3 / 4 := by nlinarith
    have hv_neck : |argumentLift (-1 / 2) v| ≤ t := by
      by_contra hgt; push Not at hgt
      have hv1 : v ≠ 1 := fun h => by
        subst h
        have h0 : argumentLift (-1 / 2) (1 : unitCircle) = 0 := by
          rw [← circleParam_zero]; exact argumentLift_circleParam (by norm_num)
        rw [h0, abs_zero] at hgt; linarith
      rw [hagree_ext v hv1 hgt.le] at hγv_im hγv_re
      set b := (1 - r (argumentLift 0 v)) / (1 + r (argumentLift 0 v))
      have hrp : 0 < r (argumentLift 0 v) := (hr_inc _ (by
        have hv' : v ≠ circleParam 0 := by simpa using hv1
        simpa using argumentLift_gt hv')).2
      have hb_abs : |b| < 1 := abs_lt.mpr
        ⟨by dsimp only [b]; rw [lt_div_iff₀ (by linarith)]; linarith,
         by dsimp only [b]; rw [div_lt_iff₀ (by linarith)]; linarith⟩
      have hby : fsTeardropY b = 0 := by simpa [l4WI_extCurve, b] using hγv_im
      unfold fsTeardropY at hby
      have hb0 : b = 0 := (mul_eq_zero.mp ((div_eq_zero_iff.mp hby).resolve_right (by positivity))).resolve_right
        (by have := abs_lt.mp hb_abs; nlinarith)
      have : (l4WI_extCurve r v).re = 1 := by simp [l4WI_extCurve, b, hb0, fsTeardropX]
      linarith
    set s := argumentLift (-1 / 2) v
    have hγv_eq : γ v = l4WI_neckCurve t s := by
      rw [← circleParam_argumentLift (-1 / 2) v]; exact hγ_neck s hv_neck
    have hψ_eq : l4WI_psi ((l4BodyPush_convexAbs t s - s) / 2) =
        l4WI_psi ((l4BodyPush_convexAbs t s + s) / 2) := by
      rw [hγv_eq] at hγv_im
      have : fsBridgeY ((l4BodyPush_convexAbs t s + s) / 2) ((l4BodyPush_convexAbs t s - s) / 2) = 0 := by
        simpa [l4WI_neckCurve] using hγv_im
      unfold fsBridgeY at this; unfold l4WI_psi; linarith
    have hρ_le : l4BodyPush_convexAbs t s ≤ 2 * t := by
      nlinarith [l4BodyPush_convexAbs_upperBound ht0 s]
    have ha_mem : (l4BodyPush_convexAbs t s + s) / 2 ∈ Icc (0 : ℝ) (3 / 32) :=
      ⟨by linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, neg_le_abs s],
       by linarith [(abs_le.mp hv_neck).2]⟩
    have hb_mem : (l4BodyPush_convexAbs t s - s) / 2 ∈ Icc (0 : ℝ) (3 / 32) :=
      ⟨by linarith [(l4BodyPush_convexAbs_ge_abs ht0 s).1, le_abs_self s],
       by linarith [(abs_le.mp hv_neck).1]⟩
    have hs0 : s = 0 := by
      have := l4WI_psi_strictMonoOn.injOn hb_mem ha_mem hψ_eq; linarith
    have hγv_re0 : (γ v).re = fsBridgeX (l4BodyPush_c0 * t / 2) (l4BodyPush_c0 * t / 2) := by
      rw [hγv_eq, hs0]; simp [l4WI_neckCurve, l4BodyPush_convexAbs_zero]
    rw [hγv_re0] at hre_dz; nlinarith
  · -- Disjointness from `fsKinkSymChart σ '' (l4WI_convexCylinder t '' closedStrip (2 * t))`
    rw [disjoint_left]
    rintro p hp_d ⟨_, ⟨⟨u, s⟩, hs, rfl⟩, rfl⟩
    change |s| ≤ 2 * t at hs
    have hp_int : fsKinkSymChart σ (l4WI_convexCylinder t (u, s)) ∈ fsKinkTeardropInt := hd_sub_int hp_d
    have hρ_pos : 0 < l4BodyPush_convexAbs t s :=
      lt_of_lt_of_le (mul_pos hc0.1 ht0) (l4BodyPush_convexAbs_ge_abs ht0 s).2
    have hρ_le : l4BodyPush_convexAbs t s ≤ 3 * t := by
      nlinarith [l4BodyPush_convexAbs_upperBound ht0 s]
    have hmem_ball : l4WI_convexCylinder t (u, s) ∈ ball (0 : complexTwoSpace) r_inj := by
      rw [mem_ball_zero_iff]
      change max ‖l4BodyPush_convexAbs t s • u.val‖ ‖(s : ℂ)‖ < r_inj
      rw [norm_smul, Real.norm_of_nonneg hρ_pos.le, u.unit, mul_one, Complex.norm_real, Real.norm_eq_abs]
      exact max_lt (by linarith) (by linarith)
    have hreal := (fsKinkSymChart_mem_plane_iff hInj hSym hmem_ball).mp hp_int.1
    have huim : u.val.im = 0 := by
      have h1 : (l4BodyPush_convexAbs t s • u.val).im = 0 := hreal.1
      simp [Complex.real_smul] at h1; exact h1.resolve_left hρ_pos.ne'
    have hure_sq : u.val.re ^ 2 = 1 := by
      have h := Complex.normSq_apply u.val
      rw [Complex.normSq_eq_norm_sq, u.unit, huim] at h; nlinarith
    rcases sq_eq_one_iff.mp hure_sq with hu1 | hum1
    · have hu_eq : u = 1 := Subtype.ext (Complex.ext hu1 huim)
      subst hu_eq
      by_cases hst : |s| ≤ t
      · obtain ⟨z, hz, hdz_eq⟩ := hp_d
        obtain ⟨c, v, hc_nn, hc_lt, hdz⟩ := hd_int z hz
        have hcyl_eq := (hneck_sym s hst).symm
        rw [hcyl_eq] at hdz_eq
        have hpl_eq : d_pl z = γ (circleParam s) := by
          rw [hγ_neck s hst]
          exact Complex.ext
            (by simpa [d₂, l4WI_flatTeardropCore] using congrArg (fun q : complexTwoSpace => q.2.re) hdz_eq)
            (by simpa [d₂, l4WI_flatTeardropCore] using congrArg (fun q : complexTwoSpace => q.1.im) hdz_eq)
        have hsc_eq : c • (γ v - (3 / 4 : ℂ)) = γ (circleParam s) - (3 / 4 : ℂ) := by
          rw [← hdz, hpl_eq]; ring
        have hc_pos : 0 < c := by
          by_contra h0; have hcz : c = 0 := le_antisymm (not_lt.mp h0) hc_nn
          rw [hcz, zero_smul] at hsc_eq; exact hγ_ne (circleParam s) hsc_eq.symm
        have hv_eq : v = circleParam s := hθ_inj (by
          rw [← hsc_eq, radialDirection_smul hc_pos _])
        subst hv_eq
        have hc_one : c = 1 := by
          have := sub_eq_zero.mpr hsc_eq
          rw [show c • (γ v - 3 / 4) - (γ v - 3 / 4) = (c - 1) • (γ v - 3 / 4) by
            rw [sub_smul, one_smul]] at this
          linarith [(smul_eq_zero.mp this).resolve_right (hγ_ne v)]
        linarith
      · push Not at hst
        have hcone : l4WI_convexCylinder t (1, s) = resolutionCylinder 0 (1, s) := by
          unfold l4WI_convexCylinder resolutionCylinder
          rw [l4BodyPush_convexAbs_agreesOutside ht0 hst.le]
          simp [smoothedAbs_zero]
        rw [hcone] at hp_int
        rcases le_or_gt 0 s with hs0 | hs0
        · rw [fsKinkSymChart_cone_pos σ 1 hs0] at hp_int
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int (mem_range_self _)
        · rw [fsKinkSymChart_cone_neg σ 1 hs0.le] at hp_int
          exact disjoint_left.mp (fs_kinkTeardropInt_disjoint_core σ) hp_int (mem_range_self _)
    · have hu_eq : u.val = -1 := Complex.ext hum1 (by simpa using huim)
      have hα_abs : |-(l4BodyPush_convexAbs t s + s) / 2| ≤ 1 / 4 := by
        have := abs_le.mp hs; rw [abs_le]; constructor <;> linarith
      have hβ_abs : |-(l4BodyPush_convexAbs t s - s) / 2| ≤ 1 / 4 := by
        have := abs_le.mp hs; rw [abs_le]; constructor <;> linarith
      have hrc_eq : l4WI_convexCylinder t (u, s) =
          (((-(l4BodyPush_convexAbs t s + s) / 2 + -(l4BodyPush_convexAbs t s - s) / 2 : ℝ) : ℂ),
           ((-(l4BodyPush_convexAbs t s + s) / 2 - -(l4BodyPush_convexAbs t s - s) / 2 : ℝ) : ℂ)) := by
        unfold l4WI_convexCylinder; rw [hu_eq]
        apply Prod.ext <;> (simp [Complex.real_smul]; try ring)
      have hval := hrc_eq ▸ fsKinkSymChart_bridge_formula σ hα_abs hβ_abs
      have hlt_half := l4WI_convexCylinder_neg_x_lt_half ht0 hα_abs hβ_abs
      have hgt_half : 1 / 2 < (fsKinkSymChart σ (l4WI_convexCylinder t (u, s))).2.re := hp_int.2.1
      rw [hval, toComplex_re] at hgt_half; linarith

end ResolvedKinkOutletDisk

/-! ## Section 4 — Normal-Frame Nullhomotopy & Multi-Site / Zero-Framed Stage Bridges -/

section NormalFrameAndStageBridge

/-- Along the exterior teardrop (`b² < 4`), the real (`a`) derivative of `OAIBridge.kinkCoreRaw σ`
at `z = i b` projects under `l4WI_teardropPlanePerm.symm` to `(0, 1 + i * s * b / (b² + 1))`:
zero tangential component in `fsKinkTeardropPlane`, and **strictly positive** normal first-column
real entry `1 > 0` identically! -/
theorem l4WI_kink_ext_normal_tangent_pos (σ : Bool) {b : ℝ} (hb : b ^ 2 < 4) :
    let v_tan : complexTwoSpace :=
      ((1 : ℂ), toComplex 0 ((if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1)))
    HasDerivAt (fun a : ℝ => OAIBridge.kinkCoreRaw σ (toComplex a b)) v_tan 0 ∧
    (l4WI_teardropPlanePerm.symm v_tan).1 = 0 ∧
    (l4WI_teardropPlanePerm.symm v_tan).2.re = 1 ∧
    (l4WI_teardropPlanePerm.symm v_tan).2.im = (if σ then (1 : ℝ) else -1) * b / (b ^ 2 + 1) := by
  intro v_tan
  refine ⟨fs_kinkCoreRaw_a_deriv_on_teardrop σ hb, ?_, ?_, ?_⟩
  · apply Complex.ext <;> simp [l4WI_teardropPlanePerm, v_tan]
  · simp [l4WI_teardropPlanePerm, v_tan]
  · simp [l4WI_teardropPlanePerm, v_tan]

/-- **Multi-Site `TowerStage .partiallyCapped` Builder with Teardrop `.second` Outlet Disks
(`l4WI_exists_towerStage_with_posFrame_outletDisks`)**:
Combines AGY #27's `l4BodyPush_exists_towerStage_with_outletDisks` with
`l4BodyPush_nullhomotopic_pos_col1_det`: any multi-site `EmbeddedCaps` admitting embedded `.second`
disks `d₂ p` and joint thickenings `(s, w₂)` whose normal frame transition `M u` has `(M u 1).re > 0`
and `det (M u) > 0` everywhere upgrades unconditionally to a full OAI `TowerStage .partiallyCapped`
with pairwise-disjoint embedded framed `.second` outlet disks `D_o`! -/
theorem l4WI_exists_towerStage_with_posFrame_outletDisks
    {f : modelSphere → complexTwoSpace} {U : Set complexTwoSpace} {C : HandleSites}
    {g : C.ambientSurface → complexTwoSpace}
    {d₁ d₂ : ScaledDisk → ℂ → complexTwoSpace}
    (b : EmbeddedCaps f U g d₁)
    {j : modelSphere × ℂ → complexTwoSpace}
    (hj_thick : ∀ x ∈ complementaryDisk, ThickeningAt j f x)
    (hj_null : HasNullFrameLoop (j ∘ Prod.map splitSphere.stereographic id))
    (hd2_emb : ∀ p ∈ C.sites, EmbeddingOn (d₂ p) closedUnitDisk)
    (hd2_pair : C.sites.PairwiseDisjoint (fun p => d₂ p '' ball (0 : ℂ) 1))
    (hd2_disj_surf : ∀ p ∈ C.sites, Disjoint (d₂ p '' ball (0 : ℂ) 1) (g '' C.surface))
    (hd2_disj_cap : ∀ p ∈ C.sites, ∀ q ∈ C.sites,
      Disjoint (d₂ p '' ball (0 : ℂ) 1) (d₁ q '' closedUnitDisk))
    (hjoint : ∀ p ∈ C.sites, ∃ (s : C.ambientSurface × ℂ → complexTwoSpace) (w₂ : ambientSelfMap),
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .first u)) ∧
      (∀ u : unitCircle, ThickeningAt s g (C.generatingCircle p .second u)) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .first (radialDirection z), (1 - ‖z‖ : ℂ)) = d₁ p z) ∧
      (∀ᶠ z in 𝓝ˢ unitCircleSet,
        s (C.generatingCircle p .second (radialDirection z),
          (TorusFactor.second.signedDistance (1 - ‖z‖) : ℂ)) = d₂ p z) ∧
      (∀ z ∈ closedUnitDisk, ThickeningAt w₂ (d₂ p) z) ∧
      let M : unitCircle → ℂ →L[ℝ] ℂ :=
        fun u => frameTransition (s ∘ C.outletChart p .second 1) w₂ u.val
      Continuous M ∧
      (∀ u, 0 < (M u 1).re) ∧
      (∀ u, 0 < (M u 1).re * (M u Complex.I).im - (M u 1).im * (M u Complex.I).re)) :
    ∃ (st : TowerStage .partiallyCapped) (D_o : st.Outlet → ambientSelfMap),
      st.surface.sites = C ∧
      SameBoundaryGerm st.surface.attachingBoundary.chart
        (j ∘ Prod.map splitSphere.stereographic id) ∧
      st.interiorSupport ⊆ U ∧
      (∀ i, DiffeoOn (D_o i) (zeroSlice closedUnitDisk)) ∧
      (∀ i, SameBoundaryGerm (D_o i) (st.outletCircle i).chart) ∧
      (∀ i, D_o i '' zeroSlice (ball (0 : ℂ) 1) = d₂ i.1.1 '' ball (0 : ℂ) 1) ∧
      (∀ i, Disjoint (D_o i '' zeroSlice (ball (0 : ℂ) 1)) st.support) ∧
      Pairwise (fun i₁ i₂ => Disjoint (D_o i₁ '' zeroSlice (ball (0 : ℂ) 1))
        (D_o i₂ '' zeroSlice (ball (0 : ℂ) 1))) :=
  l4BodyPush_exists_towerStage_with_outletDisks b hj_thick hj_null
    hd2_emb hd2_pair hd2_disj_surf hd2_disj_cap fun p hp => by
      obtain ⟨s, w₂, h1, h2, h3, h4, h5, hMc, hM11, hMdet⟩ := hjoint p hp
      exact ⟨s, w₂, h1, h2, h3, h4, h5, l4BodyPush_nullhomotopic_pos_col1_det hMc hM11 hMdet⟩

/-- **Zero-Framed Stage-Box + Concentric Meridional Dual-Disk Package
(`l4WI_exists_zeroFramed_stageBox_with_dualDisks`)**:
Packages AGY #37's `l4HR_exists_std_partiallyCapped_stage_box_ST g hg` (standard zero-framed
`.partiallyCapped` OAI stage box with built-in pairwise-disjoint embedded `.second` outlet disks
`D o`) together with Module 1's `l4WI_exists_concentric_zeroFramedDualDisks` (`N` concentrically
pairwise-disjoint embedded meridional dual 2-disks for the `e = 0` model `l4HR_zeroFramedSphere`,
contrasting with the `ℤ Wr ℤ` obstruction `l4WI_wreath_kink_obstruction` when `e ≠ 0`). -/
theorem l4WI_exists_zeroFramed_stageBox_with_dualDisks
    (g : ℕ) (hg : 1 ≤ g) (N : ℕ) {δ_lo δ_hi : ℝ}
    (hlo : 0 < δ_lo) (hlh : δ_lo < δ_hi) (hhi : δ_hi < 1 / 2) :
    Nonempty (StdPartiallyCappedStageBox_ST g hg) ∧
    (∃ (δ : Fin N → ℝ) (R : ℝ),
      0 < R ∧
      (∀ i, δ_lo < δ i ∧ δ i < δ_hi) ∧
      (∀ i, ContDiff ℝ ∞ (l4WI_zeroFramedMeridianDisk (δ i) R)) ∧
      (∀ i, Injective (l4WI_zeroFramedMeridianDisk (δ i) R)) ∧
      (∀ i, Pairwise fun (j : Fin N) (k : Fin N) =>
        j = i → k ≠ i →
        Disjoint (range (l4WI_zeroFramedMeridianDisk (δ j) R))
          (range (l4WI_zeroFramedMeridianDisk (δ k) R))) ∧
      (∀ i, Disjoint (range (l4WI_zeroFramedMeridianDisk (δ i) R))
        (range l4HR_stdHandleSurface))) := by
  refine ⟨l4HR_exists_std_partiallyCapped_stage_box_ST g hg, ?_⟩
  obtain ⟨δ, R, hR, hδ, hcd, hinj, hpw, hsurf, _, _, _⟩ :=
    l4WI_exists_concentric_zeroFramedDualDisks N hlo hlh hhi
  exact ⟨δ, R, hR, hδ, hcd, hinj, fun _ j k _ hjk _ => hpw hjk, hsurf⟩

end NormalFrameAndStageBridge

#print axioms l4WI_teardropInt_starConvex_combo
#print axioms l4WI_roundedTeardropCurve_props
#print axioms l4WI_exists_resolvedKink_teardropOutletDisk
#print axioms l4WI_kink_ext_normal_tangent_pos
#print axioms l4WI_exists_towerStage_with_posFrame_outletDisks
#print axioms l4WI_exists_zeroFramed_stageBox_with_dualDisks

end Poincare4DModern.Core
