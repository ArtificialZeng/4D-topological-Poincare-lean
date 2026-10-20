import ActualBoundaryPsiTorusDescent
import ActualBoundaryPsiOrient
import DifferentialGeometry.External.Schoenflies.Concatenate
import DifferentialGeometry.External.Schoenflies.Polygonal
import DifferentialGeometry.External.Schoenflies.JordanSchoenflies
import DifferentialGeometry.Topology.PlanarJordan.CompactRegion
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# E2.5a: the explicit page charts into the torus, and two planar tools

Same task (CL-ACTUAL-BOUNDARY-PSI), route `E2-TORUS-ROUTE.md`, step 2 (the chart of the target floor page).

* `angCls u = -arg u / 2π mod 1` (`continuousAt_angCls`, `angCls_exp`).
* **Ring chart** `ringLift q = 1/(5q)`: the outer ring `2 ≤ ‖q‖ ≤ 8` of the floor page goes to the annulus
  `1/40 ≤ ‖w‖ ≤ 1/10` about the corner, the outer circle to the corner circle, a rotation of `q` by `β` to the rotation
  of `w` by `-β`, the real and imaginary axes to themselves.
* **Collar charts**: `1 + ρ e^{iα} ↦ (1/4 - (ρ - 1/32)·2/7, -α/2π)` and `-1 + ρ e^{iα} ↦ (-(…), 1/2 + α/2π)`, so the hole
  circles go to the vertical circles `X = ± 1/4` of the torus, a rotation about a hole to a vertical shear.
* `exists_homeomorph_images_of_loops`: two loops with the same parameter give a homeomorphism of their images.
* `isArcBetween_rep_circleArc`: a circular arc of angle `< 2π`, as an arc in the Schoenflies plane.

Not claimed: the middle of the page, the band chart, the full chart, `Z`, E2.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualBoundaryPsi.TorusCore

open Complex Set Metric Topology
open Schoenflies

/-! ### Angle classes -/

theorem two_pi_ne : (2 * Real.pi : ℝ) ≠ 0 := by positivity

/-- The angle class `-arg u / 2π` in `ℝ/ℤ`. -/
def angCls (u : ℂ) : AddCircle (1 : ℝ) :=
  -(AddCircle.homeomorphAddCircle (2 * Real.pi) 1 two_pi_ne one_ne_zero ((Complex.arg u : ℝ) : Real.Angle))

theorem continuousAt_angCls {u : ℂ} (hu : u ≠ 0) : ContinuousAt angCls u := by
  unfold angCls
  have h := Complex.continuousAt_arg_coe_angle hu
  exact ((AddCircle.homeomorphAddCircle (2 * Real.pi) 1 two_pi_ne one_ne_zero).continuous.continuousAt.comp h).neg

theorem angCls_exp (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    angCls ((ρ : ℂ) * Complex.exp (α * I)) = ((-α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ)) := by
  unfold angCls
  have h : ((Complex.arg ((ρ : ℂ) * Complex.exp (α * I)) : ℝ) : Real.Angle) = (α : Real.Angle) := by
    have := Complex.arg_mul_cos_add_sin_mul_I_coe_angle hρ (α : Real.Angle)
    rw [Real.Angle.cos_coe, Real.Angle.sin_coe] at this
    rw [Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
    exact this
  rw [h]
  change -(((α * ((2 * Real.pi)⁻¹ * 1) : ℝ)) : AddCircle (1 : ℝ)) = _
  rw [← AddCircle.coe_neg]
  congr 1
  field_simp

/-! ### The ring chart -/

/-- The ring chart lift, the inversion `q ↦ 1/(5q)` near the corner. -/
def ringLift (q : ℂ) : ℂ := (5 * q)⁻¹

theorem norm_ringLift (q : ℂ) : ‖ringLift q‖ = 1 / (5 * ‖q‖) := by
  unfold ringLift; rw [norm_inv, norm_mul]; simp

theorem ringLift_rot (q : ℂ) (β : ℝ) :
    ringLift (q * Complex.exp (β * I)) = ringLift q * Complex.exp (-(β : ℂ) * I) := by
  unfold ringLift
  rw [show -(β : ℂ) * I = -((β : ℂ) * I) by ring, Complex.exp_neg, ← mul_inv, mul_assoc]

theorem ringLift_conj (q : ℂ) : ringLift ((starRingEnd ℂ) q) = (starRingEnd ℂ) (ringLift q) := by
  unfold ringLift; rw [map_inv₀, map_mul, map_ofNat]

theorem ringLift_neg (q : ℂ) : ringLift (-q) = -ringLift q := by
  unfold ringLift; rw [mul_neg, inv_neg]

theorem continuousOn_ringLift : ContinuousOn ringLift {q | q ≠ 0} := by
  intro q hq
  unfold ringLift
  exact ((continuous_const.mul continuous_id).continuousAt.inv₀ (mul_ne_zero (by norm_num) hq)).continuousWithinAt

theorem ringLift_injective : Function.Injective ringLift := by
  intro a b h
  unfold ringLift at h
  have := inv_injective h
  exact mul_left_cancel₀ (by norm_num : (5 : ℂ) ≠ 0) this

/-- The ring chart of the floor page. -/
def ringChart (q : ℂ) : Tor := π (ringLift q)

/-! ### The collar charts -/

/-- The collar abscissa: `1/4` on the hole circle, `3/16` on the collar circle of radius `1/4`. -/
def collarX (ρ : ℝ) : ℝ := 1 / 4 - (ρ - 1 / 32) * (2 / 7)

theorem collarX_hole : collarX (1 / 32) = 1 / 4 := by norm_num [collarX]
theorem collarX_edge : collarX (1 / 4) = 3 / 16 := by norm_num [collarX]

theorem collarX_injective : Function.Injective collarX := by
  intro a b h; unfold collarX at h; linarith

/-- The collar chart about hole I: `1 + ρ e^{iα} ↦ (collarX ρ, -α/2π)`. -/
def collarIChart (q : ℂ) : Tor := ((collarX ‖q - 1‖ : ℝ), angCls (q - 1))

/-- The collar chart about hole III: `-1 + ρ e^{iα} ↦ (-collarX ρ, 1/2 + α/2π)`. -/
def collarIIIChart (q : ℂ) : Tor := ((-collarX ‖q + 1‖ : ℝ), ((1 / 2 : ℝ) : AddCircle (1 : ℝ)) - angCls (q + 1))

theorem collarIChart_polar (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    collarIChart (1 + (ρ : ℂ) * Complex.exp (α * I)) =
      (((collarX ρ : ℝ) : AddCircle (1 : ℝ)), ((-α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  unfold collarIChart
  rw [add_sub_cancel_left, angCls_exp α hρ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]

theorem collarIIIChart_polar (α : ℝ) {ρ : ℝ} (hρ : 0 < ρ) :
    collarIIIChart (-1 + (ρ : ℂ) * Complex.exp (α * I)) =
      (((-collarX ρ : ℝ) : AddCircle (1 : ℝ)), ((1 / 2 + α / (2 * Real.pi) : ℝ) : AddCircle (1 : ℝ))) := by
  unfold collarIIIChart
  rw [show (-1 + (ρ : ℂ) * Complex.exp (α * I)) + 1 = (ρ : ℂ) * Complex.exp (α * I) by ring,
    angCls_exp α hρ, norm_mul, Complex.norm_exp_ofReal_mul_I, mul_one,
    Complex.norm_real, Real.norm_of_nonneg hρ.le]
  congr 1
  rw [← AddCircle.coe_sub]; congr 1; ring

/-! ### Two planar tools -/

/-- **Two loops with the same parameter give a homeomorphism of their images**, `f t ↦ g t`. -/
theorem exists_homeomorph_images_of_loops {f g : ℝ → Plane} (hf : IsLoop f) (hg : IsLoop g) :
    ∃ e : (f '' unitInterval) ≃ₜ (g '' unitInterval), ∀ t (ht : t ∈ unitInterval), (e ⟨f t, ⟨t, ht, rfl⟩⟩ : Plane) = g t := by
  -- the two images are compact and Hausdorff
  have hfc : IsCompact (f '' unitInterval) := isCompact_I.image_of_continuousOn hf.continuousOn
  have hgc : IsCompact (g '' unitInterval) := isCompact_I.image_of_continuousOn hg.continuousOn
  -- a coincidence of `f` on `I` is a coincidence of `g`
  have hsame : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, f s = f t → g s = g t := by
    intro s hs t ht hst
    by_cases hs1 : s = 1
    · by_cases ht1 : t = 1
      · rw [hs1, ht1]
      · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
        have h0 : f 0 = f t := by rw [hf.closes, ← hs1, hst]
        have := hf.injOn ⟨le_rfl, zero_lt_one⟩ ht' h0
        rw [hs1, ← this, ← hg.closes]
    · have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      by_cases ht1 : t = 1
      · have h0 : f s = f 0 := by rw [hst, ht1, ← hf.closes]
        have := hf.injOn hs' ⟨le_rfl, zero_lt_one⟩ h0
        rw [this, ht1, hg.closes]
      · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
        rw [hf.injOn hs' ht' hst]
  have hsame' : ∀ s ∈ unitInterval, ∀ t ∈ unitInterval, g s = g t → f s = f t := by
    intro s hs t ht hst
    by_cases hs1 : s = 1
    · by_cases ht1 : t = 1
      · rw [hs1, ht1]
      · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
        have h0 : g 0 = g t := by rw [hg.closes, ← hs1, hst]
        have := hg.injOn ⟨le_rfl, zero_lt_one⟩ ht' h0
        rw [hs1, ← this, ← hf.closes]
    · have hs' : s ∈ Ico (0 : ℝ) 1 := ⟨hs.1, lt_of_le_of_ne hs.2 hs1⟩
      by_cases ht1 : t = 1
      · have h0 : g s = g 0 := by rw [hst, ht1, ← hg.closes]
        have := hg.injOn hs' ⟨le_rfl, zero_lt_one⟩ h0
        rw [this, ht1, hf.closes]
      · have ht' : t ∈ Ico (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
        rw [hg.injOn hs' ht' hst]
  -- the parameter map onto the image of `f` is a quotient map
  let pf : unitInterval → f '' unitInterval := fun t => ⟨f t, t, t.2, rfl⟩
  let pg : unitInterval → g '' unitInterval := fun t => ⟨g t, t, t.2, rfl⟩
  have hpf : Continuous pf := (hf.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)).subtype_mk _
  have hpg : Continuous pg := (hg.continuousOn.comp_continuous continuous_subtype_val (fun t => t.2)).subtype_mk _
  have hpfs : Function.Surjective pf := by
    rintro ⟨x, t, ht, rfl⟩; exact ⟨⟨t, ht⟩, rfl⟩
  have : CompactSpace (f '' unitInterval) := isCompact_iff_compactSpace.mp hfc
  have hq : Topology.IsQuotientMap pf := (hpf.isClosedMap).isQuotientMap hpf hpfs
  -- the induced map
  let e₀ : f '' unitInterval → g '' unitInterval := fun x => pg (Function.surjInv hpfs x)
  have he₀ : ∀ t : unitInterval, e₀ (pf t) = pg t := by
    intro t
    apply Subtype.ext
    have h1 : pf (Function.surjInv hpfs (pf t)) = pf t := Function.surjInv_eq hpfs _
    exact hsame _ (Function.surjInv hpfs (pf t)).2 _ t.2 (congrArg Subtype.val h1)
  have hc : Continuous e₀ := by
    rw [hq.continuous_iff]
    have : e₀ ∘ pf = pg := funext he₀
    rw [this]; exact hpg
  have hinj : Function.Injective e₀ := by
    intro x y hxy
    obtain ⟨s, rfl⟩ := hpfs x
    obtain ⟨t, rfl⟩ := hpfs y
    rw [he₀, he₀] at hxy
    exact Subtype.ext (hsame' s s.2 t t.2 (congrArg Subtype.val hxy))
  have hsurj : Function.Surjective e₀ := by
    rintro ⟨y, t, ht, rfl⟩
    exact ⟨pf ⟨t, ht⟩, by rw [he₀]⟩
  let e : (f '' unitInterval) ≃ₜ (g '' unitInterval) :=
    hc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective e₀ ⟨hinj, hsurj⟩)
  have he : ∀ x, e x = e₀ x := fun x => rfl
  refine ⟨e, fun t ht => ?_⟩
  rw [he]
  exact congrArg Subtype.val (he₀ ⟨t, ht⟩)

/-- A circular arc of angular extent in `(0, 2π)`, read in the Schoenflies plane. -/
theorem isArcBetween_rep_circleArc (c : ℂ) {r : ℝ} (hr : 0 < r) {α₀ α₁ : ℝ} (h01 : α₀ ≠ α₁)
    (h2 : |α₁ - α₀| < 2 * Real.pi) :
    IsArcBetween ((fun t : ℝ => PlanarOrient.rep (c + (r : ℂ) * Complex.exp ((α₀ + t * (α₁ - α₀) : ℝ) * I))) '' unitInterval)
      (PlanarOrient.rep (c + (r : ℂ) * Complex.exp (α₀ * I)))
      (PlanarOrient.rep (c + (r : ℂ) * Complex.exp (α₁ * I))) := by
  refine ⟨fun t : ℝ => PlanarOrient.rep (c + (r : ℂ) * Complex.exp ((α₀ + t * (α₁ - α₀) : ℝ) * I)),
    ?_, ?_, rfl, ?_, ?_⟩
  · apply Continuous.continuousOn
    exact PlanarOrient.rep.continuous.comp (continuous_const.add (continuous_const.mul
      (Complex.continuous_exp.comp ((Complex.continuous_ofReal.comp
        (continuous_const.add (continuous_id.mul continuous_const))).mul continuous_const))))
  · intro s hs t ht hst
    have h1 := PlanarOrient.rep.injective hst
    have h2' : Complex.exp ((α₀ + s * (α₁ - α₀) : ℝ) * I) = Complex.exp ((α₀ + t * (α₁ - α₀) : ℝ) * I) := by
      have hr' : (r : ℂ) ≠ 0 := by exact_mod_cast hr.ne'
      exact mul_left_cancel₀ hr' (add_left_cancel h1)
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.mp h2'
    have hre : (α₀ + s * (α₁ - α₀)) = (α₀ + t * (α₁ - α₀)) + n * (2 * Real.pi) := by
      have := congrArg Complex.im hn
      simp at this
      linarith
    have hn0 : n = 0 := by
      have hst' : |(s - t) * (α₁ - α₀)| < 2 * Real.pi := by
        rw [abs_mul]
        have hsI : |s - t| ≤ 1 := by rw [abs_le]; constructor <;> linarith [hs.1, hs.2, ht.1, ht.2]
        calc |s - t| * |α₁ - α₀| ≤ 1 * |α₁ - α₀| := mul_le_mul_of_nonneg_right hsI (abs_nonneg _)
          _ < 2 * Real.pi := by linarith
      have heq : (s - t) * (α₁ - α₀) = n * (2 * Real.pi) := by linarith
      have hp : (0 : ℝ) < 2 * Real.pi := by positivity
      have h3 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := heq ▸ hst'
      rw [abs_mul, abs_of_pos hp] at h3
      have hn1 : |(n : ℝ)| < 1 := (mul_lt_iff_lt_one_left hp).mp h3
      have : |n| < 1 := by exact_mod_cast hn1
      have := abs_lt.mp this
      omega
    rw [hn0] at hre
    push_cast at hre
    have hne : α₁ - α₀ ≠ 0 := sub_ne_zero.mpr (Ne.symm h01)
    have : (s - t) * (α₁ - α₀) = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h
    · linarith
    · exact absurd h hne
  · simp
  · simp

end Poincare4D.ActualBoundaryPsi.TorusCore
