import ActualBoundaryPsiSmallE1

/-!
# E1.2: the source phase slab of the capped compression on the small boundary

Same task, small boundary at `ρ = smallRadius (tubeRadius (sgn s))` (radius consumer `b9979d321`, Codex `61d69555`).
The phase flow is the library's `CassonNormalProduct.boundaryAction`, a single continuous action on the whole plumbing
boundary. It shifts the WHOLE periodic tube family in its transverse `v` (`boundaryAction_periodicFamily`).

* `rhoOne = 3ρ/2`, inside the ribbon, the periodic tube and `1` (`rhoOne_lt_ribbon`, `rhoOne_lt_periodic`,
  `rhoOne_lt_one`).
* `tube_mem_surfaceSet_iff`: in the closed tube chart with `‖w‖ ≤ ρ₁`, the library Seifert surface is exactly
  `Im w = 0`, on every quarter.
* `boundaryAction_tube`: the phase flow acts on the tube chart by `w ↦ w + i t`.
* `stretch t x`: for `ρ ≤ |x| ≤ ρ₁`, the explicit level-`t` stretch.
  - It sends the band edges `±ρ` to `±√(ρ²-t²)` (`stretch_edge`) and fixes `±ρ₁` (`stretch_outer`).
  - So the level-`t` point over a band edge is the tube point `ρ e^{iu}` with `ρ sin u = t` (`slabBand_edge`), which is
    exactly the cap collar (`slabCap_edge`).
* `slabBand`, `slabRest`, `slabCap`: the three slab-point formulas.
  - band: chart `(θ, stretch t x + i t)`;
  - rest of the kept surface: `boundaryAction (t, p)`;
  - caps: the child cell at `ρ e^{i u_b(t)}`.

  The seams are proved: band/rest at `|x| = ρ₁` (`slabBand_outer`), band/cap at `|x| = ρ` (`slabBand_edge`,
  `slabCap_edge`).

Not claimed: continuity/injectivity of the assembled slab, its image, the target slab, the slab map, rN, E2, ψ.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology unitInterval
open DifferentialGeometry.Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualFilledCutBallBoundary
open Poincare4D.ActualCofaceSmallRadiusTransport
open Poincare4D.CoreFramedTubeBridge

variable (s : Bool)

/-! ### Constants -/

theorem rho_le_half_tube : rho s ≤ rad s / 2 := by
  unfold rho GeneratorRadiusChange.smallRadius
  linarith [min_le_left (rad s) GeneratorOutsideRibbon.radius]

theorem rho_le_half_ribbon : rho s ≤ GeneratorOutsideRibbon.radius / 2 := by
  unfold rho GeneratorRadiusChange.smallRadius
  linarith [min_le_right (rad s) GeneratorOutsideRibbon.radius]

/-- The outer edge of the stretch band, `ρ₁ = 3ρ/2`. -/
abbrev rhoOne : ℝ := 3 * rho s / 2

theorem rho_lt_rhoOne : rho s < rhoOne s := by unfold rhoOne; linarith [rho_pos s]

theorem rhoOne_lt_ribbon : rhoOne s < GeneratorOutsideRibbon.radius := by
  unfold rhoOne; linarith [rho_le_half_ribbon s, GeneratorOutsideRibbon.radius_pos]

theorem rhoOne_lt_periodic : rhoOne s < ExplicitPeriodicTube.radius s := by
  have h1 := rho_le_half_tube s
  have h2 := FiniteSingleCancellation.tubeRadius_le (sgn s)
  have h3 := FiniteSingleCancellation.tubeRadius_pos (sgn s)
  unfold rhoOne
  change 3 * rho s / 2 < ExplicitPeriodicTube.radius s
  have : rad s ≤ ExplicitPeriodicTube.radius s := h2
  have : 0 < rad s := h3
  linarith

theorem rhoOne_lt_one : rhoOne s < 1 := by
  have h := (rhoOne_lt_ribbon s).trans (GeneratorOutsideRibbon.radius_lt_width.trans
    BoundaryPeriodicFamily.width_lt_local)
  have hg : BoundaryPeriodicLocal.gap < 1 := by
    norm_num [BoundaryPeriodicLocal.gap, GlobalSelfPlumbing.portRadius, GlobalSelfPlumbing.normalRadius]
  linarith

/-! ### The closed source tube chart: Seifert level and phase flow -/

/-- **The library Seifert surface in the tube chart.** For `‖w‖ ≤ ρ₁` the tube point is on the surface iff `Im w = 0`,
on every quarter of the loop. -/
theorem tube_mem_surfaceSet_iff (θ : loopCircle) (w : CutGeneratorLift.NormalDisk s) (hw : ‖(w : ℂ)‖ ≤ rhoOne s) :
    (ExplicitPeriodicTube.tube s (θ, w) : GlobalSelfPlumbing.Space s) ∈ GeneratorSeifertSurface.surfaceSet s ↔
      (w : ℂ).im = 0 := by
  have hu : |((ActualCutGeneratorBallTube.tq s w).1 : ℝ)| ≤ GeneratorOutsideRibbon.radius :=
    (Complex.abs_re_le_norm _).trans (hw.trans (rhoOne_lt_ribbon s).le)
  have hv : |(ActualCutGeneratorBallTube.tq s w).2| < 1 :=
    (Complex.abs_im_le_norm _).trans_lt (hw.trans_lt (rhoOne_lt_one s))
  exact GeneratorSeifertSurface.periodicFamily_mem_surfaceSet_iff s θ _ hu hv

/-- **The phase flow on the tube chart** is `w ↦ w + i t`. -/
theorem boundaryAction_tube (t : ℝ) (θ : loopCircle) (w w' : CutGeneratorLift.NormalDisk s)
    (hw' : (w' : ℂ) = (w : ℂ) + (t : ℂ) * Complex.I) :
    CassonNormalProduct.boundaryAction s (t, ExplicitPeriodicTube.tube s (θ, w)) = ExplicitPeriodicTube.tube s (θ, w') := by
  change CassonNormalProduct.boundaryAction s (t, BoundaryPeriodicFamily.periodicFamily s
    (θ, ActualCutGeneratorBallTube.tq s w)) = BoundaryPeriodicFamily.periodicFamily s (θ, ActualCutGeneratorBallTube.tq s w')
  rw [CassonNormalProduct.boundaryAction_periodicFamily]
  congr 2
  apply Prod.ext
  · apply Subtype.ext
    change (w : ℂ).re = (w' : ℂ).re
    rw [hw']
    simp
  · change (w : ℂ).im + t = (w' : ℂ).im
    rw [hw']
    simp

/-! ### The explicit level stretch -/

/-- The band edge at level `t`: `√(ρ² - t²)`. -/
def edgeAt (t : ℝ) : ℝ := Real.sqrt (rho s ^ 2 - t ^ 2)

/-- **The level-`t` stretch** on `ρ ≤ |x| ≤ ρ₁`: linear from `±√(ρ²-t²)` to `±ρ₁`. -/
def stretch (t x : ℝ) : ℝ :=
  SignType.sign x * (edgeAt s t + (|x| - rho s) * (rhoOne s - edgeAt s t) / (rhoOne s - rho s))

theorem stretch_outer (t : ℝ) {x : ℝ} (hx : |x| = rhoOne s) : stretch s t x = x := by
  have hne : rhoOne s - rho s ≠ 0 := (sub_pos.2 (rho_lt_rhoOne s)).ne'
  unfold stretch
  rw [hx, mul_div_cancel_left₀ (rhoOne s - edgeAt s t) hne,
    show edgeAt s t + (rhoOne s - edgeAt s t) = rhoOne s by ring]
  rcases lt_trichotomy x 0 with h | h | h
  · rw [sign_neg h]
    rw [abs_of_neg h] at hx
    norm_num
    linarith
  · exfalso
    rw [h, abs_zero] at hx
    linarith [rho_lt_rhoOne s, rho_pos s]
  · rw [sign_pos h]
    rw [abs_of_pos h] at hx
    norm_num
    linarith

theorem stretch_edge (t : ℝ) {x : ℝ} (hx : |x| = rho s) : stretch s t x = SignType.sign x * edgeAt s t := by
  unfold stretch
  rw [hx, sub_self, zero_mul, zero_div, add_zero]

theorem edgeAt_sq {t : ℝ} (ht : |t| ≤ rho s) : edgeAt s t ^ 2 = rho s ^ 2 - t ^ 2 := by
  unfold edgeAt
  rw [Real.sq_sqrt]
  nlinarith [abs_nonneg t, sq_abs t, rho_pos s]

theorem edgeAt_nonneg (t : ℝ) : 0 ≤ edgeAt s t := Real.sqrt_nonneg _

/-- The level-`t` band edge is on the small tube boundary: `|edgeAt t + i t| = ρ`. -/
theorem norm_edge_point {t : ℝ} (ht : |t| ≤ rho s) (b : ℝ) (hb : b = 1 ∨ b = -1) :
    ‖((b * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ = rho s := by
  have hsq : ‖((b * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ^ 2 = rho s ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
      Complex.ofReal_im, Complex.add_im, Complex.mul_im]
    have hb2 : b * b = 1 := by rcases hb with rfl | rfl <;> norm_num
    have he := edgeAt_sq s ht
    nlinarith [he, hb2]
  have h0 : 0 ≤ ‖((b * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ := norm_nonneg _
  nlinarith [sq_nonneg (‖((b * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ - rho s),
    sq_nonneg (‖((b * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ + rho s), rho_pos s]

/-! ### The three slab-point formulas -/

/-- A normal-disk point given by a complex number of norm `≤ ρ₁`. -/
def chartNormal (w : ℂ) (hw : ‖w‖ ≤ rhoOne s) : CutGeneratorLift.NormalDisk s :=
  ⟨w, mem_closedBall_zero_iff.2 (hw.trans (rhoOne_lt_periodic s).le)⟩

/-- **Band piece.** Over the band point `tube (θ, x)` (`ρ ≤ |x| ≤ ρ₁`, `x` real) the level-`t` slab point is the chart
point `(θ, stretch t x + i t)`. -/
def slabBand (θ : loopCircle) (x t : ℝ) (h : ‖((stretch s t x : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ≤ rhoOne s) :
    GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  ExplicitPeriodicTube.tube s (θ, chartNormal s _ h)

/-- **Rest of the kept surface.** The level-`t` slab point is the phase flow `boundaryAction (t, p)`. -/
def slabRest (p : GlobalPlumbingBoundaryDefs.BoundarySpace s) (t : ℝ) : GlobalPlumbingBoundaryDefs.BoundarySpace s :=
  CassonNormalProduct.boundaryAction s (t, p)

/-- The cap-collar angle: `u = arcsin (t/ρ)` on cap `true` (`w = +ρ`), `π - arcsin (t/ρ)` on cap `false` (`w = -ρ`). -/
def capAngle (b : Bool) (t : ℝ) : ℝ := if b then Real.arcsin (t / rho s) else Real.pi - Real.arcsin (t / rho s)

/-- **Cap piece.** The level-`t` slab point over the cap point `(b, d)` is the child cell at `ρ e^{i u_b(t)}`. -/
def slabCap (b : Bool) (d : GeneratorRadiusChange.HandleDisk) (t : ℝ) : GeneratorRadiusChange.Filled s (rho_protected s) :=
  adjunctionCell (GeneratorRadiusChange.handleAttach (rho s)) (GeneratorRadiusChange.restrictedTube s (rho_protected s))
    (d, ⟨rho s • ((Circle.exp (capAngle s b t) : Circle) : ℂ), by
      rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le]⟩)

/-- **Seam band/rest.** At the outer band edge `|x| = ρ₁` the band formula is the phase flow of the band point. -/
theorem slabBand_outer (θ : loopCircle) {x t : ℝ} (hx : |x| = rhoOne s)
    (h : ‖((stretch s t x : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ≤ rhoOne s)
    (h0 : ‖((x : ℝ) : ℂ)‖ ≤ rhoOne s) :
    slabBand s θ x t h = slabRest s (ExplicitPeriodicTube.tube s (θ, chartNormal s _ h0)) t := by
  unfold slabBand slabRest
  rw [boundaryAction_tube s t θ (chartNormal s _ h0) (chartNormal s _ h)]
  change ((stretch s t x : ℝ) : ℂ) + (t : ℂ) * Complex.I = ((x : ℝ) : ℂ) + (t : ℂ) * Complex.I
  rw [stretch_outer s t hx]

/-- The cap-collar normal at level `t` has real part `±√(ρ²-t²)` and imaginary part `t`. -/
theorem capAngle_point (b : Bool) {t : ℝ} (ht : |t| ≤ rho s) :
    rho s • ((Circle.exp (capAngle s b t) : Circle) : ℂ) =
      (((if b then 1 else -1) * edgeAt s t : ℝ) : ℂ) + (t : ℂ) * Complex.I := by
  have hρ := rho_pos s
  have hq : |t / rho s| ≤ 1 := by rw [abs_div, abs_of_pos hρ, div_le_one hρ]; exact ht
  obtain ⟨hq1, hq2⟩ := abs_le.1 hq
  have hsin : Real.sin (Real.arcsin (t / rho s)) = t / rho s := Real.sin_arcsin hq1 hq2
  have hcos : Real.cos (Real.arcsin (t / rho s)) = edgeAt s t / rho s := by
    rw [Real.cos_arcsin]
    unfold edgeAt
    rw [show rho s ^ 2 - t ^ 2 = rho s ^ 2 * (1 - (t / rho s) ^ 2) by field_simp, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq hρ.le]
    field_simp
  rw [Circle.coe_exp]
  apply Complex.ext
  · simp only [Complex.real_smul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_re, Complex.I_re, Complex.I_im, mul_zero, sub_zero, zero_mul,
      mul_one]
    unfold capAngle
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.cos_pi_sub, hcos]
      field_simp
      ring
    · simp only [↓reduceIte, hcos]
      field_simp
      ring
  · simp only [Complex.real_smul, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im, Complex.add_im, Complex.I_re, Complex.I_im, mul_zero, zero_add, mul_one,
      zero_mul, add_zero]
    unfold capAngle
    cases b
    · simp only [Bool.false_eq_true, ↓reduceIte, Real.sin_pi_sub, hsin]
      field_simp
    · simp only [↓reduceIte, hsin]
      field_simp

/-- **Seam band/cap.** At the band edge `|x| = ρ` the folded band point at level `t` IS the cap-collar cell over the same
loop angle, on the cap `b = (0 < x)`. -/
theorem slab_band_cap_seam (θ : loopCircle) {x t : ℝ} (hx : |x| = rho s) (ht : |t| ≤ rho s)
    (h : ‖((stretch s t x : ℝ) : ℂ) + (t : ℂ) * Complex.I‖ ≤ rhoOne s) :
    adjunctionLower (i := GeneratorRadiusChange.handleAttach (rho s))
        (GeneratorRadiusChange.restrictedTube s (rho_protected s))
        ((slabBand s θ x t h : GlobalPlumbingBoundaryDefs.BoundarySpace s) : GlobalSelfPlumbing.Space s) =
      slabCap s (decide (0 < x)) ⟨(AddCircle.homeomorphCircle one_ne_zero θ : Circle), by simp⟩ t := by
  have hcap := capAngle_point s (decide (0 < x)) ht
  have hsign : ((if decide (0 < x) then 1 else -1 : ℝ)) = (SignType.sign x : ℝ) := by
    rcases lt_trichotomy x 0 with hneg | hzero | hposx
    · rw [sign_neg hneg]; simp [not_lt.2 hneg.le]
    · exfalso; rw [hzero, abs_zero] at hx; linarith [rho_pos s]
    · rw [sign_pos hposx]; simp [hposx]
  have hw : rho s • ((Circle.exp (capAngle s (decide (0 < x)) t) : Circle) : ℂ) ∈ closedBall (0 : ℂ) (rho s) := by
    rw [mem_closedBall_zero_iff, norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg (rho_pos s).le]
  unfold slabCap
  change _ = adjunctionCell _ _ (GeneratorRadiusChange.handleAttach (rho s) (θ, ⟨_, hw⟩))
  rw [adjunction_coherence]
  congr 1
  change ((ExplicitPeriodicTube.tube s (θ, chartNormal s _ h) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s) = ((ExplicitPeriodicTube.tube s (θ, ⟨rho s • ((Circle.exp (capAngle s (decide (0 < x)) t) : Circle) : ℂ), _⟩)) :
      GlobalPlumbingBoundaryDefs.BoundarySpace s)
  congr 3
  apply Subtype.ext
  change ((stretch s t x : ℝ) : ℂ) + (t : ℂ) * Complex.I = rho s • ((Circle.exp (capAngle s (decide (0 < x)) t) : Circle) : ℂ)
  rw [hcap, stretch_edge s t hx, hsign]

end Poincare4D.ActualBoundaryPsi
