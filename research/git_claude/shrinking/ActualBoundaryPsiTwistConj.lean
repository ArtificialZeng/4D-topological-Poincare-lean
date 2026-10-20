import ActualBoundaryPsiTwistIso

/-!
# E2.9c: Hopf coordinates of the strip, and the level stretch on Hopf meridian angles

Same task (CL-ACTUAL-BOUNDARY-PSI), toward `A τ_a A⁻¹`. The concentrated twist `τ_a` lives at Hopf heights
`σ ∈ [σ₁, σ₂] ⊂ (ρ, gap/2)`.

* `stripHeight_le_true`: for `s = true`, a strip point of local time `t` and coordinate `x` has Hopf height at most
  `max (sigA t) (x/2)`, for every real `x`.
* `pageChart_outside_arc`: chart points over the outside half of the loop are outside points.
* **`annulus_eq_pageChart`**: suppose a Hopf annulus point of height `ρ < σ < gap` is a chart point `pageChart (ℓ, x)`.
  Then `ℓ` is on the local arc at a time `t` with `σ = sigA t`, and its meridian angle is `π/2 + x/2`.
* **`pageStr_annulus`**: at heights `ρ < σ < gap` the floor stretch `pageStr θF` acts on Hopf points through one fixed
  map of meridian angles, `strAng`. It is `π/2 + x/2 ↦ π/2 + levelStr θF x / 2` on the strip angles and the identity on
  the others.

Not claimed: the chart on the twist band, the conjugate of `τ_a`, E2.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ActualBoundaryPsi

open Set Metric Topology
open DifferentialGeometry.Topology
open Poincare4D.CoreFramedTubeBridge
open GeneratorCompressionDisk GeneratorAnnulusCut GeneratorSeifertSurface
open Poincare4D.BoundaryPeriodicLocal

variable (s : Bool)

/-! ### Hopf coordinates of strip points -/

/-- For the negative sign, the Hopf height of a strip point is at most `max (sigA t) (x/2)`. -/
theorem stripHeight_le_true (t : unitInterval) (x : ℝ) :
    (localCoordinates true (longitudinal true t, x, 0)).1 ≤ max (sigA true t) (x / 2) := by
  have hpi := Real.pi_pos
  rw [(localCoordinates_zero true (longitudinal true t, x)).1]
  change (BoundaryPeriodicLocal.negativeBaseMap (longitudinal true t, x)).1 ≤ _
  unfold BoundaryPeriodicLocal.negativeBaseMap BoundaryLocalFlowbox.graph
  rw [longitudinal_eq]
  unfold sigA leftParameter rightParameter
  simp only [↓reduceIte]
  set v := Real.pi / 2 - gap + (t : ℝ) * (3 * Real.pi / 2 + gap - (Real.pi / 2 - gap)) + x / 2 with hv
  rcases le_total v (Real.pi / 2) with h1 | h1
  · rw [max_eq_right (by linarith : v - Real.pi / 2 ≤ 0), max_eq_right (by linarith : v - 3 * Real.pi / 2 ≤ 0)]
    apply le_max_of_le_left; linarith
  · rcases le_total v (3 * Real.pi / 2) with h2 | h2
    · rw [max_eq_left (by linarith : 0 ≤ v - Real.pi / 2), max_eq_right (by linarith : v - 3 * Real.pi / 2 ≤ 0)]
      apply le_max_of_le_right; linarith
    · rw [max_eq_left (by linarith : 0 ≤ v - Real.pi / 2), max_eq_left (by linarith : 0 ≤ v - 3 * Real.pi / 2)]
      apply le_max_of_le_right; linarith

/-- Chart points over the outside half of the loop are outside points. -/
theorem pageChart_outside_arc {y : ℝ} (h1 : 1 / 2 < y) (h2 : y < 1) (x : Strip s) :
    pageChart s (((y : ℝ) : loopCircle), x) ∈ outPart s := by
  obtain ⟨t, ht⟩ : ∃ t : unitInterval, (((y : ℝ)) : loopCircle) = (((1 - (t : ℝ) / 2 : ℝ)) : loopCircle) :=
    ⟨⟨2 - 2 * y, by constructor <;> linarith⟩, by congr 1; show y = 1 - (2 - 2 * y) / 2; ring⟩
  show ((pageChart s (((y : ℝ) : loopCircle), x) : GlobalPlumbingBoundaryDefs.BoundarySpace s) :
    GlobalSelfPlumbing.Space s) ∈ range (GlobalSelfPlumbing.outsideInclusion s)
  rw [ht]
  change (BoundaryPeriodicFamily.periodicFamily s ((((1 - (t : ℝ) / 2 : ℝ)) : loopCircle), (⟨(x : ℝ), ?_⟩, 0)) :
    GlobalSelfPlumbing.Space s) ∈ _
  rw [BoundaryPeriodicSeamInjectivity.periodicFamily_outside_time]
  exact ⟨_, rfl⟩

/-- **A Hopf annulus point of height `ρ < σ < gap` that is a chart point is a strip point of the local arc.** -/
theorem annulus_eq_pageChart {a : Annulus} (ha1 : rho s < (a.1 : ℝ)) (ha2 : (a.1 : ℝ) < gap) {ℓ : loopCircle}
    {x : Strip s} (h : annulusPage s a = pageChart s (ℓ, x)) :
    ∃ t : unitInterval, ℓ = ((((t : ℝ) / 2 : ℝ)) : loopCircle) ∧ (a.1 : ℝ) = sigA s t ∧
      a.2 = Circle.exp (Real.pi / 2 + (x : ℝ) / 2) := by
  obtain ⟨y, hy0, hy1, hye⟩ := lift_rep ℓ
  by_cases hy : y ≤ 1 / 2
  · let t : unitInterval := ⟨2 * y, by constructor <;> linarith⟩
    have hℓ : ℓ = ((((t : ℝ) / 2 : ℝ)) : loopCircle) := by rw [← hye]; congr 1; show y = 2 * y / 2; ring
    rw [hℓ, pageChart_local'] at h
    have h' := annulusPage_injective s h
    have hc := localCoordinates_zero s (longitudinal s t, (x : ℝ))
    refine ⟨t, hℓ, ?_⟩
    by_cases hb : s = true → (x : ℝ) / 2 ≤ sigA s t
    · rw [baseHomeomorph_strip s t hb] at hc
      constructor
      · rw [h']; exact hc.1
      · rw [h']; show Circle.exp (localCoordinates s (longitudinal s t, (x : ℝ), 0)).2.1 = _; rw [hc.2]
    · exfalso
      obtain ⟨hs, hlt⟩ := not_imp.mp hb
      have hlt := not_le.mp hlt
      subst hs
      have hle := stripHeight_le_true t (x : ℝ)
      have ha : (a.1 : ℝ) = (localCoordinates true (longitudinal true t, (x : ℝ), 0)).1 := by rw [h']; rfl
      have hx := x.2.2
      unfold rhoTwo at hx
      rw [max_eq_right hlt.le] at hle
      linarith
  · exfalso
    have hout := pageChart_outside_arc s (not_le.mp hy) hy1 x
    rw [hye, ← h] at hout
    rcases GeneratorOutsideCutSource.annulus_in_outside_end s a hout with h1 | h1
    · linarith
    · linarith [rho_pos s, gap_pos]

/-! ### The level stretch on Hopf meridian angles -/

theorem strip_angle_unique {x x' : Strip s} (h : Circle.exp (Real.pi / 2 + (x : ℝ) / 2) =
    Circle.exp (Real.pi / 2 + (x' : ℝ) / 2)) : x = x' := by
  obtain ⟨n, hn⟩ := Circle.exp_eq_exp.mp h
  have hx := x.2; have hx' := x'.2
  have hρ := rho_lt_eighth s; have hρ0 := rho_pos s
  have hpi := Real.two_le_pi
  have h1 : |(n : ℝ) * (2 * Real.pi)| < 2 * Real.pi := by
    rw [show (n : ℝ) * (2 * Real.pi) = Real.pi / 2 + (x : ℝ) / 2 - (Real.pi / 2 + (x' : ℝ) / 2) by linarith]
    rw [abs_lt]; constructor <;> linarith [hx.1, hx.2, hx'.1, hx'.2]
  have hn0 : n = 0 := by
    rw [abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * Real.pi)] at h1
    have : |(n : ℝ)| < 1 := by nlinarith [Real.pi_pos]
    have h2 : |n| < 1 := by exact_mod_cast this
    have h3 := abs_lt.mp h2
    omega
  subst hn0
  apply Subtype.ext
  simp only [Int.cast_zero, zero_mul, add_zero] at hn
  linarith

open Classical in
/-- **The floor stretch on Hopf meridian angles.** -/
def strAng (c : Circle) : Circle :=
  if h : ∃ x : Strip s, c = Circle.exp (Real.pi / 2 + (x : ℝ) / 2) then
    Circle.exp (Real.pi / 2 + levelStr s thF (h.choose : ℝ) / 2) else c

theorem strAng_strip (x : Strip s) :
    strAng s (Circle.exp (Real.pi / 2 + (x : ℝ) / 2)) = Circle.exp (Real.pi / 2 + levelStr s thF (x : ℝ) / 2) := by
  have h : ∃ x' : Strip s, Circle.exp (Real.pi / 2 + (x : ℝ) / 2) = Circle.exp (Real.pi / 2 + (x' : ℝ) / 2) := ⟨x, rfl⟩
  unfold strAng
  rw [dite_eq_left h]
  rw [← strip_angle_unique s h.choose_spec]

theorem strAng_of_not {c : Circle} (hc : ¬∃ x : Strip s, c = Circle.exp (Real.pi / 2 + (x : ℝ) / 2)) :
    strAng s c = c := by
  unfold strAng; rw [dite_eq_right hc]

theorem ellH_time_mem {σ : ℝ} (h1 : -gap ≤ σ) (h2 : σ ≤ gap) : 2 * ellH s σ ∈ unitInterval :=
  two_ellH_mem s ⟨σ, h1, h2⟩

/-- At height `σ`, the strip point of coordinate `x` is the Hopf point of angle `π/2 + x/2`. -/
theorem pageChart_eq_annulus {σ : ℝ} (hσ1 : rho s < σ) (hσ2 : σ < gap) (x : Strip s) :
    pageChart s (((ellH s σ : ℝ) : loopCircle), x) =
      annulusPage s (⟨σ, by constructor <;> linarith [rho_pos s]⟩, Circle.exp (Real.pi / 2 + (x : ℝ) / 2)) := by
  have hρ := rho_pos s
  let t : unitInterval := ⟨2 * ellH s σ, ellH_time_mem s (by linarith) hσ2.le⟩
  have hb : s = true → (x : ℝ) / 2 ≤ sigA s t := by
    intro _
    show (x : ℝ) / 2 ≤ sigA s (2 * ellH s σ)
    rw [sigA_two_ellH]
    have := x.2.2; unfold rhoTwo at this; linarith
  obtain ⟨hσ, he⟩ := pageChart_hopf' s t x hb
  have hl : ((((t : ℝ) / 2 : ℝ)) : loopCircle) = (((ellH s σ : ℝ)) : loopCircle) := by
    congr 1; show 2 * ellH s σ / 2 = ellH s σ; ring
  rw [hl] at he
  rw [he]
  unfold hopfPt
  congr 2
  exact Subtype.ext (sigA_two_ellH s σ)

/-- **The floor stretch on Hopf points of height `ρ < σ < gap`.** -/
theorem pageStr_annulus {a : Annulus} (ha1 : rho s < (a.1 : ℝ)) (ha2 : (a.1 : ℝ) < gap) :
    pageStr s thF (annulusPage s a) = annulusPage s (a.1, strAng s a.2) := by
  by_cases hc : ∃ x : Strip s, a.2 = Circle.exp (Real.pi / 2 + (x : ℝ) / 2)
  · obtain ⟨x, hx⟩ := hc
    have ha : a = (⟨(a.1 : ℝ), by constructor <;> linarith [rho_pos s, a.1.2.1]⟩,
        Circle.exp (Real.pi / 2 + (x : ℝ) / 2)) := Prod.ext rfl hx
    have e1 := pageChart_eq_annulus s ha1 ha2 x
    have e2 := pageChart_eq_annulus s ha1 ha2 (stripStr s thF x)
    rw [hx, strAng_strip]
    conv_lhs => rw [ha, ← e1]
    rw [pageStr_chart, e2]
    rfl
  · have hn : annulusPage s a ∉ range (pageChart s) := by
      rintro ⟨⟨ℓ, x⟩, hxe⟩
      obtain ⟨t, -, -, hang⟩ := annulus_eq_pageChart s ha1 ha2 hxe.symm
      exact hc ⟨x, hang⟩
    rw [pageStr_of_not_mem s thF hn, strAng_of_not s hc]

end Poincare4D.ActualBoundaryPsi
