import HalfCollarFormula

/-!
# CL-ACTUAL-LOCAL-ARC-HALF-COLLAR: the original parent inward half-collar over the open local arc

`localArcHalfCollar_holds : localArcHalfCollarTarget`.

**Smoothness away from depth zero.** For `d ≠ 0`, `smoothMax`, `smoothGraph`, `smoothWeight` and the radii are
`C^∞` in `(d, ·)`; the square-root radicands are positive. Hence the forward collar is `C^∞` at every point of
nonzero depth (`cda_collarReal`). It is continuous everywhere.

**The explicit inverse.** `collarInv = collarInvCore ∘ polarCoords`.
- `polarCoords` takes radii and phases in slit windows. It is `C^∞` on `phaseDom`, which consists of both phases
  in their windows, via `log`.
- `collarInvCore` is the algebraic radial, angle and base inverse. It is continuous everywhere. It is `C^∞` where
  the radial radicand `m² + 3σ²` and the depth are nonzero.

**The good region.** Near the centre `((τ₀, ζ₀), 0)`, with `cᵢ` the centre phases, the conditions are:
- the regularized sigma satisfies `|σ| < gap`. At the centre this is strict, by the original graph cases
  (`centre_sigma`);
- `|d| < normalRadius/2`;
- both phases lie in `(cᵢ − π, cᵢ + π)`.

There, at depth `d ≥ 0`:
- both radii lie in `(0, portRadius)`, and one radius is `≤ normalRadius − d/2` (`good_radii`, `good_cross`);
- the point lies in the closed cross and in `phaseDom`;
- `collarInv` is a left inverse.

`collarInv` is a right inverse on all of `Ambient`, and every closed-cross point has `collarInv`-depth `≥ 0`.
Hence the realization image of `V × [0, ε)` is `cross ∩ phaseDom ∩ collarInv⁻¹(V × (−ε, ε))`, which is open in the
cross (`halfHomeo`).

**Open embedding into the ORIGINAL parent block.** The map is composed from:
- `closedPlumbingHomeomorph.symm`;
- `Sigma.mk k`;
- the ORIGINAL `AdjunctionOffTrace.isOpenEmbedding_cellAwayMap`. The points are not port points, because both
  realization norms are `< portRadius` (`collar_not_port`).

**Depth zero.** `localArcFormula`: the half-collar is the ORIGINAL `explicitAttachMap` at
`circleCoordinate.symm τ` and normal `(normalRadius/δ)·ζ`.

**Boundary.** `localInclusion_interior_iff`: at `d = 0` both radii are `≥ normalRadius`, so the point is on the
boundary. At `d > 0` one radius is `< normalRadius`, so the point is interior, lies in the open cross, and equals
the CP3 `localChart`.

The path junctions `τ = 1/2` and `τ = 0 ≡ 1`, the crossing chart and the full seam atlas are NOT part of this
module.
-/

noncomputable section
set_option autoImplicit false
set_option synthInstance.maxSize 4096

namespace Poincare4D.ThreeStageSmoothAtlas

open Set Metric Function Topology
open scoped Manifold ContDiff
open DifferentialGeometry.Topology (loopCircle)
open GlobalSelfPlumbing (Plane Ambient normalRadius portRadius)
open BoundaryPeriodicLocal (gap epsilon phaseConstant leftParameter rightParameter)

/-! ### Smoothness away from depth zero -/

section smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f g : E → ℝ} {x : E}

theorem cda_sqrt_sum (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => Real.sqrt (g y ^ 2 + f y ^ 2)) x := by
  have h0 : 0 < f x ^ 2 := by rw [sq]; exact mul_self_pos.mpr hx
  exact ((hg.pow 2).add (hf.pow 2)).sqrt (by positivity)

theorem cda_smoothMax (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => smoothMax (f y) (g y)) x := by
  unfold smoothMax
  exact (hg.add (cda_sqrt_sum hf hg hx)).div_const 2

theorem cda_smoothGraph (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => smoothGraph (f y) (g y)) x := by
  unfold smoothGraph
  exact ((contDiffAt_const.sub hg).add ((cda_smoothMax hf (hg.sub contDiffAt_const) hx).const_smul (2 : ℝ))).sub
    ((cda_smoothMax hf (hg.sub contDiffAt_const) hx).const_smul (2 : ℝ))

theorem cda_smoothWeight (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => smoothWeight (f y) (g y)) x := by
  unfold smoothWeight
  exact contDiffAt_const.add (((cda_sqrt_sum hf (hg.sub contDiffAt_const) hx).sub
    (cda_sqrt_sum hf (hg.add contDiffAt_const) hx)).div_const _)

theorem cda_collarRadius1 (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => collarRadius1 (f y) (g y)) x := by
  unfold collarRadius1
  exact (contDiffAt_const.add ((hg.add (cda_sqrt_sum hf hg hx)).div_const 2)).sub hf

theorem cda_collarRadius2 (hf : ContDiffAt ℝ ∞ f x) (hg : ContDiffAt ℝ ∞ g x) (hx : f x ≠ 0) :
    ContDiffAt ℝ ∞ (fun y => collarRadius2 (f y) (g y)) x := by
  unfold collarRadius2
  exact (contDiffAt_const.add ((hg.neg.add (cda_sqrt_sum hf hg hx)).div_const 2)).sub hf

end smooth

/-! ### The forward collar -/

theorem cS_eq (negative : Bool) (p : (ℝ × ℂ) × ℝ) :
    cS negative p = leftParameter negative + 2 * p.1.1 * (rightParameter negative - leftParameter negative) := by
  unfold cS; rw [lineMap_real]

theorem contDiff_cS (negative : Bool) : ContDiff ℝ ∞ (cS negative) := by
  have : cS negative = fun p => leftParameter negative + 2 * p.1.1 * (rightParameter negative - leftParameter negative) :=
    funext (cS_eq negative)
  rw [this]
  fun_prop

theorem contDiff_re_snd_fst : ContDiff ℝ ∞ (fun p : (ℝ × ℂ) × ℝ => p.1.2.re) :=
  Complex.reCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)

theorem contDiff_im_snd_fst : ContDiff ℝ ∞ (fun p : (ℝ × ℂ) × ℝ => p.1.2.im) :=
  Complex.imCLM.contDiff.comp (contDiff_snd.comp contDiff_fst)

theorem cda_cB (negative : Bool) {p : (ℝ × ℂ) × ℝ} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (cB negative) p := by
  have hs := (contDiff_cS negative).contDiffAt (x := p)
  have hu := contDiff_re_snd_fst.contDiffAt (x := p)
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => q.2) p := contDiffAt_snd
  cases negative
  · have : cB false = fun q => (-cS false q, Real.pi / 2 + q.1.2.re / 2) := rfl
    rw [this]
    exact hs.neg.prodMk (contDiffAt_const.add (hu.div_const 2))
  · have : cB true = fun q => ((smoothGraph q.2 (cS true q + q.1.2.re / 2) - cS true q + q.1.2.re / 2) / 2,
        (smoothGraph q.2 (cS true q + q.1.2.re / 2) + cS true q + 3 * q.1.2.re / 2) / 2) := rfl
    rw [this]
    have hG := cda_smoothGraph hd (hs.add (hu.div_const 2)) hp
    exact (((hG.sub hs).add (hu.div_const 2)).div_const 2).prodMk
      (((hG.add hs).add ((hu.const_smul (3 : ℝ)).div_const 2)).div_const 2)

theorem cda_cA (negative : Bool) {p : (ℝ × ℂ) × ℝ} (hp : p.2 ≠ 0) : ContDiffAt ℝ ∞ (cA negative) p := by
  have hB := cda_cB negative hp
  have hσ : ContDiffAt ℝ ∞ (fun q => (cB negative q).1) p := hB.fst
  have hθ : ContDiffAt ℝ ∞ (fun q => (cB negative q).2) p := hB.snd
  have hv := contDiff_im_snd_fst.contDiffAt (x := p)
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => q.2) p := contDiffAt_snd
  have hW := cda_smoothWeight hd hσ hp
  have : cA negative = fun q => ((cB negative q).1,
      (cB negative q).2 + epsilon negative * smoothWeight q.2 (cB negative q).1 * q.1.2.im,
      -epsilon negative * (cB negative q).2 + phaseConstant negative +
        (1 - smoothWeight q.2 (cB negative q).1) * q.1.2.im) := rfl
  rw [this]
  exact hσ.prodMk ((hθ.add ((hW.const_smul (epsilon negative)).mul hv)).prodMk
    (((hθ.const_smul (-epsilon negative)).add contDiffAt_const).add ((contDiffAt_const.sub hW).mul hv)))

/-- **The regularized collar is `C^∞` at every point of nonzero depth.** -/
theorem cda_collarReal (negative : Bool) {p : (ℝ × ℂ) × ℝ} (hp : p.2 ≠ 0) :
    ContDiffAt ℝ ∞ (collarReal negative) p := by
  have hA := cda_cA negative hp
  have hσ : ContDiffAt ℝ ∞ (fun q => (cA negative q).1) p := hA.fst
  have ha1 : ContDiffAt ℝ ∞ (fun q => (cA negative q).2.1) p := hA.snd.fst
  have ha2 : ContDiffAt ℝ ∞ (fun q => (cA negative q).2.2) p := hA.snd.snd
  have hd : ContDiffAt ℝ ∞ (fun q : (ℝ × ℂ) × ℝ => q.2) p := contDiffAt_snd
  have : collarReal negative = fun q => (collarRadius1 q.2 (cA negative q).1 • expI (cA negative q).2.1,
      collarRadius2 q.2 (cA negative q).1 • expI (cA negative q).2.2) := funext (collarReal_eq negative)
  rw [this]
  exact ((cda_collarRadius1 hd hσ hp).smul (contDiff_expI.contDiffAt.comp p ha1)).prodMk
    ((cda_collarRadius2 hd hσ hp).smul (contDiff_expI.contDiffAt.comp p ha2))

theorem continuous_cA (negative : Bool) : Continuous (cA negative) := by
  have hs := (contDiff_cS negative).continuous
  cases negative
  · have : cA false = fun q => (-cS false q, Real.pi / 2 + q.1.2.re / 2 + epsilon false *
        smoothWeight q.2 (-cS false q) * q.1.2.im, -epsilon false * (Real.pi / 2 + q.1.2.re / 2) +
        phaseConstant false + (1 - smoothWeight q.2 (-cS false q)) * q.1.2.im) := rfl
    rw [this]
    unfold smoothWeight
    fun_prop
  · have : cA true = fun q => ((smoothGraph q.2 (cS true q + q.1.2.re / 2) - cS true q + q.1.2.re / 2) / 2,
        (smoothGraph q.2 (cS true q + q.1.2.re / 2) + cS true q + 3 * q.1.2.re / 2) / 2 + epsilon true *
          smoothWeight q.2 ((smoothGraph q.2 (cS true q + q.1.2.re / 2) - cS true q + q.1.2.re / 2) / 2) * q.1.2.im,
        -epsilon true * ((smoothGraph q.2 (cS true q + q.1.2.re / 2) + cS true q + 3 * q.1.2.re / 2) / 2) +
          phaseConstant true + (1 - smoothWeight q.2
            ((smoothGraph q.2 (cS true q + q.1.2.re / 2) - cS true q + q.1.2.re / 2) / 2)) * q.1.2.im) := rfl
    rw [this]
    unfold smoothWeight smoothGraph smoothMax
    fun_prop

theorem continuous_collarReal (negative : Bool) : Continuous (collarReal negative) := by
  have hA := continuous_cA negative
  have : collarReal negative = fun q => (collarRadius1 q.2 (cA negative q).1 • expI (cA negative q).2.1,
      collarRadius2 q.2 (cA negative q).1 • expI (cA negative q).2.2) := funext (collarReal_eq negative)
  rw [this]
  have he := contDiff_expI.continuous
  have hσ : Continuous fun q => (cA negative q).1 := continuous_fst.comp hA
  have h1 : Continuous fun q => (cA negative q).2.1 := continuous_fst.comp (continuous_snd.comp hA)
  have h2 : Continuous fun q => (cA negative q).2.2 := continuous_snd.comp (continuous_snd.comp hA)
  have hd : Continuous fun q : (ℝ × ℂ) × ℝ => q.2 := continuous_snd
  have hQ : Continuous fun q => Real.sqrt ((cA negative q).1 ^ 2 + q.2 ^ 2) :=
    ((hσ.pow 2).add (hd.pow 2)).sqrt
  have hr1 : Continuous fun q => collarRadius1 q.2 (cA negative q).1 :=
    (continuous_const.add ((hσ.add hQ).div_const 2)).sub hd
  have hr2 : Continuous fun q => collarRadius2 q.2 (cA negative q).1 :=
    (continuous_const.add ((hσ.neg.add hQ).div_const 2)).sub hd
  exact (hr1.smul (he.comp h1)).prodMk (hr2.smul (he.comp h2))

/-! ### The explicit inverse: polar coordinates followed by an algebraic core -/

/-- Radii and windowed phases. -/
def polarCoords (c₁ c₂ : ℝ) (x : Ambient) : ℝ × ℝ × ℝ × ℝ := (‖x.1‖, ‖x.2‖, argAt c₁ x.1, argAt c₂ x.2)

/-- The algebraic part of the inverse. -/
def collarInvCore (negative : Bool) (y : ℝ × ℝ × ℝ × ℝ) : (ℝ × ℂ) × ℝ :=
  let r := collarRadialInv y.1 y.2.1
  let a := collarAngleInv negative r.2 (r.1, y.2.2.1, y.2.2.2)
  let b := collarBaseInv negative r.2 (a.1, a.2.1)
  (((b.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2, ⟨b.2, a.2.2⟩), r.2)

theorem collarInv_eq (negative : Bool) (c₁ c₂ : ℝ) (x : Ambient) :
    collarInv negative c₁ c₂ x = collarInvCore negative (polarCoords c₁ c₂ x) := rfl

/-- Both phases lie in the slit windows. -/
def phaseDom (c₁ c₂ : ℝ) : Set Ambient :=
  {x | x.1 * (Circle.exp (-c₁) : ℂ) ∈ Complex.slitPlane ∧ x.2 * (Circle.exp (-c₂) : ℂ) ∈ Complex.slitPlane}

theorem isOpen_phaseDom (c₁ c₂ : ℝ) : IsOpen (phaseDom c₁ c₂) :=
  (Complex.isOpen_slitPlane.preimage (continuous_fst.mul continuous_const)).inter
    (Complex.isOpen_slitPlane.preimage (continuous_snd.mul continuous_const))

theorem cda_argAt (c : ℝ) {z : ℂ} (hz : z * (Circle.exp (-c) : ℂ) ∈ Complex.slitPlane) :
    ContDiffAt ℝ ∞ (argAt c) z := by
  have hlog : ContDiffAt ℝ ∞ Complex.log (z * (Circle.exp (-c) : ℂ)) := (Complex.contDiffAt_log hz).restrict_scalars ℝ
  have hm : ContDiffAt ℝ ∞ (fun w : ℂ => w * (Circle.exp (-c) : ℂ)) z := (contDiff_id.mul contDiff_const).contDiffAt
  have : argAt c = fun w => c + (Complex.log (w * (Circle.exp (-c) : ℂ))).im := by
    funext w; unfold argAt; rw [Complex.log_im]
  have hc : ContDiffAt ℝ ∞ (fun w : ℂ => Complex.log (w * (Circle.exp (-c) : ℂ))) z :=
    ContDiffAt.comp (g := Complex.log) (f := fun w : ℂ => w * (Circle.exp (-c) : ℂ)) z hlog hm
  rw [this]
  exact contDiffAt_const.add (Complex.imCLM.contDiff.contDiffAt.comp z hc)

theorem phaseDom_ne {c₁ c₂ : ℝ} {x : Ambient} (hx : x ∈ phaseDom c₁ c₂) : x.1 ≠ 0 ∧ x.2 ≠ 0 :=
  ⟨fun h => Complex.slitPlane_ne_zero hx.1 (by rw [h, zero_mul]),
    fun h => Complex.slitPlane_ne_zero hx.2 (by rw [h, zero_mul])⟩

theorem cda_polarCoords {c₁ c₂ : ℝ} {x : Ambient} (hx : x ∈ phaseDom c₁ c₂) :
    ContDiffAt ℝ ∞ (polarCoords c₁ c₂) x := by
  obtain ⟨h1, h2⟩ := phaseDom_ne hx
  exact ((contDiffAt_norm ℝ h1).comp x contDiffAt_fst).prodMk (((contDiffAt_norm ℝ h2).comp x contDiffAt_snd).prodMk
    (((cda_argAt c₁ hx.1).comp x contDiffAt_fst).prodMk ((cda_argAt c₂ hx.2).comp x contDiffAt_snd)))

section mk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {U W : E → ℝ} {x : E}

omit [NormedAddCommGroup E] [NormedSpace ℝ E] in
theorem complexMk_eq : (fun y => (⟨U y, W y⟩ : ℂ)) = fun y => (U y : ℂ) + (W y : ℂ) * Complex.I := by
  funext y; apply Complex.ext <;> simp

theorem cda_complexMk (hU : ContDiffAt ℝ ∞ U x) (hW : ContDiffAt ℝ ∞ W x) :
    ContDiffAt ℝ ∞ (fun y => (⟨U y, W y⟩ : ℂ)) x := by
  rw [complexMk_eq]
  exact (Complex.ofRealCLM.contDiff.contDiffAt.comp x hU).add
    ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hW).mul contDiffAt_const)

omit [NormedSpace ℝ E] in
theorem continuous_complexMk (hU : Continuous U) (hW : Continuous W) : Continuous (fun y => (⟨U y, W y⟩ : ℂ)) := by
  rw [complexMk_eq]
  exact (Complex.continuous_ofReal.comp hU).add ((Complex.continuous_ofReal.comp hW).mul continuous_const)

end mk

/-- The depth read from radii. -/
def radDepth (y : ℝ × ℝ × ℝ × ℝ) : ℝ := (collarRadialInv y.1 y.2.1).2

/-- The radicand of the radial inverse. -/
def radRadicand (y : ℝ × ℝ × ℝ × ℝ) : ℝ := (y.1 + y.2.1 - 2 * normalRadius) ^ 2 + 3 * (y.1 - y.2.1) ^ 2

theorem collarInvCore_eq (negative : Bool) : collarInvCore negative = fun y =>
    let σ := y.1 - y.2.1
    let d := radDepth y
    let v := y.2.2.2 + epsilon negative * y.2.2.1 - phaseConstant negative
    let θ := y.2.2.1 - epsilon negative * smoothWeight d σ * v
    let b := collarBaseInv negative d (σ, θ)
    (((b.1 - leftParameter negative) / (rightParameter negative - leftParameter negative) / 2, ⟨b.2, v⟩), d) := rfl

theorem cda_collarInvCore (negative : Bool) {y : ℝ × ℝ × ℝ × ℝ} (hR : radRadicand y ≠ 0) (hd : radDepth y ≠ 0) :
    ContDiffAt ℝ ∞ (collarInvCore negative) y := by
  have hρ1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.1) y := contDiffAt_fst
  have hρ2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1) y := contDiffAt_snd.fst
  have ha1 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1) y := contDiffAt_snd.snd.fst
  have ha2 : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2) y := contDiffAt_snd.snd.snd
  have hσ := hρ1.sub hρ2
  have hm : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.1 + y.2.1 - 2 * normalRadius) y := (hρ1.add hρ2).sub contDiffAt_const
  have hD : ContDiffAt ℝ ∞ radDepth y := by
    have : radDepth = fun y => (-2 * (y.1 + y.2.1 - 2 * normalRadius) +
        Real.sqrt ((y.1 + y.2.1 - 2 * normalRadius) ^ 2 + 3 * (y.1 - y.2.1) ^ 2)) / 3 := rfl
    rw [this]
    exact ((contDiffAt_const.mul hm).add (((hm.pow 2).add (contDiffAt_const.mul (hσ.pow 2))).sqrt hR)).div_const 3
  have hv : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2 + epsilon negative * y.2.2.1 - phaseConstant negative) y :=
    (ha2.add (contDiffAt_const.mul ha1)).sub contDiffAt_const
  have hθ : ContDiffAt ℝ ∞ (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1 - epsilon negative * smoothWeight (radDepth y) (y.1 - y.2.1) *
      (y.2.2.2 + epsilon negative * y.2.2.1 - phaseConstant negative)) y :=
    ha1.sub ((contDiffAt_const.mul (cda_smoothWeight hD hσ hd)).mul hv)
  have hRL := (right_sub_left_pos negative).ne'
  rw [collarInvCore_eq]
  cases negative
  · simp only [collarBaseInv, Bool.false_eq_true, ite_false]
    exact ((((hσ.neg.sub contDiffAt_const).div_const _).div_const 2).prodMk (cda_complexMk
      ((contDiffAt_const.mul hθ).sub contDiffAt_const) hv)).prodMk hD
  · simp only [collarBaseInv, ite_true]
    have hG := cda_smoothGraph hD (hθ.sub hσ) hd
    have hu := (hθ.add hσ).sub hG
    exact (((((hθ.sub hσ).sub (hu.div_const 2)).sub contDiffAt_const).div_const _).div_const 2 |>.prodMk
      (cda_complexMk hu hv)).prodMk hD

theorem continuous_collarInvCore (negative : Bool) : Continuous (collarInvCore negative) := by
  have hρ1 : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.1) := continuous_fst
  have hρ2 : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.2.1) := continuous_snd.fst
  have ha1 : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1) := continuous_snd.snd.fst
  have ha2 : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2) := continuous_snd.snd.snd
  have hD : Continuous radDepth := by
    have : radDepth = fun y => (-2 * (y.1 + y.2.1 - 2 * normalRadius) +
        Real.sqrt ((y.1 + y.2.1 - 2 * normalRadius) ^ 2 + 3 * (y.1 - y.2.1) ^ 2)) / 3 := rfl
    rw [this]; fun_prop
  have hv : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.2 + epsilon negative * y.2.2.1 - phaseConstant negative) := by
    fun_prop
  have hW : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => smoothWeight (radDepth y) (y.1 - y.2.1)) := by
    unfold smoothWeight; fun_prop
  have hθ : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => y.2.2.1 - epsilon negative * smoothWeight (radDepth y) (y.1 - y.2.1) *
      (y.2.2.2 + epsilon negative * y.2.2.1 - phaseConstant negative)) := by fun_prop
  rw [collarInvCore_eq]
  cases negative
  · simp only [collarBaseInv, Bool.false_eq_true, ite_false]
    refine (Continuous.prodMk ?_ (continuous_complexMk ?_ hv)).prodMk hD
    · fun_prop
    · fun_prop
  · simp only [collarBaseInv, ite_true]
    have hG : Continuous (fun y : ℝ × ℝ × ℝ × ℝ => smoothGraph (radDepth y)
        (y.2.2.1 - epsilon true * smoothWeight (radDepth y) (y.1 - y.2.1) *
          (y.2.2.2 + epsilon true * y.2.2.1 - phaseConstant true) - (y.1 - y.2.1))) := by
      unfold smoothGraph smoothMax; fun_prop
    refine (Continuous.prodMk ?_ (continuous_complexMk ?_ hv)).prodMk hD
    · fun_prop
    · fun_prop

theorem continuousOn_collarInv (negative : Bool) (c₁ c₂ : ℝ) :
    ContinuousOn (collarInv negative c₁ c₂) (phaseDom c₁ c₂) := fun _ hx =>
  ((continuous_collarInvCore negative).continuousAt.comp (cda_polarCoords hx).continuousAt).continuousWithinAt

theorem cda_collarInv (negative : Bool) {c₁ c₂ : ℝ} {x : Ambient} (hx : x ∈ phaseDom c₁ c₂)
    (hR : radRadicand (polarCoords c₁ c₂ x) ≠ 0) (hd : radDepth (polarCoords c₁ c₂ x) ≠ 0) :
    ContDiffAt ℝ ∞ (collarInv negative c₁ c₂) x :=
  (cda_collarInvCore negative hR hd).comp x (cda_polarCoords hx)

/-! ### Windows and bounds -/

/-- The good region around the centre: strict sigma bound, small depth, both phases in their windows. -/
def collarGood (negative : Bool) (c₁ c₂ : ℝ) (p : (ℝ × ℂ) × ℝ) : Prop :=
  |(cA negative p).1| < gap ∧ |p.2| < normalRadius / 2 ∧ |(cA negative p).2.1 - c₁| < Real.pi ∧
    |(cA negative p).2.2 - c₂| < Real.pi

theorem isOpen_collarGood (negative : Bool) (c₁ c₂ : ℝ) : IsOpen {p | collarGood negative c₁ c₂ p} := by
  have hA := continuous_cA negative
  have h0 : Continuous fun p => (cA negative p).1 := continuous_fst.comp hA
  have h1 : Continuous fun p => (cA negative p).2.1 := continuous_fst.comp (continuous_snd.comp hA)
  have h2 : Continuous fun p => (cA negative p).2.2 := continuous_snd.comp (continuous_snd.comp hA)
  exact (isOpen_lt h0.abs continuous_const).inter ((isOpen_lt continuous_snd.abs continuous_const).inter
    ((isOpen_lt (h1.sub continuous_const).abs continuous_const).inter (isOpen_lt (h2.sub continuous_const).abs continuous_const)))

theorem norm_polar {r a : ℝ} (hr : 0 ≤ r) : ‖r • (Circle.exp a : ℂ)‖ = r := by
  rw [norm_smul, Circle.norm_coe, mul_one, Real.norm_of_nonneg hr]

theorem gap_lt_port : normalRadius + gap = portRadius := by unfold gap; ring

section good

variable {negative : Bool} {c₁ c₂ : ℝ} {p : (ℝ × ℂ) × ℝ}

theorem good_radii (hg : collarGood negative c₁ c₂ p) (hd : 0 ≤ p.2) :
    0 < collarRadius1 p.2 (cA negative p).1 ∧ 0 < collarRadius2 p.2 (cA negative p).1 ∧
    collarRadius1 p.2 (cA negative p).1 < portRadius ∧ collarRadius2 p.2 (cA negative p).1 < portRadius := by
  obtain ⟨h1, h2, h3, h4, -⟩ := collarRadius_bounds hd (cA negative p).1
  have hσ := hg.1
  have hdn := (abs_lt.mp hg.2.1).2
  have hnR : normalRadius = 1 / 8 := rfl
  have hpR : portRadius = 1 / 4 := rfl
  rw [gap_val] at hσ
  rw [hnR] at h1 h2 h3 h4 hdn
  rw [hpR]
  refine ⟨by linarith, by linarith, by linarith, by linarith⟩

theorem good_norms (hg : collarGood negative c₁ c₂ p) (hd : 0 ≤ p.2) :
    ‖(collarReal negative p).1‖ = collarRadius1 p.2 (cA negative p).1 ∧
    ‖(collarReal negative p).2‖ = collarRadius2 p.2 (cA negative p).1 := by
  obtain ⟨h1, h2, -, -⟩ := good_radii hg hd
  rw [collarReal_eq]
  exact ⟨norm_polar h1.le, norm_polar h2.le⟩

theorem good_cross (hg : collarGood negative c₁ c₂ p) (hd : 0 ≤ p.2) :
    collarReal negative p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius := by
  obtain ⟨n1, n2⟩ := good_norms hg hd
  obtain ⟨-, -, h3, h4⟩ := good_radii hg hd
  obtain ⟨-, -, -, -, h5⟩ := collarRadius_bounds hd (cA negative p).1
  have hnR : normalRadius = 1 / 8 := rfl
  rcases h5 with h5 | h5
  · right; refine ⟨?_, by rw [n2]; exact h4.le⟩
    rw [n1, hnR]; rw [hnR] at h5; linarith
  · left; refine ⟨by rw [n1]; exact h3.le, ?_⟩
    rw [n2, hnR]; rw [hnR] at h5; linarith

theorem polar_slit {r a c : ℝ} (hr : 0 < r) (ha : |a - c| < Real.pi) :
    r • (Circle.exp a : ℂ) * (Circle.exp (-c) : ℂ) ∈ Complex.slitPlane := by
  rw [Complex.mem_slitPlane_iff_arg]
  have hz : r • (Circle.exp a : ℂ) * (Circle.exp (-c) : ℂ) ≠ 0 := by
    rw [Complex.real_smul]
    exact mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr hr.ne') (Circle.coe_ne_zero _)) (Circle.coe_ne_zero _)
  refine ⟨?_, hz⟩
  have := argAt_polar hr ha
  unfold argAt at this
  intro h
  rw [h] at this
  obtain ⟨h1, h2⟩ := abs_lt.mp ha
  linarith

theorem good_phaseDom (hg : collarGood negative c₁ c₂ p) (hd : 0 ≤ p.2) :
    collarReal negative p ∈ phaseDom c₁ c₂ := by
  obtain ⟨h1, h2, -, -⟩ := good_radii hg hd
  rw [collarReal_eq]
  exact ⟨polar_slit h1 hg.2.2.1, polar_slit h2 hg.2.2.2⟩

theorem good_leftInv (hg : collarGood negative c₁ c₂ p) (hd : 0 ≤ p.2) :
    collarInv negative c₁ c₂ (collarReal negative p) = p := by
  obtain ⟨h1, h2, -, -⟩ := good_radii hg hd
  exact collarInv_collarReal negative c₁ c₂ p h1 h2 hg.2.2.1 hg.2.2.2

end good

theorem cross_depth_nonneg (negative : Bool) (c₁ c₂ : ℝ) {x : Ambient}
    (hx : x ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius) : 0 ≤ (collarInv negative c₁ c₂ x).2 := by
  change 0 ≤ (collarRadialInv ‖x.1‖ ‖x.2‖).2
  apply collarRadialInv_nonneg
  rcases hx with hx | hx
  · exact Or.inr hx.2
  · exact Or.inl hx.1

theorem collar_radicand (σ d : ℝ) (hd : 0 < d) :
    0 < (collarRadius1 d σ + collarRadius2 d σ - 2 * normalRadius) ^ 2 +
      3 * (collarRadius1 d σ - collarRadius2 d σ) ^ 2 := by
  obtain ⟨-, h2, -⟩ := sqrt_sum_bounds σ d
  rw [abs_of_pos hd] at h2
  have hQ2 : Real.sqrt (σ ^ 2 + d ^ 2) ^ 2 = σ ^ 2 + d ^ 2 := Real.sq_sqrt (by positivity)
  have he : (collarRadius1 d σ + collarRadius2 d σ - 2 * normalRadius) ^ 2 +
      3 * (collarRadius1 d σ - collarRadius2 d σ) ^ 2 = (2 * Real.sqrt (σ ^ 2 + d ^ 2) - d) ^ 2 := by
    unfold collarRadius1 collarRadius2
    nlinarith [hQ2]
  rw [he]
  have : 0 < 2 * Real.sqrt (σ ^ 2 + d ^ 2) - d := by linarith
  positivity

/-! ### The sigma bound at the centre -/

theorem centre_sigma (negative : Bool) {τ : ℝ} {ζ : ℂ} (hτ : τ ∈ Ioo (0 : ℝ) (1 / 2)) (hu : |ζ.re| < gap / 2) :
    |(cA negative ((τ, ζ), 0)).1| < gap := by
  rw [cA_fst]
  unfold cB
  rw [collarBase_zero]
  have hs := cS_eq negative ((τ, ζ), 0)
  set s := cS negative ((τ, ζ), 0) with hsdef
  simp only at hs
  have hg := BoundaryPeriodicLocal.gap_pos
  obtain ⟨hu1, hu2⟩ := abs_lt.mp hu
  have hπ := Real.pi_pos
  cases negative
  · change |-s| < gap
    simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, Bool.false_eq_true,
      ite_false] at hs
    rw [abs_lt]
    constructor <;> nlinarith [hτ.1, hτ.2]
  · change |(BoundaryPeriodicLocal.negativeBaseMap (s, ζ.re)).1| < gap
    simp only [BoundaryPeriodicLocal.leftParameter, BoundaryPeriodicLocal.rightParameter, ite_true] at hs
    have hsl : Real.pi / 2 - gap < s := by nlinarith [hτ.1]
    have hsr : s < 3 * Real.pi / 2 + gap := by nlinarith [hτ.2]
    unfold BoundaryPeriodicLocal.negativeBaseMap
    simp only
    rw [abs_lt]
    by_cases hl : s + ζ.re / 2 ≤ Real.pi / 2
    · rw [BoundaryLocalFlowbox.graph_left hl]
      constructor <;> linarith
    · by_cases hr : s + ζ.re / 2 ≤ 3 * Real.pi / 2
      · rw [BoundaryLocalFlowbox.graph_middle (le_of_not_ge hl) hr]
        constructor <;> linarith
      · rw [BoundaryLocalFlowbox.graph_right (le_of_not_ge hr)]
        constructor <;> linarith

/-! ### The half-collar map into the ORIGINAL parent block -/

section package

variable {n : ℕ} (sign : Fin n → Bool) (k : Fin n) {c₁ c₂ : ℝ} {V : Set (ℝ × ℂ)} {ε : ℝ}

theorem ico_good (hε : 0 < ε) (hgood : ∀ p ∈ V ×ˢ Ioo (-ε) ε, collarGood (sign k) c₁ c₂ p)
    (p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ))) :
    collarGood (sign k) c₁ c₂ p ∧ 0 ≤ (p : (ℝ × ℂ) × ℝ).2 :=
  ⟨hgood p ⟨p.2.1, by linarith [p.2.2.1], p.2.2.2⟩, p.2.2.1⟩

/-- **The half-collar**: the ORIGINAL patch point of the regularized realization. -/
def halfCollar (hε : 0 < ε) (hgood : ∀ p ∈ V ×ˢ Ioo (-ε) ε, collarGood (sign k) c₁ c₂ p)
    (p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ))) : FiniteKinkPlumbing.Space sign :=
  FiniteKinkPlumbing.localInclusion sign k
    ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
      ⟨collarReal (sign k) p, good_cross (ico_good sign k hε hgood p).1 (ico_good sign k hε hgood p).2⟩)

/-- The realization image, inside the closed cross. -/
def halfImage (c₁ c₂ : ℝ) (V : Set (ℝ × ℂ)) (ε : ℝ) : Set (KinkyPlumbing.closedCrossSet normalRadius portRadius) :=
  {y | (y : Ambient) ∈ phaseDom c₁ c₂ ∧ collarInv (sign k) c₁ c₂ y ∈ V ×ˢ Ioo (-ε) ε}

theorem isOpen_halfImage (hV : IsOpen V) : IsOpen (halfImage sign k c₁ c₂ V ε) :=
  ((continuousOn_collarInv (sign k) c₁ c₂).isOpen_inter_preimage (isOpen_phaseDom c₁ c₂)
    (hV.prod isOpen_Ioo)).preimage continuous_subtype_val

/-- The half-collar parameters are homeomorphic to the realization image, with the explicit inverse. -/
def halfHomeo (hε : 0 < ε) (hgood : ∀ p ∈ V ×ˢ Ioo (-ε) ε, collarGood (sign k) c₁ c₂ p) :
    (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) ≃ₜ halfImage sign k c₁ c₂ V ε where
  toFun p := ⟨⟨collarReal (sign k) p, good_cross (ico_good sign k hε hgood p).1 (ico_good sign k hε hgood p).2⟩,
    good_phaseDom (ico_good sign k hε hgood p).1 (ico_good sign k hε hgood p).2, by
      change collarInv (sign k) c₁ c₂ (collarReal (sign k) p) ∈ _
      rw [good_leftInv (ico_good sign k hε hgood p).1 (ico_good sign k hε hgood p).2]
      exact ⟨p.2.1, by linarith [p.2.2.1], p.2.2.2⟩⟩
  invFun y := ⟨collarInv (sign k) c₁ c₂ y.1.1, y.2.2.1, cross_depth_nonneg (sign k) c₁ c₂ y.1.2, y.2.2.2.2⟩
  left_inv p := Subtype.ext (good_leftInv (ico_good sign k hε hgood p).1 (ico_good sign k hε hgood p).2)
  right_inv y := Subtype.ext (Subtype.ext (collarReal_collarInv (sign k) c₁ c₂ y.1.1))
  continuous_toFun :=
    (((continuous_collarReal (sign k)).comp continuous_subtype_val).subtype_mk _).subtype_mk _
  continuous_invFun :=
    ((continuousOn_collarInv (sign k) c₁ c₂).comp_continuous (continuous_subtype_val.comp continuous_subtype_val)
      (fun y => y.2.1)).subtype_mk _

/-- Patch points with both realization norms below `portRadius` are not port points. -/
theorem collar_not_port (x : KinkyPlumbing.closedCrossSet normalRadius portRadius)
    (h1 : ‖(x : Ambient).1‖ < portRadius) (h2 : ‖(x : Ambient).2‖ < portRadius) :
    (⟨k, (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm x⟩ :
      FiniteKinkPlumbing.LocalPatches sign) ∉ range (FiniteKinkPlumbing.localPorts sign) := by
  rintro ⟨⟨⟨j, b⟩, t⟩, he⟩
  have hj : j = k := congrArg Sigma.fst he
  subst hj
  have heq : GlobalSelfPlumbing.localPorts (sign j) (b, t) =
      (KinkyPlumbing.closedPlumbingHomeomorph (sign j) (by norm_num : normalRadius ≤ portRadius)).symm x :=
    eq_of_heq (Sigma.mk.inj he).2
  have hr := congrArg (KinkyPlumbing.closedRealization (sign j) (by norm_num : normalRadius ≤ portRadius)) heq
  rw [realization_localPorts, realization_symm sign j x] at hr
  have ht := mem_sphere_zero_iff_norm.mp t.1.2
  cases b
  · simp only [Bool.false_eq_true, ite_false] at hr
    rw [← hr] at h1
    exact absurd h1 (by rw [ht]; exact lt_irrefl _)
  · simp only [ite_true, KinkyPlumbing.signedSwap_apply] at hr
    rw [← hr] at h2
    simp only [norm_planeTwist] at h2
    exact absurd h2 (by rw [ht]; exact lt_irrefl _)

/-- **The half-collar is an open embedding into the ORIGINAL parent block, boundary included.** -/
theorem isOpenEmbedding_halfCollar (hV : IsOpen V) (hε : 0 < ε)
    (hgood : ∀ p ∈ V ×ˢ Ioo (-ε) ε, collarGood (sign k) c₁ c₂ p) :
    IsOpenEmbedding (halfCollar sign k hε hgood) := by
  have hf : IsOpenEmbedding (fun p => ((halfHomeo sign k hε hgood p : halfImage sign k c₁ c₂ V ε) :
      KinkyPlumbing.closedCrossSet normalRadius portRadius)) :=
    (isOpen_halfImage sign k hV).isOpenEmbedding_subtypeVal.comp (halfHomeo sign k hε hgood).isOpenEmbedding
  have hg := (KinkyPlumbing.closedPlumbingHomeomorph (sign k)
    (by norm_num : normalRadius ≤ portRadius)).symm.isOpenEmbedding.comp hf
  have hnp : ∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
      (⟨k, (KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
        ((halfHomeo sign k hε hgood p : halfImage sign k c₁ c₂ V ε) :
          KinkyPlumbing.closedCrossSet normalRadius portRadius)⟩ :
        FiniteKinkPlumbing.LocalPatches sign) ∉ range (FiniteKinkPlumbing.localPorts sign) := fun p => by
    obtain ⟨hg', hd⟩ := ico_good sign k hε hgood p
    obtain ⟨n1, n2⟩ := good_norms hg' hd
    obtain ⟨-, -, r1, r2⟩ := good_radii hg' hd
    exact collar_not_port sign k _ (by change ‖(collarReal (sign k) p).1‖ < _; rw [n1]; exact r1)
      (by change ‖(collarReal (sign k) p).2‖ < _; rw [n2]; exact r2)
  let j : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) → AdjunctionOffTrace.CellAway (FiniteKinkPlumbing.localPorts sign) :=
    fun p => ⟨_, hnp p⟩
  have hj : IsOpenEmbedding j :=
    IsOpenEmbedding.of_comp _
      (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range.isOpen_compl.isOpenEmbedding_subtypeVal
      (IsOpenEmbedding.sigmaMk.comp hg)
  exact (AdjunctionOffTrace.isOpenEmbedding_cellAwayMap (FiniteKinkPlumbing.localPorts sign)
    FiniteKinkPorts.outsidePort (FiniteKinkPorts.injective_outsidePort n)
    (FiniteKinkPlumbing.isClosedEmbedding_localPorts sign).isClosed_range).comp hj

end package

/-! ### The frozen target -/

/-- The half-collar statement for an arbitrary actual block, kink and child count. -/
theorem halfCollar_exists {n : ℕ} (sign : Fin n → Bool) (count : Fin n → ℕ) (k : Fin n) (τ₀ : ℝ) (ζ₀ : ℂ)
    (hτ : τ₀ ∈ Ioo (0 : ℝ) (1 / 2)) (hζ : ‖ζ₀‖ < ExplicitFiniteGeneratorTubes.radius sign k) :
    ∃ ε : ℝ, 0 < ε ∧ ∃ V : Set (ℝ × ℂ), IsOpen V ∧ (τ₀, ζ₀) ∈ V ∧
      V ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (ExplicitFiniteGeneratorTubes.radius sign k) ∧
      ∃ c₁ c₂ : ℝ, ∃ C : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)) → FiniteKinkPlumbing.Space sign,
        IsOpenEmbedding C ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
          ∃ h : collarReal (sign k) p ∈ KinkyPlumbing.closedCrossSet normalRadius portRadius,
            C p = FiniteKinkPlumbing.localInclusion sign k
              ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm ⟨_, h⟩)) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), (p : (ℝ × ℂ) × ℝ).2 = 0 →
          ∃ a : FiniteKinkPorts.OuterTorus (count k),
            a.1 = (FiniteOuterCoordinates.circleCoordinate (count k)).symm (((p : (ℝ × ℂ) × ℝ).1.1 : ℝ) : loopCircle) ∧
            (a.2 : ℂ) = (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • (p : (ℝ × ℂ) × ℝ).1.2 ∧
            C p = CoreFramedTubeBridge.explicitAttachMap sign count k a) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)),
          C p ∈ FiniteKinkBoundary.boundarySet sign ↔ (p : (ℝ × ℂ) × ℝ).2 = 0) ∧
        (∀ p : (V ×ˢ Ico (0 : ℝ) ε : Set ((ℝ × ℂ) × ℝ)), 0 < (p : (ℝ × ℂ) × ℝ).2 →
          C p ∈ blockInterior sign ∧
          ∃ h : collarReal (sign k) p ∈ GlobalPlumbingInteriorCharts.localSource,
            C p = FiniteNormalGerms.localChart sign k ⟨_, h⟩) ∧
        (∀ p ∈ V ×ˢ Ico (0 : ℝ) ε, collarInv (sign k) c₁ c₂ (collarReal (sign k) p) = p) ∧
        ContinuousOn (collarInv (sign k) c₁ c₂) (collarReal (sign k) '' (V ×ˢ Ico (0 : ℝ) ε)) ∧
        IsOpen (collarReal (sign k) '' (V ×ˢ Ioo (0 : ℝ) ε)) ∧
        ContDiffOn ℝ ∞ (collarReal (sign k)) (V ×ˢ Ioo (0 : ℝ) ε) ∧
        ContDiffOn ℝ ∞ (collarInv (sign k) c₁ c₂) (collarReal (sign k) '' (V ×ˢ Ioo (0 : ℝ) ε)) := by
  have hδ := ExplicitFiniteGeneratorTubes.radius_pos sign k
  have hδlt := seamRadius_lt n sign k
  have hu : |ζ₀.re| < gap / 2 := by
    rw [gap_val]
    calc |ζ₀.re| ≤ ‖ζ₀‖ := Complex.abs_re_le_norm ζ₀
      _ < _ := hζ
      _ < _ := hδlt
      _ = 1 / 8 / 2 := by norm_num
  set c₁ := (cA (sign k) ((τ₀, ζ₀), 0)).2.1 with hc₁
  set c₂ := (cA (sign k) ((τ₀, ζ₀), 0)).2.2 with hc₂
  set O : Set ((ℝ × ℂ) × ℝ) := {p | p.1 ∈ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (ExplicitFiniteGeneratorTubes.radius sign k) ∧
    collarGood (sign k) c₁ c₂ p} with hOdef
  have hO : IsOpen O := ((isOpen_Ioo.prod isOpen_ball).preimage continuous_fst).inter (isOpen_collarGood _ _ _)
  have hp₀ : ((τ₀, ζ₀), (0 : ℝ)) ∈ O := by
    refine ⟨⟨hτ, mem_ball_zero_iff.mpr hζ⟩, centre_sigma (sign k) hτ hu, ?_, ?_, ?_⟩
    · rw [abs_zero]; norm_num [normalRadius]
    · rw [sub_self, abs_zero]; exact Real.pi_pos
    · rw [sub_self, abs_zero]; exact Real.pi_pos
  obtain ⟨U, hU, W, hW, hUW⟩ := mem_nhds_prod_iff.mp (hO.mem_nhds hp₀)
  obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.mp hW
  have hO' : ∀ p ∈ interior U ×ˢ Ioo (-ε) ε, p ∈ O := fun p hp =>
    hUW ⟨interior_subset hp.1, hεW (by rw [Metric.mem_ball, Real.dist_eq, sub_zero]; exact abs_lt.mpr hp.2)⟩
  have hgood : ∀ p ∈ interior U ×ˢ Ioo (-ε) ε, collarGood (sign k) c₁ c₂ p := fun p hp => (hO' p hp).2
  have hVsub : interior U ⊆ Ioo (0 : ℝ) (1 / 2) ×ˢ ball (0 : ℂ) (ExplicitFiniteGeneratorTubes.radius sign k) :=
    fun q hq => (hO' (q, 0) ⟨hq, by constructor <;> linarith⟩).1
  have hIoo : ∀ p ∈ interior U ×ˢ Ioo (0 : ℝ) ε, p ∈ interior U ×ˢ Ioo (-ε) ε :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  have hIco : ∀ p ∈ interior U ×ˢ Ico (0 : ℝ) ε, p ∈ interior U ×ˢ Ioo (-ε) ε :=
    fun p hp => ⟨hp.1, by linarith [hp.2.1], hp.2.2⟩
  refine ⟨ε, hε, interior U, isOpen_interior, mem_interior_iff_mem_nhds.mpr hU, hVsub, c₁, c₂,
    halfCollar sign k hε hgood, isOpenEmbedding_halfCollar sign k isOpen_interior hε hgood,
    fun p => ⟨_, rfl⟩, ?_, ?_, ?_, fun p hp => good_leftInv (hgood p (hIco p hp)) hp.2.1, ?_, ?_, ?_, ?_⟩
  · -- depth zero: the ORIGINAL attaching map
    rintro ⟨⟨⟨τ, ζ⟩, d⟩, hp⟩ (hd0 : d = 0)
    subst hd0
    have hτ' : τ ∈ Icc (0 : ℝ) (1 / 2) := ⟨(hVsub hp.1).1.1.le, (hVsub hp.1).1.2.le⟩
    have hζ' : ‖ζ‖ < ExplicitFiniteGeneratorTubes.radius sign k := mem_ball_zero_iff.mp (hVsub hp.1).2
    have hnn : (normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • ζ ∈ closedBall (0 : ℂ) normalRadius := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (by positivity)]
      calc normalRadius / ExplicitFiniteGeneratorTubes.radius sign k * ‖ζ‖
          ≤ normalRadius / ExplicitFiniteGeneratorTubes.radius sign k * ExplicitFiniteGeneratorTubes.radius sign k :=
            mul_le_mul_of_nonneg_left hζ'.le (by positivity)
        _ = normalRadius := div_mul_cancel₀ _ hδ.ne'
    obtain ⟨h, he⟩ := localArcFormula sign count k τ hτ' ⟨_, hnn⟩
    have hz : (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) •
        ((normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • ζ) = ζ := by
      rw [smul_smul, div_mul_div_cancel₀ (by norm_num [normalRadius]), div_self hδ.ne', one_smul]
    refine ⟨((FiniteOuterCoordinates.circleCoordinate (count k)).symm (τ : loopCircle), ⟨_, hnn⟩), rfl, rfl, ?_⟩
    rw [he]
    exact congrArg (fun y => FiniteKinkPlumbing.localInclusion sign k
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm y))
      (Subtype.ext (show collarReal (sign k) ((τ, ζ), 0) = collarReal (sign k)
        ((τ, (ExplicitFiniteGeneratorTubes.radius sign k / normalRadius) •
          ((normalRadius / ExplicitFiniteGeneratorTubes.radius sign k) • ζ)), 0) by rw [hz]))
  · -- the physical boundary is exactly depth zero
    intro p
    obtain ⟨hg, hd⟩ := ico_good sign k hε hgood p
    obtain ⟨n1, n2⟩ := good_norms hg hd
    have hint := localInclusion_interior_iff sign k
      ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
        ⟨collarReal (sign k) p, good_cross hg hd⟩)
    rw [realization_symm] at hint
    change _ ↔ _ at hint
    have hb : halfCollar sign k hε hgood p ∈ FiniteKinkBoundary.boundarySet sign ↔
        ¬ halfCollar sign k hε hgood p ∈ blockInterior sign := by
      unfold blockInterior; rw [mem_compl_iff, not_not]
    rw [hb, show halfCollar sign k hε hgood p ∈ blockInterior sign ↔ _ from hint]
    change ¬ (‖(collarReal (sign k) p).1‖ < normalRadius ∨ ‖(collarReal (sign k) p).2‖ < normalRadius) ↔ _
    rw [n1, n2]
    have hnR : normalRadius = 1 / 8 := rfl
    constructor
    · intro hn
      by_contra hne
      have hpos : 0 < (p : (ℝ × ℂ) × ℝ).2 := lt_of_le_of_ne hd (Ne.symm hne)
      obtain ⟨-, -, -, -, h5⟩ := collarRadius_bounds hd (cA (sign k) p).1
      exact hn (h5.imp (fun h => by rw [hnR] at h ⊢; linarith) (fun h => by rw [hnR] at h ⊢; linarith))
    · intro h0
      have hz := collarRadius_zero_ge (cA (sign k) p).1
      rw [h0]
      rintro (h | h)
      · linarith [hz.1]
      · linarith [hz.2]
  · -- positive depth: block interior and the CP3 local chart
    intro p hpos
    obtain ⟨hg, hd⟩ := ico_good sign k hε hgood p
    obtain ⟨n1, n2⟩ := good_norms hg hd
    obtain ⟨-, -, r1, r2⟩ := good_radii hg hd
    obtain ⟨-, -, -, -, h5⟩ := collarRadius_bounds hd (cA (sign k) p).1
    have hnR : normalRadius = 1 / 8 := rfl
    have hsmall : collarRadius1 (p : (ℝ × ℂ) × ℝ).2 (cA (sign k) p).1 < normalRadius ∨
        collarRadius2 (p : (ℝ × ℂ) × ℝ).2 (cA (sign k) p).1 < normalRadius :=
      h5.imp (fun h => by rw [hnR] at h ⊢; linarith) (fun h => by rw [hnR] at h ⊢; linarith)
    refine ⟨?_, ?_, rfl⟩
    · have hint := localInclusion_interior_iff sign k
        ((KinkyPlumbing.closedPlumbingHomeomorph (sign k) (by norm_num : normalRadius ≤ portRadius)).symm
          ⟨collarReal (sign k) p, good_cross hg hd⟩)
      rw [realization_symm] at hint
      refine hint.mpr ?_
      change ‖(collarReal (sign k) p).1‖ < normalRadius ∨ ‖(collarReal (sign k) p).2‖ < normalRadius
      rw [n1, n2]
      exact hsmall
    · rcases hsmall with h | h
      · right; exact ⟨by rw [n1]; exact h, by rw [n2]; exact r2⟩
      · left; exact ⟨by rw [n1]; exact r1, by rw [n2]; exact h⟩
  · -- continuity of the explicit inverse on the image
    refine (continuousOn_collarInv (sign k) c₁ c₂).mono ?_
    rintro _ ⟨p, hp, rfl⟩
    exact good_phaseDom (hgood p (hIco p hp)) hp.2.1
  · -- the positive-depth image is open
    have hJ : collarReal (sign k) '' (interior U ×ˢ Ioo (0 : ℝ) ε) =
        phaseDom c₁ c₂ ∩ collarInv (sign k) c₁ c₂ ⁻¹' (interior U ×ˢ Ioo (0 : ℝ) ε) := by
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        refine ⟨good_phaseDom (hgood p (hIoo p hp)) hp.2.1.le, ?_⟩
        rw [mem_preimage, good_leftInv (hgood p (hIoo p hp)) hp.2.1.le]
        exact hp
      · rintro ⟨-, hp⟩
        exact ⟨_, hp, collarReal_collarInv _ _ _ x⟩
    rw [hJ]
    exact (continuousOn_collarInv _ _ _).isOpen_inter_preimage (isOpen_phaseDom _ _) (isOpen_interior.prod isOpen_Ioo)
  · -- forward smoothness at positive depth
    intro p hp
    exact (cda_collarReal (sign k) (ne_of_gt hp.2.1)).contDiffWithinAt
  · -- inverse smoothness at positive depth
    rintro _ ⟨p, hp, rfl⟩
    have hg := hgood p (hIoo p hp)
    have hd : 0 < p.2 := hp.2.1
    obtain ⟨n1, n2⟩ := good_norms hg hd.le
    have hR : radRadicand (polarCoords c₁ c₂ (collarReal (sign k) p)) ≠ 0 := by
      unfold radRadicand polarCoords
      simp only
      rw [n1, n2]
      exact (collar_radicand _ _ hd).ne'
    have hD : radDepth (polarCoords c₁ c₂ (collarReal (sign k) p)) ≠ 0 := by
      unfold radDepth polarCoords
      simp only
      rw [n1, n2, collarRadialInv_radius]
      exact hd.ne'
    exact (cda_collarInv (sign k) (good_phaseDom hg hd.le) hR hD).contDiffWithinAt

/-- **The original local-arc inward half-collar (frozen `localArcHalfCollarTarget`).** -/
theorem localArcHalfCollar_holds : localArcHalfCollarTarget := fun T w τ₀ ζ₀ hτ hζ =>
  halfCollar_exists (T.sign 1 (T.children 1 w).1) (fun _ => T.kinkCount 2 w) (T.children 1 w).2 τ₀ ζ₀ hτ hζ

end Poincare4D.ThreeStageSmoothAtlas
