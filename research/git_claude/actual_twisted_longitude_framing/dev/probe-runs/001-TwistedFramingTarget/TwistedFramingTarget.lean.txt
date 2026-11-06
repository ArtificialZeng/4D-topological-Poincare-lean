import TwistedClaspDiskTarget
import WhiteheadSpanningDiskTubeCollar

/-!
# CL-ACTUAL-TWISTED-LONGITUDE-FRAMING: frozen raw targets (standardness lane, S10 route certificate)

Freedman 1982, p. 425 (type II elements): a diagonal solid torus `B ≅ S¹ × D² × I` together with a flat disk `d`
"meeting `B` along `S¹ × (boundary point) × 1/2`". On p. 407, `d = δ + θ(δ)`, where `δ = Δ - int(collar)` and `Δ` is
the clasp disk bounded by the core. So `∂δ` is the inner edge of `Δ`'s own collar. In the original chart this edge is
`u ↦ tubeChart (u, R · collarNormal u)` (`WhiteheadSpanningDiskTubeCollar`, `WhiteheadSpanningDiskCollarRetained`).

The S10 route (`integration 0b7dd5669`) asked for a clasp disk bounded by the twisted zero-framed longitude
`twistedLongitude u = tubeChart (u, u.toCircle²)` instead. Design v2 of `actual_twisted_clasp_disk` (`fe0b8aa9b`)
proposed to get it from a fiberwise rotation of the tube that turns `collarNormal u` into `u.toCircle²`. These targets
test that proposal against the ORIGINAL objects.

* **`relativeFrame u = u.toCircle² · conj (collarNormal u)`.** This is the direction of the twisted longitude measured
  against the clasp disk's own inward collar normal. Both factors have norm one.
* **`relativeDegreeTwoTarget`.** `relativeFrame` has an explicit continuous real lift `ψ` with
  `ψ (σ + 2π) = ψ σ + 4π`. That is, its degree is exactly two.
* **`noCollarRotationTarget`.** No continuous `φ : S¹ → ℝ` satisfies `e^{iφ(u)} · collarNormal u = u.toCircle²`. So no
  fiberwise rotation of the original tube carries the disk-framed collar longitude onto the twisted longitude. Design
  v2's rotation `φ(·, 1)` does not exist.
* **`twistedLongitude_frameTarget`.** The literal relation of the two longitudes in the SAME chart:
  `twistedLongitude u = tubeChart (u, relativeFrame u · collarNormal u)`.

Not claimed:
- the classical linking number;
- the general statement that NO one-clasp disk bounded by `twistedLongitude` has a collar leaving the radius-one
  tube (this is a framing argument, recorded in the report as mathematics only);
- the framing integer of the Casson handle;
- any spanning disk, Casson standardness, DET or Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTwistedLongitudeFraming

open Set Metric Topology Real
open Poincare4D.BingShrinking.Whitehead (tubeChart collarNormal)
open Poincare4D.ActualTwistedClaspDisk (twistedLongitude)

/-- The twisted longitude's direction, measured against the original clasp disk's inward collar normal. -/
def relativeFrame (u : Real.Angle) : ℂ :=
  ((u.toCircle : ℂ) ^ 2) * (starRingEnd ℂ) (collarNormal u)

/-- **Relative degree two.** There is an explicit continuous real lift with increment `4π` per period. -/
def relativeDegreeTwoTarget : Prop :=
  ∃ ψ : ℝ → ℝ, Continuous ψ ∧ (∀ σ : ℝ, ψ (σ + 2 * π) = ψ σ + 4 * π) ∧
    ∀ σ : ℝ, relativeFrame (σ : Real.Angle) = Complex.exp ((ψ σ : ℂ) * Complex.I)

/-- **No collar rotation.** No fiberwise rotation turns the clasp disk's collar normal into the twisted direction. -/
def noCollarRotationTarget : Prop :=
  ¬ ∃ φ : Real.Angle → ℝ, Continuous φ ∧
    ∀ u : Real.Angle, Complex.exp ((φ u : ℂ) * Complex.I) * collarNormal u = ((u.toCircle : ℂ) ^ 2)

/-- **The two longitudes in the same chart.** -/
def twistedLongitude_frameTarget : Prop :=
  ∀ u : Real.Angle, twistedLongitude u = tubeChart (u, relativeFrame u * collarNormal u)

end Poincare4D.ActualTwistedLongitudeFraming
