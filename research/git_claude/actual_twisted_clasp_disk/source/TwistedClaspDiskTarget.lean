import DesignOpenCharts

/-!
# CL-ACTUAL-TWISTED-CLASP-DISK: frozen raw targets (standardness lane, S10 route)

Authorized by Codex root (`integration 0b7dd5669`, `CL-ACTUAL-DESIGN-DATUM/ROOT_REPLY.md`) and ACKed in `a0a48adcc`.
The route needs the ACTUAL clasp spanning disk, with boundary POINTWISE equal to the twisted zero-framed longitude of
the corrected prototype, together with the explicit mirror/gauge transport for the other sign. This is Freedman 1982
§6, p. 407: the immersed disk `Δ`, whose double points are simply clasps. The type II longitude disk is on p. 425.

* `twistedLongitude u = tubeChart (u, u.toCircle²)`. This is the `z = 1` boundary curve of the S4b prototype
  `signedTubeParam₀ false`, and definitionally `TwistedLongitude.twistedLongitude` of receipts 39/40.
* `IsClaspDisk γ Δ` is a map `Δ` of the closed unit disk with the following properties:
  - it is continuous;
  - its boundary is POINTWISE `γ`: `Δ (u.toCircle) = γ u`;
  - its image lies in the open parent solid torus `‖w‖ < 2`;
  - it satisfies an EXACT one-clasp collision law: two disjoint injective preimage arcs `a`, `b` with the same image,
    where `a` starts on the boundary and ends inside, and `b` starts inside and ends on the boundary, and every pair
    of distinct points with equal image is a pair `(a r, b r)`.
* **`twistedClaspDiskTarget`.** The twisted longitude bounds a clasp disk.
* **`signedClaspDiskTarget`.** For both signs and both gauges, the signed gauged longitude also bounds a clasp disk.
  This curve is `u ↦ signedTubeParam₀ s (parameterGauge true rN (u, 1))`, read in `S¹ × ℂ`.

Not claimed here, each a separate genuine leaf:
- the local flatness of the two sheets at the clasp;
- the collar removal `δ` and the graph `d = δ + θ(δ)` with properties (1)–(4);
- Lemma 8.1 for each disk, and the Step 3 cones;
- the framing integer, Casson standardness, DET and Poincaré.

No successful disk is assumed.
-/

noncomputable section
set_option autoImplicit false

namespace Poincare4D.ActualTwistedClaspDisk

open Set Metric Topology
open Poincare4D.ActualSignedRamifiedDesignBridge
open Poincare4D.ActualDesignOpenCharts (toPair)

/-- The literal twisted (zero-framed) longitude of the prototype Whitehead tube. -/
def twistedLongitude (u : Real.Angle) : Real.Angle × ℂ :=
  Poincare4D.BingShrinking.Whitehead.tubeChart (u, ((u.toCircle : Circle) : ℂ) ^ 2)

/-- **A clasp disk bounded pointwise by `γ`** (Freedman p. 407: the double points are simply clasps). -/
structure IsClaspDisk (γ : Real.Angle → Real.Angle × ℂ) (Δ : ℂ → Real.Angle × ℂ) : Prop where
  continuousOn : ContinuousOn Δ (closedBall 0 1)
  boundary : ∀ u : Real.Angle, Δ ((u.toCircle : Circle) : ℂ) = γ u
  image : ∀ p ∈ closedBall (0 : ℂ) 1, ‖(Δ p).2‖ < 2
  clasp : ∃ a b : ℝ → ℂ,
    ContinuousOn a (Icc 0 1) ∧ ContinuousOn b (Icc 0 1) ∧ InjOn a (Icc 0 1) ∧ InjOn b (Icc 0 1) ∧
    Disjoint (a '' Icc 0 1) (b '' Icc 0 1) ∧
    (∀ r ∈ Icc (0 : ℝ) 1, a r ∈ closedBall (0 : ℂ) 1 ∧ b r ∈ closedBall (0 : ℂ) 1 ∧ Δ (a r) = Δ (b r)) ∧
    ‖a 0‖ = 1 ∧ ‖a 1‖ < 1 ∧ ‖b 0‖ < 1 ∧ ‖b 1‖ = 1 ∧
    ∀ p ∈ closedBall (0 : ℂ) 1, ∀ q ∈ closedBall (0 : ℂ) 1, p ≠ q → Δ p = Δ q →
      ∃ r ∈ Icc (0 : ℝ) 1, (p = a r ∧ q = b r) ∨ (p = b r ∧ q = a r)

/-- **The twisted longitude bounds a clasp disk.** -/
def twistedClaspDiskTarget : Prop := ∃ Δ : ℂ → Real.Angle × ℂ, IsClaspDisk twistedLongitude Δ

/-- The unit-normal coface parameter `(u, 1)`. -/
def unitParam (u : Real.Angle) : Parameters := (u, ⟨1, by simp⟩)

/-- **Mirror/gauge transport.** For both signs and both gauges, the signed gauged longitude bounds a clasp disk. -/
def signedClaspDiskTarget : Prop :=
  ∀ s rN : Bool, ∃ Δ : ℂ → Real.Angle × ℂ,
    IsClaspDisk (fun u => toPair (signedTubeParam₀ s (parameterGauge true rN (unitParam u)))) Δ

end Poincare4D.ActualTwistedClaspDisk

#print axioms Poincare4D.ActualTwistedClaspDisk.twistedClaspDiskTarget
#print axioms Poincare4D.ActualTwistedClaspDisk.signedClaspDiskTarget
