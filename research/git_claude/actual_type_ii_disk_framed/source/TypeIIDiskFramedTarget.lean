import TwistedFramingTarget
import WhiteheadSpanningDiskBoxHeight

/-!
# CL-ACTUAL-TYPE-II-DISK-FRAMED: proposed corrected type II consumer (frozen raw target; proof awaits root review)

Freedman 1982, p. 425: a type II element is a diagonal solid torus `B ≅ S¹ × D² × I` together with a flat disk `d`
"meeting `B` along `S¹ × (boundary point) × 1/2`" and a Cantor set of hairs. On p. 407, `d = δ + θ(δ)`: `δ` is the
clasp disk `Δ` minus the interior of its own collar, and `θ` is a radial height that vanishes on `∂δ`.

**The boundary of the existing producer.** The compiled ORIGINAL producer `box_avoiding_height_contract`
(`shrinking/WhiteheadSpanningDiskBoxHeight.lean`) has `d = boxLift W L '' truncDisk R`. Its boundary is literally the
disk-collar longitude `u ↦ tubeChart (u, R · collarNormal u)` at level `L`, and `d ∩ spanBox R L w = ∂d`. This file
keeps that literal boundary. It does NOT replace it by `twistedLongitude`: by `CL-ACTUAL-TWISTED-LONGITUDE-FRAMING`,
the two longitudes have relative degree two, and no real phase rotates one into the other.

**What is added: the product structure of `B`.** For `B = spanBox R L w`, the closed box over the ORIGINAL tube
`spanClosedTube R`, define:
- `diskFramedBox L w (u, z, y) = tubeChart (u, collarNormal u · z)` at level `L + w · y`;
- `twistedBox L w (u, z, y) = tubeChart (u, u.toCircle² · z)` at level `L + w · y`. This uses the design's twisted
  zero-framed fiber coordinate, the `z` of `signedTubeParam₀ false` (S4b).

**`typeIIDiskFramedTarget`.** For `0 < R ≤ 2` and `0 < w < W`:
1. `diskFramedBox` is a homeomorphism of `S¹ × D²(R) × [-1, 1]` onto the ORIGINAL closed box `spanBox R L w`;
2. the ORIGINAL type II disk meets that box EXACTLY in `diskFramedBox '' (S¹ × {R} × {0})`, which is Freedman's
   `S¹ × pt × 1/2`;
3. the original-to-corrected identification, literally:
   `diskFramedBox L w (u, z, y) = twistedBox L w (u, conj (relativeFrame u) · z, y)`.
   So in the design's twisted chart, the attaching curve is `u ↦ (u, R · conj (relativeFrame u), 0)`, of fiber degree
   −2 by `relativeDegreeTwoTarget`.

Not claimed:
- the hairs, and the star-like neighbourhoods of Step 3 (Addenda C/E);
- Lemma 8.1 for `d`;
- the mirror/gauge transport to the actual signed children;
- the 4D Cantor-level charts;
- Casson standardness, DET or Poincaré.
-/

noncomputable section

set_option autoImplicit false

namespace Poincare4D.ActualTypeIIDiskFramed

open Set Metric
open Poincare4D.BingShrinking.Whitehead
open Poincare4D.ActualTwistedLongitudeFraming (relativeFrame)

/-- The disk-framed product chart of the closed box: the fiber coordinate is measured against the ORIGINAL clasp
disk's inward collar normal, and `y ∈ [-1, 1]` is the normalized level. -/
def diskFramedBox (L w : ℝ) (p : Real.Angle × ℂ × ℝ) : Ambient :=
  ((tubeChart (p.1, collarNormal p.1 * p.2.1)).1, L + w * p.2.2, (tubeChart (p.1, collarNormal p.1 * p.2.1)).2)

/-- The same box in the design's twisted zero-framed fiber coordinate `tubeChart (u, u.toCircle² · z)`. -/
def twistedBox (L w : ℝ) (p : Real.Angle × ℂ × ℝ) : Ambient :=
  ((tubeChart (p.1, ((p.1.toCircle : ℂ) ^ 2) * p.2.1)).1, L + w * p.2.2,
    (tubeChart (p.1, ((p.1.toCircle : ℂ) ^ 2) * p.2.1)).2)

/-- The model `S¹ × D²(R) × [-1, 1]`. -/
def boxModel (R : ℝ) : Set (Real.Angle × ℂ × ℝ) := univ ×ˢ closedBall (0 : ℂ) R ×ˢ Icc (-1 : ℝ) 1

/-- **The corrected type II consumer on the ORIGINAL objects.** -/
def typeIIDiskFramedTarget : Prop :=
  ∀ {R W w : ℝ}, 0 < R → R ≤ 2 → 0 < w → w < W → ∀ L : ℝ,
    (∃ e : boxModel R ≃ₜ spanBox R L w, ∀ p : boxModel R, (e p : Ambient) = diskFramedBox L w p) ∧
    boxLift W L '' truncDisk R ∩ spanBox R L w =
      diskFramedBox L w '' (univ ×ˢ {((R : ℝ) : ℂ)} ×ˢ {(0 : ℝ)}) ∧
    ∀ p : Real.Angle × ℂ × ℝ,
      diskFramedBox L w p = twistedBox L w (p.1, (starRingEnd ℂ) (relativeFrame p.1) * p.2.1, p.2.2)

end Poincare4D.ActualTypeIIDiskFramed
