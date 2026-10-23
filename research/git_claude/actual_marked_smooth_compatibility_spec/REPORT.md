# REPORT — CL-ACTUAL-MARKED-SMOOTH-COMPATIBILITY-SPEC

Contract: integration `097fbc78d`. Author: Claude-Q. ACK `949d28485`. This is a bounded specification investigation:
- NO theorem is claimed;
- the probe is an archived interface check only;
- root's normal-product boundary preimage is not duplicated.

## 1. The first formula where C⁰ does not supply what 4.3 needs

The immediate consumer is p.389:
> "by general position (of points and arcs in a 2-disk and arcs and annuli in a C_j) we can assume"

That is, the marked annular shadows are put in general position with the smooth Casson-move arcs. p.379 supplies the
category:
> "Each kinky handle (k, ∂⁻k) is a mapping cylinder of a piecewise smooth p"

The terminal annuli (root's `ActualTerminalNormalProducts.annulus`) lie in the single TOP block, off every seam (my
`terminal_tube_not_other`, `0022c78f8`). So the first missing fact is block-local.

- **Where C⁰ forgets structure.** The canonical `FiniteKinkBoundary.exists_chart`/`chosenChart` gives
  `∃ e : OpenPartialHomeomorph (FiniteKinkPlumbing.Space sign) Model, x ∈ e.source ∧ Compatible e (boundarySet sign)`.
  - The charts are obtained by `Classical.choose`; the only structure is `isManifold_zero : IsManifold (𝓡∂ 4) 0`.
  - Nothing smooth or piecewise smooth can be stated about the actual annuli in these charts.
- **The underlying explicit model IS piecewise smooth.** Probe 002 (exit 0) checks that the actual port gluing is
  AFFINE in explicit ambient coordinates.
  - The canonical `FiniteKinkQuotient.Space sign = AdjunctionSpace (localPorts sign) FiniteKinkPorts.outsidePort` is
    built from finitely many explicit pieces:
    - each patch has a closed embedding into ℂ², `KinkyPlumbing.closedRealization` (onto
      `closedCrossSet r R = closedTube r R ∪ closedTube R r`);
    - the outside `Outside n = outsideBase n × closedBall 0 normalRadius ⊂ ℂ × ℂ`.
  - At the ports, `outsidePort a = (center a + z, w)`. In ambient coordinates:
    - left port: outside = `(center a, 0) + local`;
    - right port: outside = `(center a, 0) + signedSwap (sign k) local`, where `signedSwap` is a swap plus a
      conjugation for negative kinks, a linear isometry.
- **A naive smooth target is FALSE in these coordinates: a concave corner.**
  - Near the corner torus `‖z‖ = ‖w‖ = normalRadius`, `closedCrossSet = {‖w‖ ≤ r} ∪ {‖z‖ ≤ r}` is the complement of an
    OPEN QUADRANT in `(‖z‖,‖w‖)`.
  - Its boundary is L-shaped, not a C¹ hypersurface. Its canonical parametrization `LocalPlumbingBoundary.firstRadius
    r s = r + max s 0` (and `secondRadius`) has a kink at `s = 0`.
  - So `IsManifold (𝓡∂ 4) ⊤` with charts smoothly compatible with the ambient ℂ² structure fails at that torus. A
    smooth atlas with (convex) corners also fails there; corner rounding would change coordinates, not the space.
  - The original terminal circle meets this torus: once for positive kinks, along a whole arc for negative kinks
    (`04813b84e`).
  - This is a NONSMOOTH CHOICE OF COORDINATES / a corner, not nonsmoothability. The space is a topological 4-manifold
    with boundary, smoothable after rounding, and piecewise smooth as it stands.
- **Other chosen-coordinate nonsmoothness**, all piecewise smooth with finitely many pieces:
  - `LocalPlumbingRetraction.coefficient C a b = min 1 (max 0 (C*(a-b)/a))` in the ray retraction;
  - `BoundaryLocalFlowbox.graph` (piecewise linear).

## 2. Which consumer: (a), (b) or (c)

- **(b) piecewise-smooth charts is the IMMEDIATE consumer** (p.389 general position; p.379 piecewise-smooth mapping
  cylinder). A faithful target must be piecewise smooth, because (a) in the ambient coordinates fails at the concave
  corner.
- **(a) a compatible smooth structure** is a later option, through corner rounding. It is not needed first, and it does
  not by itself give (c).
- **(c) the Kirby zero framing is SEPARATE and later.** p.390:
  > "There remains a framing problem. These 'singular-Norman-tricks' have changed the framing of the attachment"

  p.378 sets the rule: "All kinky handles will be attached with zero framing."
  - What exists:
    - an explicit tube framing, `ExplicitProtectedTube.tube_apply : tube (z,w) = periodicFamily (z, (Re w, Im w))`;
    - an explicit corrected child marking, `FiniteCorrectedOuterMark.correction sign = -2 * Σₖ (±1)`, with
      `correction_eq_actual_normalIndex` and `markingTwist`.
  - What is missing: ANY framing-integer definition that identifies this normal-index correction with the Kirby
    framing of the attaching circle, i.e. the p.390 formula (*), "framing = relative Euler class + 2·(#double points)".
    That needs immersed disks in a (b)-structure. (b) does NOT remove (c).

## 3. Proposed leaf

One bounded Lean leaf on the SAME block: `NEXT_LEAF.md`, the actual block's finite piecewise-smooth piece atlas with
affine transitions.

## 4. Nearest suppliers

I checked only the following.
- Not duplicated:
  - root `f3e47bd27` (44 spec; its C⁰/MC gaps are now closed);
  - my atlas/off-seam `4f238add9`, circles `b543a9ca8` and open tubes `0022c78f8`;
  - root's collar and products `cceda578c`/`03e1642af`.
- There is no existing piecewise-smooth or affine-piece declaration on `FiniteKinkPlumbing.Space`. This search was
  bounded to the files read (`FiniteKinkBoundaryAtlas`, `FiniteKinkQuotient`, `KinkyPlumbing`,
  `LocalPlumbingBoundary`, `ExplicitProtectedTube`, `FiniteCorrectedOuterMark`); it is not a global census.

**Probe.** `probes/runs/001-PortAffine` failed (`rfl`: needs `zero_add`, and `outsidePort` must be unfolded).
`probes/runs/002-PortAffine` (exit 0) checks both affine port formulas. The probe ran with my
`actual_terminal_open_tubes` environment, read only. It is an interface check, not a deliverable proof.
