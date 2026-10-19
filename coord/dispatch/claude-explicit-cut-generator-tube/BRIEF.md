# CL-ACTUAL-CUT-GENERATOR-TUBE — assigned original geometry proof

Owner: external Claude, existing worktree `/Users/zeng/Lean4D-worktrees/claude`, branch `agent/claude`. Continue directly after `9a9fa310` / receipt42; do not reread the full project. This is the next authorized bounded actual-geometry module, not a review request. Use current authorized Opus5.5 highest; no account/payment/model changes. ACK then CP1 lower/local geometry, CP2 full exact tube formula, CP3 boundary and whole endpoint consistency. Author success immediately permits the next checkpoint, no routine review wait.

# Proposed bounded Claude packet: the WHOLE original cut generator in ball coordinates

This is a read-only specification, not a proved Lean result, task acceptance,
architecture change or progress milestone. The implementation remains with
the original Claude author; Codex has not implemented it in parallel.

## Scope and exact consumer

Continue Claude's cut-ball positive route after proof `7ab8d85b`.
Suggested owner-local new module: `research/git_claude/shrinking/ActualCutGeneratorBallTube.lean`.
Import the existing `ActualSignedCofaceCutBall` and canonical
`Poincare4D.CutParentBall`; use the author's existing environment.

Deliver an explicit ambient formula for the image of **every**
`(t,w) : I × CutGeneratorLift.NormalDisk negative` under the EXISTING
`CutParentBall.ballTube negative`. This is the tube-placement input for the
actual filled dumbbell boundary/cancellation consumer. It does not itself
prove the filled boundary, cancellation, zero framing, linking, DET or CP2.

Do not reconstruct `cutTube`, choose a new radius or transverse family, or
replace either sign, phase, original path speed, normal disk or quarter split.
No new `choose` is allowed. The original library's fixed `radius negative`
and its already selected width remain literal inputs through `NormalDisk`.

## Explicit lower/collar formula: the one genuine calculation to expose

Namespace abbreviations below are only for readability:
`H = ParentHalfOutsideCollar`, `C = ActualCofaceCutBall`,
`K = KinkyPlumbing`, `G = CutGeneratorLift`.

For `b : Bool` and `p : halfOutside b`, define the **actual arithmetic** time

```lean
def collarTime (b : Bool) (p : halfOutside b) : ℝ :=
  ((H.radialTime b (H.halfToShell b p).1) : ℝ)
```

This uses the explicit radial inverse functions, not a homeomorphism
evaluation. Unfolding gives exactly

```
ρ = ‖(p.val.1 : ℂ) - center b‖
z = (portRadius / ρ) • ((p.val.1 : ℂ) - center b)
collarTime = (ρ / portRadius - 1) / (roof b z - 1).
```

The `z` above is the existing `direction b (halfToShell b p).1` sphere point;
do not invent a sphere membership assumption. `outsideBase_dist_center`,
`norm_shell_pos` and `roof_gt_one` already supply denominator/nonzero facts.

Define a raw ambient point without ANY `ballTube`, `cutTube`, `homeomorph`,
`cutCrossHomeomorph`, inverse-homeomorphism or quotient-fold call in its body:

```lean
def outsideCrossPoint (negative b : Bool) (p : halfOutside b) : K.Ambient :=
  let u : ℂ :=
    (portRadius * (1 + 3 * collarTime b p)) • C.hubDir b (p.val.1 : ℂ)
  if b then K.signedSwap negative (u, (p.val.2 : ℂ))
       else (u, (p.val.2 : ℂ))
```

First precise obligation:

```lean
theorem cutCross_lower_explicit (negative b : Bool) (p : halfOutside b) :
    (CutParentCross.cutCrossHomeomorph negative
      (cutLower negative ⟨b,p⟩) : K.Ambient) =
    outsideCrossPoint negative b p
```

Proof path: write `p = halfCollarHomeomorph b ((halfCollarHomeomorph b).symm p)`
INSIDE THE PROOF, use `cutCrossHomeomorph_collar_coordinates`, and substitute
the three existing `halfCollarHomeomorph_symm_base/normal/time` formulas.
`direction = portRadius • hubDir` accounts for the essential `portRadius`
factor. Using inverse cancellation inside the proof is appropriate; hiding
the desired map in the new explicit definition is not.

Do **not** put `collarTime = 1` throughout the outside arc. It is 1 at the
cut feet and 0 at each port. Claude's `homeomorph_of_time_one` only handles
the roof and cannot supply the interior of the generator tube.

## Local arc: no extra signed swap

Define the local raw point directly in the EXISTING physical coordinates:

```lean
def localTubeCross (negative : Bool) (s : I)
    (w : G.NormalDisk negative) : K.Ambient :=
  BoundaryPeriodicLocal.polarMap
    (BoundaryPeriodicLocal.localCoordinates negative
      (BoundaryPeriodicLocal.longitudinal negative s,
        (w : ℂ).re, (w : ℂ).im))
```

Second precise obligation:

```lean
theorem cutCross_localLift_explicit (negative : Bool) (s : I)
    (w : G.NormalDisk negative) :
    (CutParentCross.cutCrossHomeomorph negative
      (G.localLift negative
        (s, ExplicitPeriodicTube.transverseCoordinates
          (ExplicitPeriodicTube.radius_lt_width negative) w)) : K.Ambient) =
    localTubeCross negative s w
```

Use `cutCrossHomeomorph_local`, `localMap` and the actual
`localPatchPoint` definition. `localBoundaryPoint` is the inverse of the
existing closed plumbing realization; its right-inverse identity gives
`polarMap` literally. The sign/phase are ALREADY in
`BoundaryPeriodicLocal.localCoordinates negative`; adding an additional
`signedSwap negative` in this branch would change the original map.

## Exact four quarters, including every transverse parameter

Let

```
q(w) = ExplicitPeriodicTube.transverseCoordinates (radius_lt_width negative) w
     = (⟨w.re, original width proof⟩, w.im).
```

Define `tubeCross negative t w : K.Ambient` by precisely these branches:

| Exact original time condition | Existing piece | Raw ambient formula |
|---|---|---|
| `t ≤ 1/4` | `firstLift (4*t,q(w))` | `outsideCrossPoint negative false ((firstOutside negative (4*t,q(w))).2)` |
| `1/4 < t ∧ t ≤ 1/2` | `localLift (2*t-1/2,q(w))` | `localTubeCross negative (2*t-1/2) w` |
| `1/2 < t ∧ t ≤ 3/4` | `localLift (2*t-1/2,q(w))` | `localTubeCross negative (2*t-1/2) w` |
| `3/4 < t` | `lastLift (4*t-3,q(w))` | `outsideCrossPoint negative true ((lastOutside negative (4*t-3,q(w))).2)` |

Each displayed time is a subtype `I` with its elementary bounds proved from
the row condition and `t.property`. The raw middle expressions coincide,
but retain the four original branch conditions in the proof/contract. The
physical outside times are respectively `1/2-2*t` and `5/2-2*t`, because
the existing first/last maps apply `firstTime`/`lastTime` internally.

Expanding each outside half-point gives the raw base
`q = BoundaryPeriodicOutside.gamma σ (w:ℂ).re` and the raw normal
`v = normalRadius • (Circle.exp (BoundaryPeriodicFamily.normalAngle
negative σ (w:ℂ).re (w:ℂ).im) : ℂ)`, where σ is that physical outside time.
In particular the physical normal is NOT the transverse parameter `w`:
replacing it by `w` loses the original phase and changes the tube.

The original folded phase remains exactly `((3/4+(t:ℝ)):loopCircle)`.
In particular, neither a reflected circle parameter nor a sign-dependent
quarter-time change is permitted.

The old `CutGeneratorFold.quarter1/2/3/4` lemmas are PRIVATE. Do not assume
they are public APIs. In the new author module, expose the four exact piece
identities by unfolding the original two `Path.trans_apply` levels, as that
109-line source already does. This is local parameter bookkeeping, not a
new cut-generator construction or a reason to edit the frozen source.

## Main deliverable: non-tautological ambient placement

Define a new raw ball-coordinate function using ONLY the raw `tubeCross`
above and the existing explicit radial arithmetic:

```lean
def explicitTubePoint (negative : Bool) (t : I)
    (w : G.NormalDisk negative) : StandardKirbyReference.E4 :=
  ClosedCrossBall.radialMap normalRadius 1 (tubeCross negative t w)

theorem ballTube_explicit (negative : Bool) (t : I)
    (w : G.NormalDisk negative) :
    (CutParentBall.ballTube negative (t,w) : StandardKirbyReference.E4) =
    explicitTubePoint negative t w
```

The proof should split the original four quarters, use the two actual cross
calculations above, and finish with `CutParentBall.homeomorph_apply`.
The definition must not mention the desired homeomorphism or `ballTube`.
Merely setting `explicitTubePoint := ↑(ballTube ...)` or
`radialMap ... (cutCrossHomeomorph ... (cutTube ...))` is tautological and
does NOT satisfy this packet.

Useful bounded corollaries once the main formula is proved:

1. `‖explicitTubePoint negative t w‖ = 1` for all t and the WHOLE closed disk.
   Outside: normal coordinate has norm exactly `normalRadius`, while the
   long-arm coordinate has norm `portRadius*(1+3*collarTime) ∈ [portRadius,1]`;
   evaluate `crossGauge`. Local: `closed_radii` gives both radii at least
   `normalRadius`, one exactly that radius, and both at most `portRadius`.
   Then use `norm_radialMap`. This is an actual boundary-placement fact.
2. Endpoint formulas agree literally with Claude's step 1b:
   `explicitTubePoint negative 0 w = ballPoint negative false
     (imaginaryPoint (tubeCutDisk negative w).1) ((tubeCutDisk negative w).2 : ℂ)`;
   at 1 use `true`. These are checks on the WHOLE endpoint disks, not a
   substitute for the interior formula.
3. The raw image set is the image of the existing ball tube, and folding
   the proved raw point yields the original phase `3/4+t` and original w.
   These follow from the new actual formula and the existing API; do not
   report them as separate deep breakthroughs.

## Source boundaries and acceptance

Read-only source checked: the four `research/cut_generator_lift` files,
`research/cut_parent_cross/CutParentCross.lean`, the explicitly referenced
canonical `HalfOutsideCollar`/`HalfRadialShell`, `NormalizedCutCross`,
`CutParentBall`, `ClosedCrossBall`, original periodic coordinate definitions,
and Claude's `ActualSignedCofaceCutBall` plus its `7ab8d85b` handoff.

Author must compile the actual new source in official 4.35.0, audit every
owned/private/generated declaration for only the standard three axioms,
commit proof and exact-SHA handoff. No progress percentage changes or full
dumbbell/CP2/framing/DET claim are part of this packet. Root decides the
formal task assignment; this note starts no worker and takes no task lock.

## Root pre-delivery reuse correction (author's current source survey is valid)

The library ALREADY contains `CutTubeBoundary.ballTube_mem_sphere`, `ballTube_boundary_formula`, `CutTubeSeamRead.cutFamily_first_quarter`, `cutFamily_last_quarter`, `cutTube_end_read`, and `cutTube_end_physical` / `sphereTube_end_chart` with their explicit original `ha/hy` domain. Reuse these. Do not reprove sphere membership or the public endpoint quarter readings. The earlier note only examined private Fold quarter lemmas and must not be read as claiming there are no public ones. Only middle quarter bookkeeping may need exposure.

The actual new deliverable is an unconditional explicit whole ORIGINAL parameter-domain raw ambient tube formula (both signs, entire disk, all quarters), with definition independent of ballTube/cutCrossHomeomorph. It may be obtained by removing/proving the existing `ha/hy` domain restrictions where applicable and using a general original collarTime formula for the rest. Current native author survey is observed and should finish safely; no interruption, overlapping worker or duplicate boundary computation is authorized. If existing source already proves the exact unconditional formula, report that source and commit instead of rewriting it; then advance to the explicit filled-boundary consumer with a precise proposed signature.

Outside physical normal is the original `normalRadius • exp(normalAngle negative sigma w.re w.im)`, not w itself. Exact original outside times are `1/2−2t` / `5/2−2t`; preserve this non-product dependence.
