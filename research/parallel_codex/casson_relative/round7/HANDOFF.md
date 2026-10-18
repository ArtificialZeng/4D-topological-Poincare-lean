# Round seven: actual outer-boundary/rim charts and strict page-interior charts

**The whole-disk ambient neighborhood and the full setwise original Filled /
retained closed solid-torus pair remain unproved.** The original Poincare
and arbitrary authenticated geometric Casson-standardness goals remain
unproved. No zero framing, whole-pair homeomorphism, or invariant obstruction
is claimed.

This checkpoint proves genuine OPEN ambient S3 charts for the old disk's
entire original outer boundary, its complete outer annulus including the
closed normal rim, and the strict local/outside page interiors off the
closed tube. Every new chart tests membership in the ENTIRE old
`GeneratorFiniteSpanningDisk.finiteSpanningDisk sign`, not only in a chosen
piece. The remaining chart gap is the closed inner port circles outside
A6's already constructed cap/seam neighborhoods. A complete cover theorem
and coherent normal neighborhood have not been assembled.

## Actual geometric consumers

All names below have prefix `Poincare4D`.

* `Round7OuterBoundaryHalfPlane.every_original_boundary_half_flat`
  (`OuterBoundaryHalfPlane.lean:197`) constructs an actual
  `OpenPartialHomeomorph S3 E3` at EVERY original radius-eight parameter
  `finiteSpanningDisk sign (finiteCircleParameter z)`. Its source contains
  that actual disk point, and for EVERY sphere point x in the source:
  `x ∈ range finiteSpanningDisk ↔ (e x) 2 = 0 ∧ 0 ≤ (e x) 1`.
  There is no chart or neighborhood existence premise.
* `Round7OuterRimCharts.every_outer_annulus_flat`
  (`OuterRimCharts.lean:308`) covers EVERY point of the OLD actual
  `GeneratorCompressionOuterPieces.outerMap`, transported by its existing
  `finiteSphereCompression`. At t=0 it has the half-plane equation above;
  at every t>0 it has a plane equation. This includes t=1, the WHOLE old
  normal rim and its actual corner join to the outside graph.
* `Round7LocalInteriorCharts.local_interior_local_flat`
  (`LocalInteriorCharts.lean:254`) covers every OLD local-annulus point
  with `-gap < sigma < gap` that is off the closed attaching tube. It
  constructs a genuine ambient plane chart for the entire old disk.
* `Round7OutsideInteriorCharts.outside_interior_local_flat`
  (`OutsideInteriorCharts.lean:174`) covers every OLD outside-graph point
  strictly between all three base boundary circles, off the closed tube.
  Again the ambient open chart's equation concerns the entire old disk.

The last two results specify their actual geometric regions through strict
base inequalities and closed-tube exclusion. They do not take a desired
chart, flat disk, clean intersection, or normal neighborhood as an input.
They do NOT themselves cover the closed inner port circles.

## Construction, and why the boundary center really moves

`ActualUncutBoundary` constructs the actual parent-to-S3 embedding off the
WHOLE closed attaching tube. The whole-adjunction fiber proof shows that
membership in the old compression there is exactly membership in the old
marked page: possible cap fibers are excluded by the actual closed tube,
and every parent fiber is checked. It calls A6's proved parent boundary/S3
argument, not an assumed boundary preservation property of cancellation.

The entire original outer marking, including EVERY point of its closed
normal-disk edge, lies in this uncut region by the actual protected-collar
theorem. `FiniteOuterDiskRead.finiteOuter_original_mark` (line 47) and
`finiteOuter_original_corrected_mark` (line 59) identify this entire torus
pointwise with the corresponding markings in the SAME original
`FiniteSingleCancellation.Filled sign` under the OLD
`finiteBallCoordinates`. No earlier chosen-tube FilledParent or separately
fixed cancellation coordinate is substituted.

The exact whole-disk/whole-torus read is `finiteOuter_mem_disk_iff` (line 37):
the normal point is `t * normalRadius * surfacePhase(z)` for some CLOSED
`t∈[0,1]`. This is a proved actual quotient equation, not an H1/framing or
center-circle argument. It supplies the exact entire-old-disk condition
consumed by the boundary charts.

At the original boundary use an angular interval at z and the actual
normal coordinates

```
w = (u+i*v) * surfacePhase(outerBase z),
|u|,|v| < normalRadius/4.
```

Negative u is a genuine ambient continuation beyond the disk boundary;
nonnegative u is the old annulus. Varying v MOVES the normal center. The
whole-disk condition becomes exactly v=0 and u>=0. The map is injective by
actual outer-mark injection and small-interval angle injection. Invariance
of domain proves its image open in actual S3, and constructs the actual
chart and inverse. This is a moving normal strip with a proved half-plane
condition; a phase-only family fixing the center is not used.

At the rim use the EXISTING actual outer collar and a signed corner
coordinate h, `-1/4<h<normalRadius`:

```
collar time = -min(h,0)
normal norm = normalRadius-max(h,0)
normal phase = surfacePhase(actual base) * exp(v).
```

For h<0 the point is on the actual outside graph's normal face. For h>0 it
is on the actual outer radial face. At h=0 both formulas agree at the
original rim. The actual collar's injection proves all cross-corner fibers;
the protected tube avoids the entire source. The entire-old-disk equation
is exactly v=0, including the rim. Old annulus parameter t>0 is inserted by
`h=normalRadius*(1-t)`, giving actual full coverage, not merely a model
corner. The t=0 case is supplied by the moving-strip half-plane chart.

The strict local charts retain the literal `localCoordinates`, with the
weighted increments `epsilon*weight(sigma)*v` and
`(1-weight(sigma))*v`. `closedBoundaryPoint_mem_marked_iff` (line 37) proves
the actual phase equation on the FULL CLOSED local piece, including BOTH
port faces, using the original quotient and signed plumbing product. Its
open-chart consumer covers the strict sigma interior. The coverage proof
constructs actual inverse coordinates with v=0 for EVERY old annulus phase;
no angular branch or coordinate witness is supplied by the caller.

The strict outside charts use unchanged actual base and
`surfacePhase(z)*exp(v)`. Their source is explicitly restricted away from
the compact closed tube, hence remains open. Every possible outer-annulus
collision is excluded using its actual radius-three base. The sphere map
and whole-old-disk equation are inherited through the checked actual
parent adjunction, not a piece-only membership predicate.

No varying-radius family is used in these proofs. In particular no joint
continuity is inferred from separately chosen old existence witnesses.

## Exact remaining constructive obligations

1. Build actual charts across the two closed inner port circles away from
   the A6 cap collars, with the WHOLE closed-port phase and signed-swap
   equations. The algebraic phase law on the closed local piece is proved;
   its extension to an OPEN source crossing into the outside graph is not.
   `PORT_ATTEMPT.md` fixes a concrete radial-projection phase construction
   using the EXISTING `GlobalPlumbingBoundarySeam.boundarySeamChart`. It is
   explicitly unproved, and is not a supplied certificate.
2. Formalize the complete atlas cover using the old actual compact piece
   cover. In particular, classify kept points on the closed tube as the
   original real-end seams already handled by A6. New strict-interior
   theorems alone are not called a complete global cover.
3. Construct a coherent normal/product neighborhood of the ENTIRE old
   disk, including its original boundary. Open local flat charts, even once
   they cover, must not be renamed such a neighborhood without proving
   the actual overlap/extension construction.
4. Compare that neighborhood with the WHOLE retained closed solid torus,
   retaining every normal-disk edge point. Construct the ambient S3 map
   and inverse and extend over the ball. Only then analyze the stronger
   prescribed pointwise corrected marking. No framing is settled here.

The eventual full setwise pair target has not changed or been packaged as
an assumption. These are proved local prerequisites for that target.

## Complete-source check, all public axioms, and exact cache boundary

Reproduce from the worker directory with

```
python3 round7/verify.py
```

The exact official Lean 4.35.0 command, input and isolated output path for
each complete source and the axiom audit are in
`final_evidence/verification.json`. `final_evidence/environment.json`
contains the complete ordered LEAN_PATH. Fresh outputs are in NEW
`round7/fresh_objects/`. All proof-source logs are empty, with no warnings.
All **70 explicit public declarations**, including public abbreviations,
are queried in `AxiomAudit.lean`; only `Classical.choice`, `Quot.sound`,
and `propext` occur. No `sorry`, `admit`, new axiom, or unsafe proof occurs.
This is a round-seven author PASS, not a new independent review.

Toolchain: project `toolchains/lean-4.35.0-darwin_aarch64/bin/lean`, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
Mathlib pin: `56a005855ea17e0b0958f73ec801ae140b0a1679`.

The old source/object policy is now STRICTLY:

* Independently PASSED 39-source disk chain from
  `../older_compression_peer_review/evidence/objects` (path relative to the
  worker directory, not this Markdown file). Source hashes match that
  review's `freeze-input.json` and successful verification.
* Exactly its 12 permitted prerequisite aliases from
  `../older_compression_peer_review/evidence/prerequisite-objects`:
  CoreCutNormalization, CoreExplicitCancellation, ExplicitCorrectedAttachment,
  FiniteSingleCancellation, FiniteSingleGlobal, FiniteSingleRadial,
  ReferenceCancellation, SingleKinkCancellation, SliceFoldComparison,
  StandardCutTriangularCoordinates, TriangularBody, TriangularBodyBall.
  Their alias/source/object hashes match the accepted peer record.
* Frozen A6 four-source `round6/fresh_objects` provisionally reused at
  their frozen author-PASS source/object hashes. A6's separate independent
  review was pending at turn start; this run does not assert it finished.
* Pinned canonical, differential-geometry, package, and official standard
  library caches. No broad author research object fallback is present.

No old source/object was rebuilt or overwritten. The actual resolved
research-cache set is exactly 55 modules (39+12+4), recorded in
`selected-research-caches.json`. Every selected cache path and SHA-256 is
recorded in `import-resolution.json` and `reused-object-hashes.json`.
All 6,285 reused-object hashes and 6,336 tracked header/configuration hashes
are unchanged across the check. No unresolved import or forbidden research
fallback exists. The new source hashes are in the verification record,
`PROGRESS.json`, and final `FREEZE.json`.

All round-six and earlier static proof/evidence artifacts remain unchanged;
`prior-freeze.json` and `final_evidence/prior-static-check.json` record this.
The only changing snapshotted path is `stderr-round7.log`, the active
current-round CLI runner log outside the artifact directory; no worker
write command targets it. Live JSONL event logs were excluded from the
initial static-proof snapshot. All failed new draft snapshots/logs remain
in `evidence/` honestly, alongside the successful final check.

All worker writes stayed in NEW round7/. No worker/agent, extra terminal,
commit, publication, submission, shared-source or global configuration
change was performed. `FREEZE.json` freezes this substantive checkpoint.
