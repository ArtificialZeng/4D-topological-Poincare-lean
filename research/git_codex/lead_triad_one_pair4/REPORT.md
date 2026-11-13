# Cancelling-pair R4: partial topological construction

Status BLOCKED / INCOMPLETE. Lead Claude. No contract defect established.
`OnePair4.triad` and `OnePair4.triad_boundary` are not defined.
The original `poincare_4d_topological` remains INCOMPLETE.

## What is proved

All names below are under `Poincare4D.TriadContractR4.OnePair4`.

- Pair4Attach: `A = Sphere4 × unitInterval`; the explicit 2-foot formula
  with rho = 1/2; sphere membership, continuity, injectivity, closed
  embedding, and placement in the upper face. Also the small northern
  cap `Disk 2 → Sphere2`, with continuity and closed embedding.
- Pair4Quotients: an elementary general adjunction theorem for compact
  Hausdorff pieces glued along two closed embeddings. It proves
  injectivity of both maps, an exact saturation formula, closedness of
  the quotient map and Hausdorffness. The actual first adjunction `B`,
  `oldTwo`, `cellTwo`, their closed embeddings and seam are constructed.
- Pair4Faces: the exact first attaching interior is characterized by
  the right three coordinates having norm < 1/2 in the old upper face.
  Its complement there is closed. The raw full outgoing face is closed
  and disjoint from the lower face. These assemble into
  `twoLayer : Layer initialFaces middleFaces 2 1`, including the actual
  quotient, all characteristic equations and the full free face.
- Pair4ThreeAttach: north/south formulas for the planned 3-foot, joined
  by the proved first seam at the equator. The combined tube is continuous
  and injective (including mixed north/south cases) and is a closed
  embedding into the same `middleFaces.upper`. `alphaThree` is the
  corresponding `C(Fin 1 × Foot 3,B)`. The literal second adjunction `X`
  is compact and Hausdorff, with closed old/cell embeddings and seam.

The second attaching formula is expressed directly in the quotient.
For s in Sphere2 its northern branch is
`cellTwo (0,(tailDisk s,sphereDisk (cap b)))`; its southern branch is
`oldTwo ((R*tail(s), oldScale(s)*cap(b)),1)`, with
R = sqrt(3/4) and oldScale(s) = sqrt(1-(3/4)*norm(tail(s))^2).
The equatorial agreement is kernel checked in `tube_seam`. This avoids
assuming the planned global beta inverse, but does not supply that full
homeomorphism of the middle face.

## Blocker and remaining obligations

The next missing concrete proof is closedness of the final raw upper face:

    oldThree '' (middleFaces.upper \ (alphaThree '' {q | ‖q.2.val.2.val‖ < 1}))
      ∪ cellThree '' {q | q.2 ∈ FreeFace 3}.

The second summand is a closed image of a closed set. The first summand
requires relative openness of the removed attaching interior in the full
middle upper face. A closed embedding of the whole attaching tube alone
does not prove this. The planned beta homeomorphism, or an equivalent
local argument covering the full attaching interior, is still missing.
Consequently there is no final Faces record, threeLayer or Filtration.

Further unproved suppliers include both StandardHandleSmooth structures,
a compatible smooth atlas on this actual X with the R4 off-corner
characteristic conditions, exact end/regular collars and lower-fixed
transports, and the singular-relative-homology bases/generator equations
for these same characteristic maps. In particular, no same-filtration
connecting-map coefficient has been computed. `InstanceOnePair`'s local
oriented incidence 1 is not used as a substitute for that computation.

No new incompatibility of an honest pair with R4 is proved here. The
earlier R3 corner contradiction does not apply after R4 excludes that
corner from smoothness/injectivity. No frozen contract was changed.
No unproved cancellation, smoothness or homology assumptions were added
to manufacture the requested instance.

## Validation

Official Lean 4.35.0 receipts, exact source hashes and failed-probe counts
are listed in HANDOFF.md. Every construction module passed an archived
probe before its official build. The completed construction modules all
have official exit 0. Audit results are recorded separately below.

Scope boundaries: all writes stayed in lead_triad_one_pair4; no Git state
changes, network, installs, configuration edits, subagents or outside
source edits were performed. The environment scripts were used unchanged.

Frozen R4 target SHA256: `6c507d43babe837fa1ea00146c5cde85cc224b38d79e1904939852d359d794a0`.

## Audit result

`Pair4AuditCore-001.json`: official exit 0. Exact types of alphaTwo,
twoLayer and alphaThree passed. All 167 owned construction declarations
are safe and use only propext, Classical.choice and Quot.sound. The
explicit closure walk found 28,437 known constants, throwing on any
unknown constant or nonstandard axiom. This is a partial topological audit.

`Pair4Audit-001.json`: official exit 1, exactly
`REQUIRED_TARGETS_MISSING: [OnePair4.triad, OnePair4.triad_boundary]`.
This is the full acceptance gate's deliberate failure on the incomplete
checkpoint. No triad/boundary exact-type success is claimed. Both its
negative probe and official receipt are archived. The positive-coefficient
type check in its source is unreachable until those targets exist.

No watchdog kills or official construction failures occurred. No module
reached a three-strike or fifteen-failed-probe threshold. Stopping is due
to the unresolved construction described above, not a cap or a proof of
contract inconsistency. `SHA256SUMS` covers all files created in this run,
including source snapshots, receipts, logs and objects; it excludes itself.
