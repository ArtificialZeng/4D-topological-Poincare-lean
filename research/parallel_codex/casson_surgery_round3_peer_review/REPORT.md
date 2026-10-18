# Independent review: actual attached-side surgery boundary

**FINAL PASS — official Lean 4.35.0, one fresh entire source and all 13 public declarations.** The complete `ActualSurgeryBoundary.lean`, both private helpers, and the final round-three `HANDOFF.md` / `PROGRESS.json` were read. No mathematical correction is requested.

Frozen source: `../casson_relative/round3/ActualSurgeryBoundary.lean`.

SHA-256: `69916e4e16899a8f34b4de38e75b1f43a0ea1cc34e5d7230fec654f97f84cd6b`.

## Actual geometry and contract

All assertions concern the same `FiniteSingleCancellation.Filled sign`, for `sign : Fin 1 → Bool`, the existing explicit generator tube and its proved positive actual radius `r = tubeRadius sign`. No alternate filling, unknown retained-pair homeomorphism or zero-framing certificate is assumed.

`replacement` is the actual full free face `D² × S¹_r` of the attached child: it is defined by the original adjunction cell followed by the inverse existing `filledToSingle` homeomorphism. It is not a new independent model assigned the desired boundary properties. The private `replacement_children` proof verifies its equality with the actual full child inclusion, using the previously proved whole-child coordinates.

`sphereCoordinates` uses the already constructed **unmarked** filling cancellation unchanged, rescales its two product-disk factors to unit disks, and applies the existing closed-cross/radial ball homeomorphism. The private `unitProductCross` is the literal product identification for cross radii `1,1`. Thus this is an explicit chart of the known unmarked ball; it does not normalize the retained outer torus.

## Mathematical checks

**Entire free face in the same sphere.** `replacement_coordinates` computes both cancellation coordinates for every closed disk point and every transverse circle point: `(diskShift z, w)`. After disk rescaling, the first norm is at most one and the transverse norm is exactly one, using the positive actual radius. The actual cross gauge is therefore one. `replacement_mem_sphere` proves norm one in the same `sphereCoordinates` chart on every parameter, rather than checking only the two prospective caps or the disk centers.

**Closed embedding.** Equality of replacement points gives equality of their cancellation images, hence equality of the complete diskShift and normal coordinates. Injectivity of the actual diskShift recovers the disk parameter and subtype equality recovers the circle parameter. Compact domain and the actual Hausdorff target then give `IsClosedEmbedding replacement`. Together with the norm-one statement, this locates the whole embedded free face in that actual filled-sphere chart.

**Full surgery-edge equation.** `replacement_gluing` holds for every native `θ : loopCircle` and every `w : sphere 0 r`. It compares the actual cell boundary `diskBoundary (phaseCoordinate θ)` with the existing actual explicit finite generator tube, preserving the exact same transverse circle point `w`. The proof transports by the same `filledToSingle`, uses its whole-parent formula and the actual finite/global tube comparison, then applies the original adjunction coherence. No angle or normal-disk edge is silently discarded, and no center-line equality is substituted for this full boundary-torus equation.

This verifies the gluing parameters of the selected original attachment. It does **not** calculate their zero-framing class relative to the retained outer torus in a normalized independent pair.

**Disjointness from the entire retained outer torus.** After identifying the replacement with the actual child inclusion, `replacement_disjoint_outer` uses the genuine adjunction cell/parent fiber classification. A hypothetical equality with a parent corrected-mark point would put an actual explicit generator-tube point on the retained outer collar at time zero. The existing whole-tube protection theorem rules this out. This argument applies to the whole corrected outer solid torus, including all its closed normal-disk edge points; it is not merely a claim about disjoint core circles.

**Actual caps at ±r.** `capNormal false = -r` and `capNormal true = +r` are proved to lie on the actual transverse circle using `r > 0`. They are not smaller points of an open normal disk. Both complete disks are restrictions of the same replacement map, so their sphere membership and closed embeddings follow from the already proved full-face statements. Their mutual disjointness follows from replacement injectivity and `r ≠ -r`. `cap_gluing` is the full replacement gluing equation specialized to these exact two circle points; each entire cap boundary is the stated actual tube longitude.

## Independent fresh evidence and reused prerequisites

The author's final `evidence/verification.json` was personally checked `pass=true` and the new source hash agrees with `FREEZE.json`'s `sha256` table. The successful independent run was session **28588**, exit `0`.

- The entire new source was compiled into a new empty `evidence/objects` directory: zero diagnostic bytes, no warnings.
- Exactly **13 public declarations** were separately queried; each reports exactly `Classical.choice`, `Quot.sound`, and `propext`. Both private helpers were read and kernel-checked as part of the complete source. No forbidden proof tokens occur in the comment-stripped body.
- **6074** actual recursive source headers and **6073** selected reused objects were resolved without missing imports.
- The author's round-three output directory **and** its two-source round-two output directory are excluded from the independent search path. The round-two modules are instead selected from this reviewer's `casson_pair_round2_peer_review/evidence/objects`; their reviewed source hashes and successful prior compilation provenance are checked.
- Exactly **15 old research objects** are reused: those two independently reviewed round-two outputs plus the thirteen previously inventoried geometry/cancellation objects (`ReferenceCancellation`, `SingleKinkCancellation`, `FiniteSingleCancellation`, `StandardCutTriangularCoordinates`, `TriangularBody`, `TriangularBodyBall`, `CoreCutNormalization`, `SliceFoldComparison`, `CoreExplicitCancellation`, `ExplicitCorrectedAttachment`, `FiniteSingleRadial`, `FiniteSingleGlobal`, `OuterCutBands`). The latter thirteen selected paths and object hashes match the author's final recorded cache list. The remaining **6058** objects are existing package/reference/canonical/toolchain caches.
- All reused objects are read-only prerequisites, not recursively rebuilt or newly independently certified in this one-source review. There is no fallback for the new target object.
- **12196** actual source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. The target frozen hash and the two reviewed round-two source hashes match.

An initial checker-only preflight stopped because it incorrectly derived the namespace from the filename. The checker was corrected to the source's actual `Poincare4D.Round3ActualSurgeryBoundary` namespace before the successful run; no author Lean source was changed.

Reproduction: `python3 research/parallel_codex/casson_surgery_round3_peer_review/verify.py` from the repository root, with a new empty independent object prefix. The checker refuses to overwrite completed objects. Machine records are in `evidence/verification.json`, the public/private inventory, per-declaration axiom results, actual header/cache selections, environment, before/after hashes and both logs.

## Scope limit

This is a proved **attached-side prerequisite**: a complete replacement free-face solid torus and two genuine embedded boundary caps, with exact original-tube gluing and actual retained-torus disjointness. It does not produce a global parent page, carry out its compression, prove a locally flat compressed spanning disk/normal neighborhood, recognize the full filled ball pair, establish the corrected pointwise marking's extension or certify Kirby zero framing. It is not arbitrary Casson-handle standardness.

Only this review directory was written. No author source/freeze, old object, canonical/reference source or configuration was modified. No round-four file was inspected or edited. No agent was spawned. Review complete; no further proof work initiated.
