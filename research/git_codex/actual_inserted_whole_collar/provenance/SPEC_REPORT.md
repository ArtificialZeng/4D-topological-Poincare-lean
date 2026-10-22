# Genuine inserted whole collar: exact next producer

## Decision

The same literal globally inserted disk can and should receive a **new `WholeCollar A`**. Its map is exactly the inserted disk expressed in the original real source coordinates. This is a real full-frontier regular neighborhood with BOTH original arc parameters and the original prescribed corner germs. It is not a claim that the disk still has the old normal-only edge ribbon.

`source/InsertedCollarTarget.lean` is frozen and actually elaborated by official Lean 4.35.0 (exit 0; std3 axioms for the raw proposition). It has **no proof yet**. It accepts only the already-proved original fitting/germ/insertion outputs and the literal `replacement`. It does not accept a successful collar, endpoint germ, or framing section.

## Why the old collar is incompatible

`ProtectedGenericDisk W.collar F N` requires equality on an OPEN neighborhood of the entire frontier (`SameRichTarget.lean:87–106`). The twist changes the bottom inward derivative at `flatTime τ = 1/4`: in the explicit patch coordinates the baseline inward vector is e2, whereas the new vector is e1−e3/2 (negative patch) or −e1−e3/2 (positive reflected patch). The unchanged boundary tangent is e0. Applying the same invertible actual room derivative and the positive scale does not remove this tangent-plane difference. Thus the same open old collar would force a false derivative equality. Boundary-value equality is not an open-collar equality.

`OpenWholeCollar E` also fixes the old lower normal-only ribbon on a prescribed open patch. Rebuilding that same record is not the next task. This does NOT make the mathematical boundary twist impossible; the exact `InsertedDisk` container already records why a general changed collar is required (`PrescribedRelativeEulerTarget.lean:57–64`).

## Exact new producer

The frozen `insertedWholeCollarTarget` outputs for each sign a `C : WholeCollar O T Q S a b A` with:

* `C.map z = replacement room τ ε η D sg (planeCoordinates.symm z)` for EVERY real source point;
* actual ambient interiority throughout `C.neighborhood`;
* actual ambient eventual equality of C.map to the old W.collar.map at BOTH original corners `(0,0)` and `(1,0)`.

The existing WholeCollar record additionally contains open neighborhood, whole frontier containment, native smoothness/rank, both full marked edge identities, and `AgreedCornerGerms` for actual original corner charts/patches. No parametrization or source disk changes.

## Concrete proof DAG

1. **Actual corner exclusion.** `fittingData` puts every point of the original rectangle in `lowerRibbonSource '' edgeMiddleOpen`. `lowerRibbonSource (σ,t)=(t,edgeScale t*σ)` and the strict middle time bounds exclude BOTH source corners. Obtain the needed `insertedRectangle` nonmembership for their original complex preimages.
2. **Genuine ambient corner germs.** Consume `ActualGlobalPostInsertionLedger.replacement_germ_outside_rectangle` (SelfPairLedger:105). This uses the actual formula outside the compact source support, not merely equality inside the closed lens. Compose with planeCoordinates.symm; use the old B.eq_open and B.frontier_K to get eventual equality to W.collar.map.
3. **New open regular room.** Extract global smoothness plus native rank/interiority on all of complexLens from the SAME insertionLaws. Apply `ActualSmoothNormalQuotientBundle.regularRoom_of_native_rank` (OpenRegularRoom:18) to this exact replacement. Pull the open room back by planeCoordinates.symm. Its source differential is an isomorphism, so native rank transports. No boundaryless-X assumption or newly supplied normal frame is needed.
4. **Original arcs.** The insertionLaws full-frontier equality plus B.left/right give C.left/right with unchanged original parameters.
5. **Actual prescribed corners.** Extract the old W.collar.corners witnesses, retaining their C/epsilon/K. Shrink only their positive delta to fit the new regular room and the actual equality germ, and to delta≤1/8. `source_corner_images_open` (CornerSourceCoordinates:73) supplies openness. The two polynomial corner maps are continuous and carry zero to the respective original corner. Their old patch formulas therefore remain true on the chosen smaller OPEN squares. Assemble the existing WholeCollar record.
6. **Same-witness consumer.** Combine with C2 `combinedLedgerNativeCrossingTarget_holds`, retaining exactly its room/U/τ/ε/η/V/D/replacement and entire native crossing + selfpair ledger. Do not select an independent insertion or reprove their facts.

The literal replacement is essential: insertionLaws for an arbitrary β only states certain outside equalities on the lens; by itself that is insufficient to retain the original ambient corner germs outside the lens. The raw target deliberately fixes the actual producer.

## Ownership and remaining dependencies

C1 owns the producer of the original `RelativeTwistGeometry`, including genuine prescribed quotient continuity/nonzero and later frame matching. C4 owns native ratio traces. This collar task must not duplicate either.

A new WholeCollar alone does not give an old-style OpenWholeCollar E or a new ProtectedGenericDisk for the old W. Existing WholeBoundarySection is typed using that protected-old-collar family; the original canonical vector field can remain geometrically prescribed, but its new quotient nonvanishing and source correspondence must be furnished by C1's actual G producer and subsequent general-collar adapter. Do not redefine the section to force zero integer.

Iteration needs either a producer of the suitable general changed-collar state with the actual prescribed section, or a carefully specified fresh untouched insertion room. Neither follows merely from this WholeCollar. Do not silently claim repeated twisting, zero framing, a Whitney move, DET, or original Poincare.

## C2 preceding host seal

Author result sealed `083743687fe4303fba76cffcdcfd800accc31ef2` in agent/codex-2: exact 121 manifest paths; all 118 listed hashes, 120 MANIFEST entries and 9 selected source/object/log/receipt/environment/snapshot bindings verified; live runner PID4234 absent; index empty before/after. No recompilation or mathematical source edit. ALL31, std3/safety, 0 selected warnings; five failed attempts retained. Author receipt is `research/git_codex/actual_native_sheet_crossing/RECEIPT.json`. This administrative seal does not replace independent milestone semantic review.
