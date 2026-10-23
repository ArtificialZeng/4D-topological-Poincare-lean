# Same original family: whole disks avoid other actual target boundaries

This packet consumes the proved `originalProtectedTargetCurveAvoidanceTarget_holds` at 5dc93b0f1 and applies it to the actual globally smooth left/right extensions of every OTHER original disk's arcs. It constructs a new protected generic disk for each fixed original TubeArcData/WholeCollar/F/N in the finite family. Every whole closed lens avoids every other actual original circle and every other new disk's actual frontier. All original collars, fillings, N sets and arcs remain the SAME objects; each replacement agrees on an open neighborhood of its whole original frontier.

Import `OriginalFamilyBoundaryMain`, namespace `Poincare4D.ActualOriginalFamilyBoundaryAvoidance`. `originalFamilyBoundaryAvoidanceTarget_holds` is the fixed-family API. `signedOriginalFamilyBoundaryAvoidanceTarget_holds` is the direct raw signed producer consumer. Both complete statements are frozen in `OriginalFamilyBoundaryTarget.lean`, hash `03e35d83764debbae2e520a96ee92a22162d4826d479dbd2ab3c3b67ad728cf1`, compiled Target002 before the proof modules.

## Exact target curves and complete boundary identity

`SmoothCleanArcPair` already stores `leftExtension` and `rightExtension` as maps from ALL real numbers into the SAME X, their global ContMDiff proofs, and exact agreement with its original unit-interval arcs. `circle_range_eq_extension_images` proves that the original circle image equals the union of these two images on `[0,1]`. This is exact, including both endpoints. The construction never assumes that the piecewise circle is smooth at its corners, and it never substitutes source-plane curves for target curves.

`protected_disk_frontier_image` proves, for every original `ProtectedGenericDisk B`,

`B.beta '' (planeCoordinates ⁻¹' frontier lens) = range (circleMap A.arcs.pair)`.

It uses the existing `frontier_lens_edges` and the SAME B.left/B.right equations. This also applies to each newly returned Bnew because its type retains the SAME A/C/F/N. Thus the new boundaries are not moved independently or silently replaced.

For disk i, the finite parameter type is `{j // j ≠ i} × Bool`. Its two curves for each j are exactly the original left/right smooth target extensions of A_j. Original pairwise boundary separation supplies the frontier-avoidance premise to 5dc. That producer returns the actual Bnew_i and an open frontier neighborhood V_i. The new whole-lens avoidance then gives:

- Disjointness from every OTHER original circle image.
- Disjointness from every OTHER Bnew_j frontier image, by the proved exact boundary identity.
- Every boundary point of Bnew_i avoids every OTHER full Bnew_j closed lens, by swapping the ordered pair of indices.

The last clause is the geometric direction needed for a `q-other` choice after the already explicit lens-to-disk source transport. It is proved for every boundary point, not only a preselected exit point.

## Direct original signed producer consumer

The second theorem actually calls the existing `SmoothSignedWhitneyBoundaries.smoothSignedBoundaryTarget_holds`. Its original raw hypotheses are preserved: the two same injective smooth regular sphere sheets f/g, finite full actual intersection, original SheetWhiskers, signs ±1, and the original signed group-ring zero equation. Its entire returned matching mate, involutivity, absence of fixed points, label preservation, sign reversal, unique positive representatives, lifted smooth arc family L, continuous fillings D, SignedFamilyGeometry and original pairwise circle disjointness remain outputs.

For every supplied TubeArcData family whose arcs are pointwise the SAME selected L.smooth, and every supplied original C/F/N/B family on those TubeArcData, the theorem supplies the fixed-family avoidance conclusion. The required equality `(A i).arcs = (L i).smooth` is an explicit same-witness compatibility condition, not an assumption of successful separation. The actual original signed producer supplies the separation; it is not a new final input. No arcs, original collars or fillings are reselected when applying the avoidance producer.

This direct consumer does not construct arbitrary TubeArcData from unrelated f/g, nor does it assert compatibility between a previously chosen unrelated disk family and the selected L. It preserves and consumes the original compatible TubeArcData/ProtectedGenericDisk data. The normal slice/T/q/source conversion and original family construction remain at their existing upstream interfaces.

## Actual downstream boundary and limitations

The inspected a5afa4b9 `NativeProtectedFamilyTarget` ultimately consumes `ManifoldFiniteFamilyDiskClearing.FamilyPosition` for maps from the closed UNIT complex disk. Besides other-disk avoidance of the exit point, it requires its complete original Position fields, regularity and source fiber control off the exceptional set, finite cross-disk intersections, surface/disk mixed no-triples, and protected Q conditions. Those do not follow merely from disjoint boundaries, and are not claimed here. Our actual whole-lens/other-frontier output is the boundary-separation component; its source transport must retain the literal original round disk maps when assembled into that consumer.

The signed raw contract pairs the full actual intersection according to its existing zero equation; it is not silently changed to an odd-intersection/retained-point contract. No embedded disk, pairwise disjoint full disks, smooth isotopy, embedded Whitney theorem, DET, or complete Freedman/Poincare theorem is asserted. No new nonempty original-family resident or independent semantic acceptance is claimed.

## Evidence

The official bounded wrapper and existing supplier objects were reused without supplier/global rebuild or supplier edits. `OriginalFamilyBoundaryRaw` copies both complete frozen proposition bodies literally. The author audit checks both Target/Main/Raw definitionally equal types and every owned declaration, including private/generated names, for standard-three transitive axioms and safety. Exact final receipts and counts are recorded in `VALIDATION.json`; source commits and resolved direct supplier object hashes are pinned in `SOURCE_PINS.json`. Failed pre-freeze ambiguity and geometry coercion attempts remain in build history; final status uses the final successful receipts only.
