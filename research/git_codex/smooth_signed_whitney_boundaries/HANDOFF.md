# CLI4 handoff: smooth_signed_whitney_boundaries

Mandatory **CP1 and CP2 are author-complete**, actually compiled under official
Lean435, with **ALL58 → ALL66** std3/safety receipts. Optional CP3 is not packaged.

Namespace: `Poincare4D.SmoothSignedWhitneyBoundaries`.

| Interface | Declaration |
|---|---|
| Generic signed smooth boundary/filling Final | `smoothSignedBoundaryTarget_holds` |
| Expanded CP1 raw consumer | `actualSmoothSignedBoundaryConsumer` |
| Retained actual smooth source witnesses | `LiftedSmoothPair` / `LiftedSheetNetwork` |
| Actual original-sheet geometric condition | `SphereMeetTransverseAt` |
| Both velocities at a certified SAME point | `CornerVelocitiesAt` |
| Actual selected-pair corner helper | `selected_pair_corner` |
| Four-dimensional transverse signed Final | `transverseSmoothSignedBoundaryTarget_holds` |
| Expanded CP2 raw consumer | `actualTransverseSmoothSignedBoundaryConsumer` |

Import `SmoothSignedBoundaries` for CP1 and `TransverseSignedBoundaries` for CP2.
The raw consumers expand the smooth extensions, retained source factorizations,
full original-sheet geometry, exact continuous disk boundary and Circle range
disjointness; CP2 also expands both endpoint nonzero/independence assertions.
The same chosen arcs and disks are preserved throughout.

The CP1 raw inputs are original smooth injective immersions, finite actual common
image, original whiskers, supplied plus/minus signs and zero actual labelled
group-ring sum. Matching and positive representatives are constructed through
the existing DS204/C3 theorems. CP2 adds actual tangent-range complementarity
at every meeting and uses the true `𝓡∂ 4` model; no Boundaryless ambient/W input.

DS100's curve theorem uses the distinct norm-sphere `CellBoundary 3`; the task's
original source is metric `SphereTwo`. The initial failed target and exact
source-interface repair are preserved. The new predicate states the same
complementarity formula on the actual metric sphere. The proof uses the existing
equality-certified fiber transport used by DS100 and Mathlib's existing
`LinearIndependent.pair_iff'` criterion, without re-proving coefficient algebra.
See `REPORT.md` for the exact distinction.

Replay sequentially with `python3 environment/build.py MODULE`:

1. `SmoothSignedBoundaryTarget`
2. `LiftedSheetNetwork`
3. `LiftedOriginalPairs`
4. `SmoothSignedBoundaries`
5. `RawSmoothSignedBoundaryConsumer`
6. `AuditSmoothSignedBoundary`
7. `ActualCornerVelocities`
8. `TransverseSignedBoundaries`
9. `RawTransverseSignedBoundaryConsumer`
10. `AuditSmoothSignedWhitneyBoundaries`

Then run `python3 environment/verify_delivery.py`. The environment pins the
official compiler/search path; `reference-inputs.json` pins source-matching
DS204, C3, ALL98, DS100 and Mathlib inputs. The predecessor ALL98 manifest's
130 files were checked unchanged. All four failed attempts are preserved.

Actual final receipt: `build/AuditSmoothSignedWhitneyBoundaries-001.json`.
It checks ALL66, including 10 internal/generated declarations, with zero private
declarations, standard-three axioms only, and no unsafe/partial/implementedBy
or owned-axiom declarations. `CP1.json`, `CP2.json`, `verification.json`,
`MANIFEST.json` and `MANIFEST.sha256` bind source bytes and evidence.

Residual: geometric orientation/sign convention and vanishing and the actual
transversality premise remain inputs. Component smoothness is not fabricated.
No whole-circle corner rounding, smooth/framed/immersed/embedded Whitney disk,
framing extension, disk disjointness, DET/moves/geometric cancellation, same-W
product or original theorem is claimed. The continuous disks may be singular
and intersect. No Git/models/push/other-scope edits were used; root owns commits.
