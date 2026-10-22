# Actual finite core identification

Status: **AUTHOR VERIFIED**. The unchanged frozen raw target and its fully expanded consumer have actual official Lean 4.35.0 proofs. The owned gate checks all 22 declarations in six mathematical modules, including eight internal/generated declarations and zero private declarations. Every transitive axiom is among `propext`, `Classical.choice`, `Quot.sound`; no owned axiom, unsafe/partial implementation, or `implementedBy` is accepted. Accepted builds have zero warnings. Failed attempts and their original source snapshots are preserved.

## Exact result

Import `FiniteCoreMain` (or `FiniteCoreConsumer`). Namespace `Poincare4D.ActualFiniteCoreIdentification`:

- `finiteCoreIdentificationTarget_holds` proves the unchanged `finiteCoreIdentificationTarget`.
- `finiteCoreIdentification_expanded` states and proves its literal raw quantifier body.
- The actual local comparison is constructed by `finiteLocalComparison` from independently proved `LocalSignedComparison` producers, retaining both complete original branch formulas. It is not an arbitrary port-compatible local homeomorphism.
- The actual outside producer supplies its same original `B`, `χ`, full trace, and both port squares. `comparisonOfComponents` constructs the whole actual-cut homeomorphism `C.equiv`.
- On the whole closed outside core: `realizedMap R C.equiv (coreDisk sign z) = d (h.symm z)`.
- On each whole closed hole `(κ i, side)`: the formula is `d (center (i,side) + χ.symm (holeCoordinate (κ i,side) z))`.
- From the actual finite closed-piece cover and the genuine source-room bounds, the range of this SAME realized standard core equals exactly `d '' S`.

The output retains `WholeFiniteCutComparison` itself, including both whole component squares, the closed embedding of its realization, and every original source-frontier parameter. No assumed whole-cut equivalence, core-image certificate, desired axis equality, or global source reparameterization is a raw input.

## Why the originally proposed given-h formula was rejected

The local constructor applies the SAME radial coordinate map χ to source and normal factors. Inside a source hole its inverse therefore uses `center + χ.symm ζ`. The given source homeomorphism h instead has the full room law with slope `A/a`, where `A = 1/4`. The radial χ has its inner disk slope `B/(r/2)`, where `B = 1/8`; only the outer sphere is required to agree with the given room law. These slopes agree only under the additional special radius relation `r = a`, which is not part of the raw task and is not generally available. Accordingly this packet proves the true piecewise formulas and setwise equality, and does not assert `J(coreDisk z) = d(h.symm z)` on the holes.

## Proof and scope boundaries

`FiniteCoreLocal`: explicit finite Sigma local comparison, full-port square, full branch-axis formula, and actual zero-normal evaluation from the same realized cut.

`FiniteCorePieces`: actual outside and hole formulas through the same constructed whole comparison.

`FiniteCoreRange`: both set inclusions. The reverse inclusion constructs the actual standard hole point, proves its whole outer-disk membership by explicit center/radius estimates, and inverts χ on the original closed room. It handles arbitrary finite n, including the empty representative case without a nonemptiness premise.

`FiniteCoreMain`: discharges every intermediate formula from the actual suppliers. `FiniteCoreConsumer` and `FiniteCoreAudit` verify the full raw target rather than a weakened substitute.

This proves the exact prerequisite for original-disk versus standard-core/push-off intersection classification. It does not prove a global h_core, corrected attaching framing, original Whitney obstruction zero, Casson standardness, DET, a Whitney move, handle cancellation, or full Poincaré. The input S is the actual generic disk source supplied upstream; this theorem does not assume or infer that an arbitrary ambient four-manifold is contractible.

## Reproducibility

Run `python3 environment/build.py FiniteCoreMain`, then `FiniteCoreConsumer`, then `FiniteCoreAudit` with the supplied objects already installed. The wrapper uses official Lean 4.35.0, a live 240-second / 5 GiB watchdog, source snapshots, immutable environment snapshots, and source/object/log hashes. No dependency bank was rebuilt. `environment/supplier-bindings.json` records four directly consumed supplier source/object pins and their first module resolution. `TARGET_FREEZE.json` binds the target source to its successful pre-proof receipt. Objects remain local and are excluded from Git; their hashes are retained in receipts.
