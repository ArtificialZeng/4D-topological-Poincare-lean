# Independent review: CutFacePlanarChart

Reviewer: `supported_avoidance`. Author: `geometry_replacement`. Review scope is the one new frozen `CutFacePlanarChart.lean` source and all 32 public declarations. Canonical dependencies are checked inputs, not counted as new independently authored declarations. No author proof source or configuration was changed.

## Full-source semantic findings

The source is a direct consumer of the literal global `BoundaryPeriodicOutside.gamma`, not a hypothesized planar inverse. The full new source and the actual gamma/height implementations were read before the independent gate.

1. `gamma_midpoint` proves the exact whole-real-parameter identity `gamma (1/2) u = i*height u` from the actual gamma polynomials/trigonometric formula. It keeps the complete real transverse coordinate and does not impose `u=0`.
2. The longitudinal real derivative is the actual value `-3+(9/8)*sin(u/2)` and is at most `-15/8`; the longitudinal imaginary derivative is zero. The private hump derivative is proved from multiplication and used in these actual derivative calculations.
3. The transverse real derivative is zero and the imaginary derivative is the existing actual `height' u`. The canonical `CocoreAttachmentHeight.deriv_height_le` gives the uniform upper bound `-1/32` for this negative derivative.
4. Both partial readings are derived by composing the actual global Fréchet derivative with the two real coordinate lines and using derivative uniqueness. `planarDerivative_apply` then proves the full derivative formula for arbitrary real input vectors by their two-basis decomposition. There is no assumed diagonal derivative or assigned sign.
5. `jacobian` is the product of those actual diagonal entries. Its lower bound `15/256` follows by multiplying their positive negative-values. The subsequent kernel/injectivity proof uses the proved entries directly; equal real dimension proves surjectivity. It does not substitute a target invertibility assumption.
6. Global `ContDiff` of the literal gamma map gives its actual strict derivative. The official inverse function theorem produces `localChart u`; the map of this chart is exactly the original gamma. The source proves actual source/target membership and both inverse readings on their correct source/target sets, as well as the open-embedding restriction.

No mathematical defect or required repair was found. The conclusions hold for every real `u`, so they include all real parts of the complete original closed transverse disk, including its parameter-circle edge. The source does not claim one global gamma inverse on the union of these chart neighborhoods, a full three-dimensional seam map, whole joining-union membership, a global bicollar, ambient standardness or framing.

## Independent verification

The checker uses a new peer object directory first in the official environment, compiles the entire frozen source, and then imports that fresh object for every public axiom query. It does not use the author's object directory. It resolves the actual recursive source-header closure, excludes hidden package directories, verifies exact frozen proof hashes and before/after source/configuration/checker hashes, scans the entire comment-free source for proof-escape tokens and rejects unresolved imports or warnings.

The machine result is `evidence/verification.json`, with commands/environment, fresh-object hashes, declaration list, full compiler logs and before/after tracked hashes in the same evidence directory. Exact final gate numbers and PASS status are recorded there.

Frozen source SHA256: `b395b66123db0052debd831ce82c8d9b1aa78a40c9c206547646d7d9f9d52a03`.

Final independent result: **PASS**. The whole source produced zero diagnostic bytes and no warnings; all 32 queries report only `propext`, `Classical.choice`, and `Quot.sound`. All 4,990 actual import-header source hashes and all 5,028 tracked hashes were unchanged. Frozen SHA matches; forbidden tokens and unresolved imports are both zero. No source edits or mathematical repair suggestions.
