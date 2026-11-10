# LEAD-CX-H7 report — PARTIAL

The proved result is faithful assembly of compact chunk products into their
prescribed quotient model. The requested compact block charts to the marked
`P × unitInterval` are **not proved**. Q2 and the original Poincaré theorem
remain INCOMPLETE.

## Frozen statement and proof

Frozen name:
`Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget`.
Proof:
`Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget_holds`.
Target SHA-256:
`f6705568c41315a06665ce11684659670ad85539f7d86a5c757f1c2c32edecfb`.
The checksum in `TARGET_FREEZE.sha256` was written after the successful target
build and before the successful proof build. The target has not changed since.

For abstract Hausdorff `W`, a locally finite countable compact cover `Z_i`, raw
products `Z_i ≃ₜ F_i × I`, and an exact prescribed seam normal form, the theorem
constructs `W ≃ₜ GluedProducts D` and
`CompactBlockCharts W (GluedProducts D)`. The block carriers are exactly `Z_i`,
and their maps and the global map preserve every original product coordinate
as a quotient class. `GluedProducts D` is the quotient of the disjoint raw
products by the supplied seam setoid, with the quotient topology. It is not a
synonym for `P × I`.

The quotient class of a point is independent of the chosen covering chunk by
the exact seam relation. Closed locally finite pasting proves continuity into
the quotient; evaluation out of the quotient is continuous by its universal
property. They are inverse. Local finiteness upgrades a pointwise cover to the
finite-union interior cover required by `CompactBlockCharts`; the proved global
homeomorphism transfers it to the quotient. This construction assumes no target
compact pieces, target cover, compatible local maps to `P × I`, or cumulative
stage charts.

The separate theorem `line_two_consecutive` proves that the indices of every
whole line lie in `{n,n+1}` for some `n`. This uses the transitive whole-line
relation and the pairwise consecutive-index condition. A bound just on seam
point equivalence classes would not justify this assertion about whole lines.
The incidence and face fields are not used for quotient pasting itself.

## What is missing, and source limits

`STATEMENT.md` describes the source and the gap in detail. Printed p.451 gives
the chunk products and follows their lines through at most two chunks, relying
on the earlier face/slab blueprint. This packet does not extract or prove the
coherent marked interval normalization from those geometric data.

The explicit missing output is a homeomorphism
`GluedProducts D ≃ₜ P × unitInterval`, respecting the actual lower boundary and
transport across the seams and side collars. In particular the normalization
must be continuous where a one-chunk itinerary becomes a two-chunk itinerary.
Local finiteness and a two-index bound alone do not construct that coordinate.
`chartsOfMarkedModel` is only an adapter taking this missing homeomorphism as
an argument; it is not a solution of that gap.

Hypotheses beyond what the last paragraph alone spells out:

- Exact equality in the same `W` iff the supplied seam relation holds. This is
  a producer obligation for the earlier incidence/face construction, rather
  than an asserted consequence of separate unmarked chunk products.
- Local finiteness in `W` and an actual pointwise cover. These encode the
  proper/cofinal assembly needed for pasting; compactness alone is insufficient.
- A transitive whole-line relation with consecutive indices. The text's word
  “two” refers to whole lines; consecutiveness uses the earlier diagram.
- The present `face` field restricts distinct-chunk intersections to initial
  and terminal horizontal faces. Native Diagram 10.6 also has side/slab data.
  A reduction to this presentation, or a generalization admitting the actual
  side-face gluings, remains unproved. The main pasting proof does not use the
  restrictive field, which makes that generalization possible without changing
  its mathematical argument.

Thus the original requested target to `P × I` was deliberately not frozen.
The fallback is an audited partial assembly result, not a claim that the full
Freedman construction is insufficient to prove a product.

## Explicit non-vacuity

`Poincare4D.ChunkBlockCharts.Example.data` is a full instance of the frozen
hypotheses for `W = unitInterval`. Its pieces are `[0,1/2]`, `[1/2,1]`, and empty
pieces at all indices at least two. The first two bases are singletons and the
others are empty. Product coordinates are `2t` and `2t−1`, with inverse maps
`s/2` and `(s+1)/2`. `middle_face` proves the overlap is nonempty.
`seam_endpoints` proves that the two distinct raw prism indices are related at
local coordinates `1` and `0`. Thus the horizontal face and two-chunk itinerary
conditions are exercised. `exampleCharts` applies the actual proved assembly
to this instance. This example is not a producer for any Morse realization.

## Official Lean 4.35.0 evidence

Commands were run from this scope using `python3 environment/build.py Module`.
All accepted sources are exactly their receipts' snapshots; no dependency was
rebuilt. The environment files were read, never modified.

| Final module | Receipt | Exit |
| --- | --- | --- |
| `ChunkBlockChartsTarget` | `build/ChunkBlockChartsTarget-002.json` | 0 |
| `ChunkBlockCharts` | `build/ChunkBlockCharts-002.json` | 0 |
| `ChunkBlockChartsExample` | `build/ChunkBlockChartsExample-001.json` | 0 |
| `GateChunkBlockCharts` | `build/GateChunkBlockCharts-001.json` | 0 |

The first target attempt (`-001`, exit 1) had a dependent-type mismatch between
`D.Z i` and the output chart's `C.B i`; it was corrected before freezing.
`ChunkBlockCharts-001` also succeeded, but predates the explicitly named
residual adapter; `-002` is the final source. No attempts were killed.

Probe runs are exploratory, have no official receipt, and are not proof evidence.
Runs 002/Api, 003/Core and 005/Example failed; their diagnostics and source
snapshots are preserved. Runs 004/Core, 006/Example and 007/Example passed.
Run 001/Imp was the pre-existing prepared import check. Run 008/Gate failed
on an incorrectly selected `liftIO` monad inside the type-checking block;
009/Gate passed after moving the diagnostic to the command block. The final
official gate passed with the same source.

## Axioms and audit

The accepted `#print axioms` output for the frozen proof and
`line_two_consecutive` is exactly the allowed set:
`[propext, Classical.choice, Quot.sound]`.
The example's `data`, `middle_face`, `seam_endpoints` and `exampleCharts` likewise
print these three axioms. The gate checks every declaration, including private
and generated declarations, in all three owned mathematical modules. It throws
on an owned axiom, any nonstandard transitive axiom, unsafe or partial code, or
an implemented-by declaration. It also throws unless the proof's type is
definitionally equal to the exact frozen target, with matching universe arity.
The gate passed for all 100 owned declarations: 28 in the target, 24 in the
proof module and 48 in the example. It printed `EXACT_FROZEN_TYPE PASS` and
`GATE_CURRENT GateChunkBlockCharts 0`. This is an automated kernel/dependency
gate, not an independent human mathematical review.

No new axiom, proof placeholder or prohibited evaluation mechanism is present
in the accepted mathematical sources. Failed exploratory compilations are
preserved as failures and are not counted as accepted proofs.

`VALIDATION.json` records that every final source, snapshot, log, object and
environment hash matches its official receipt, and that the target checksum
still matches the freeze. `INPUT_PROVENANCE.sha256` pins the read-only authority
and mathematical inputs. `FILES.sha256` inventories the entire delivery,
including `HANDOFF.md`, receipts, binaries and all exploratory evidence (the
checksum inventory itself is excluded to avoid self-reference).
