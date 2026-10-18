# Actual formal path concatenation

Status: author compiled under official Lean 4.35.0; ready for root consumption and staging. No Git changes, old-source edits, shared-bank changes, or whole-library audit were performed.

## Terminal API

Import `FormalPathConcatenation`; namespace `LashofFormalPathConcat`.

For arbitrary topological parameter `P`, the original model `E`, original charted spaces `M,Q`, and arbitrary `X : Set M`:

```lean
H0 H1 : FormalGerm (E := E) (P × unitInterval) M Q X
hjoin : reparam H0 (DS028.atTime 1) = reparam H1 (DS028.atTime 0)
```

`concat H0 H1 hjoin` is an actual class in that same formal germ space. `concat_left` and `concat_right` identify its restrictions on the entire closed half cylinders with the original paths reparametrized by `DS028.doubleLeft` and `doubleRight`. `concat_zero` and `concat_one` give the two literal outer endpoint equalities. `exists_concat` exposes the requested existential terminal.

`exists_join_of_common_endpoint` takes equality of the two original final germs and produces a path between their original initial germs, consuming `DS029.reverse`. `reverse`, `reverse_zero`, and `reverse_one` are only aliases of the fixed DS029 implementation/theorems.

There is no compactness assumption on `P`, no closedness assumption on `X`, no supplied filler, and no additional seam-compatibility hypothesis.

## Construction and source preservation

`exists_representative_concat` extracts the original endpoint `UniformlyAgree` witness, including its common spatial open set and ambient open source containing the whole section. The parameter overlap is the genuine seam `leftHalf ∩ rightHalf`, homeomorphic to `P` at time `1/2`. `exists_ambient_parameter_source` lifts that witness to the surrounding total space. It is not applied to an arbitrary whole half cylinder.

The two BMRs are directly `DS028.leftBMR` and `DS028.rightBMR`. The existing `glue_finite_closed_representatives` produces an actual common-domain representative. Both source membership and values from its pasting conclusion are retained in the `UniformlyAgree` witnesses on the whole halves. Thus endpoint agreement follows from actual closed-cover gluing, not from a newly assumed path certificate.

## Provenance

The four unchanged DS028 sources are copied under `inputs/` from commit `46f0744f8a1a03c52819242153d33bcef90e758c`; the unchanged DS029 reversal source is copied from `838f012e61afc7dec7db43d99ca1023fc9037177`. `INPUTS.json` records every original path and source SHA. All five were normally compiled into this scope's private objects; mathematical credit remains with DeepSeek.

The new Codex sources are `FormalConcatSeam.lean` and `FormalPathConcatenation.lean`. The seam helper was produced by the disjoint `core_semantics` child. Its bounded read-only check of the main gluing proof found no semantic defect; it did not review its own seam helper and did not run an independent full gate.

## Actual build evidence

- Main: `build/FormalPathConcatenation-006.json` and `.log`; exit 0, 2.78 seconds, zero diagnostics. Ten printed terminal declarations use only `propext`, `Classical.choice`, `Quot.sound`.
- Main source SHA256: `677d272693f737b335b0f091878bd1710ee7c8aa8174f737913a1cb995c01180`.
- Seam: `build-seam/run-002.json`; exit 0, zero diagnostics, three printed declarations standard-three only. Source SHA256: `c57ebabcf03d228634753c04bd1d62183d46aa5381a8be428bc716635ab5540b`.
- DS reference builds: `build/{TimeMaps,Pieces,LiftedCover,AdapterPieces,FormalPathReversal}-001.json`. Original TimeMaps has four warning headers; LiftedCover has two; the other three have none. All exit 0.
- Earlier main attempts are preserved: run 001 established representative gluing; 002/003 exposed only endpoint subtype transparency; 004 completed the quotient result; 005 exposed generic-Bool unfolding after explicit DS adapter reuse; 006 resolves that by the definitional adapter identity and consumes DS029.

`SOURCE_FREEZE.json` binds current source hashes. The complete usable `LEAN_PATH` is in `environment.json`; its leading new prefixes are this scope's `objects/` and `build-seam/objects/`, followed by immutable inherited banks. Only these two new modules and the five exact input sources were compiled.

This closes the DS028 finite closed-cover remainder. It does not assert associativity, naturality of the chosen concatenation, or a new global smoothing result.
