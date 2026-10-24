# HANDOFF — CL-ACTUAL-FINITE-CHART-SUPPORTED-EXTENSION

Status: **DONE (author-compiled).**
- ACK `72a4167bc`, freeze `cccc6c563`, proof `cd351e59a`, report `16e9ec794`.
- Accepted gate: Gate-001, ALL14, std3, `@exactRaw`, zero warnings, canonical-only imports.
- Receipts: `build/ChartSupportedExtension{Target,Raw}-001.json`, `build/ChartSupportedExtension-001.json`,
  `build/GateChartSupportedExtension-001.json`.

## Consumer API

Module `ChartSupportedExtension`, namespace `Poincare4D.ActualFiniteChartSupportedExtensionProof`.

- `finiteChartSupportedExtensionTarget_holds`.
- `extension sign i hK hKs h hfix` gives `∃ hmem H` with:
  - the pointwise marking;
  - fixation off `chartMap '' (val⁻¹' K)`, a compact image that contains the moved closure;
  - fixation of the whole boundary;
  - the inverse law and inverse fixation;
  - image transport and disjointness transport.
- `local_availability sign x hx`: `(i, p, r)` with `closedBall p r ⊆ sourceSet i` and `chartMap i p = x`.
- `preserve_iff`, `image_K`, `maps_K`, `symm_fix`: generic, for any space.
- `restrict`, `restrict_coe`, `isCompact_preimage`.

## For root

Feed `extension` the compactly supported Ambient homeomorphism from your GP-b cutoff (`actual_supported_translation`),
with `K ⊆ sourceSet i` (use a `local_availability` ball). It yields `H` on the SAME finite quotient, fixing the whole
physical boundary. GP-a's (`110cc9b61`) small `v` plus your `h` give `Disjoint (h '' A) B`, and `extension`'s clause (4)
transports that disjointness.

Not done: the unconditional ambient move, the actual arcs/annuli, Stage PS, framing, 4.3, DET. No push. No new agents or
models.
