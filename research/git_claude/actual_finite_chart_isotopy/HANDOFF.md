# HANDOFF — CL-ACTUAL-FINITE-CHART-ISOTOPY

Status: **DONE (author-compiled).**
- ACK `c80031bab`, freeze `c17b53fe3`, proof `ba6b9c38b`, report `d6b2d0834`.
- Accepted gate: Gate-001, ALL6, std3, `@exactRaw`, zero warnings.
- Receipts: `build/ChartIsotopy{Target,Raw}-001.json`, `build/ChartIsotopy-001.json`, `build/GateChartIsotopy-001.json`.

## Consumer API

Module `ChartIsotopy`, namespace `Poincare4D.ActualFiniteChartIsotopyProof`. For the `LEAN_PATH`, see
`environment/environment.json` (it includes my sealed `actual_finite_chart_supported_extension/objects`).

- `finiteChartIsotopyTarget_holds`.
- `isotopy sign i hK hKs h hfix hc hci h0`. The input is a local family fixing the same `Kᶜ`, jointly continuous
  both ways, with `h 0 = refl`. It returns `∃ hmem hmem' H` with:
  - the forward and inverse pointwise marking;
  - joint continuity both ways, and `H 0 = refl`;
  - the compact common support, with complement fixed both ways and moved closures inside;
  - the boundary fixed both ways at all times;
  - image and disjointness transport;
  - terminal stationarity.
- `restrict_symm_coe`.

## For root

Feed `isotopy` your `addLipschitzIsotopy` cutoff family, with `K` a `local_availability` ball from `cd351e59a`. It
yields a genuine ambient isotopy of the SAME finite quotient that fixes the whole physical boundary. Its terminal map
transports your terminal disjointness (GP-a `110cc9b61` vector `v`).

Not done: the cutoff isotopy itself (root), glued Stage, corrected `C_j`, Whitney, DET. No push. No new agents or models.
