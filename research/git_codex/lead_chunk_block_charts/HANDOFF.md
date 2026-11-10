# HANDOFF — LEAD-CX-H7

Status: **PARTIAL**. Task dated 2026-11-10; handoff completed 2026-11-11 (+08).
Stopped after documentation and verification. No running compiler remains.
No Git state changes, installs, environment edits, dependency rebuilds, outside
writes or sub-agents were used.

## Proved, with exact scope

`Poincare4D.ChunkBlockCharts.chunkBlockChartsTarget_holds` proves the frozen
fallback target `chunkBlockChartsTarget`: a locally finite compact chunk
product presentation of abstract Hausdorff `W` gives a faithful homeomorphism
to its prescribed quotient model and compact block charts to that model,
preserving all chunk coordinates. `line_two_consecutive` proves that each
whole line has indices in `{n,n+1}`. The separate example is the two closed
half-interval slabs with local coordinates `2t` and `2t−1`, and explicitly
checks the nonempty seam and its reset local time.

**NOT proved:** `Nonempty (CompactBlockCharts W (P × unitInterval))` for the
actual Morse realization, or the native geometric normalization that would
imply it. `chartsOfMarkedModel` is an adapter with a missing marked-model
homeomorphism as an explicit input. Q2 is still OPEN. The original Poincaré
theorem is INCOMPLETE. No submission or original-theorem completion is claimed.

The frozen fallback's cross-chunk face restriction has also not been derived
from native Diagram 10.6. See STATEMENT.md and REPORT.md before reuse.

## Official receipts and failed-build counts

All final modules used the supplied restored Lean 4.35.0 environment, with
240-second / 8-GiB caps. No job was killed. Final source hashes and all receipt
artifacts were independently matched by the local VALIDATION.json check.

| Module | Final receipt | Final exit | Failed official attempts | Failed probe attempts |
| --- | --- | --- | --- | --- |
| ChunkBlockChartsTarget | `build/ChunkBlockChartsTarget-002.json` | 0 | 1 | 0 |
| ChunkBlockCharts | `build/ChunkBlockCharts-002.json` | 0 | 0 | 1 (`003-Core`) |
| ChunkBlockChartsExample | `build/ChunkBlockChartsExample-001.json` | 0 | 0 | 1 (`005-Example`) |
| GateChunkBlockCharts | `build/GateChunkBlockCharts-001.json` | 0 | 0 | 1 (`008-Gate`) |
| API discovery only | none | n/a | 0 | 1 (`002-Api`) |

Official history: Target-001 exit 1, Target-002 exit 0; Main-001 exit 0,
Main-002 exit 0; Example-001 exit 0; Gate-001 exit 0. The first main receipt
predates the explicit residual adapter and is superseded by Main-002.
No module reached a stop-rule threshold. All failed source snapshots and logs
are retained; failed diagnostics are not accepted proof evidence.

Gate-001: exact frozen type PASS; all 100 owned declarations safe with
transitive axiom sets contained in `{propext, Classical.choice, Quot.sound}`;
28 target declarations, 24 proof declarations, 48 example declarations.
The frozen proof and all printed exported results report these three axioms.
The gate includes generated/private constants and rejects owned axioms,
nonstandard dependencies and prohibited execution declarations. No independent
human semantic review is claimed.

## Open points for the lead

1. Decide whether this quotient-realization fallback is useful to retain. It
   does not supply the requested marked-product block charts.
2. Supply the actual lower-boundary marking by P, exact side/slab transition
   maps and comparison of the exchanged chunks with the same W.
3. Prove a continuous normalization of complete one/two-chunk lines, including
   itinerary-changing corners, and a continuous inverse. The desired missing
   result is `GluedProducts D ≃ₜ P × unitInterval` with that marking.
4. Generalize the input interface to native side-face gluings, or prove an
   appropriate refinement. The quotient-pasting argument itself does not use
   the restrictive horizontal-face field.
5. Apply that genuine marked-model theorem and `chartsOfMarkedModel` to the
   literal `W := CappedCylinder U`. No such application is asserted here.

These points concern what has not been formalized in this packet; they do not
refute Freedman's full geometric construction.

## SHA-256 inventory

`FILES.sha256` gives the SHA-256 of every regular file in this scope, including
this HANDOFF, prepared environment files, sources, objects, receipts, snapshots
and probe logs. Only `FILES.sha256` itself is excluded, as a checksum list
cannot contain its own digest. Key delivery hashes are repeated below.
`TARGET_FREEZE.sha256` pins the unchanged target source. Input hashes are in
`INPUT_PROVENANCE.sha256`.

| File | SHA-256 |
| --- | --- |
| `STATEMENT.md` | `6bf3b2ac505696de8f9832b4ead46e8e89026bee7777f260278083547c25f455` |
| `REPORT.md` | `db738177bba20128371a9e5586b468f4c52ccafb50e23e03825c676550ae94a2` |
| `TARGET_FREEZE.sha256` | `65166051fdae995df31bddafaae080531ea5f85477c7f9a3ed9637a1eb80f166` |
| `INPUT_PROVENANCE.sha256` | `97897600215e3b5a13ef8685b00a7123eda28eb45642c75d94a4b20d5baae475` |
| `VALIDATION.json` | `77efb0f7a22c2f59f2b15a37e27dcadc118ffe7dae34d87b8c97635eef139963` |
| `source/ChunkBlockChartsTarget.lean` | `f6705568c41315a06665ce11684659670ad85539f7d86a5c757f1c2c32edecfb` |
| `source/ChunkBlockCharts.lean` | `d969613a8d360ab1eaab2ce88b809709640697eadf18c21d8eb85ced5243597a` |
| `source/ChunkBlockChartsExample.lean` | `a359887fa5cc12cd752bc737f305b90fd501ac6fc09a2b149f043bed67f6abea` |
| `source/GateChunkBlockCharts.lean` | `f2cc9ef17e73b855ccb2025aeb124da6657d9d3256c8083b32865da92777a7db` |
| `build/ChunkBlockChartsTarget-002.json` | `8d7d711f698f728b27d262281b761cb8588f0ae80a2930ecccdbbe5f07b3d51f` |
| `build/ChunkBlockCharts-002.json` | `d25607b7fe363db7e3e20e382ea6758e4daebbd8b036bcbc9083551d214f25ae` |
| `build/ChunkBlockChartsExample-001.json` | `fd96ef0a6d049060422fce77449bbd34f7e858e52c4e2b58252e156dfbf865c4` |
| `build/GateChunkBlockCharts-001.json` | `ca7f2886e4f211ba4d62622b0987035d1bdfe7154008e2e7c0b4efcc8d8c27a1` |
