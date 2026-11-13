# Compact carrier in one original finite source stage

## Status

AUTHOR_VERIFIED. Items 1–3 are complete. Independent mathematical review is pending.

The proved theorem is `Poincare4D.CompactCarrierStage.compactCarrierStageTarget_holds` with exact type `compactCarrierStageTarget`.

For every Type-0 P with the same topological, charted, smooth-manifold and Hausdorff instances as `OriginalRealization`, every `U : Opens P`, every `R : OriginalRealization U`, and every compact `Z ⊆ CappedCylinder U`, there exist a single natural-number stage n and a closed embedding of Z into the carrier of the original `stages R.inputs R.data.smooth R.data.sublevels R.bottom_baseline R.top_baseline n`. Each embedded point maps through the original `colimitInclusion` and `R.realization` to its value in Z.

Compactness of Z is the sole additional hypothesis. The statement includes the empty carrier.

## Proof

1. Apply `R.exhaustion.exists_superset_of_isCompact` to select n containing Z.
2. Use `R.exhaustion_eq n` to map Z into the original closed sublevel at `R.inputs.level n`.
3. Give Z its compact-space instance. The subtype map into the Hausdorff sublevel is continuous and injective, hence a closed embedding.
4. Compose that map with the inverse of the existing original stage homeomorphism.
5. Apply `R.point` and the homeomorphism inverse identity to obtain the exact original point formula.

The construction follows the survey plan. `Stage.homeo` is the existing stage-homeomorphism field. Name checks and source reads established its target as `DifferentialGeometry.Topology.Morse.SublevelSpace`.

## Official evidence

Commands were run inside this scope with `python3 environment/build.py <Module>` using the prepared official Lean 4.35.0 environment.

| Module | Official receipt | Exit |
|---|---|---|
| CompactCarrierTarget | build/CompactCarrierTarget-001.json | 0 |
| CompactCarrierProof | build/CompactCarrierProof-001.json | 0 |
| AuditCompactCarrier | build/AuditCompactCarrier-001.json | 0 |

All three current source hashes, snapshots, logs and output objects match their receipts. Official logs contain zero warnings. There were 3 official builds and 0 official failures. Every build completed within the 240-second and 8-GiB caps.

## Throwing audit

`source/AuditCompactCarrier.lean` checks the proof constant's type by exact expression equality with the frozen target constant. It enumerates both mathematical modules through their module constant inventories and audits all 5 owned constants, including 3 generated target proof constants. It rejects owned axioms, unsafe or partial declarations, compiler implementation replacements, and any transitive axiom outside `propext`, `Classical.choice`, and `Quot.sound`.

A separate explicit worklist walk traverses every owned constant's type and body, including opaque bodies, and continues through all referenced imported constants. An unknown constant throws an error. Every reached axiom is checked against the same three-element allowlist. The successful actual closure contains 55,568 constants and exactly the 3 allowed axioms.

The audit also verifies the supplier modules for `OriginalRealization`, `OriginalRealization.point`, `stages`, and `colimitInclusion`, and requires their membership in the actual dependency closure. The official log ends with `COMPACT_CARRIER_EXACT_TYPE_OWNED_SAFETY_STD3_CLOSURE_PASS`.

Probe 012 confirms that the audit module adds zero declarations and that the theorem imports with its exact target type.

## Probe record

Author probes are runs 003–012. Eight succeeded and two failed, with zero watchdog kills. The lead-prepared runs 001–002 are outside these counts.

- Run 005 found an unqualified target name and an incorrect exploratory `SublevelSpace` namespace. Source inspection and the corrected name probe 009 resolved both.
- Run 006 found an ambiguous subtype projection in the injectivity proof. An explicit sublevel type fixed the projection. Proof probes 008 and 011 succeeded. Run 011 also verifies the final warning-free proof source.

Failed-probe counts per file are 1 for `CarrierExtraNames.lean` and 1 for `CompactCarrierProof.lean`. Every other probe file has zero failures. Each official module has zero failures.

## SHA-256

- `source/AuditCompactCarrier.lean` — `f678c8c343b4a9dd08b75cc7ed852630715ad5f51052422ad083f6153e503619`
- `source/CompactCarrierProof.lean` — `b3fd68f6266b9945a7295c1610f4f3d70730787012b55a69e26f6c19532b6cc9`
- `source/CompactCarrierTarget.lean` — `8a53ce091b8d59183aaa78392496f2253669d7a54c2d78e05a5bfb7999f7a151`

`TARGET_FREEZE.sha256` freezes the compiled target. `ARTIFACTS.sha256` lists every author-created artifact, including this report, the handoff, probe sources and archived runs, official snapshots, receipts, logs and objects. The inventory excludes its own bytes.

## Mathematical boundary

The original theorem `poincare_4d_topological` remains INCOMPLETE. The completed result supplies the compact-carrier point-set adapter. Construction of geometric carriers, relative modifications, cancellation, and the final product remains open in the project context.
