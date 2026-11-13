**Continuation 5 stopped with the raw parent transitions open.** Items 1 and 2 are complete. Item 3 has certified local inverses, raw charts, transport and boundary reductions. Item 4's single-input terminal remains pending. The main module reached three official failed builds.

The two statement files are frozen in `STATEMENT_FREEZE_R4.sha256`.

- `source/SBA5R4Certified.lean` imports only `PCollStatementsR2` and uses namespace `Poincare4D.ParentCollarLead`. Its SHA256 is `b498951157ddf571d5016e2de567c8d33fc701e7172cd34d8bc6eb0f5d966df8`.
- `source/SBA5R4Statements.lean` defines `Poincare4D.SBA5.R4.ParentCompatibilityTargetR4`. Its SHA256 is `50b83ad2224a49fde1210ed5a2f2f1d32f575b32cd6f945a4ac6c9f2e8ff709a`.

The certificate body and argument order match the requested frozen definitions. It evaluates the four junction clauses at the actual collar's profile and cutoff scale. The forgetful implication to `pcollA2TargetR2` is proved. Certified collar existence remains the A2 worker's input.

The strongest compiled terminal is `Poincare4D.SBA5.R4.smoothStage_of_A2certified_and_parentR4 : smoothStageTarget` with exactly

1. `Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2`
2. `Poincare4D.SBA5.R4.ParentCompatibilityTargetR4`

`stageBase_of_A2certified_and_parentR4` has the same two hypotheses and concludes `stageBaseTarget`. Each seam keeps the certified collar selected with width cap 1 through its concrete halves and through the supplied parent chart. Existing fields enforce the smaller geometric bounds. The accepted child family and openness are reused.

The completed proof modules provide the following entry points.

- `R4.certified_junction_local_inverse` and `R4.parent_cone_inverse` give smooth inverses at all certified parent points in the junction boxes, including zero depth.
- `R4.parent_local_model_inverse` and `R4.parent_outside_model_inverse` apply the proved PCS producers directly.
- `R4.rawParentChart_source`, `rawParentChart_target`, `rawParentChart_apply` and `rawParentChart_reads` describe the exact block parent chart.
- `R4.parentChart_eq_transport` identifies any supplied Stage parent chart with the raw chart's off-seam transport.
- `R4.parent_compat_certified_base_of_raw` transports raw compatibility to the certified Stage base.
- `R4.parentCompatibilityTargetR4_of_shape_compat` reduces the target to canonical and five-shape raw compatibility.
- `R4.parent_compat_of_canonical_and_boundary` reduces literal compatibility to common boundary charts once canonical compatibility is proved.

Remaining work is the explicit identification of the actual chart transitions with the model maps and their inverses. Canonical overlaps need the bridge from `P.smooth_neg` to the half-space groupoid transition. Boundary overlaps need phase normalization, the appropriate local/outside/cone representative, a common boundary chart and the coordinate identities on its neighborhood. The inverse-function theorem component across depth zero is compiled.

`source/SBA5R4ParentCompat.lean` preserves the final failed construction. Official receipts `build/SBA5R4ParentCompat-001.json`, `-002.json`, `-003.json` all have exit 1. Their snapshots preserve the three approaches. The final attempt derives zero depth and the off-core annulus at boundary overlaps and specializes the smooth inverse data. Canonical smoothness and the common boundary-chart construction remain open. The module stopped at the binding three-official-strike limit. Probe failures were not counted. No object exists for the failed module, and completed modules do not import it.

`parentCompatibilityTargetR4_holds` and `smoothStage_of_A2certified` remain pending. The old profile-localization approach was dropped by lead decision. The new junction producer modules were unnecessary for the completed items.

| Completed module | Current official receipt | Exit code |
|---|---|---|
| `SBA5R4Certified` | `build/SBA5R4Certified-001.json` | 0 |
| `SBA5R4Statements` | `build/SBA5R4Statements-001.json` | 0 |
| `SBA5R4Assembly` | `build/SBA5R4Assembly-001.json` | 0 |
| `SBA5R4JunctionInverse` | `build/SBA5R4JunctionInverse-001.json` | 0 |
| `SBA5R4ParentModels` | `build/SBA5R4ParentModels-001.json` | 0 |
| `SBA5R4ParentRawChart` | `build/SBA5R4ParentRawChart-001.json` | 0 |
| `SBA5R4ParentTransport` | `build/SBA5R4ParentTransport-001.json` | 0 |
| `SBA5R4ModelCoordinates` | `build/SBA5R4ModelCoordinates-001.json` | 0 |
| `SBA5R4RawReduction` | `build/SBA5R4RawReduction-001.json` | 0 |
| `SBA5R4BoundaryReduction` | `build/SBA5R4BoundaryReduction-001.json` | 0 |
| `SBA5AuditR4` | `build/SBA5AuditR4-002.json` | 0 |

`SBA5AuditR4-001` also exits 0. The current 002 audit includes the boundary reduction. It checks 426 owned constants and 295 theorems, with full closure 83,571 and R4 root closure 83,268. Both use exactly the three allowed axioms. Unknown constants throw. The R4 roots exclude the earlier residual inputs and weak selected base. Statement/import and exact theorem-type checks pass.

All eleven completed source/object/log/receipt hashes verify and each has a byte-identical passing probe. Twelve freeze manifests verify. `VERIFICATION_R4.json`, `SOURCE_R4_FREEZE.sha256`, `INPUTS_R4.json` and `INPUTS_R4_FREEZE.sha256` record the evidence. All completed modules are at most 112 lines. The accepted earlier source and gap bytes are preserved. `HANDOFF_R4_CHECKPOINT_HISTORY.md` preserves this turn's checkpoints, and `REPORT.md` gives the full scope and receipt record.

The original Poincare theorem remains incomplete.
