# LEAD-R16-CX-H1-I4

Start UTC 19:25:45 on the host work clock. T1 was recorded at 19:35:02, before the 19:45:45 deadline. Start no new work after 20:45:45. Hard stop 21:05:45.

The frozen endpoint is `Poincare4D.H1.Handle.i4GeometryWR21 R` in `H1HandleTargetR21.lean:177`. The consumer is `H1I2.improveTargets_of_geometry` in integration's `lead_h1_i2_geometry/source/H1I2Status.lean:14`.

| Deliverable | Status |
|---|---|
| T1 | [CHAIN.md](CHAIN.md) records exact Lean declarations, clauses, size classes and local library suppliers. |
| T2 | [I4XStatements](source/I4XStatements.lean) and [I4XReduction](source/I4XReduction.lean) received official exit 0. The theorem is `i4GeometryWR21_of_leaves`. |
| T3 | The actual input excision leaf is closed by `collarExcisionLeaf_holds` in [I4XCollar](source/I4XCollar.lean), official exit 0. The controlled surgery and trace comparisons are closed by `controlledSurgeryExcisionLeaf_holds` and `controlledTracePushLeaf_holds`, both official exit 0. |
| T3 reductions | [I4XFinal](source/I4XFinal.lean), official exit 0, isolates seven named hypotheses in `i4GeometryWR21_of_remaining_leaves`. |
| Audit | [I4XAudit.lean](source/I4XAudit.lean) checked the frozen target, exact theorem types and 256 declaration roots. [Official exit 0](build/I4XAudit-001.json). |

The seven open hypotheses in the strongest compiled endpoint are `CompactSideBufferLeaf R`, `CompactSideAbsoluteFiniteLeaf R`, `AbsoluteDiskImageLeaf R`, `ConnectingDiskImageLeaf R`, `BatchRealizationLeaf R`, `CorePairH1Leaf R`, and `CocoreRemovalPreserveLeaf R`. The single-batch route uses interior sites and mixed sites on the parity-selected minus side. The frozen endpoint remains open.

Sources are the frozen R2.1 definitions, Freedman F:3510–3529, and the `lead_h1_exchanges/PROOF_DAG.md` I4 row. The paired scope was excluded. [PROGRESS.md](PROGRESS.md) records build activity.
