# Probe provenance: CL-RESUME-C3-NEGATIVE-PIECE-COVER

Every probe run is kept, failed ones included, as `build/probes/runs/NNN-<stem>.lean` and `.log`.
- The source snapshot is taken BEFORE the run.
- The last log line records `exit`, the watchdog `reason`, peak RSS and wall time.
- Runner: `build/probes/probe.py`, with the same `lean` and LEAN_PATH as `environment/build.py`, no receipt and no olean, and a 6 GiB / 240 s self-watchdog.

| run | file | exit | peak | note |
|---|---|---|---|---|
| 001 | C3NegPieceCoverTarget | 0 | 4.06 GB | std3; byte-identical to the frozen official source (`C3NegPieceCoverTarget-001`) |
| 002 | C3NegPieceCover | 1 | 4.14 GB | the defs `pieceLeft`/`pieceRight` and the statements of `pieceLeft_on_rect`/`pieceRight_on_rect` lacked the `ChartedSpace (EuclideanHalfSpace 4) ieSet` instance (`toPartialEquiv` of `lChartDiffeo` is instance-implicit). The other errors and warnings were consequences. Fixed by `letI := lChartedSpace …` in those bodies and statements and in the two label proofs |
| 003 | C3NegPieceCover | 0 | 4.15 GB | std3, zero warnings; byte-identical to the official `C3NegPieceCover-001` source |
| 004 | ConsumerShape (`build/probes/ConsumerShape.lean`) | 0 | 4.04 GB | diagnostic only: `T2Space (ieSet T (parent w))` is inferred and `lIsManifold` gives `IsManifold JFour ∞`. These are the ambient instances root's `compactCrossDiskFamilyPreparationTarget` needs for `X = ieSet` |
| 005 | AuditC3NegPieceCover | 0 | 4.81 GB | gate passes; byte-identical to the official `AuditC3NegPieceCover-001` source |

- The contract's constants were not changed. The buffer bounds were checked by hand before freezing (`ACK.md`: a joint bound, since separate extremes fail). In Lean, `right_mem` proves the joint bound with two `mul_lt_mul_of_pos_left` hints and `linarith`.
- No write outside this scope.
