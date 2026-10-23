# Probe provenance (CL-ACTUAL-MOVED-WHOLE-THREE-HANDLE)

Every scratch probe run is archived in `build/probes/`. Each run keeps `NNN-<stem>.lean`, the source snapshot taken
BEFORE the run, and `NNN-<stem>.log`. The runner is `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as
`environment/environment.json`, no receipts and no objects, and a self-watchdog of 240 s and 5 GiB.

Runs 001–008 compiled against the DRAFT statement. 009–010 ran after the first two pre-freeze edits (G wording, `M`
locality); 009's source is byte-identical to `MovedWholeThreeHandleTarget-002`. 011 ran after the third edit
(contentful `Φ` base square); its source is byte-identical to `MovedWholeThreeHandleProof-002`. (Erratum: corrected
in the handoff commit.)

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | draft `MovedWholeThreeHandleTarget` | 0 | draft statement compiles, zero warnings | — |
| 002 | TS1 (= `ThreeHandleSource`) | 0 | whole three-handle source producer, first try, zero warnings | — |
| 003 | MU1 (= `MovedUnion`) | 0 | ONE warning: the binder `S` was unused | removed |
| 004 | MU1 | 0 | zero warnings | — |
| 005 | MP1 (= `MovedWholeThreeHandleProof`) | 1 | unknown identifiers `ReferencePair.φ2/φ3`, `StandardPair.*` and `signedClosedParameter`. The replayed T1 header qualifies these names, but the new branch and the target text use the short opened names | opens added by `spec/gen_proof.py` |
| 006 | MP1 | 0 | full proof against the draft; zero warnings | — |
| 007 | GateMovedWholeThreeHandle | 1 | the typo guard threw on `rebaseAtRefl_holds`: neither L0 nor T1's `PairRebaseProof` is in this import closure | those two are now checked as ABSENT from the environment |
| 008 | GateMovedWholeThreeHandle | 0 | full gate against the draft | — |
| 009 | revised `MovedWholeThreeHandleTarget` | 0 | after the review edits (G wording, `M` locality) | — |
| 010 | MP1 | 0 | proof including `M`'s locality, first try | — |
| 011 | MP1 | 0 | proof with the contentful base square (`Φ (cell q) = C₃.homeo (lowerCopy (attaching q))`) | — |

## Official receipts in `build/`

- **Superseded, kept for history:**
  - `MovedWholeThreeHandleTarget-001/-002`, `MovedWholeThreeHandleRaw-001/-002`: the draft and the first revision.
  - `ThreeHandleSource-001/-002`, `MovedUnion-001/-002`, `MovedWholeThreeHandleProof-001`: built against those
    targets.
- **Final:** `-003` for Target, Raw, `ThreeHandleSource` and `MovedUnion`; `MovedWholeThreeHandleProof-002`;
  `GateMovedWholeThreeHandle-001`. All exit 0 with zero warnings.
- `build/superseded-env/`: the same Target/Raw sources built under environment metadata copied from T1, before
  `purpose`/`based_on` were corrected.
- `build/aborted-config/`: two builder crashes, caused by a missing `watchdog` key in my first environment file. Lean
  ran, and no receipt was written.
