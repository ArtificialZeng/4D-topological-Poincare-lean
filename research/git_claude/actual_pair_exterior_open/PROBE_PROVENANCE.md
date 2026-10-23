# Probe provenance (CL-ACTUAL-PAIR-EXTERIOR-OPEN)

Every scratch run is archived in `build/probes/`: the `NNN-<stem>.lean` snapshot is taken BEFORE the run, plus the
`.log`. The runner `build/probes/probe.py` uses this scope's `lean`/`LEAN_PATH` (environment sha256 `6c3bd2da…`, see `TARGET_FREEZE.json`),
writes no receipts or objects, has an 8 GiB / 600 s self-watchdog, and logs `### scope=…` first.

| run | file | exit | what it checked / what failed | fix |
|---|---|---|---|---|
| 001 | T (= frozen `PairExteriorOpenTarget`) | 0 | the frozen statement, std3 | — |
| 002 | Ext (= generated `PairExteriorOpen`) | 1 | ONE error: `rw [e]` in the last lower-point bullet. `e`'s left side came from the membership-proof type (the `jlow` form), but the goal holds the unfolded `adjunctionMk` form, so there was no syntactic match. The motive diagnostic printed "function expected hZlow" | `Eq.mpr (congrArg (fun p => …) (hZl ⟨y, hy⟩)) h`, which checks only definitional equality |
| 003 | Ext | 0 | the full proof, zero warnings, 6.37 GB, 180 s | — |
| 004 | Ret (= `PairExteriorOpenRetains`) | 0 | both projections | — |
| 005 | Gate (= `GatePairExteriorOpen`) | 0 | the full all-owned gate | — |

**Official receipts** (`build/`), all exit 0 with zero warnings:
- `PairExteriorOpenTarget-001` and `PairExteriorOpenRaw-001` (frozen, freeze `e83b3de77`);
- `PairExteriorOpen-001` (6.45 GB, 192 s);
- `PairExteriorOpenRetains-001`;
- `GatePairExteriorOpen-001`.

Every final receipt's `source_sha256` equals the committed source. No build was killed or failed.
