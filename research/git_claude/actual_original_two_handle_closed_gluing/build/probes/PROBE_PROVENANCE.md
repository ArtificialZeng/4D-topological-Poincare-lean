# Development probe provenance — CL-ACTUAL-ORIGINAL-TWO-HANDLE-CLOSED-GLUING

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - the two freeze builds;
  - `ClosedGluing-001`;
  - `OriginalTwoHandleClosedGluing-001`;
  - `GateTwoHandleClosedGluing-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All six runs are here unchanged; none is reconstructed.
- Results: 2 exited with errors, 4 exited 0. None was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-CG1` | closed gluing leaf | errors: in the seam subtype binder, `range a₂`/`range a₃` did not coerce the continuous maps (an application type mismatch, then an unsolved goal). Two style warnings preferred `have` over `haveI` for the `CompactSpace` propositions |
| `002-CG2` | same, with explicit `⇑a₂`/`⇑a₃` and `have` | error: `rw [Homeomorph.apply_symm_apply]` met a beta-unreduced goal `(fun x => ↑(D x)) (D.symm ⟨y, hy⟩) = y` |
| `003-CG3` | same, with `simp only [Homeomorph.apply_symm_apply]` | **exit 0, zero warnings**: the leaf alone |
| `004-CG4` | leaf plus the original-data compatibility lemma | **exit 0, zero warnings**. It equals `source/ClosedGluing.lean` minus its module docstring |
| `005-OG1` | full original target, ONE call of `originalTwoHandleOverlapTarget_holds` | **exit 0, zero warnings**, 4.56 GB. It equals `source/OriginalTwoHandleClosedGluing.lean` minus its module docstring |
| `006-GateTwoHandleClosedGluing` | strict gate with the raw consumer, the projection and the expanded consumer | exit 0, ALL27 (18 private or generated), std3. Byte-identical to `source/GateTwoHandleClosedGluing.lean` |

## Other files

- `gen_gate.py` + `gate_body.txt` generate the gate.
  - They splice the FROZEN full target.
  - The only change is that the bare `closedWholeCellFaceConclusion …` becomes its literal content, plus two DERIVED conjuncts.
- `dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
