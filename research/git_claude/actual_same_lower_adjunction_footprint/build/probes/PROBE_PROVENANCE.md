# Development probe provenance — CL-ACTUAL-SAME-LOWER-ADJUNCTION-FOOTPRINT

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - `SameLowerAdjunctionTarget-001` and `OriginalLowerAdjunctionTarget-001`;
  - `SameLowerAdjunction-001`;
  - `OriginalLowerAdjunction-001`;
  - `GateSameLowerAdjunction-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All ten runs are here unchanged; none is reconstructed.
- Results: 4 exited with errors, 6 exited 0. None was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-D1` | definition probe (`CutFamily.attaching`, `face`, `incomingFace`, `SameFlowFootprintPullback`, …) | exit 0. `attaching q` is literally `⟨allCellMap q.val, _⟩` |
| `002-SL1` | helper | errors: `unknown free variable` in `lowerRestrict` (a `rw` inside `invFun` on an unresolved `hlow _`); a `Prod.ext` argument whose implicit point was not inferred; a continuity term with an unresolved `continuous_const.smul` constant; then the cascading unknown `lowerRestrict` |
| `003-SL2` | same, `fibreScale` fixed (explicit points, `const_smul`) | errors: the same `unknown free variable` in `lowerRestrict`, and its cascade |
| `004-LR1` | `lowerRestrict` isolated over bare Mathlib imports | errors: `ℝ` unknown (no real-number import) |
| `005-LR2` | same, adding `Mathlib.Data.Real.Basic` | error: that object is absent from the first Mathlib overlay directory of the pinned `LEAN_PATH`. Isolation was abandoned; iteration returned to the full-target import |
| `006-SL3` | helper, with the two membership proofs as separate lemmas `lower_symm_mem`/`lower_symm_open` | **exit 0, zero warnings**. It equals `source/SameLowerAdjunction.lean` minus its module docstring (and one blank line beside it) |
| `007-OL1` | full original target, derived from `originalFiveDPullbackTarget_holds` | **exit 0, zero warnings**, 4.53 GB, 27 s. It equals `source/OriginalLowerAdjunction.lean` minus its module docstring (and one blank line beside it) |
| `008-D2` | adjunction-space API listing | error: a nested monadic action could not be lifted in the `run_cmd` |
| `009-D3` | same listing, corrected | exit 0. `adjunction_coherence` exists and is used by the gate |
| `010-GateSameLowerAdjunction` | strict gate with three raw consumers | exit 0, ALL79 (42 private or generated), std3. Byte-identical to `source/GateSameLowerAdjunction.lean` |

## Other files

- `gen_gate.py` generates the gate from `gate_body.txt`.
  - It splices the FROZEN original target's own lines.
  - The only change is that the bare `Nonempty (SameLowerAdjunctionFootprint …)` becomes the expanded literal content, at `Hc 1`.
  - The same template, at a generic `Hc`, states `expand` and `sameLower_consumer`.
- `dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
