# Development probe provenance — CL-ACTUAL-ORIGINAL-TWO-HANDLE-INCIDENCE

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`. Every one exits 0:
  - the three freeze builds;
  - `OverlapLeaves-001`, `TwoHandleIncidence-001`, `StrongComposition-001` and `OriginalTwoHandleOverlap-001`;
  - `GateTwoHandleOverlap-001`.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through
  `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts and no objects.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`.
- All thirteen runs are here unchanged; none is reconstructed.
- Results: 4 exited with errors, 9 exited 0. None was killed by a watchdog.
- No official `build.py` attempt failed.

| run | step | result (from the original log) |
|---|---|---|
| `001-D1` | suspension and model definitions (`endpointHomeomorph_point`, `scalar_zero_of_band_derivative`, `smoothCap`, `halfEllipsoid`, `endFamily`, …) | exit 0 |
| `002-D2` | dynamics, native step and cap transport API | error: the guessed name `capTransport_negPart` does not exist (not needed; the half-ellipsoid bound is used instead) |
| `003-D3` | reference model `H2`/`H3`/`chart2`/`chart3`/`cylBall` | exit 0 |
| `004-D4` | `collarLift`/`flow_lift_value`/`unionHomeomorph_cell` lemma list | exit 0 |
| `005-LV1` | both leaves | errors: `le_or_lt` is no longer a name; `field_simp` lacked `r ≠ 0`; a redundant `rfl`; the final `rw` hit `q.r` instead of the definitionally equal `C.r₁`. Leaf 1 already compiled |
| `006-LV2` | same, fixed | exit 0, with ONE unused-variable warning (`hδr` in `smoothCap_pos`) |
| `007-LV3` | same, the unused binder removed | **exit 0, zero warnings**. It equals `source/OverlapLeaves.lean` minus its module docstring |
| `008-TI1` | generic incidence module | error: one `linarith` saw the same point with two syntactically different membership proofs as different atoms |
| `009-TI2` | same, using `sub_sub`/`sub_eq_zero` and a definitional `Iff.rfl` | **exit 0, zero warnings**. It equals `source/TwoHandleIncidence.lean` minus its module docstring |
| `010-SC1` | strengthened N3 replay (`gen_strong.py`) | **exit 0, zero warnings**, 4.71 GB. It equals `source/StrongComposition.lean` minus its module docstring |
| `011-OOV1` | full original replay (`gen_overlap.py`) | **exit 0, zero warnings**, 4.87 GB, 77 s. It equals `source/OriginalTwoHandleOverlap.lean` minus its module docstring |
| `012-GateTwoHandleOverlap` | strict gate | error: the spliced expansion was one closing parenthesis short. The audit then THREW on the resulting `sorryAx` |
| `013-GateTwoHandleOverlap` | same, fixed | exit 0, ALL46 (23 private or generated), std3. Byte-identical to `source/GateTwoHandleOverlap.lean` |

## Other files

- `gen_strong.py`: ONE replay of the accepted N3 proof. The statement is the accepted text VERBATIM plus ONE appended conjunct, and the proof gets ONE more `refine` hole. Every edit is asserted single-occurrence.
- `gen_overlap.py`: ONE replay of the accepted `OriginalTwoHandleLower.lean`. Each change is asserted single-occurrence; `build/REPLAY_DELTA.diff` is the complete diff.
  1. the strengthened composition call, retaining `hTop`;
  2. `whole_cell_incidence` at the terminal branch;
  3. the export.
- `gen_gate.py` + `gate_body.txt` generate the gate. They splice the FROZEN full target; the only change is two DERIVED conjuncts after the frozen `Dtwo` outputs.
- `dev-probe-runner.py` is the runner (`probe.py` in scratch, with this scope's path).
