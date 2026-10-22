# Development probe provenance — CL-ACTUAL-REFERENCE-MARKED-FACE-UNION

**None of these files is evidence.**
- Evidence is only the official `environment/build.py` receipts in `build/`: the two freeze receipts, `FaceUnion-001` and `GateFaceUnion-001`, all exit 0.
- Every probe ran the SAME `lean` binary and `LEAN_PATH` as `environment/environment.json`, through `dev-probe-runner.py` (240 s / 5 GiB self-watchdog). The probes wrote no receipts.

## Every run is preserved

The runner copies the source to `NNN-<stem>.lean` BEFORE running and writes the full original log to `NNN-<stem>.log`. All eleven runs are here unchanged; none is reconstructed.

| run | step | result (from the original log) |
|---|---|---|
| `001-U1` | gluing lemma | 2 errors: `adjunctionHomeomorphOfFibers` unknown (missing import of `DifferentialGeometry.Topology.Attachment.AdjunctionHomeomorph`) |
| `002-U1` | gluing lemma | exit 0 |
| `003-U1` | actual face maps | **killed by my own 240 s watchdog** (peak 4.43 GB); no message. Root did not kill it. The cause, found in 004, was a `Continuous.const_smul` Pi-form term that sent `whnf` into a loop |
| `004-U1` | same, heartbeats capped at 300000 | 3 errors: the `whnf` heartbeat timeout in `continuous_outFace`; a `const_smul` form mismatch; a subtype projection in `inFace_injective`. Also 4 unused-section-variable lints |
| `005-U1` | same | 3 errors: `Continuous.smul` gives the same Pi form; an unreduced `Prod.fst` in the final step of `inFace_injective` |
| `006-U1` | same (`fun_prop` for the scalar factors) | exit 0 |
| `007-U1` | reference faces and seam | 28 errors, all one cause: `StandardHandle` unknown, with cascades (missing `open DifferentialGeometry.Topology.Handle`). Also 2 unused-variable lints |
| `008-U1` | same | 1 error: an unreduced `Prod.fst` in `refOut_injective` |
| `009-U1` | same | exit 0 |
| `010-U1` | producer | exit 0 on its first run; std3 |
| `011-Gate` | gate with the expanded consumer | exit 0, ALL456, std3 |

Before run 011, the gate-text generator (`gen_gate.py`) stopped on its own line-index assertion. The slice for the frozen telescope pointed at line 194 instead of line 188. That was a Python check, not a Lean run; no `Gate.lean` was produced. `gate_body.txt` is the template the generator fills from the frozen target's own lines.

Run `010-U1.lean` equals `source/FaceUnion.lean` minus the module docstring. Run `011-Gate.lean` equals `source/GateFaceUnion.lean`.
