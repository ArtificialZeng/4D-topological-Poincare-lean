# Probe provenance — CL-ACTUAL-PARAMETRIC-PORT-SEAM

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`: 4 modules, all
`-001`, exit 0, zero warnings. The gate passed on its first build.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as `environment/environment.json` and
archives every run. All 6 runs are kept in `build/probes/`, together with `finalize.py`, which assembled the official
source from run 004's file.

| run | result | what failed / changed |
|---|---|---|
| 001 | exit 1 | `norm_torusCoordinates_snd` from my block-cover scope is not on this path. Replaced by a local DEFINITIONAL `torusCoordinates_normal` (`rfl`) rather than adding that scope's environment |
| 002 | exit 1 | `inv_mul_cancel_left₀` did not match the norm goal `‖r⁻¹ * (r/N)‖ * N = 1` |
| 003 | exit 0 | `field_simp` normalisation `r⁻¹ * (r/N) = N⁻¹`; helpers `radialMark_normal`, `seamDirection`, `seamDirection_smul` |
| 004 | exit 1 | `annularBase_val`, `parent_seam`, `child_block_seam`, `child_global_seam` and `parametricPortSeamTarget_holds` all compiled (std3). The ONLY error: a stray `theorem exactRaw_consumed :=` with no type (the raw consumer belongs in the gate) |
| 005 | exit 1 | NOT a new attempt. A shell quoting slip (unquoted heredoc) left the probe file unchanged; the source is byte-identical to 004, with the same error |
| 006 | exit 0, 0 warnings | Stray line removed, module docstring added (`finalize.py`); std3 |

The official `ParametricPortSeam` source is byte-identical to run 006; one build, `-001`.
