# Probe provenance — CL-ACTUAL-TERMINAL-RAY-BLOCK-INTERIOR

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

**Runner.** `build/probes/probe.py`: the same `lean` and `LEAN_PATH` as `environment/environment.json`, a 240 s /
6 GiB self-watchdog, and no receipts. Every run is archived before it starts, as `runs/NNN-*.lean` plus `.log`.

**Official builds** (all exit 0, zero warnings, std3):
- Target-001 and Raw-001 (freeze `da3390f1b`).
- Proof `TerminalRayBlockInterior`-001.
- **Gate-001**, the accepted gate:
  - ALL19 (private 0, generated 1: the `outsideExtension.eq_1` equation lemma that `simp` generates in my module);
  - closure 82,533; 17 USES;
  - exact whitelist of 141 sealed modules;
  - the 9d285a504 Stage law is NOT used.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The draft Target. The official Target is byte-identical. |
| 002-M | exit 1 | Two ordinary errors. (a) `positivity` cannot prove `0 ≤ t*r + (2-t)*max a 0` for a variable `a`; fixed with an explicit `add_nonneg`/`mul_nonneg`. (b) `rw [localsInclusion_mem_iff]` found no `localsInclusion` pattern in a `localInclusion` goal; fixed with `(localInclusion_mem_iff …).trans (localBoundary_iff … ⟨k,_⟩)`. |
| 003-M | exit 0, 0 warnings, std3 | Whole target proved. The official proof body is byte-identical (only the import and module docstring differ). |
| 004-ImportsProbe | exit 0 | Diagnostic: 144 non-canonical modules (3 owned plus 141 sealed). Saved as `spec/noncanonical_imports.txt`. |
| 005-GateProbe | exit 0 | The generated gate (no receipt): ALL19, std3. The official gate is byte-identical. |

No run was deleted.
