# Probe provenance — CL-ACTUAL-CORRECTED-SEAM-SMOOTH-PIECES

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `a783cd097`): exit 0, zero warnings.
- The proof `CorrectedSeamSmoothPieces`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0 (ALL40, private 0, generated 8, closure 42,466, std3), zero warnings. This is the accepted
  gate. It requires root's sealed `BoundarySmoothPieces*` modules to be imported, and their four receipts' sources
  equal `c76c08247` byte for byte. It throws if any root `BoundaryPiece*` immersion module is imported, or any
  interior-atlas, collar or boundary-layer module.

The runner (`build/probes/probe.py`) uses the same `lean` and `LEAN_PATH` as the scope. It archives every run in
`build/probes/runs/`, taking the source snapshot BEFORE the run.

| run | result | what failed / changed |
|---|---|---|
| 001-G | exit 1 | Geometry section: `reCLM.contDiff.comp ((contDiff_snd).const_smul _)` metavariable mismatch |
| 002-G | exit 0, 0 warnings | Fixed with an explicit `hs` using typed `contDiff_snd (𝕜 := ℝ) (E := ℝ) (F := ℂ)` |
| 003-C | exit 0, 0 warnings | Added `local_chain`, `common_outside`, `outside_chain` |
| 004-M | exit 1 | Clauses and main theorem: `extension_agrees` not opened (root namespace); `le_refl` against a set-membership goal |
| 005-M | exit 0, 0 warnings | Full name `ActualPeriodicBoundarySmoothPieces.extension_agrees`; `show (1/2:ℝ) ≤ 1/2 from le_rfl`; std3 |
| 006-N | killed (TIME, 240 s) | Diagnostic name lookup; its per-target rescans of the 42k closure ran too long. Not a proof run |
| 007-N2 | exit 0 | The same lookup in one pass: resolved the full names of the adjunction lemmas for the gate USES list |
| 008-GateProbe | exit 0 | The generated gate (no receipt): ALL40, std3 |

- The official proof's body is byte-identical to run 005-M. Only the module docstring was added.
- The official gate source is byte-identical to run 008-GateProbe.
