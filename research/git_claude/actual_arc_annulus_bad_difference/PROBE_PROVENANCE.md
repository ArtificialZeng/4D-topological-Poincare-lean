# Probe provenance — CL-ACTUAL-ARC-ANNULUS-BAD-DIFFERENCE

Development probes are NOT evidence. Evidence is only the `environment/build.py` receipts in `build/`.

Official builds:
- Target-001 and Raw-001 (freeze `67434745d`): exit 0, zero warnings.
- Proof `ArcAnnulusBadDifference`-001: exit 0, zero warnings, std3.
- **Gate-001**: exit 0, zero warnings. It is the accepted gate.
  - ALL28 (private 0, generated 8), closure 34,998, std3, 10 USES.
  - Imports are Mathlib/core only.
  - The deprecated convex `ContDiffOn.dimH_image_le`, `ContDiffOn.dense_compl_image_of_dimH_lt_finrank` and
    `ContDiff.dense_compl_range_of_finrank_lt_finrank` are asserted NOT used.

| run | result | what failed / changed |
|---|---|---|
| 001-TargetProbe | exit 0, 0 warnings | The frozen Target |
| 002-M | exit 1 | `abel` on an un-beta-reduced image hypothesis; an unused section variable; `Complex.finrank_real_complex` needed its Mathlib import |
| 003-M | exit 0, 0 warnings | `change` before `abel`; `omit`; import added; whole target, std3 |
| 004-GateProbe | exit 0 | The generated gate (no receipt): ALL28 |

- The official proof body is byte-identical to run 003-M. Only the module docstring was added.
- The official Target is byte-identical to run 001, and the official gate to run 004.
