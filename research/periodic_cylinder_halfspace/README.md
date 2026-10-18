# Periodic cylinder half-space model

**Frozen author PASS: 1 source / 21 public declarations**, official Lean 4.35.0, empty full-source diagnostics, standard three axioms, all tracked hashes unchanged.

`PeriodicCylinderHalfSpace.exists_cylinder_halfSpace_chart` gives an actual open partial chart on `AddCircle 1×ℂ` at every `(z,w)` with `norm w=δ>0`, maps that point to zero, and proves whole-source closed-cylinder membership iff radial deficit is nonnegative. It uses real angular windows and a genuine radial open embedding; no new tube radius is chosen.

Reproduce with `python3 research/periodic_cylinder_halfspace/verify.py`. Full contract, evidence, and limits: `REPORT.md`, `source-freeze.json`, `evidence/verification.json`.

The actual BoundarySpace transport is a separate **uncompiled candidate**, waiting for the strengthened periodic-tube API to enter canonical normal imports. This model alone is not claimed to prove that consumer or global bicollar/standardness.
