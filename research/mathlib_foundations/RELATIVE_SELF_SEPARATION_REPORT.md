# Relative self-separation: final author result

`RelativeSelfSeparation.lean` has exactly one public theorem:
`IsCompact.exists_pos_self_separation_of_eqOn_protected`.

For arbitrary compact `s` in a finite-dimensional real normed source, it
combines an open protected region `P` with a compact regular buffer `K`, under
`s ⊆ P ∪ interior K`. The old map is only required to be locally injective
relative to `s` on `s ∩ P`, and to have a continuous injective derivative field
on `K`. There is one common positive derivative tolerance and one common
positive separation radius for **all** maps `g` agreeing with the old map on
`s ∩ P` and derivative-close/differentiable on `K`.

The compact source need not be convex. The target need not be finite-dimensional
or complete. No derivative condition at protected corners, global smoothness
of either map, or value-closeness condition is imposed. The compact buffer is
the actual control domain, not merely the unbuffered complement of the corner
points. The theorem does not assume final injectivity or finite self-pairs.

The proof uses `CompactImmersion`'s compact convex-ball estimate, finite
subcover extraction, and a Lebesgue number of a fixed cover. This fixed-cover
step gives the required `∃ε,r,∀g` order, rather than choosing a radius for each
`g`. Detailed design, an obstruction to using derivative bounds only on an
arbitrary compact set, and the intended actual cutoff consumer are in
`../corner_separation_design/REPORT.md`. Actual corner and regular-buffer data
for a Whitney filling remain separate geometric obligations.

Frozen source SHA-256:
`c29fb307a97e49f5d8ea7749cc5c801c2811fd5fc07ffc908fb82b6ed33653e1`.
Prerequisite `CompactImmersion.lean` is unchanged at
`e97ce27bf0fce4d70a917099f9e1df9e12b3cc90c5e5f4f4ff042f0a4b92c54d`.

Author gate **43478** terminated with exit code 0:

| Version | Fresh sources | Own public queries | Source diagnostics | Actual recursive headers | Tracked hashes |
|---|---:|---:|---|---:|---:|
| Lean 4.35.0 | prerequisite 1 + own 1 | 1 | empty logs | 3958 | 3962 unchanged |
| Lean 4.36.0-rc1 | prerequisite 1 + own 1 | 1 | empty logs | 4019 | 4023 unchanged |

The sole public theorem uses only `propext`, `Classical.choice`, `Quot.sound`.
The gate excludes project/reference paths and other author research object
directories, freshly builds `CompactImmersion` first for each version, and
records actual recursive source/config hashes before and after. Ordinary
Mathlib/package caches are reused. No canonical, reference, configuration, or
previously frozen proof source was edited.

Evidence: `relative-self-separation-435/verification.json` and
`relative-self-separation-436/verification.json`; both contain the exact
compiler commands and paths to source and axiom/type logs. Manifest:
`RelativeSelfSeparation-freeze.json`; reproducer:
`verify_relative_self_separation.py`.

This is final author verification, not an independent peer review or an
integrated project result.
