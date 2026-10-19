# Handoff — CL twisted longitude (e3ba973b): CP1 + CP2 complete (Claude, receipt 40)

- Proof SHA: see `git log` for "twisted-longitude packet e3ba973b complete" on `agent/claude`. It extends `117bc2f6`.
  ACK: `ca375bc1`.
- File: `research/git_claude/shrinking/WhiteheadLongitudeIntersectionTwisted.lean`. Receipt:
  `longitude-intersection-build/RECEIPT-40.md`. Exact types are in `types-twist.txt`. Five terminal results, standard
  three axioms, no warnings; the control is rejected.
- **CP1: the paper prediction holds literally.**
  - `twistedLongitude_source_law`, the exact existential form: source angles `cA`, `cB`, `3π/2`, `5π/2`.
  - `source_points_distinct`.
  - Explicit witnesses `ptA … ptD` in `spanDomain`.
  - The exhaustive (u, p) law `twistedLongitude_eq_spanMap_iff`.
- **CP2.**
  - `twist_crossing_certificates`: actual `HasDerivAt` signs `+, +, −, −`.
  - `twist_boundary_bookkeeping`: the global clockwise `coreBoundaryParam` lift (receipt 38) together with the
    twisted local-sign sum `0` and the original sum `2` (reused from receipt 36).
- Not claimed: the classical linking theorem, `lk` values, chirality, a corrected CP2, or changes to frozen objects.
