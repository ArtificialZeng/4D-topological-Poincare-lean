# Actual periodic-tube side half-space chart

The actual consumer now has a complete official Lean 4.35.0 direct check with empty diagnostics and is frozen; it is no longer the uncompiled candidate. **FINAL author PASS:** fresh complete source has empty diagnostics; 11/11 public queries use the standard three axioms; all 5,029 tracked hashes are stable. Evidence is `evidence/verification.json`; independent peer review is separate.

`PeriodicTubeSideHalfSpace.exists_tube_side_halfSpace_chart` constructs a genuine BoundarySpace open partial chart at every `tube(z,w)` with `norm w=publicRadius`, sends the exact point to zero, and proves the entire chart-source tube member predicate iff its normal coordinate is nonnegative. The decisive whole-image characterization is derived from actual `ambientTube` injectivity and its complete closed-disk restriction.

All dependencies are normal canonical487 imports. No raw overlay, new smaller radius, historical-radius equality, desired source/germ condition, or expected tube-member predicate is used. The S3 off-cut transport is a separate obligation.

Reproduce: `python3 research/periodic_tube_side_halfspace/verify.py`. Full scope: `REPORT.md`; frozen proof hash: `source-freeze.json`.
