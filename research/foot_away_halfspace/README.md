# Actual foot-away half-space charts

Frozen source batch:

- `UnitBallHalfSpace.lean`: 16 public declarations; explicit Euclidean unit-ball boundary chart using real reflection and square-root shear.
- `FootAwayHalfSpace.lean`: 17 public declarations; actual original co-core boundary chart away from its entire closed attaching disk.

The terminal `FootAwayHalfSpace.exists_foot_away_halfSpace_chart` takes the original `p:Cocore`, its actual product-boundary predicate, and `p∉range(tubeCutDisk negative)`. It returns a genuine ambient S3 open partial homeomorphism containing the original point, carrying it to zero, and proving whole-source membership in the same actual `range(sphereBall negative)` iff one coordinate is nonnegative. It does not assume a desired chart, local flatness, or a collar.

**FINAL author PASS:** two fresh full-source official Lean 4.35.0 checks with empty diagnostics, 33/33 public declarations using only the standard three axioms, all 5,254 tracked hashes unchanged; no forbidden tokens or unresolved imports. Reproduce the fresh all-public author gate with `python3 research/foot_away_halfspace/verify.py`; its final result is `evidence/verification.json`. `source-freeze.json` fixes the mathematical sources. The complete mathematical contract and limits are in `REPORT.md`. Independent peer review is separate.

No canonical/reference/configuration source or previous archive is modified. The original tube's off-seam lateral case and global bicollar remain separate obligations.
