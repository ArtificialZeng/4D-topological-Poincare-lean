# Independent review of ComplexBoundaryDegree

**FINAL PASS.** Fresh dependency and target source checks both have empty
diagnostics; all 14 public queries use only `Classical.choice`, `Quot.sound`,
and `propext`. All 5,336 actual import-header sources and 5,375 tracked hashes
are unchanged. Forbidden tokens and unresolved imports are absent, and both
frozen proof hashes match.

The complete frozen source and its relevant coordinate/degree references were
read without editing any author proof or canonical file. The proof source is
`research/complex_boundary_degree/ComplexBoundaryDegree.lean`, SHA256
`5d08b5f714ab9c3705a5aaa26de082e162191d9e517b9d732db534c442fc7cf2`.
It has 14 public declarations. Its raw `BallBoundaryDegree` dependency has
SHA256 `a73a1b839bfb8e4d946a834e1915b396e4a8cf1e1f91e802c7cb82795ed01d0b`.

## Mathematical checks

* `ballMap` is the actual field conjugated by
  `Complex.orthonormalBasisOneI.repr`, restricted to the closed radius-`r`
  disk. The same real linear isometry is used on the source and target.
  The existing derivative conjugation theorem preserves the real determinant;
  no extra orientation equality is assumed here.
* Boundary nonvanishing is transported from the literal complex sphere.
  The ball-boundary map uses the actual positive affine scaling `v ↦ r • v`
  with `0 < r`. Normalization is by the norm of the actual field value.
* `normalIndex_eq_ballDegree` uses finite zeros, differentiability and nonzero
  real determinant at those zeros, continuity on the whole closed disk, and
  nonzero values on its entire boundary. It does not demand regularity along
  an unspecified perturbation or assume the desired degree equality.
* `normalIndex_eq_boundarySphereDegree` composes that genuine finite-local-
  degree theorem with the raw relative-ball/boundary-sphere homology
  comparison. The source/target homology normalization is inherited from
  the same already proved ball-degree interface.
* `circleCoordinates` uses the very same real coordinates as `ballMap`.
  `boundaryAngle_apply` proves the actual pointwise expression
  `phaseCoordinate.symm (phase (f (r • phaseCoordinate θ)))`.
  `boundarySphereMap_eq_conjugate` is a whole-map equality, not only a
  selected basepoint computation.
* `boundaryWinding` is native AddCircle winding applied to the image of the
  actual positive base-circle loop. Its basepoint is the actual image of
  zero under `boundaryAngle`; it is not silently required to be zero.

No mathematical repair is requested. This module proves equality with the
homological sphere degree and defines its literal angular winding. It does
not yet prove equality of the latter integer with that degree. It does not
establish a preferred longitude, parent Kirby zero framing, or a relative
intersection invariant.

## Independent verification

`verify.py` uses official Lean 4.35.0. It compiles the entire raw
`BallBoundaryDegree` dependency and then the entire target source into new
peer-owned objects, placing only those fresh objects before the canonical
dependency path. It checks all 14 public declarations, the complete actual
import-header source closure, configs, provenance, and freeze hashes.
The authoritative terminal outcome is `evidence/verification.json` and the
explicit queries are in `evidence/AxiomAudit.lean`.

The initial checker stopped before compiling because the author's declaration
inventory was a list of records whereas the checker expected a dictionary.
That metadata-only attempt is preserved in
`evidence_initial_declaration_schema_error`. The final checker compares the
complete explicit name lists and reruns all compilation and axiom checks;
neither author source was changed.
