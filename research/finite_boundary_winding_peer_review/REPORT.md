# Independent review of FiniteBoundaryWinding

**FINAL PASS.** All eight fresh complete-source checks have empty diagnostics;
all 10 new public queries use only `Classical.choice`, `Quot.sound`, and
`propext`. All 5,471 actual import-header sources and 5,510 tracked hashes
are unchanged. No forbidden token or unresolved import occurs, and all
frozen proof hashes match.

The complete final proof was read without author or canonical source edits.
The target is `research/finite_boundary_winding/FiniteBoundaryWinding.lean`,
SHA256 `f92f485819e172906bc4c070d95e9e0db0fcc3776046827a77f550a4322703c0`,
with 10 public declarations. The seven raw dependencies are freshly rebuilt
as environment dependencies. The six geometry sources authored by this
reviewer are not counted as newly independently reviewed here; their prior
root peer gates remain separate.

## Mathematical checks

* `outerSource` is the literal inclusion of the outer source sphere into the
  original finite core disk. `boundaryMap` evaluates the actual bounded field
  there, using `FiniteOuterCoordinates.circleCoordinate.symm`. Its values
  are in the actual punctured closed normal disk by the given bound and
  nonzero outer-boundary values, not by an assumed winding condition.
* `actual_push_boundary` is the entire outer-mark formula for the actual
  variable push-off. It retains both the actual source point and its full
  normal value for every circle parameter. This rules out silently replacing
  the boundary with a decorative curve having a desired integer.
* The original finite-circle coordinate has the pointwise expression
  `outerRadius n • phaseCoordinate θ`. The radius is strictly positive for
  every natural `n`, including zero. This is exactly the source
  parametrization in `ComplexBoundaryDegree.boundaryAngle_apply`, with no
  conjugation, reversal, omitted period factor, or independently chosen
  angular homeomorphism.
* `normalAngle_boundaryMap` proves the literal phase-map equality using
  those coordinate formulas. `boundaryWinding_eq_actual_normalWinding` then
  compares the actual mapped paths through their pointwise composition,
  and applies the native winding function. No equality of unrelated winding
  conventions, fixed initial phase, or positive-real target basepoint is an
  input.
* `signedCount_eq_actual_normalWinding` composes the already proved actual
  finite point-range count with the degree/native-winding comparison. It
  retains continuity on the whole source disk, the normal bound, nonzero
  whole-hole values, finite zeros, nonzero outer boundary, differentiability
  at every zero, and nonzero derivative determinants there. These are the
  natural hypotheses needed for both real zero index and actual open-chart
  recognition.
* The correction is the sum over the genuinely arbitrary finite kink index,
  with both actual crossing branches contributing for every kink. For
  `n=0` the cross labels and correction sum are empty; there is no hidden
  nonempty kink assumption or substitution of the one-kink constant.
* The zero-count iff is integer arithmetic after the proved formula, rather
  than a definition of preferred framing. The two-field comparison uses the
  same finite sign family and therefore cancels the same correction. Its
  two nonzero whole-hole constants may differ; their actual initial normal
  phases are unrestricted.

No mathematical repair is requested. The result concerns the specified
actual-chart determinant-sign count for these bounded regular normal
graphs. It does not assert arbitrary ambient perturbation invariance,
ambient isotopy, a converse classification of peripheral curves in the
whole complement, parent Kirby zero framing, or the original Poincaré
endpoint. This batch does not add a separate boundary-homotopy theorem.

## Independent verification

The peer checker uses official Lean 4.35.0. It rebuilds all seven complete raw
dependencies and then the entire new source into peer-owned objects before
checking all 10 public axiom queries. The actual import-header source closure,
configs, provenance and freezes are hashed before and after. No author object
is reused for those eight modules. Exact commands and the authoritative
terminal outcome are in `evidence/verification.json`; all queries are retained
in `evidence/AxiomAudit.lean`.
