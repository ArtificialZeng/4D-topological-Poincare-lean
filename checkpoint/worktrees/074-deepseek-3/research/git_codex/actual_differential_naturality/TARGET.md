# CX112-DIFFERENTIAL-NATURALITY

Owner: Codex root. Only this scope is writable. Source: Lashof pp298–300,
the differential of parameterized immersions as a semi-simplicial map, used
by the disk/point comparison and later relative homotopy comparison.

Construct the actual pullback of an arbitrary tangent formal representative
along ANY continuous parameter map, preserving both original spatial points.
Then show that the already proved actual regular-family reparameterization
and the actual differential commute on ONE open common source containing
the entire section. Both differential sources are retained. No injectivity
of the parameter map, expected formal pullback or naturality witness is input.

Precise Lean signatures live in ActualDifferentialNaturality.lean. The final
all-owned audit must print them and check every owned/generated declaration.
Calibrate with a noninjective parameter map (constant from a real interval)
and the identity spatial family; avoid empty-parameter witnesses.

This does not establish the disk/point restriction homotopy equivalence,
relative handle comparison preserving H2, the quotient semi-simplicial
construction, S2 or the original Poincare theorem. Those remain explicit.
Reuse ParameterBaseChange; do not reprove its actual total-regularity lemma.
