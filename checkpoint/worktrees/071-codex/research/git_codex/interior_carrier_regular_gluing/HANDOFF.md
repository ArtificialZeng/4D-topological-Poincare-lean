# CX-INTERIOR-CARRIER-REGULAR-GLUING

Status: AUTHOR_COMPILED.
Proof commit: `102327a08eef2da2658149eb7be260c577266a20`.

Import `WholeOldInteriorGluing` from this scope's objects. Terminal:
`LashofInteriorCarrierRegularGluing.exists_regular_family_of_whole_old_stage_agreement`.
The generic arbitrary-parameter version is
`LashofInteriorCarrierRegularGluing.exists_regular_family_on_interior_union`.

Input: the actual sequence D_n, f_n, H_n, successive inclusions of carriers
and successive actual WholeOldRepresentativeAgreement. Output: an actual
RegularFamily on union_n interior(D_n), literally agreeing with every f_n
on its entire interior for every original parameter.

The proof recovers original regular restriction-germ equality, uses its
actual common neighborhood to derive literal map equality on the carrier,
propagates this across the increasing sequence, and invokes EXISTING
LashofSpatialPasting.glue (df97c78e). The total local-homeomorphism condition
is retained. Closedness of D_n is unnecessary for this stronger generic
lemma. No local-finiteness/support/stationarity premise is added.

Official Lean 4.35.0: two mathematical modules and Audit exit 0, zero warnings;
four public queries use only standard axioms. Exact current source hashes
and successful receipts are in verification.json; development error output
is preserved. No existing producer or globalizer was modified/recompiled.

This does not construct the actual sequence, prove coverage of the target
manifold by the interiors, globalize H_n, or prove smoothing/DET/Poincare.
Boundary points outside the interior union remain outside this conclusion.
The next consumer must supply actual stages and the needed interior cover.
