# Regular gluing on increasing carrier interiors

Task CX-INTERIOR-CARRIER-REGULAR-GLUING. Author: Codex.

The main actual-stage consumer is
`LashofInteriorCarrierRegularGluing.exists_regular_family_of_whole_old_stage_agreement`.
It takes an actual regular representative f_n and original whole-I formal
representative H_n on D_n, inclusions D_n subset D_(n+1), and the already-defined
WholeOldRepresentativeAgreement at successive stages. It produces an actual
RegularFamily on Omega = union_n interior(D_n), and a literal evaluation
formula agreeing with each f_n on all of interior(D_n), for every original
zero-simplex parameter. It does not replace parameterwise regularity for the
TOTAL local-homeomorphism requirement.

The more general terminal `exists_regular_family_on_interior_union` works
with an arbitrary original parameter space P and actual regular restriction-
germ equalities. An actual uniform agreement neighborhood contains every
carrier point, so it gives literal evaluation equality on D_n. Monotonicity
propagates this equality to every later stage; the interiors therefore form
an actual compatible open cover. The proof directly calls the EXISTING
LashofSpatialPasting.glue and its evaluation theorem, preserving total
regularity. Only the restriction to the relative interior cover is formed
here; the gluing engine is not re-proved.

The generic statement does not require the D_n to be closed; the intended
application has closed stages, and removing that unused restriction makes
the statement stronger. No supports, local finiteness, shrinking choices,
stationarity certificate or global-family existence is assumed.

A bounded search of RegularFamilySpatialGluing, RegularFamilyUnion,
LocallyStationaryRegularLimit, PartialStageGlobalization and point-relative
representatives found no existing same interior-carrier consumer. Existing
stationary-tail and locally finite support globalizers remain unchanged.

Official Lean 4.35.0 compiled both mathematical modules plus Audit with zero
errors/warnings. Four public declarations use only the standard three
axioms (interiorUnion itself uses only propext and Quot.sound). Exact source
hashes, commands and outputs are in verification.json; a development error
receipt is preserved. No dependency rebuild was performed.

Limits: the actual sequence f_n/H_n/D_n is an explicit input. This result
neither constructs that sequence nor proves Omega equals the target open
manifold. Boundary points outside Omega are not covered. Formal homotopies
are not globalized by this theorem, and smoothing/DET/Poincare are not
claimed. The new result removes a separate regular-map stationarity proof
only after the actual increasing compatible stages have been built.
