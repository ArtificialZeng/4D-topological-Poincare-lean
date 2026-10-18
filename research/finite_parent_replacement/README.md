# Actual finite-kink parent replacement inside the child attachment

These two sources consume the proved homotopic-attaching-map equivalence,
seam-fixed parent SDR descent, and parent homeomorphism transport. They add
no recognition assumption to the original problem.

## General actual SDR replacement

`ParentSDRReplacement.spanEquiv D i f` has conclusion
`Span i f ≃ₕ Span i (D.retraction.comp f)` for a genuine SDR D of G in P.
Unlike the seam-fixed descent lemma alone, f is an arbitrary continuous map
into P; it need not already land in G. The actual attaching homotopy is
`D.homotopy.toHomotopy.compContinuousMap f`. The homotopic-attachment
equivalence moves f to inclusion ∘ D.retraction ∘ f, and the seam-fixed SDR
equivalence then replaces P by G. Both maps retain every original B-point;
on P/G they are exactly D.retraction and subtype inclusion. The interior of
the mapping cylinder may move during the first step.

## Concrete finite-kink parent and ordinary Next

`FiniteKinkParentReplacement.spanEquiv sign i f` instantiates this construction
first with the **already constructed actual finite-kink core SDR**, then with
the **already constructed actual graph-image SDR**, and finally with the
inverse of the actual pinched-interval/graph-image homeomorphism. Its target
is the actual Span with the same i and parent `PinchedInterval n`, attached
by `pinchedMark sign f`. `projection` and `inclusion` are explicit compositions
of those genuine maps. Forward/backward formulas are proved for every parent
point and original B-point. There is no supplied hEq/atlas/desired-quotient
conclusion in this concrete endpoint's parameters.

`nextEquiv parentSign count childSign` goes further: it starts from the genuine
ordinary finite-family `FiniteKinkActualChildren.Next`, uses the proved collar
absorption comparison to its actual mapping-cylinder Span, and applies the
concrete parent replacement. The result is the explicit `PinchedModel`.
Counts and signs are independent for every child, and n=0 is permitted.

The ordinary-attachment parent formula uses its actual parent inclusion and
the explicit projection. The child formula is intentionally exact about the
collar: the point represented by
`absorption childSign (mappingCylinderOriginal outerMap b)` goes to the
original B-coordinate in the final Span. It does **not** claim that an
unabsorbed ordinary child collar is fixed. The only elaboration transparency
options are local to the two formulas identifying the definitional Span and
CylinderSpace presentations; both are the same actual quotient topology.

## Verification scope

`verify.py` freshly compiles all five required research dependency sources
in this batch's own object directory, followed by both new full sources,
then queries all 21 new public declarations. The frozen inputs, actual
recursive source/configuration hashes, commands, and results are recorded
under `source-freeze.json` and `evidence/`.

Independent review is recorded separately under
`research/finite_parent_replacement_peer_review/`. The result supplies an
actual finite attachment homotopy model; it does not yet compute its full
homotopy type, prove preferred zero framing or relative Casson standardness,
or complete the four-dimensional Poincare endpoint.
