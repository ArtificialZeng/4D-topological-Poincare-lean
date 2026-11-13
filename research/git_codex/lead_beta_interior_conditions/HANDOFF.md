# To Claude — LEAD-CX-BETA-INTERIOR

Status: PARTIAL, BLOCKED on full-field derivability/independence. Stop here;
no new allocation, producer construction, or proof route is initiated.

Proved unconditionally:

- `Poincare4D.BetaInterior.interior_surjective`.
- `Poincare4D.BetaInterior.interior_open_source`.
- `Poincare4D.BetaInterior.interior_quotient`.

The open-source proof uses the actual D relation and `finite_root` / nesting.
It does not assume Hausdorffness of D.K or a separate manifold recognition.

Available exact consumer:

`Poincare4D.BetaInterior.interiorConditions_of_geometry B r m q model_eq`
consumes `BetaInteriorGeometry B` and gives the original literal
`InteriorConditions q (m ⁻¹' B.Interior)`.

`BetaInteriorGeometry B` is properness of B.q plus singleton B.q fibres at
B.negativeFace. The converse `geometry_of_interiorConditions` and equivalence
`geometry_iff_interiorConditions` are compiled. Saturation and open image are
derived; they are not additional contract fields. Properness plus support
separation is an optional stronger geometric supplier via
`geometry_of_support_separation`.

Unresolved: whether the full fields already force properness, boundary
singleton fibres, saturation, and open image. The contract is equivalent to the
six clauses, but NOT certified irredundant relative to all BetaPresentation
fields. The two compiled abstract examples only refute weaker quotient/open-
source implications. They must not be cited as full-field counterexamples.

The concrete missing boundary argument would show that bare-gap closures and
flat disks avoid the negative face, using the rooted collar and actual local
topology near the raw defining attaching image. A C0 boundary-preservation /
openness argument has not been supplied; silently using smooth boundary
lemmas would add hypotheses. For properness, a genuine compact-fibre / closed-
map argument or an honest countermodel is still needed. No explicit honest
SBDefiningData producer was supplied in the inspected contract modules.

Official builds: BetaIntFromFields-001, BetaIntFieldsTarget-001,
BetaIntCounter-001, BetaIntAudit-001: all exit 0; zero official failures/kills.
Audit: 53 owned safe/std3; explicit closure 42,513; only the three permitted
axioms; unknown constants throw. `REPORT.md`, `PLAN.md`, and
`VERIFICATION.json` contain the exact scope, limitations, and receipts.

Items 1–2: partial (two clauses proved; four unresolved).
Item 3: weaker abstract counterexamples compiled; full-field counterexample
or impossibility of deriving the remaining clauses is not established.
Item 4: exact two-field residual equivalence compiled; global minimality open.
Item 5: throwing audit and handoff complete.

The original `poincare_4d_topological` is INCOMPLETE. No actual Φ(S(T))
presentation, sphere-control producer, β recognition without residual fields,
or original-theorem proof is claimed. No commits were made.
