# LEAD-CX-BETA-INTERIOR — bounded findings

Status: PARTIAL; full-field classification BLOCKED. No assertion that an unresolved
clause is independent of the complete `BetaPresentation` fields.

Write scope: this directory only. Claude remains lead. No network, subagents,
Git mutations, dependency rebuilds, environment changes, or installs.

Put `U = m ⁻¹' B.Interior`, with the exact model equation
`∀ x, q x = realizedBetaMap B r (m x)`. The source is the literal retained
quotient of the supplied `SBDefiningData`, not an arbitrary substitute manifold.

| Clause | Result from full fields in this packet | Exact lemma / remaining issue |
|---|---|---|
| proper | UNRESOLVED | No full-field proof or counterexample. Quotient topology alone does not imply properness; `Counter.collapse_not_proper` refutes that weaker implication. |
| surjective | PROVED | `interior_surjective`: `B.quotient_q.surjective`, then the two homeomorphisms and the model equation. |
| open_source | PROVED | `interior_open_source`, via `interior_open_source_retained`, `negative_eq_closed`, `closed_closedAttaching`. |
| open_target | UNRESOLVED unconditionally | `interior_open_target` follows from residual geometry. It uses only the quotient-map certificate, source openness, and saturation. The abstract `collapse_not_open_target` does not refute the full fields. |
| saturated | UNRESOLVED unconditionally | `saturated_of_regular` proves it from boundary singleton fibres; `interior_saturated` transports it. The abstract `collapse_not_saturated` does not refute the full fields. |
| regular_complement | UNRESOLVED | `interior_regular_complement` transports the residual boundary-singleton property. `geometry_of_support_separation` supplies it if the negative face is disjoint from support. No claim this separation fails for the full presentation. |

The source-openness argument uses actual defining data. An attaching point
avoids each level-1 region: nesting places that region inside a level-0
interior, whereas `finite_root` places the attaching point in its complement.
Consequently every generator of the raw defining relation preserves the
singleton attaching point; an explicit `Relation.EqvGen` induction extends
this to equality in `D.K`. The preimage of the closed attaching image is the
closed base-radius locus in the full handle. Quotient topology makes the image
closed in `D.K`, without assuming `T2Space D.K`. In `D.Retained`, the normal rim
is removed, so that image restricts exactly to `B.negativeFace`.

# Residual contract

`BetaInteriorGeometry B` contains exactly:

1. `IsProperMap B.q`.
2. `∀ x, x ∈ B.negativeFace → ∀ z, B.q z = B.q x → z = x`.

`interiorConditions_of_geometry` and `geometry_of_interiorConditions` prove
that these two fields are equivalent to all six requested clauses for every
supplied metric model. Thus the contract has no extra strength beyond the
requested conditions, and does not require open_target or saturation as
independent inputs. It contains no recognition, majorant approximation, sphere
control, or actual-design-identification field.

This is a minimal residual specification relative to the two unconditional
clauses established here, NOT a certified globally irredundant extension of
`BetaPresentation`: either residual field might yet follow from its full
geometry. Determining that is the remaining task.

# Why the requested full classification is not completed

No explicit honest `SBDefiningData` / actual Φ(S(T)) presentation was supplied
by the inspected contract/target modules. Constructing one is an upstream
obligation; a generic metric quotient cannot serve as its counterexample.
The closed-design and embedding fields do not *explicitly state* the needed
separation/compactness lemmas, but this is not evidence of non-implication.

In particular, the supplied Euclidean open charts for flat disks and a rooted
collar may rule out boundary intersections using topological invariance of
boundary and openness near the attaching face. Those deductions were not
formalized here. The imported manifold boundary API states smooth/local
Diffeomorphism results and explicitly lists general finite-dimensional
topological versions as future work; simply applying those lemmas to a C0
collar would add unsupported smoothness. This is a reason to hand off an
unresolved obligation, not a proof of independence.

No full-field candidate counterexample is asserted. The compiled abstract
examples specify precisely the weaker implication they refute.
