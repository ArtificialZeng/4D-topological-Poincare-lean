# LEAD-CX-H1-TUBEPARTS plan

Authority: Claude leads. All writes remain in this scope. Frozen inputs are read-only.
The original poincare_4d_topological theorem is INCOMPLETE.

## T1: ha_flowRegularityTarget U
Use NativeBoundaryFlow.exists_capped_complete_solution_family (through HA2Statements imports).
It supplies zero, integral curves, group law, strata, stationarity off tsupport and local joint
smoothness. Cover the compact tsupport by finitely many local boxes, take a common positive
time, and use stationarity on the open complement to obtain smoothness for this time strip
at every point. Subdivide arbitrary time into finitely many small times and compose. Joint
smoothness at (t,w) follows by the group law from the strip near zero and the smooth fixed-time
map. Derive support invariance from stationarity and the inverse flow at -t.
Existing wrappers: hc_uniform_capped_flow, NativeFlow.integralCurve_eq,
NativeFlow.integralCurveOn_Ioo_eqOn; manifold ContMDiffAt composition and locality lemmas.
No new ODE existence or parameter-dependence theorem is required.

## T2a: ha_centerChartTarget U
Interior: straighten core locally in one extChartAt, complement its injective derivative and
apply the ordinary Euclidean inverse function theorem. Half: straighten haPi composed with
core in a P chart and take the product with height via haIb (or haIt).
Existing: HA1Mixed.ha_tangent_eq_zero, ha_core_height_deriv_zero, ha_bottom_range,
ha_top_range; HA3Flow.haIb_smooth and haIt_smooth; capped charts,
openSubtypePartialDiffeomorph, isInvertible_mfderiv_partialDiffeomorph;
HasStrictFDerivAt.toOpenPartialHomeomorph, OpenPartialHomeomorph.contDiffAt_symm.
Inspect exact frozen immersion and injectivity fields before constructing the inverse.
Mixed placement is impossible by HandleSiteR2.placement_ne_mixed.

## T2b: ha_radialFieldTarget U
Extend d core(-x) locally through immersion coordinates, shrink charts to avoid the remainder
of the embedded compact disk, glue with finitely many SmoothBumpFunction pieces and normalize.
Half case uses horizontal lifts and ha_core_height_deriv_zero. Compactness of the core disk
and openness of G keep tsupport inside G. No sigma-compactness is assumed.
Existing: SmoothBumpFunction.nhds_basis_tsupport, eventuallyEq_one, contMDiff,
ContMDiffOn.smul_section_of_tsupport; IsIntegralCurve/IsMIntegralCurve calculus (Mathlib and
NativeFlow); finite-subcover machinery. Search local APIs before adding helpers.

## Verification
Each <=400-line HTP module is probed with dev/probe/run.py before environment/build.py.
At most three official attempts per module. A throwing HTPAudit will check owned declarations,
exact claimed target types and transitive axioms (only propext/Classical.choice/Quot.sound).
REPORT.md and HANDOFF.md are refreshed after each official module. Unproved targets stay OPEN.

## Final outcome
T1 proved and exact-type audited. T2a/T2b remain OPEN with officially compiled supporting
constructions. Six official builds, all exit 0; all-owned STD3 audit passed.
See REPORT.md and HANDOFF.md for the exact stopping point; original theorem INCOMPLETE.

## Continuation 2 completed constructions (2026-11-14)
T2b now constructed by chart pullback, projected-core horizontal lifting and the accepted HLF
finite normalization pattern. T2a now constructed by ordinary normal completion and explicit
endpoint-product transfer, with open image obtained by inverse preimage of a ball. Both exact
frozen target modules officially exit 0; final cumulative HTPAudit2 is in progress.

Final cumulative audit HTPAudit2-008 officially exits 0 (probe 081 exit 0). Exact frozen T1,
T2a and T2b types PASS; 167 owned declarations / 53,041 closure constants, STD3 only.
All 15 continuation proof modules officially exit 0 on first attempt, no strikes.
