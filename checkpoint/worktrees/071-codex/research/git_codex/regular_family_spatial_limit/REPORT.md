# Actual spatial regular-family gluing and locally stationary limits

Three complete sources implement genuine spatial pasting and stage limits. Root authored RegularFamilySpatialGluing and LocallyStationaryRegularLimit; supported_avoidance authored RegularFamilyUnion. That coauthor must not be counted as an independent reviewer of this package. Status: AUTHOR_VERIFIED, pending an independent nonauthor gate and reciprocal integration.

## Mathematical scope

`LashofSpatialPasting.glue` takes an actual open cover of the original source M and total-regular families on each member, agreeing uniformly for all parameters on each overlap. Its evaluation is the actual continuous open-cover gluing. The total parameter-preserving map is locally a given regular map after an open inclusion; cancellation on that inclusion proves total local-homeomorphism regularity. Neither a Hausdorff target nor global injectivity of the glued map is assumed. Every complete input family is retained on its entire original domain.

`exists_glue_union` applies this construction on the literal open subtype U sup V. Nested open-subspace pullbacks are actual local homeomorphisms. The output preserves both complete original families, not merely pointwise germs. The active chart-handle task consumes exactly this theorem after producing neighborhoods whose whole overlap lies in the uniform attaching germ.

`exists_of_locally_stationary` handles actual partial stage families on arbitrary open domains V_n; the domains are not assumed nested. Its explicit geometric input is that each point has one actual open neighborhood W included in every sufficiently late stage domain, with all tail maps equal there uniformly in the ENTIRE parameter. At overlapping selected neighborhoods, comparison through stage max(N_i,N_j) proves compatibility. The resulting total-regular global family retains every sufficiently late map on those neighborhoods. No desired global family or convergence certificate is an input.

`locally_stationary_of_locally_finite_supports` produces uniform local stationarity for a sequence of already global regular families: if successive changes are confined to a locally finite carrier family, a neighborhood meets only finitely many carriers. A single N works for all its points and all parameters. `exists_limit_of_locally_finite_supports` actually consumes the first producer to construct the limit. `identity_limit_example` supplies a real nonempty instance on parameter/source/target R.

The last locally finite corollary concerns GLOBAL stage families. It does not on its own supply eventual domain inclusion for arbitrary partial stages. The chart geometry must produce those premises for the first, more general theorem. No actual chart cover/derived handle assembly, top-index omission, local formal/actual comparison, Lees, full B, S2 or Poincare is proved by this package.

## Actual verification

Official Lean4.35.0 empty fresh prefix, all three COMPLETE sources, zero diagnostics. A separate native reader with setExporting=false checks all 30 owned declarations: 16 spatial gluing, 9 union, 5 limits, including private/generated declarations. All transitive axioms lie in propext/Classical.choice/Quot.sound. No owned axiom, unsafe, partial or implemented_by declaration is allowed. Actual loader5900 = 3 fresh + 5897 inherited. All 11837 source/main/control hashes were fixed before/after. All selected inherited main objects and source bindings exactly match the locked prior bank; no target fallback was allowed.

Old objects include the real historical flattened LashofHandleContract identity. They are hash-bound inherited evidence, not a fresh historical rebuild or new acceptance of old provisional branches. Main-object binding is not a claim to re-audit every old companion artifact. Read evidence/environment.json, verification.json, actual-loader.json and inherited-source-object-pairs.json for the precise selection.

One prior strict formal attempt compiled the target sources successfully but rejected an unnecessarySimpa warning in the nonvacuity example. Its full evidence and exact earlier source/freeze remain under development/formal-attempt01. The sole repair replaces that simpa with simp; no theorem statement or mathematical hypothesis changed. Other development elaboration attempts are also retained. Final formal status is based only on the successful fresh attempt.

The immediate actual consumer is `lashof_chart_handle_assembly/ProtectedHandleAdjoining.lean`: produced local lift, real spatial separation, then actual union pasting with exterior/domain preservation. Its independent acceptance is separate. A future global chart iteration must establish the exact stage stationarity above.
