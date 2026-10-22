# Actual one-corner lower coefficient interface

Scope: `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_one_corner_lower_coefficient/`.
Namespace: `Poincare4D.ActualOneCornerLowerCoefficient`.

Import `OneCornerLowerFinal` for `actualOneCornerLowerCoefficientTarget_holds` and `actual_one_corner_lower_coefficient`. Inputs are the SAME original A, γL/γR, E/W and time proofs `0<t<1`, `1-t<F.width/8`. Outputs compare `ActualLowerWhitneyRepresentative.canonicalLowerClass W t ht` with the actual `oneCornerLowerClass W t ht hsmall`. Both are nonzero; the real comparison coefficient is unique and nonzero. Its sign is not assumed or concluded positive.

Import `OneCornerLowerConsumer` for the fully expanded exact raw consumer, nonempty actual time-window theorem, and original A-only constructor that internally keeps the original producer's selected E/W and lift equalities.

Import `OneCornerLowerDeterminant` for explicit `oneCornerDeterminantRatio E t`, `actual_one_corner_coefficient_formula`, and `actual_one_corner_determinant_ratio_comparison`. This is the actual determinant ratio with strictly positive quarter-turn denominator, not a choice from a desired certificate.

Import `OneCornerLowerContinuity` for `oneCornerDeterminantRatio_continuousAt`, `oneCornerDeterminantRatio_continuousOn`, and `actual_one_corner_ratio_forward_sign`. The latter is EXACTLY coefficient-positive iff the original FORWARD NS-reading determinant is NEGATIVE. The source reflection sign is proved explicitly. Continuity uses the genuine native tangent bundle and actual open normal-coordinate chart source.

Accepted official435 builds: OneCornerLowerTarget001, OneCornerReflectedReadings002, OneCornerLowerGeometry002, OneCornerLowerFinal001, OneCornerLowerConsumer001, OneCornerLowerDeterminant004, OneCornerLowerContinuity002, AuditOneCornerLower001. ALL43 / 7, private1 / other-generated16, standard3, safety, exact parameterized raw-type gate, zero warnings in all NEW accepted builds. `VERIFICATION.json` binds actual sources, objects, logs and receipts; `SUPPLIER_PINS.json` records selected dependencies and the accurately scoped inherited provenance caveats.

Final001 source SHA256 `199732ab69bc056fa74eab54257cfb197eed38848d89fa88310d08f1ff4896b5`.
Final001 object SHA256 `e160752bc4e1669613f3fca89e2ce05f103496ba554eb1106283dcb4a9a55373`.
Final001 receipt SHA256 `bcf653922bc25930cf7d04397abb55a883f988351726945f5083ecabb793db90`.
Continuity002 source SHA256 `eb95f733319675533ed1063ee67fcb979bd080f840440e361649c93261b15aa0`.
Continuity002 object SHA256 `1438761bf8c343b72e7d6a70498eed1f967abfeeacb5455bff80c7bd5076d48f`.

Remaining: relate this actual determinant to consistent original ambient/sheet orientation and actual endpoint intersection signs, then use an honest opposite-sign hypothesis. TubeArcData has no opposite-sign field. No whole-circle θ, zero obstruction or DET conclusion is included. Freedman p.437 was read only for this precise semantic boundary.

All math bytes are sealed. Rebuild only if needed using `python3 environment/build.py MODULE` in the dependency order above; each new attempt receives a fresh receipt. `python3 environment/verify.py` checks the designated accepted source/object/receipt pins without rebuilding dependencies. Root handles Git; `HOST_MANIFEST.json` excludes generated objects.
