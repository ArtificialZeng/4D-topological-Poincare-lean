# Reviewer Note for Independent Check (`REVIEW_NOTE.md`)

1. **Architecture (`R4AStatements.lean`):** Imports ONLY `R4DStatements` (zero proof imports, zero theorems, ≤ 120 lines).
   All 22 unchanged Row 4 target `Prop`s are re-exported in `Poincare4D.Row4Design.R2` via `abbrev` and checked `rfl`-equal
   to `Poincare4D.Row4Design.*` in `R4AAudit.lean`. Thus `Reembedding`, `theorem41Strong`–`theorem44Strong`, and all
   `Thm51Rows34.R2` targets are literally shared with zero type duplication.
2. **D1 check (`SubTower`):** Only `SubTower.smooth` is deleted; the 8 retained fields match `Row4Design.TopologicalSubTower`
   verbatim. Verify `subTowerTarget_holds` has zero hypotheses, `actualSubTower_block_interior_smooth` retains block-interior
   smoothness separately, and `refutation1_resolved` holds on the exact counterexample host `B7A.unaryCanonicalTower`.
3. **D2 check (`Graft`):** Check our key design choice: `Graft` uses a branch-level collar embedding
   `collar : ∀ a, C(Stage (P a).tree m, Stage Q (m+1))` so the compressed child embedding is `collar a ∘ (J a).into.into`
   (coupling `W` directly to `J a`, unlike an uncoupled `C(Stage (J a).tree m, Stage Q (m+1))` which would decouple `W` from `J`),
   with `collar_embedding`, `collar_range_sub`, `collar_spine`, `collar_avoids_boundary`, and
   `upper_eq : whole.into.into '' upperPart whole.tree (m+1) = ⋃ a, collar a '' range (J a).into.into`.
4. **Watchpoint on `graftPi1Target` / `addendumSevenTarget`:** We kept `Graft` purely geometric (matching frozen `R4DStatements.Graft`,
   which also omitted root-thinning constraints) and did NOT bake a `π₁` condition into `Graft`. Please check whether
   `graftPi1Target` (which quantifies `∀ W : Graft G P J`) needs an exterior-`π₁` field on `collar` (e.g. `imageExterior_pi1`,
   which already holds for all `m` on `B7BBranch.canonical` and is proved on `actualPlacement` in `B7Exterior.theorem42_child_localNegligible`)
   or root-block thinning data before `graftPi1Target` is dispatched universally.
5. **Exactness of `R4AAssembly.lean`:** Verify `theorem42Strong_of`, `theorem44Strong_of`, and `row4_of_leaves` have the
   EXACT conclusions `Row4Design.theorem42Strong`, `Row4Design.theorem44Strong`, and the six `Thm51Rows34.R2` targets.
6. **Honesty of `R4AInhabit.lean`:** Verify every remaining open hypothesis for inhabiting `R2.Graft` via
   `B7Theorem42Actual.actualPlacement` is named explicitly:
   - `h41 : theorem41Strong` (produces child reembeddings `actualJ`), and
   - `hsmooth : actualPlacementSmoothHypothesis h41 G pin K` (relative smooth rounding `I.IsSmooth`, still open; see DEFECT #8b).
   Check `refutation2_resolved` on the concrete pinned host `unaryTower3` with certified depth-0 seam collar `unaryRootCollar`.
7. **Audit & freeze:** Verify `STATEMENT_FREEZE.sha256` matches `source/R4AStatements.lean` and all four official build
   receipts (`R4AStatements`, `R4AAssembly`, `R4AInhabit`, `R4AAudit`) exit 0 with only `propext`, `Classical.choice`, `Quot.sound`.
