# Semantic milestone: actual original closed shell and manifold adjoining

**Verdict: PASS for one original top-cell shell, with the exact scope below.** No missing premise, changed hole radius, time reparameterization in the old restriction, or desired-comparison assumption was found in the inspected composition.

Producer proof: `07a365bd1e3a5ddf808de92e6f05e6fc1f701d2e`, `original_punctured_topcell_comparison/ActualShellComparison.lean` and its new direct helpers. Manifold adjoining proof: `0de6d621227fc8bc697c92de7fc81f5258e840e8`, `original_shell_adjoining/{ClosedIntervalAdjoining,ChartShellTransport,OriginalShellAdjoining}.lean`. Six principal source snapshots were checked against their frozen commits; exact hashes are in `source-checks.json`. Author confirmation stated that subsequent work was handoff documentation only.

## Actual assertion

`LashofOriginalShellComparison.exists_topcell_comparison_whole_cell_formal_input` starts with an actual finite combinatorial four-manifold cell, its entire `lowerTrace`, an old point-parameter regular representative there, a **whole-cell** formal representative Φ, and the entire original interval formal representative hOld on the trace with the given endpoint equations.

It constructs one globally sourced chart c, with the original unit closed-ball/cell and unit sphere/lowerTrace equalities, and regular/formal germs on

```text
S = (derivedNeighborhoodCell R s).space \ c '' ball 0 ρ.
```

This is the **closed shell**, retaining the radius-ρ inner sphere. Its regular restriction is fOld, its formal endpoints are the actual regular differential and Φ restricted to S, and its whole interval restriction is `germ hOld`.

`LashofOriginalShellAdjoining.exists_original_chart_shell_adjoining` then transports this through the supplied original chart `e : OpenPartialHomeomorph Euclidean4 M`, and constructs actual representatives on `A ∪ e '' S`, retaining the old representatives near the entire original closed set A. It does not merely return an abstract relative comparison proposition as a new assumption.

## Closed shell and the original hole

DS026 is invoked at radius **ρ/2**, so its image-control statement, which removes a closed smaller ball, applies to every point of S: `closedBall 0 (ρ/2) ⊆ ball 0 ρ` because ρ>0. The output throughout the new theorem still deletes `c '' ball 0 ρ` with the caller's original ρ. There is no replacement of the output hole by the smaller auxiliary one.

The chart c is chosen by the existing DS026 producer and then kept unchanged through all output statements, transport and adjoining. It is an existential output, **not** an assertion that every independently chosen previous chart would work. Downstream DS056/DS057 must use this returned chart if they describe this actual shell.

The output doubled-hole containment uses this same globally sourced c and `2ρ<1`, with its actual unit-ball image, to prove `c '' closedBall 0 (2ρ) ⊆ interior cell`. The smaller DS026 containment is not incorrectly used as the larger one. The actual whole trace stays in S by chart injectivity and unit-sphere versus inner-ball separation. S is proved closed using closedness of the actual compact cell and openness of the same chart's image of the open ball.

## Whole old interval is retained literally

`exists_old_agreement_neighborhood` obtains one actual spatial neighborhood V of the trace from the endpoint germ equalities. Carrier enlargement changes only the `contains` fields, not the domains or underlying maps. DS026 produces an actual source isotopy fixed on an open neighborhood O of the whole trace; the fixed-trace helpers check physical tangent pairs as well as base points.

`ShellFormalComparison` uses the already-proved DS027 physical source action on the original **whole-cell** Φ. It constructs two formal edges with a common terminal vertex. The first projects to the actual old edge; the second projects to its constant terminal edge because the source isotopy is fixed near the trace. The formal restriction fibration is supplied by the existing theorem `LashofFormalGermSSet.formal_restriction_fibration`, whose inputs are the actual set inclusion, closedness of the trace and original metrizable charted space. No regular sphere/whole-ball comparison or formal realization theorem is assumed.

`ShellStrictEdge.exists_strict_edge_of_common_target` fills the actual outer horn over `σ₁ ≫ old`. The returned edge c satisfies **`c ≫ q = old`**. This is an equality of the original whole 1-simplex, not merely endpoint agreement or a homotopy class. The subsequent interval conversion explicitly uses

```lean
intervalCoordinate_intervalSimplex
reparam_id
```

to conclude `restrict hAS H = restrict hAV (germ hOld)`. There is no accelerated interval, concatenated-time substitution, or added stationary tail in that final old restriction.

The final `IntervalRepresentativeComparison` was expanded during review. Its `WholeOldRepresentativeAgreement` supplies one open spatial W containing A, and one open physical total-space S containing the zero section at **every original t : unitInterval**. The output and original regular values coincide there; the two full formal representative maps coincide on S, with both source-membership conditions. This is stronger than a collection of unrelated timewise germs. Endpoints agree as the original uniform formal representatives near the appropriate zero sections. It does not claim equality on every arbitrarily chosen old representative domain.

## Original manifold chart and real closed-overlap gluing

Every pullback/inverse use is confined to the original e.source/e.target by explicit `MapsTo` and source-containment proofs. `ChartShellTransport` uses the existing actual source-chart pullbacks, their inverse cancellation, differential naturality and restriction/reparameterization identities. It does not endow M with a different topology or identify M with the Euclidean model globally.

The final theorem's geometric overlap input is

```text
A ∩ e '' wholeCell = e '' lowerTrace.
```

This is an honest finite-stage geometric condition, provided by the ordered-cell geometry at the intended application; it is neither the target shell comparison nor a compact-core coverage claim. The output shell overlap is **derived** from this whole-cell overlap and the proved trace inclusion. The shell's image is closed because the shell is compact, e is continuous on its actual source and M is Hausdorff. A is closed by input.

`ClosedIntervalAdjoining` pastes actual regular and formal quotient germs on those two closed sets using the existing closed-overlap gluing API. The overlap equality includes the entire interval formal germ; full-domain equality of arbitrarily chosen representatives is not assumed. Original endpoints are recovered by union-germ extensionality and differential naturality. Only then are actual representatives selected, with the old-neighborhood agreement furnished by `wholeOldRepresentativeAgreement_of_germ_eq`. The shell germs and their overlap equations are outputs of the preceding construction, not caller-supplied success certificates.

## Verification and provenance

* Reused the author's successful official Lean 4.35 joint receipts. The local producer manifest lists seven new mathematical modules plus its audit, zero warnings and 16 standard-three-axiom public queries. The adjoining manifest lists three mathematical modules plus its audit, four public and two private-helper axiom queries; all have exit 0, zero warnings and only `propext`, `Classical.choice`, `Quot.sound`.
* Performed only one fresh lightweight terminal query: imported `OriginalShellAdjoining`, printed the exact two terminal types and queried their axioms, the strict-edge theorem and `WholeOldRepresentativeAgreement`. Exit 0 in 7.50 seconds; only the standard three axioms. Evidence: `TerminalAudit.lean`, `terminal-audit.json`, `terminal-audit.log`. No author module or dependency was rebuilt.
* DS025/DS026/DS027 credit remains explicit: shell geometry, actual ambient isotopy and original physical formal source action are reused DeepSeek results. Codex supplied the whole-cell endpoint binding, strict old-edge argument, chart transport and closed adjoining. The previously resolved DS027 source/Contract identity issue was not re-audited.
* The saved producer environment uses existing development object banks, including historical DS caches. This review confirms the actual joint environment and frozen new sources; it does not assert a portable clean reconstruction of all dependencies.

## Boundary and independence

This is the **point-parameter** original shell step with the entire original interval formal homotopy. It is not a full higher-parameter prism theorem. It does not choose and adjoin all top cells, show that the resulting perforated carrier covers an original compact core, establish cross-stage hole separation/local finiteness, construct the countable locally stationary stages, realize global S2, or prove smoothing/DET/Poincaré. DS057 is separately addressing the exact finite perforated-carrier coverage, and the later global-stage invariants remain needed.

The reviewer did not author either of these shell modules. The reviewer authored earlier generic comparison composition and prepared adjacent DeepSeek geometry contracts, and therefore is not context-blind or independent of the entire project. The present review is independent of the new implementation and bounded to its actual composition risks; it is not a full-library audit or external mathematical certification. No author source, shared state, Claude/DeepSeek task or permissions were changed.
