# LEAD-CX-H6-CANCEL report

Claude leads. All writes were confined to this scope. No Git state changes, network, installs, environment edits, sub-agents, or session control were used.

## Status

The original `poincare_4d_topological` is INCOMPLETE. The frozen `cancellationProductTarget` is proved here **only conditionally**:

```lean
Poincare4D.Section10H6.cancellationProduct_of_pairModel :
  PairModelStatement → cancellationProductTarget
```

No proof of `PairModelStatement` or unconditional `cancellationProductTarget` is supplied.

1. **C1 complete — H6CPair.** The explicit relation identifies only equal points within a summand and the specified crossing points between summands. `pairHomeomorph` maps its quotient to the actual pair carrier, compatibly with both cell maps. Distinct pairs are disjoint. `pairCarrier_inter_base` gives exactly the two-foot image plus the three-foot image with the open crossing box removed. The crossing seam remains in the base. Every base meeting occurs at time one and away from the side. Pair carriers are compact.
2. **C4 complete in collar/lens coordinates — H6CLens.** `lensesUnion` is the literal union of the old collar and finitely many disjoint closed supported lenses, with continuous nonnegative heights zero on the ambient frontier. `absorbLenses` is a homeomorphism to the old collar; `absorbLenses_lower`, `absorbLenses_off`, and `absorbLenses_top_iff` give the markings. `absorbLensesToBase` transports to any specified embedded base collar range. H6CAssemble supplies the actual-carrier-to-this-union identification, conditional on C2. `RevH6Check` is imported, making C3 available without reproving it. Zero extension itself needs only the ambient-frontier zero condition, so the assembly does not invoke invariance of domain separately. Establishing that frontier condition from reference geometry remains part of C2.
3. **Frozen C2 and C5 complete — H6CPairModel / H6CAssemble.** The statement source was officially compiled and hashed BEFORE any consumer was written. See `STATEMENT_FREEZE.sha256`. `PairModelStatement` supplies an individual crossing-quotient lens model for each matched pair, rel its actual attaching region in `Z.lower`, with continuous nonnegative height, height zero exactly on its ambient frontier, and upper face equal to the height graph. It supplies no whole-carrier homeomorphism or global product. The C5 proof constructs the compact atlas, proves compatible coordinates have exactly the same fibres as the actual atlas map, descends them, proves bijectivity, absorbs the lenses, and verifies the lower, upper and side clauses of `TriadProduct`.
4. **C2 partial; three-module geometry limit reached.**
   - `H6CModelNormalize`: explicitly tame sphere patches are homeomorphic to the same identity-boundary double of `Disk 2`. Changes preserve both disk parameters. Both `across/acrossCo` and `along/alongCo` instantiate the construction.
   - `H6CModelCone`: `coneSphereHomeomorph` extends a sphere homeomorphism to `Disk 3`, preserving radius and its prescribed boundary map. The proof uses the compact radial quotient; no Schoenflies result.
   - `H6CModelTransport`: these coned changes give homeomorphisms on both handles and `pairQuotientChange` on the crossing quotients. The crossing parameters `c,a` are preserved. This does not assert a lens model or the relative attaching-region marking.
5. **Throwing audit COMPLETE — H6CAudit-001, official exit 0.** Exact types pass. All 219 owned declarations are safe and have only standard three axioms in their dependency closure. The explicit constant walk visited 28,229 known constants and threw on any unknown or nonstandard axiom; it passed. The frozen definitions and conditional status were checked.

## Remaining C2 work, precisely

The three allowed new geometry modules have been used. No fourth geometry module was started. A successor still needs the following.

* Construct an actual reference `TameSpherePair`, for example the two hemisphere parameterizations `H±(c) = (c₀,c₁,±sqrt(1-‖c‖²))`, with the required embeddings, cover, seam and exact cross-glue proofs. The normalization module compares two supplied tame systems; it does not construct this reference.
* Let `Q₀` be `(D²×D³ ⊕ D³×D²)/((c,H+(a)) ~ (H+(c),a))`. Construct its relative lens homeomorphism. Its attaching subset `E₀` is the image of `Foot 2` together with `Foot 3` minus `{(H+(c),a) | ‖c‖<1}`. Supply an explicit four-disk parameterization of `E₀`, a continuous height positive on its interior and zero on its boundary, and a homeomorphism `Q₀ ≃ₜ {(e,u) | 0≤u≤height(e)}` fixing that attaching subset. Show the remaining marked upper boundary is exactly the graph. A mere unmarked five-ball homeomorphism is insufficient.
* The present `pairQuotientChange` compares two supplied full `CancellingPresentation` values. Before applying it to a standalone reference quotient, generalize its construction to two pairs of `TameSpherePair` data (its formulas and relation proof read only these patches), or construct an actual reference presentation. This generalization has not been supplied. Transport the reference model through the resulting change. Prove that the norm-preserving handle changes carry the exposed feet to the reference exposed feet. Use `pairHomeomorph`, `pairCarrier_inter_base`, and the inverse embedded collar top to identify the transported attaching set with `pairAttachingRegion D k`.
* Verify the transported four-disk interior is open in `Z.lower` using the imported `revH6_lower_open_image`, and identify its ambient frontier with its disk boundary (including exclusion of boundary points from the ambient interior). This supplies the exact `zero_iff` field of the frozen `PairLensModel`. Finally verify `top` from the reference marked-boundary calculation and the frozen `upper_eq`.

The obstruction is this missing explicit marked reference lens geometry, not point-set assembly, lens absorption, or an axiom/prover limitation. No failed official-build threshold was used to abandon a module.

## Official validation

Commands were `python3 environment/build.py <Module>`, after probe development via `python3 dev/probe/run.py dev/probe/<Module>.lean`. The prepared environment is Lean 4.35.0 with the supplied 240-second / 8-GiB watchdog. Each accepted mathematical module has one official attempt, exit 0; no official failures.

| Module | Official receipt | Exit |
|---|---|---|
| H6CPair | build/H6CPair-001.json | 0 |
| H6CLens | build/H6CLens-001.json | 0 |
| H6CPairModel | build/H6CPairModel-001.json | 0 |
| H6CAssemble | build/H6CAssemble-001.json | 0 |
| H6CModelNormalize | build/H6CModelNormalize-001.json | 0 |
| H6CModelCone | build/H6CModelCone-001.json | 0 |
| H6CModelTransport | build/H6CModelTransport-001.json | 0 |
| H6CAudit | build/H6CAudit-001.json | 0 |

The frozen C2 source SHA256 is `78dc35efede508373c2ae07ef3508640925c9023853f76ee3992b988891ddf27`. It is unchanged. All eight current source files (including the audit) and their object hashes match their successful official receipts. Accepted mathematical sources contain none of the prohibited proof placeholders, new axiom declarations or unsafe mechanisms.

Probe failure counts (all below fifteen): Pair 2, Lens 6, PairModel 0, Assemble 4, Normalize 2, Cone 0, Transport 0. One initial missing-file runner invocation failed before Lean; it is not an official build. No module reached any strike limit.

Frozen-input provenance:

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_h6_one_chunk/source/TopChunkTarget.lean`: `de57a7db08c653d4e6b55edbc85f0fb4e9ef514308fb5ffd2993922d2b478213`.

- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_review_h6/source/RevH6Check.lean`: `6ef63ee6966cd0ca14fcdd5c1063d32dfec47ee01e83c52a486cc771556b89c2`.

Final audit: one failed probe (expected binder order corrected), then probe success and first official build success. All eight official exits are 0. No module reached a strike limit. `SOURCE_SHA256SUMS.txt` records the accepted sources. The only audit axioms were `propext`, `Classical.choice`, and `Quot.sound`.

## C2 continuation: module 1 / 6
H6CModelReference officially compiled: build/H6CModelReference-001.json, exit 0. Rechecked cylinder/cone radial normalization in local RefGeometry namespace. One failed probe was an unavailable import; replacement local proof passed. No frozen file or environment changed. C2 is still open. Next: explicit reference patches.

## C2 continuation: module 2 / 6
H6CModelPatches officially compiled: build/H6CModelPatches-001.json, exit 0. Explicit cylinder cap/complement and cone slope/bottom give referenceAlong/referenceAcross TameSpherePair values, with exact seam and cross-glue. Three failed probes before success. C2 remains open.

## C2 continuation: module 3 / 6
H6CModelPair officially compiled: build/H6CModelPair-001.json, exit 0. Rechecked explicit reference H2/H3 charts, their inverse homeomorphisms and attaching-set identities. reference2/reference3 convert metric disks and satisfy the full crossing identity. Two failed Lean probes (plus an input-generation/runner failure before Lean) before success. C2 remains open.

## C2 continuation: module 4 / 6
H6CModelQuotient officially compiled: build/H6CModelQuotient-001.json, exit 0. reference_overlap proves exact cross-only contact. The actual patch changes give model2/model3, and referencePairHomeomorph maps the frozen crossing quotient homeomorphically to the literal H2∪H3 reference union. Two failed Lean probes before success. It remains to identify the actual attaching region, lens bottom and marked top.

## C2 continuation: module 5 / 6
H6CModelLens officially compiled: build/H6CModelLens-001.json, exit 0. Explicit referenceLensHomeomorph, actual referencePair_base_iff, attachingHomeomorph from actual pairAttachingRegion to the reference rectangle, continuous actualLensHeight, actualPairLensHomeomorph and its exact relative bottom identity. One failed probe before success; appended attaching-region and relative-lens construction passed first probe. Remaining frozen fields: zero_iff (ambient frontier), top (actual upper marking).

## C2 continuation: module 6 / 6
H6CModelFinish officially compiled: build/H6CModelFinish-001.json, exit 0. actualLensHeight_zero_iff proves the ambient-frontier field using both directions of invariance of domain. Explicit reference roof calculations and the frozen upper_eq prove actualPairLensHomeomorph_top. actualPairLensModel supplies all frozen fields; pairModelStatement_holds : PairModelStatement and cancellationProductTarget_holds : cancellationProductTarget are proved unconditionally from the frozen input types. Two failed probes before final success. No C2 field remains. Original Poincare theorem remains incomplete. New continuation audit pending.

Final count correction: H6CModelPair had one failed Lean probe and one separate pre-Lean generation/runner failure. Final audit H6CContinuationAudit-001 exit 0. All C2 fields are discharged. See final REPORT.md.
