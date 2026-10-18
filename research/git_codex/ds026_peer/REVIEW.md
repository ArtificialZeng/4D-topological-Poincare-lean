# DS026 independent bounded semantic review

**SEMANTIC PASS for the original top-cell ambient-isotopy contract.** Fixed proof snapshot: `3992e49fc021ae41118aa6b04dcaf3d3a79de47c`. I read all four requested Lean bodies (314 lines), the original dispatch brief/Spec, the handoff, the exact Alexander and parametric extension APIs, and only the relevant DS025 construction. No mathematical defect or weakened terminal contract was found. No Lean compilation, inherited-library audit, Git mutation, author-file edit or state change was performed. DeepSeek may continue its next independent task; this review does not impose a waiting requirement.

I am not the author of these four DS026 sources. I prepared the earlier task specification/continuation design and authored some older chart/regular prerequisites, whose existing acceptance is inherited. This is Codex's nonauthor semantic review of the actual DeepSeek implementation, not a new whole-closure kernel/provenance gate.

## Exact original contract

`TopCellShellIsotopySpec.lean` at the fixed commit is byte-identical to Codex's approved `coord/dispatch/deepseek-top-cell-isotopy/Spec.lean` (SHA256 `6cee7b2493451edf25480ef1ae642c196528fdf659ac1855632b8777611b9de5`). The wrapper proves its actual `LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E`, not a renamed weaker Prop.

All original inputs are retained: an arbitrary finite-dimensional real normed E of finrank 4, the actual finite combinatorial 4-manifold R, the same nonboundary face s of card 5, the original open V containing the whole `lowerTrace R s`, and the original `0 < ρ < 1/2`. There is no supplied chart, model homeomorphism, isotopy, compact support or trace-neighborhood certificate.

The actual produced chart has source **univ**, closed unit-ball image equal to the same `derivedNeighborhoodCell R s`, unit-sphere image equal to the same original trace, and its double-ρ ball inside the same cell interior. The proof reuses DS025's genuine `exists_top_cell_chart`; it does not derive a globally sourced open chart merely from a closed-pair homeomorphism. The read DS025 source is the frozen SHA `e94bf94efc039f0d747f05adbb32279d3fc6eaf856c721d411276b530fb43148`.

## Direction, endpoint and actual ambient construction

The proof uses the actual three-stretch compression e from DS025's ingredients. It establishes that e maps the closed a-ball into the open ρ-ball and fixes every point of norm at least b, where `ρ < a < b < 1`. The desired shell motion is therefore **e.symm**: if `‖z‖ > ρ`, then `‖e.symm z‖ > a`; its norm remains at most 1 for original unit-ball points. The radius lemma then puts its c-image in the original V. Using e instead would have reversed this step; this implementation does not make that error.

`Homeomorph.alexander_trick` actually returns time 0 equal to refl and time 1 equal to its input. Applying it to `e.symm` thus supplies exactly `Hm 0 = refl` and `Hm 1 = e.symm`, with joint forward and inverse continuity and exterior-b fixing for every time. Restriction to the actual unit interval is continuous on both sides.

The actual family extension theorem used is `DifferentialGeometry.Topology.exists_homeomorph_extension_family_of_isOpenEmbedding`, with `j := c`, compact model support `closedBall 0 b`, the produced all-time exterior fixing, and both joint continuities. Its output is a family of genuine ambient homeomorphisms F, not maps postulated to be invertible. Its formula is

```text
F t (c y) = c (Hm t y),
F t x = x when x ∉ c '' closedBall 0 b.
```

Consequently the endpoint is literally the inverse-compression action `F 1 (c y) = c (e.symm y)`, and is identity off the common compact carrier. This is the same actual radial shell action on the original chart, not just an endpoint homotopy class. The theorem existentially constructs its c/e/F witnesses; it does not claim an isotopy to every externally preselected DS025 witness H, a stronger statement absent from the approved Spec.

## All times, full trace, original cell

- Identity at time zero follows from the family extension's genuine identity normalization, not a separately assumed ambient identity.
- For each time, fixing every model point outside radius b<1 and injectivity imply that the closed unit ball is mapped **onto itself**. The proof gives both inclusions, using the actual inverse for surjectivity. Transport by the exact c-image equality yields `F t '' originalCell = originalCell` for all t.
- The endpoint shell proof starts with an arbitrary point of the same original cell outside `c '' closedBall 0 ρ`, obtains its original model coordinate, uses the correct e.symm bounds above, and lands in the original V. No shell condition is asserted at time 0 or at all intermediate times.
- One common compact support is `K = c '' closedBall 0 b`. Compactness comes from continuity of c; `b<1` and c's open embedding give `K ⊆ interior originalCell`. The family extension fixes every ambient point outside this same K at every time. Thus the outside-interior fixation also follows, without treating an arbitrary open chart as proper.
- One common open trace neighborhood is `O = c '' {y | b < ‖y‖}`. It is open by the actual open embedding, contains the **whole** original trace via its unit-sphere image, and is fixed at every time by the same model exterior-b law. There is no parameterwise choice of smaller trace neighborhoods.

## Existing author compilation evidence, not rerun

The fixed commit contains official Lean 4.35.0 receipts:

| Receipt | Source/module | Owned declarations | Recorded result |
|---|---|---:|---|
| `DS-026-MODEL/20261018T211139Z` | `ModelIsotopy` | 2 | exit 0; empty diagnostics; named/native census axioms std3 |
| `DS-026-PROOF/20261018T211128Z` | `TopCellIsotopy` | 11 (terminal plus generated simplifier declarations) | exit 0; `push_neg` deprecation and unused-variable warnings, not errors; axioms std3 |
| `DS-026-CONTRACT/20261018T211115Z` | `Contract` | 1 | exit 0; empty diagnostics; terminal axioms std3 |

The three receipts' source SHAs match the three fixed bodies below. They explicitly say the dependency-cache hash lock is not supplied by that scoped driver, and the environment inherits DS025's development/import bank. This semantic review does not silently upgrade those inherited caches or call these historical author receipts a new independent fresh audit. `TopCellShellIsotopySpec` is the exact approved definition, not an additional proved geometric result.

## Import-only follow-up and submission metadata caveat

The requested `3992e49f` snapshot imports temporary names `Iso` and `Main`. Follow-up `fedd5d6761073b294aa90ea4f8a4af387a686dfa` changes only those imports to `ModelIsotopy` and `TopCellIsotopy`; comparison after deleting import lines confirms the proof bodies are byte-identical. `Spec` remains the approved packet alias. The later `/tmp/ds26v/Spec.lean` is exactly the approved Spec bytes, and its four other Lean sources match the follow-up sources and frozen DS025. The handoff at `b55eaaebad695163f42b402b6ce13437b9febfc2` reports that private fresh five-module rebuild. I did not rerun it or infer a new hash-locked closure receipt from prose.

The follow-up inbox still names candidate `3992e49f` while listing the **follow-up** SHA values for its two import-revised files. A strict candidate-blob validator will reject that metadata mismatch. Integration should bind the import-only follow-up explicitly (or its two exact rewrites), retain the exact Spec alias mapping, and not pretend those different SHA values were present at 3992. This is a packaging/administrative caveat, not a change to or failure of the mathematical proof; no author or registry file was modified here.

## Fixed-source hashes

| File | Lines | SHA256 at 3992e49f |
|---|---:|---|
| `TopCellShellIsotopySpec.lean` | 41 | `6cee7b2493451edf25480ef1ae642c196528fdf659ac1855632b8777611b9de5` |
| `ModelIsotopy.lean` | 30 | `3d37105a4223e5f5999a52a9076eb08d09d7dbaa322abbba73336743ba069516` |
| `TopCellIsotopy.lean` | 228 | `2e73b5eb3c36e17e3a8ec64d4e6e03a7f40f2aec06aa19f31900c77139a4daeb` |
| `Contract.lean` | 15 | `53c869e649b3fca2285bc43ad17d14314c19fafa8a4ce7c018a6984eb9b1a683` |

For the import-only follow-up, `TopCellIsotopy.lean` is SHA `53a2ecd3d50fb9b5fbf35482752c13c7cd0558ab22956ac17e185b3b3f034047` and `Contract.lean` is SHA `736a9fdc6738dd7dd7c2f3f5b2dec9a09c92f1f8e2626adbad234bd4d64c4efc`; the other two bodies are unchanged.

## Scope boundary

This closes the specified original top-cell ambient-isotopy construction, subject to ordinary integration of its exact imports/dependencies. It does not prove formal-germ realization, a source-isotopy consumer for an old family defined only on V along arbitrary intermediate F t, formal Kan/homotopy equivalence, S2, actual W product, DET, Casson standardness or Poincaré. The prior correction distinguishing evaluation-map local homeomorphism from **parameter-preserving total-map** regularity is retained; this isotopy theorem itself adds neither mistaken premise.
