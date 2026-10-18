# Independent review: global smooth proper exhaustion

**FINAL PASS.** Both frozen sources were read in full (153 lines), then compiled from an empty independent object directory with official Lean 4.35.0. Both complete compilations returned exit 0 with empty diagnostic logs and no warnings. All three public theorems were independently enumerated, queried, and found to depend only on `propext`, `Classical.choice`, and `Quot.sound`. No mathematical defect or necessary source correction was found.

This is an independent review of these two sources. None was authored by this reviewer. No author source, shared object, reference, canonical file, or configuration was edited. The completed gate is process/session **93507, DONE exit 0**.

## Frozen sources and complete inventory

| Source | Lines | Public | SHA-256 |
|---|---:|---:|---|
| `SmoothProperExhaustion.lean` | 73 | 2 | `f70e18dc30dfbb31f8c0f01e691dc6d524ca2b573ad0e153b7eff224f9ce71a8` |
| `ActualCappedSmoothExhaustion.lean` | 80 | 1 | `6f97d51a70b8e6570025d978d5a501d7e84d0e5da8abf73a25ea39fb07e53055` |

All declarations have namespace `Poincare4D.ProperSmoothExhaustion`:

1. `exists_smooth_proper_for_exhaustion`;
2. `exists_nonnegative_smooth_proper`;
3. `exists_actual_capped_smooth_exhaustion`.

The source census includes all declaration kinds, with leading whitespace allowed. There are no private helpers in these sources. An independent compiled-environment/module-ownership census found exactly these three semantic public declarations and no additional generated public declarations. The complete raw compiled inventory is retained. Forbidden proof tokens, unresolved imports, missing selected objects, and new-source fallback objects are all absent.

## Generic mathematical contract

`SmoothProperExhaustion.lean:15–18` explicitly assumes a finite-dimensional real normed model, a model with corners `I`, an actual smooth manifold structure, sigma compactness, and Hausdorffness. It does not assume nonemptiness, a boundaryless manifold, an existing proper function, or any regular-level data.

At lines 23–59, the input `K : CompactExhaustion M` is arbitrary. The proof uses its actual layer rank `K.find x`, rather than a replacement exhaustion. For every point, `K.exists_mem_nhds` gives an open-neighborhood bound on that rank. Hence the real convex sets `Ici (K.find x : ℝ)` satisfy the local constant-selection condition. Native Mathlib `exists_contMDiffMap_forall_mem_convex_of_local_const` constructs one global smooth function majorizing this rank. The relevant library local-selection and partition-of-unity proof and its hypotheses were checked; the desired smooth majorant is not supplied as an assumption.

The rank inequality proves nonnegativity and the exact integer containment `{x | f x ≤ n} ⊆ K n`. For arbitrary real `a`, the sublevel is closed by continuity and lies in a sufficiently large compact `K n`, so it is compact. Properness is then proved for arbitrary compact subsets of the real target: their preimages are closed subsets of compact sublevels. The native `isProperMap_iff_isCompact_preimage` applies because the target is the Hausdorff, locally compact real line. Thus the result is the full native `IsProperMap`, not merely a bounded-sublevel predicate. Conversely, the image of each compact source subset is bounded above, giving cofinality of the integer sublevels.

Lines 63–71 derive local compactness from the finite-dimensional model and its actual charts, choose a compact exhaustion, and apply the first theorem. No additional local-compactness oracle is introduced. Empty and compact manifolds are not excluded. The proof works with corners, including a genuine boundary.

## Actual same-U, same-cap consumer

`ActualCappedSmoothExhaustion.lean:23–50` states the original topological homotopy-sphere hypotheses and **explicitly** supplies a compatible smooth charted-space structure `c` on the same original puncture topology, together with `hc`. Existence of such a compatible smoothing remains an input and is not proved by this theorem.

Lines 51–54 call `exists_actual_both_strong_deformations h p` once. The one resulting `U` is retained as `Uo`; the original closed embedded cap `b : Disk 4 → puncture` and its entire interior-image equality are returned unchanged. There is no second existential cap selection. The retained `U ≃ₜ Euclidean4` is obtained from the same cap chart. Nothing claims that the original closed cap map is smooth up to its rim.

Lines 55–67 install the supplied puncture atlas, the inherited open atlas on this `U`, and `CappedBoundary.cappedChartedSpace Uo` on the literal `CappedCylinder U`. The last atlas is the actual open-subspace atlas from `puncture × unitInterval`, with half-space model on the interval factor. The previously proved `CappedBoundary.isManifold_capped` supplies the manifold-with-boundary instance. The proof never treats this W as boundaryless. Local compactness and sigma compactness of W are derived from the actual charted topology, original second countability, and openness.

At lines 68–75, the two complete end inclusions are smooth because their maps into the ambient product are literally `x ↦ (x,0)` and `u ↦ (u.val,1)`. The top uses U's inherited charted-space structure. Their genuine properness is the `hi` and `hj` obtained from the same original one-U construction, not a new desired end-map assumption. Lines 76–78 compose the global function with both full end inclusions and use proper preimages to obtain compact real sublevels on each entire end. This includes sequences approaching the deleted top rim; the statement is not limited to compact pieces of that end.

The complete supporting contracts `ActualBothStrongDeformations.lean` and `CappedBoundary.lean` were read to check this witness/atlas matching. Older supporting bodies remain accepted prior reviewed dependencies, not new review results of this batch.

## Independent gate and provenance

The gate script is `verify.py`; its complete commands, tool version, stage durations, and per-stage exit/diagnostic records are in `evidence/verification.json`. Both author new-object locations are excluded. The fresh actual consumer imports this review's newly compiled generic object; no same-name fallback is present.

- **2** complete new sources, rebuilt into this review's initially empty `evidence/objects`;
- **3** source public declarations, **3** compiled semantic public declarations, **0** extra generated public declarations;
- **6,185** recursively resolved real source headers, including implicit `Init`;
- **6,183** reused old module objects; all **27** research objects come from accepted independent peer directories;
- **49,164** selected old object/loader artifacts, including the present `.olean` sidecars and IR artifacts;
- **6,283** source/configuration/control hashes; **55,449** distinct tracked hashes in total, unchanged before and after;
- no source patches, unresolved imports, forbidden tokens, missing objects, or new-source fallbacks.

For each of the 27 research prerequisites, the gate checks the prior independent `verification.json` is PASS, that its accepted source SHA equals the actual selected source SHA, and that its named whole-source stage completed exit 0 with no warnings/diagnostics and `-o` pointing to precisely the selected current object path. The corresponding empty successful log is also checked. Current object bytes and all present loader sidecars are individually recorded and unchanged through this run. The complete per-object evidence is `evidence/reviewed-research-provenance.json`; the entire native/reference/canonical/package cache selection is `evidence/cache-provenance.json`.

This is a fresh two-source gate against explicitly identified old caches, **not** a rebuild or new semantic certification of the entire transitive library. Header/configuration and selected-cache byte stability is reported precisely as such.

## Scope and remaining obligations

The result supplies a global nonnegative smooth proper exhaustion with compact real sublevels, and its two complete smooth proper restrictions on the same actual capped W. It does **not** supply a compatible smoothing of the original puncture, regular values, smooth sublevel frontiers, a Morse function, handle operations, a proper cobordism product recognition, or the original Poincare endpoint. There is no basis for counting this as a Morse or product theorem.

Primary evidence: `evidence/verification.json`, `evidence/AxiomAudit.lean`, `evidence/axioms-by-declaration.json`, `evidence/generated-public-census.json`, `evidence/source-config-{before,after}.json`, `evidence/selected-cache-sidecars-{before,after}.json`, and `semantic-read.json`.
