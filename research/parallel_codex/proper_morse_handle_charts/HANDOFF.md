# Actual five-dimensional Morse handle charts on the same controlled W

## Frozen result and evidence

AUTHOR FINAL PASS: official Lean 4.35 session **26288**, fresh **six complete modules**, all source logs empty, compiled ownership census and axiom audit of **634** public declarations using only `propext`, `Classical.choice`, and `Quot.sound`. The six consist of **two new mathematical sources (seven public declarations)** and **four complete reference compatibility copies (627 public declarations)**. See `source-order.json`, `source-freeze.json`, `evidence/verification.json`, and `evidence/compiled-declarations.json`.

New proof sources (288 lines total):

* `MorseHandleCharts.lean` — 186 lines, six public declarations and one private index bound; SHA256 `84b36cb9353b0edc3f03eb49088de2f7bf9e2b053fde3d2ef242440acc65df39`.
* `ActualMorseHandleCharts.lean` — 102 lines, one public terminal; SHA256 `8f3d36229f31c0cb3872babb1fc39f88794aefaf8a0be1d3d4511e085ab210bb`.

Source, environments and verifier are frozen. Independent review is assigned to supported avoidance in `proper_morse_handle_charts_peer_review/`; this author record does not claim that review before its separate final evidence.

## Direct APIs

Namespace `Poincare4D.ProperMorseHandleCharts`:

1. `exists_morse_chart_in I hf p hp k hk hnd hi O hO hpO` obtains a reference `MorseChart` for the actual function at p, with its entire open target contained in the prescribed open O and in the native interior. It includes the genuine normal-form equation on the whole chart source. The input is a nondegenerate INTERIOR critical point, not an existing chart. The proof consumes `DifferentialGeometry.Morse.exists_interior_morse_normal_form`, restricts its target to O, then constructs positive R, smoothRadius and ε=R²/4, the closed Morse-ball inclusion, √(2ε)≤R, and both smoothness fields of the native handle-chart record.
2. `exists_finite_disjoint_handle_charts` applies this simultaneously to a finite set of nondegenerate interior critical points. Mathlib's actual `Set.Finite.t2_separation` constructs the open separating neighborhoods; target restriction then gives pairwise disjoint entire chart targets. O remains an arbitrary specified actual open set containing the centers, so this API can place the charts in an open regular band rather than only in the entire space. The index is computed as the true Hessian negative signature, with its bound derived from the native signature finrank theorem; no index certificate is supplied by the caller.
3. `fiveCoordinates` and `fiveModel` are a continuous-linear reindexing of the actual capped vector model `Euclidean4 × EuclideanSpace ℝ (Fin 1)` into `MorseModel 5`. The equality of finranks to five is proved. The model space underlying the charted W remains the SAME product half-space. It is not replaced by a boundaryless model.
4. `HasSeparatedHandleCharts U f` is the explicit output property: on every compact K the complete native critical set in K is finite, and each of its points carries the actual five-dimensional native `MorseChart`, with its original point, zero-source/point-target formulas, entire target in the native interior, full normal-form formula, and pairwise disjoint targets.
5. `hasSeparatedHandleCharts_of_morse U hf hnd N hN hbN hNC` DERIVES that property on the literal actual `CappedCylinder U`. It uses the given actual noncritical boundary neighborhood to prove all critical points interior and to compute their compact finiteness. It then transports nondegeneracy through the genuine identity diffeomorphism between the two linearly equivalent models. It never assumes finiteness, a chart collection or a boundaryless W.
6. **Terminal** `exists_actual_controlled_morse_handle_charts h p c hc` calls the accepted `ControlledMorseLevels.exists_actual_controlled_morse_sublevels` exactly ONCE, preserves its full witness tuple, and appends `HasSeparatedHandleCharts U g` for that SAME function. Its only external inputs are the original homotopy-sphere h, specified p, and the explicitly compatible puncture smooth atlas c/hc. It does not take a proper Morse function or chart data as input.

## Same-witness retention

The terminal keeps exactly the previously constructed U and literal W, actual embedded cap/chart, W contractibility/SC/SCI, exact end retractions a/b, proper strong deformations R/S each relative to its own complete end, original controlling K, global g and both end functions, common-regular sequence ℓ, actual sublevel exhaustion D, and all five StepControl clauses for THESE R/S and D. It does not obtain a second U or choose a second Morse function or level sequence. It adds only the actually constructed chart property. In particular, D n and compact slabs cut out between consecutive ℓ-values may be fed to the new property; for explicit containment of chart targets in the open band, the stronger finite-set API above accepts that very open band once regularity excludes its two boundary levels.

## Reference compatibility and build provenance

The exact reference API was located in `SmoothNormalForm.lean:39`, `SmoothMorseChart.lean:17` and `Attachment/ManifoldHandle.lean:121` (`MorseChart`). Those declarations used `Type` for some ambient/model universe binders; actual original M is `Type u`. Four COMPLETE copies are under `ported/`, with original source hashes, unified diffs and Apache-2.0 license. Only the necessary `Type`→`Type*` binders are generalized; the entire proof bodies and mathematical premises/formulas are unchanged. In the 20,479-line ManifoldHandle compatibility file, ONLY the two H/M universe binders on the `MorseChart` structure are changed. All later old handle-theory statements remain otherwise unchanged, including their own original universe restrictions. The 621 compiled public declarations of that complete file are included in the audit; this is not a claim that all 20,479 unchanged lines received a new independent human mathematical review.

`universe-port-provenance.json`, `*-universe.diff` and `source-freeze.json` record these exact copies. Old canonical/reference files were not edited.

The original missing dependency plan contained 43 reference modules. Their complete sources were actually compiled in this new directory's isolated `reference-objects/` before the final author gate. Two unchanged old compatibility sources from the frozen `manifold_arc_realization/compat/` are selected: the two smulRightL extensionality fixes in FiniteOrder and the explicit A/Z₁/Z₂ arguments in LinearODE.Solution. Their old sources are read-only. The original ModelCell and old FiniteOrder compatibility build have inherited linter warnings, honestly retained in their logs; no new six-target source has any warning. `reference-cache-manifest.json` gives every source/hash/object/full log.

**The final gate rebuilds the four target compatibility modules plus the two new mathematical modules. It reuses the other 39 prior-built necessary reference modules read-only. It is NOT a fresh43 build or an independent review of all those reference proofs.** The historical `unchanged_necessary_references_freshly_built_in_independent_prefix` provenance flag in the author JSON refers to those prior real builds in this isolated author directory; its explicit annotation fields distinguish the prior plan43, current reused39, and current fresh4 compatibility sources.

The fresh six target objects are absent before their respective compiles, and all six author target fallbacks are removed. The output package directories contain only read-only prerequisite artifact symlinks before the six new outputs are produced; this is necessary because Lean chooses a hierarchical namespace root as a whole. The actual dependency resolver/hashes include implicit Init: **6,409** source headers, **6,403** reused old objects, **63** accepted independently reviewed research modules, and **56,961** unchanged before/after hashes. Exact selected real sources, object artifacts, old review provenance, configuration, verifier and tool hashes are recorded. No whole repository rebuild is claimed.

## Remaining mathematical boundary

This batch constructs the actual local normal forms and finite separated native handle-chart data. It does not yet prove that an entire compact regular slab is a sequence of handle adjunctions. That consumer still needs the appropriate critical-free flow/attachment arguments and any additional quantitative radii needed by its exact chosen library theorem. The native relative rounded-sublevel attachment statement also has additional numerical/geometric hypotheses; no such theorem is claimed solely from the existence of a chart.

The explicit compatible smoothing c/hc on the original topological puncture remains an unproved existence input. No smoothness is inferred from an unmarked topological homeomorphism. No global handle exchange, cancellation, proper h-cobordism product or original four-dimensional recognition result is proved here.
