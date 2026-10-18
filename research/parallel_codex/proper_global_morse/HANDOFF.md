# Actual both-end global Morse approximations on one capped W

This directory contains two separately frozen proof sources. The generic `GlobalProperMorse.lean` has already passed author fresh1/all2 and root's independent fresh1/all2 review. The new `ActualEndMorse.lean` is its actual consumer; it is not another abstract conditional Morse input. The two sources are frozen independently so no new consumer can invalidate the generic review.

## Generic producer

See `GENERIC_HANDOFF.md` for the complete stationary-exhaustion proof. Its two public APIs are `Poincare4D.GlobalProperMorse.exists_global_proper_morse_near` and `exists_nonnegative_global_proper_morse`.

The first constructs a global smooth proper native Morse function within distance one of any global smooth proper seed on a finite-dimensional Hausdorff sigma-compact boundaryless smooth manifold. The second produces its seed and compact exhaustion rather than assuming them. Local final stationarity, the final function itself, all-point Morse nondegeneracy, a uniform value bound, properness, nonnegativity and compact real sublevels are genuinely proved. The source does not assume a stable sequence or global Morse oracle.

Author evidence: `generic-evidence/verification.json`, source SHA `4d14c1fa078ca852e4f43c874363fd177a0403da6c9f68a14ee4e85098b1a847`, official435 session23547 DONE0. Root independent evidence: `../proper_global_morse_peer_review/REPORT.md` and `evidence/verification.json`, session31013 DONE0. That independent object is the actual consumer's final selected prerequisite.

## Actual terminal and unchanged original hypotheses

`ActualEndMorse.lean` has ONE public theorem:

```
Poincare4D.GlobalProperMorse.exists_actual_both_end_morse_approximations h p c hc
```

Inputs are the original topological homotopy-sphere h, original puncture p, and an explicitly supplied compatible C∞ atlas c on the SAME puncture topology. Its existence is not proved or inferred from the topological cap. There is no cap/U, proper function, final Morse function, critical-point certificate, end equivalence or proper homotopy supplied as an input.

The proof calls `exists_actual_strong_controlled_ends h p` EXACTLY ONCE. It retains that one open U and the literal `W = CappedCylinder U`, together with all of the following existing actual outputs:

* U is nonempty and homeomorphic to Euclidean4;
* an actual closed embedded D4 in the original puncture with precisely U as the image of its interior, and the actual partial cap chart's whole source/target equations;
* W is contractible, simply connected, and simply connected at infinity;
* actual exact retractions a:W→P and b:W→U;
* the original id-to-inclusion/retraction `HomotopyRel` R and S, each fixed on its OWN whole end, and native properness of their WHOLE time cylinders;
* both actual proper end inclusions and both proper retractions;
* the same controlling compact exhaustion K and all five `StepControl` clauses for these EXACT R,S.

No second actual-W existence theorem is called or existential U swapped later.

## One seed, two genuinely constructed complete end functions

The proof installs c on P and the actual inherited OPEN-subspace atlas on U. It supplies the native `IsManifold` proof on U directly from `U.instHasGroupoid (contDiffGroupoid ...)`, so the top function is analyzed on the actual smooth open subspace, not by pretending the topological cap homeomorphism is a diffeomorphism. Local compactness, sigma compactness and second countability are derived from these actual charts and the original h.

On W it installs ONLY `CappedBoundary.cappedChartedSpace U` and its proved `isManifold_capped` instance, with the genuine model `Euclidean4 × EuclideanHalfSpace 1`. **W is never assumed boundaryless.**

The independently reviewed generic smooth-proper producer constructs one nonnegative global smooth proper seed f on this W. Its restrictions to both COMPLETE ends are smooth: in the real open-subspace atlas the inclusions are literally x↦(x,0) and u↦(u.val,1). They are proper by composition with the SAME actual proper end inclusions.

Apply the new global Morse producer to these TWO restrictions. The returned f₀:P→R and f₁:U→R satisfy:

```
ContMDiff infinity f₀, IsProperMap f₀,
∀x, dist(f₀ x, f(bottom U x)) < 1,
∀x, IsCriticalPointAt f₀ x → IsNondegenerateCriticalPointAt f₀ x;

ContMDiff infinity f₁, IsProperMap f₁,
∀u, dist(f₁ u, f(top U u)) < 1,
∀u, IsCriticalPointAt f₁ u → IsNondegenerateCriticalPointAt f₁ u.
```

The notation labels are fixed: **bottom=P, top=U**. These statements cover the entire noncompact ends, including approaches to the deleted top rim. They are not finite-compact-piece Morse assertions. Both are derived for the one W seed; no independently selected second U or second W is used.

## Downstream contract and precise boundary

The immediate assigned downstream producer (supported_avoidance, `proper_boundary_morse_seed/`) constructs a bounded proper compatible extension of these actual f₀/f₁ to the SAME W, with exact normal forms near the full ends. Root's separate `proper_relative_global_morse/` corrects the interior while fixing the resulting boundary neighborhood. These are not assumed or duplicated in this source.

In particular, TWO independently constructed end functions do not already constitute ONE global Morse W function. This batch does not claim compatibility/extension across the whole W, native interior Morse behavior for the seed f, boundary normal forms, distinct critical values, a handle decomposition/cancellation, proper product recognition, smoothing existence, Casson/DET or the original Poincare endpoint. It supplies the genuine global boundaryless producer and the actual full-end inputs needed by those next producers.

## Verification and provenance

The generic and actual sources each have their own frozen manifest, empty fresh author output, all-public axiom audit and exact recursive import/cache/configuration hash record. `verify_actual.py` uses the accepted independent `GlobalProperMorse` object, the accepted independent B9 19+3 object tree, and prior independent proper-recognition/end-control/seed caches read-only. It excludes both this directory's development objects and B9 author objects, compiles the full new consumer into an empty `actual-evidence/objects`, and queries its sole public theorem. It does not rebuild or newly review the entire old library. The source is actual original-hypotheses geometry consumption, not a structure whose fields assume the desired end functions.

## Final author result and immutable outputs

Both sources are complete and frozen. Generic fresh author session **23547**: whole source empty diagnostics, all **2** public queries exactly standard three axioms, **3** private helpers included in full compilation; **4582** actual headers, **4581** selected old objects, **22** accepted independent research objects, **41906** tracked hashes unchanged. Root separately independently accepted this source (session31013, compiled census exactly two public declarations).

Actual consumer fresh author session **51885**: whole source empty diagnostics, its **1** public theorem exactly standard three axioms, **0** source private helpers; **6240** actual headers, **6239** selected old objects, **52** accepted independent research objects, **55763** tracked hashes unchanged. Its imported generic object is precisely root's accepted independent output, rather than this directory's development object. Every source hash matches its frozen manifest and both runs exclude author/development fallbacks. Existing old libraries were not rebuilt.

The actual source SHA256 is `522eb5abb8de8c988781655cf68163ce6c5ea09904f348f41c96f96949f38e85`. The combined `source-freeze.json` contains exactly the two proof sources, while the separate `source-freeze-generic.json` and `source-freeze-actual.json` preserve the scope of each gate. `PROGRESS.json` records author PASS and the independent generic result distinctly. Actual independent review is being performed by root; it is not represented as this author's independent result.

No source or shared cache is being edited after freeze. Further optional compiled public-census checking of the actual theorem is part of root's independent gate. No reported inference to a global W Morse function is added pending the two distinct downstream producers described above.
