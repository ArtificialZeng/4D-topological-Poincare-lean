# Independent review — actual five-dimensional Morse charts

**FINAL PASS.** Independently reviewed the two new mathematical producers, the complete short reference ports and the used native `MorseChart` contract, recomputed all four complete-file universe diffs, and freshly rebuilt all six complete target modules with official Lean 4.35.0. No author, canonical, reference or earlier frozen proof file was edited.

## Sources and independent kernel check

The six frozen source hashes are preserved exactly in `evidence/verification.json` and match the author's final `source-freeze.json`. The new mathematical sources are:

- `MorseHandleCharts.lean`: `84b36cb9353b0edc3f03eb49088de2f7bf9e2b053fde3d2ef242440acc65df39`.
- `ActualMorseHandleCharts.lean`: `8f3d36229f31c0cb3872babb1fc39f88794aefaf8a0be1d3d4511e085ab210bb`.

The initially absent six target objects were produced only by the independent full-source compiles; all six author target fallbacks were excluded. Every source log is empty, with exit 0 and no warnings. Independent compiled module ownership, rather than a hand-selected list of theorem names, gives:

| Complete module | Public declarations checked |
|---|---:|
| SmoothNormalForm | 1 |
| ModelTransport | 4 |
| Attachment.ManifoldHandle | 621 |
| SmoothMorseChart | 1 |
| MorseHandleCharts | 6 |
| ActualMorseHandleCharts | 1 |
| Total | 634 |

All 634 declarations, including native record constructors/projections and other generated public declarations, were queried. Only `propext`, `Classical.choice`, and `Quot.sound` occur. Independent session **19592** completed exit 0.

## New proof semantics

`exists_morse_chart_in` consumes the actual smooth function, a nondegenerate native INTERIOR critical point, its actual Hessian index, and a genuine open neighborhood O. It obtains the proved interior partial diffeomorphism normal form, restricts its target to O, and chooses a positive R inside the actual source. It constructs all fields of the native `MorseChart`: zero maps to p; positive R, smoothRadius and epsilon; epsilon=R²/4 and sqrt(2epsilon)≤R; the full closed Morse-ball source inclusion; and both required smoothness fields. The distinction between the ambient model norm and `morseNorm` is explicitly handled by `supNorm_le_morseNorm`. The returned normal-form equation holds on the ENTIRE restricted open source, not merely at zero or on one selected sphere.

The finite-set theorem computes k from the genuine Hessian negative signature and proves k≤n. It constructs actual T2 separating open neighborhoods and then restricts the charts to those neighborhoods intersected with O. Consequently the ENTIRE chart targets are pairwise disjoint. Neither a chart collection nor an index certificate is input to this finite producer. The empty critical-set case is allowed, while nonempty cases receive genuine charts point by point.

The capped vector model is really five-dimensional. `fiveCoordinates` is a continuous linear equivalence from Euclidean4 times EuclideanSpace(Fin 1) to MorseModel 5. The underlying half-space model and literal W are retained. Actual smoothness, critical/nondegenerate Hessian data and interior points are transported through the identity diffeomorphism between these linearly equivalent models. The short ModelTransport port proves Hessian congruence at actual critical interior points; it does not assert that a general coordinate change preserves second derivatives away from critical points.

The capped theorem never assumes Boundaryless W. A constructed/given noncritical open neighborhood of the ENTIRE native boundary first forces every actual critical point to be interior. For compact K, it removes that open neighborhood, obtaining a compact interior set, and only then uses interior critical-point finiteness. Those actual points are supplied to the five-dimensional finite chart producer. The output predicate `HasSeparatedHandleCharts` is proved, not supplied as input.

The actual terminal invokes `exists_actual_controlled_morse_sublevels` ONCE and appends this proved chart property for that SAME g. Its proof destructures and returns the identical U/W, embedded cap, contractibility/SC/SCI, a/b, original-direction proper strong relative deformations R/S, K, g/f₀/f₁, exact whole-end formulas, common regular levels ell, actual sublevel exhaustion D and all five consecutive StepControl clauses. No second cap, function, regular sequence, normal chart or desired decomposition is assumed or selected instead.

No mathematical blocker or requested source repair remains.

## Universe compatibility and old-cache scope

`independent-port-diff-review.json` and the four independently generated `*-independent-universe.diff` files verify the complete original/selected files against their hashes. After the added provenance header, the ENTIRE bodies match exactly after only the declared Type→Type* binder substitutions. There are no proof-body, mathematical-formula or premise changes. In the 20,479-line ManifoldHandle file only the H/M binders of the `MorseChart` structure change. The structure's complete geometric contract and its relevant constructor interfaces were read; the unchanged later 20k-line handle theory is validated here by exact full-body comparison and complete-source kernel/all-public checking, not misrepresented as a new line-by-line human mathematical audit of every old theorem.

In particular the OLD `morseChart` constructor's boundaryless assumption remains in the old reference. The new producer does not call that constructor: it uses the proved interior normal form and builds the actual record fields. Old downstream Type0 and boundaryless requirements have not been silently generalized.

The earlier missing-reference plan had 43 modules: four are the freshly rebuilt target ports and **39 non-target necessary reference modules are reused read-only**. This gate does NOT freshly rebuild those 39 or claim a fresh43/whole-repository build. Both preexisting frozen ODE compatibility copies were independently diffed: FiniteOrder changes two CLM equality proofs to extensionality/reflexivity; LinearODE.Solution only supplies explicit family arguments at an unchanged uniqueness call. No declaration or mathematical statement changes there. These existing prerequisites remain a cache/snapshot provenance scope, not new mathematical modules in this review.

All **6,409** actual recursive headers (including implicit Init), **6,403** selected old modules, **63** accepted independent research-cache modules and **56,970** tracked hashes were stable before/after. Exact selected source paths and physical cache/loader targets are recorded. All selected research proof modules match accepted independent evidence; unchanged required reference builds have their explicit source/object/build provenance. Old libraries and reference caches are not advertised as newly independently rebuilt.

## Remaining scope

This batch gives local native normal forms and finite pairwise disjoint handle-chart data on the actual same W and g. It does not yet construct a global compact-slab handle-adjunction decomposition, its required critical-free flow, all quantitative attachment hypotheses, handle exchange/cancellation, or a proper product. The compatible puncture smoothing c/hc is still explicit and its existence is not proved. No Casson standardness, DET, original recognition or Poincare endpoint is claimed.

Authoritative records: `evidence/verification.json`, `runs.json`, `compiled-declarations.json`, `axioms-by-declaration.json`, full source logs, before/after hashes, independent port-diff review and existing-compat snapshots.
