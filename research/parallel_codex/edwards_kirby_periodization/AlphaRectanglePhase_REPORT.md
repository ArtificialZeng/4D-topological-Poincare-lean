# Explicit rectangle phase: author FINAL PASS

`AlphaRectanglePhase.lean` is frozen at SHA256 `53c88b45bcddaceed0db21478de43210677cea242a82a526ddcfc753101ba665`. Official Lean 4.35.0 whole-source compilation and the fresh author gate both passed. Gate session 33427 exited 0. Evidence: `alpha-phase-evidence/verification.json`.

The namespace is `EdwardsKirbyPeriodization.AlphaRectanglePhase`. Its two definitions are the actual four-piece `upper l r h s` supplied in the parent contract and its reflected full `phase l r h s`. They do not use quotient, embedding, inverse or injectivity data as inputs.

The seven public theorems are:

- `continuous_phase`: joint continuity of `fun z : (ℝ × ℝ × ℝ) × ℝ => phase z.1.1 z.1.2.1 z.1.2.2 z.2`, with no inequalities on the real parameters.
- `phase_central (l r h s) (hs : |s| ≤ 3)`: the literal value `(l,s)`.
- `phase_four (l r h)` and `phase_neg_four (l r h)`: both actual endpoint values are `(r,0)`.
- `phase_mem_rectangle (hlr : l<r) (hh : 3<h) (hs : s∈Icc (-4) 4)`: bounds in conjunction order `l≤fst ∧ fst≤r ∧ -h≤snd ∧ snd≤h`.
- `phase_mem_boundary (l r h s)`: `fst=l ∨ fst=r ∨ snd=-h ∨ snd=h`. This edge-membership statement in fact needs no parameter or phase inequalities.
- `phase_eq_iff (hlr : l<r) (hh : 3<h) (hs : s∈Icc (-4) 4) (ht : t∈Icc (-4) 4)`: equality of the actual phase values is equivalent to `s=t ∨ (s=-4 ∧ t=4) ∨ (s=4 ∧ t=-4)`.

The continuity proof pastes the actual polynomial formulas at all three positive breakpoints, then uses their actual agreement at zero for the reflected branch. The injectivity proof first proves the entire upper path injective from the explicit coordinate formulas, using `r-l>0` and `h-3>0`. On `[0,4]` its second coordinate is nonnegative and vanishes exactly at phase 0 or 4. Opposite-sign full phases can consequently agree only at the two actual endpoints; `l<r` excludes a spurious phase-zero/phase-four collision. All four edges and every original closed-interval parameter are retained in these statements.

## Fresh validation scope

The author runner started with an empty new object directory and freshly compiled this one complete source. It then enumerated all constants defined by this module through the actual compiled environment and checked each with native `Lean.collectAxioms`.

- Fresh source: 1; prior research/reference prerequisites: 0.
- Compiled declarations checked: 25, including private/generated constants; public declarations: 9 (two definitions plus seven theorems).
- Whole-source diagnostics: zero bytes; all checks exited 0, with no warnings. The all-declarations log contains structured loader/declaration output, not source diagnostics.
- Every transitive axiom belongs to `propext`, `Classical.choice`, `Quot.sound`.
- Actual imported module headers: 4783, including implicit Init. Each actual loader path was verified against the single complete evidence overlay.
- Tracked hashes: 49127, identical before and after, including sources, native cache objects/loader sidecars, toolchain and available project/package controls, the verifier and generated query source.
- Only existing native Mathlib/package/toolchain objects were reused read-only. Their full library was not rebuilt. No Poincare, DifferentialGeometry or other research object was imported, and no old target object fallback was possible.

The reusable fresh prefix is `alpha-phase-evidence/objects`. `AlphaRectanglePhase-source-freeze.json`, actual loader records, complete declaration census and before/after hashes are retained. This is author validation, not independent review.

## Remaining consumer

This package supplies the exact phase factor for the proposed adjusted planar alpha. It does not yet descend the phase through AddCircle, establish separation between two different nested rectangles, construct the planar or four-dimensional alpha embedding, or produce any supported Euclidean deformation. Those consumers can now use the actual formula and exact fibres instead of an assumed embedding certificate. Frozen prior sources and canonical files were not changed.
