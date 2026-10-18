# Controlled Morse sublevels — author result

**AUTHOR FINAL PASS; independent review pending.** Both frozen complete sources compile with official Lean 4.35.0 to a fresh, initially empty object prefix, with zero diagnostics and warnings. The compiled ownership census includes all five public declarations (three theorems and two generated local instances); all five use only `propext`, `Classical.choice`, and `Quot.sound`.

The new actual theorem `Poincare4D.ControlledMorseLevels.exists_actual_controlled_morse_sublevels` consumes the accepted original-space global-Morse producer once. It returns the same U/W, original a/b, original-direction proper strong relative deformations R/S, old exhaustion K and its five controls, and the same g/f₀/f₁ with all their end formulas and Morse/properness conclusions. It constructs levels ℓ and a compact exhaustion D with:

- `StrictMono ℓ` and `(n:ℝ)<ℓ n` for every n (a quantitative cofinality bound).
- `D n = {z | g z≤ℓ n}` and `K n⊆interior (D n)`.
- Every ℓ n is simultaneously noncritical on the complete level fibers of g, f₀, and f₁.
- The whole-time two-homotopy controls and all three loop-family controls hold for every consecutive D n/D(n+1), with the same maps and direction as the original K controls.

No good-value sequence is input. Proper inverse images of compact real intervals and actual compact critical-point finiteness show that the union of the three critical-value images is finite in every compact interval. Each recursive step captures the current sublevel in K_m, bounds g on K_(m+1) union K_(n+1), and picks a higher value outside that finite bad set. The existing five-clause `stepControl_refine` transfers the controls. Continuity gives the genuine interior inclusions, and domination of the original K gives the full union of D. No new Sard theory is used.

The generic topological producer only needs compact sublevels and a bad-value set finite on compact intervals. Its native capped specialization derives the bad set from the actual functions and their accepted proper/Morse data; the original-space consumer eliminates those intermediate inputs by using the accepted actual theorem.

## Verification and provenance

Author session 87054 completed exit 0. `evidence/verification.json` records two fresh complete sources, all five public queries, 6,263 actual recursive headers (including implicit Init), 6,261 selected old modules, 61 accepted independent research-cache modules, and 55,936 unchanged tracked hashes. There was no new library build, author-object fallback, source modification, or forbidden proof token. Older libraries and reviewed research dependencies were reused read-only and are not claimed as rebuilt here.

Sources are frozen in `source-freeze.json`; exact executable commands and diagnostics are in `evidence/runs.json` and the source logs. The actual source preserves the reviewed original witness shape from `ActualCappedGlobalMorse.lean` and consumes that frozen theorem; the five-control monotonicity is consumed from the accepted smooth-barriers peer cache. Neither prior source was edited.

## Remaining scope

A compatible smooth puncture atlas c/hc is still explicit. This result connects the controlled exhaustion to genuine common-regular sublevels of the same function; it does not construct their native manifold-with-corners atlas, a handle decomposition/exchange, a proper product, arbitrary Casson standardness, DET, or the original Poincare endpoint.
