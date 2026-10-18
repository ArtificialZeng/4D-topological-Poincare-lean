# Global smooth proper Morse producer — frozen generic source

**AUTHOR FINAL PASS.** `GlobalProperMorse.lean` is frozen at SHA256 `4d14c1fa078ca852e4f43c874363fd177a0403da6c9f68a14ee4e85098b1a847`; `source-freeze-generic.json` fixes this single proof source. Official Lean4.35 fresh session **23547** completed exit 0, with empty whole-source log and both public declarations using exactly `propext`, `Classical.choice`, `Quot.sound`.

Namespace `Poincare4D.GlobalProperMorse`. Finite-dimensional real normed model E and model carrier H are in Type (matching the accepted B9 producer); the actual manifold M is universe-polymorphic. Hypotheses are an actual smooth C∞ manifold structure, Hausdorffness, sigma compactness and a boundaryless model `I.Boundaryless`. There is no compact-manifold hypothesis, prescribed final sequence, global Morse input, critical-point finiteness input, or desired proper function in the existence theorem.

## Exact public APIs

1. `exists_global_proper_morse_near (hf : ContMDiff I 𝓘(ℝ,ℝ) ∞ f) (hp : IsProperMap f)` constructs one g which is globally smooth, natively proper, uniformly `dist(g x,f x)<1`, and satisfies `∀x, IsCriticalPointAt I g x → IsNondegenerateCriticalPointAt I g x`.
2. `exists_nonnegative_global_proper_morse (I := I)` produces the proper seed itself using the already independently reviewed `ProperSmoothExhaustion.exists_nonnegative_smooth_proper`. It returns a nonnegative globally smooth proper g, native nondegeneracy at every critical point, and compactness of EVERY real sublevel. No input f, compact exhaustion or sequence is required.

The three private helpers (`morse_of_eventuallyEq`, `Good`, `exists_next`) are fully compiled. The locality helper uses the chartwise double-fderiv argument of the reference `Topology/Morse/Naturality.lean::isNondegenerateCriticalPointAt_congr_of_eventuallyEq`; it re-proves the short argument in the source rather than importing an unnecessary dependency branch. It does not redefine the native critical/Hessian predicates.

## Actual globalization, including the stationary limit

Local compactness is derived from finite-dimensional actual manifold charts. Choose `K = (CompactExhaustion.choice M).shiftr`, so K0 is empty. A dependent Nat.rec constructs f_n, smooth and proper, Morse on K_n. The true B9 `exists_proper_relative_morse_correction` produces f_(n+1), Morse on the next compact K_(n+1), with support avoiding K_n and global value error below `(1/2)^(n+2)`. Its protected-locus hypothesis is discharged by the ACTUAL previously constructed f_n nondegeneracy on K_n. Boundarylessness proves all compact correction points are native interior points. This is the place where the B9 restriction to interior is genuinely used.

The B9 open fixed buffer implies exact equality on K_n. Monotonicity and induction prove `f_m = f_n` on K_n for every m≥n. Define the actual final function pointwise by `g x = f_(K.find x) x`. Another use of the stationary identities proves equality g=f_n on the WHOLE K_n. Every point has some K_n in its neighborhood, so g has the germ of the globally smooth f_n there and inherits its native critical-point nondegeneracy. This constructs and proves the local final stationarity; it is not an input stable sequence or an unproved C∞ limit inference.

The finite-step estimate is proved explicitly by induction:

```
dist(f_n x,f x) ≤ 1/2 − (1/2)^(n+1).
```

It applies at the finite index selected by K.find, giving the required uniform bound (in fact stronger than one). Preimages of compact target sets lie in proved compact preimages of a bounded enlargement under f and are closed by g's actual continuity. This yields native `IsProperMap g`, not just a boundedness assertion.

For the second API, shift the constructed nonnegative proper seed by one. The near-seed theorem then gives nonnegative g without needing any further Morse-invariance-under-translation oracle. Its sublevels are preimages of compact intervals `[0,a]` because g≥0.

## Evidence and exact scope

`generic-evidence/verification.json`: **1** complete new source, **2** public queries, **3** private helpers, **4582** actual source headers including Init, **4581** selected reused old objects, **22** accepted independent research objects (B9's 19 freshly reviewed library sources and two generic sources, plus the reviewed proper seed), **41906** tracked source/cache-artifact/configuration/control hashes unchanged. All target development-object fallbacks and B9 author objects are excluded. `verify_generic.py` freshly rebuilds the whole source into empty `generic-evidence/objects` before its axiom queries. The existing reference/package/canonical cache is explicitly reused, not rebuilt or newly reviewed.

The B9 independent prerequisite is `proper_morse_round9_peer_review/REPORT.md` and its evidence. The source contains no sorry, new axiom, unsafe implementation or global options suppressing diagnostics. This is an author integration gate, not an independent self review. Root is performing the independent review separately.

This generic source MUST NOT be instantiated with a fictitious Boundaryless structure on the actual capped W. Its immediate consumers are the complete bottom P and complete top U, both genuinely boundaryless with the explicitly chosen compatible smoothing. The separate new `ActualEndMorse.lean` implements that actual one-U/W consumer. Compatibility/extension of the two functions to ONE W function is a separate producer, assigned to supported_avoidance; interior global correction with protected boundary seed is assigned to root. No Morse normal form for W, critical value separation, handle decomposition, cancellation, proper product, smoothing existence or original Poincare endpoint follows merely from this file.
