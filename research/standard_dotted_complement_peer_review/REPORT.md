# Independent review: actual standard dotted complement

**PASS for the frozen first source, 1 source / all 17 public declarations.** The full source body and the relevant existing `StandardKirbyReference` coordinate, sphere, height, and tube proofs were read. The independent complete-source check uses official Lean 4.35.0 and a newly created peer object directory; no author object is on the import path. There are no proof changes or repair requests.

`evidence/verification.json` records empty whole-source diagnostics, all 17 public queries using only `propext`, `Classical.choice`, and `Quot.sound`, 4,978 actual recursive import-header source files, and all 5,018 tracked source/configuration/checker/provenance hashes unchanged. The exact source SHA matches the author freeze: `f06a6bcc727f6121f25cef812acbcfa442ea5f5c98d6a22e1c4a942cf1c595c4`. Forbidden and unresolved counts are zero.

## Mathematical contract

The carrier is literally `{(z,w) : ℂ×ℂ | ‖z‖²+‖w‖²≤1 ∧ ε≤‖z‖}`. Its Euclidean B4 interpretation is proved via the actual existing real-coordinate homeomorphism and its squared Euclidean norm formula; it is not confused with the product sup-norm ball.

For ε>0, the complete carrier has the actual polar homeomorphism to `Circle × radialBody ε`, sending `(z,w)` to `(z/‖z‖,(‖z‖,w))` and with explicit inverse `(c,(a,w))↦(a*c,w)`. The real radius is proved strictly positive from the carrier, which justifies every division and both inverse proofs. Both continuity directions are provided. No upper bound ε<1 is needed for this statement: if the carrier is empty, the radial body is also empty; no nonempty or ball-type conclusion is asserted there.

The reference tube is the pre-existing independent S3 tube `(sqrt(1-‖w‖²)*phase(θ),w)`. Under the natural conditions ε>0, 0<r<1, and ε²+r²≤1, **every** closed normal-disk parameter is proved to lie in the carrier. The entire tube remains on the literal original Euclidean S3 face, is a closed embedding, and the polar coordinate formulas preserve the phase and full complex normal parameter. These are whole-tube formulas, not merely center or range statements.

## Scope

This review establishes the stated independent standard model. It does not identify the actual plumbing parent with this model, prove a relative marked-pair homeomorphism, or determine the parent's Kirby framing. The later `RadialBodyBall.lean` is outside this first-source verification; a separate full-batch gate and report will cover it only after its final author verification.

## Final full-batch follow-up

The later second source has now also completed an independent fresh full-batch 2/30 PASS. See `REPORT_ALL.md` and `evidence_all/verification.json`. This original first-source review and its evidence are retained unchanged apart from this pointer.
