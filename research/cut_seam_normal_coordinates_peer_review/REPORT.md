# Independent review: cut-seam reciprocal-radius normal coordinates

**FINAL PASS**, 2026-10-17. Author: root. Independent reviewer: `cell_stretching`. No source or configuration was edited.

Frozen source: `research/cut_seam_normal_coordinates/CutSeamNormalCoordinates.lean`, SHA-256
`f06956e7bf0f34c96ae8a5dbde861ef2d53fc62a4205b1b2cb09b306b06fc4db`.

## Independent verification

The author's FINAL PASS and frozen hash were checked before starting. The complete source was compiled again with official Lean **4.35.0**, into this review directory's own object. The author object directory was not on `LEAN_PATH`.

- Fresh whole-source compilation: exit 0, empty diagnostics, zero warnings.
- All **9** public declarations, independently rescanned and compared with the author list: only `propext`, `Classical.choice`, and `Quot.sound` in the transitive axiom queries. No private or named instance was omitted; this source has none.
- **4078** actual header-import source files, **4116** total tracked hashes: unchanged before/after.
- Frozen SHA matched; unresolved imports and forbidden proof tokens: zero.

Authoritative result: `evidence/verification.json`. Exact official commands and logs, the full query list, and fresh-object hashes are retained under `evidence/`. Reproduce from the workspace root:

```text
python3 research/cut_seam_normal_coordinates_peer_review/verify.py
```

## Full mathematical review

The complete source was read, as were the exact consumed native polar homeomorphism in Mathlib `Analysis/Normed/Module/Ball/RadialEquiv.lean:31–71` and the actual phase-window definition and open-embedding proof in canonical `BoundaryPhaseCoordinates.lean:59–81`.

`normalRadiusCoordinate` uses the actual `normalRadius / L` for **all** `L > portRadius`. The constants satisfy `normalRadius > 0` and `portRadius > 0`, so the denominator is strictly positive. Its open-embedding proof is the composition of the open inclusion into the nonzero real line, inversion, and multiplication by the actual nonzero normal radius, followed by the genuine positive-radius codomain restriction. It does not assume injectivity, local invertibility, or an arbitrary coordinate equivalence.

`normalWindow c` sends `(L,θ)` to `(normalRadius/L) • exp(i(c+θ))`. The domain is the whole specified `Ioi portRadius × Ioo(-π,π)`. Product commutation puts the phase and the positive radius in the exact order required by `homeomorphUnitSphereProd ℂ`. That native homeomorphism's inverse is the actual scalar multiplication of the sphere point by its positive radius; inclusion of the punctured complex plane is open. Composing with the proved phase-window and reciprocal-radius embeddings therefore proves the claimed **actual** open embedding. The open argument endpoints are essential and are not included accidentally.

`norm_normalWindow` uses the phase point's true unit norm and positivity of `normalRadius/L`. `recover_length` consequently recovers the original varying `L` from the norm, with nonzeroness of the actual normal radius discharged. `normalWindow_apply` retains the whole original phase formula. In particular, no theorem replaces the radius by its endpoint value `normalRadius`; the normal values are not claimed to lie on one fixed-radius circle.

`spatialWindow` preserves the real height coordinate exactly and uses the above normal map on the other two real coordinates. Its open embedding is the genuine product of the identity with that normal open embedding. The independent declaration queries cover these three definitions, all three open-embedding results, and all three coordinate/recovery formulas.

## Scope

The target is the actual coordinate space `ℝ × ℂ`, and the result is a genuine three-dimensional open coordinate map. This module does not itself identify a joining seam with that target, prove the whole-union half-space predicate, or supply a global bicollar. Those later consumers may now use its actual varying-radius interface. No local-flatness, ambient standardness, or Kirby-framing conclusion is inferred here. No correction is requested.
