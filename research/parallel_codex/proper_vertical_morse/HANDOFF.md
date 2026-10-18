# Vertical noncriticality on the actual capped cobordism

`VerticalMorse.lean` is frozen at SHA256 `cd8197379465f2ac0e1055f13baedde1b6d6c3bec30cd517f160160c446cc3c2` (147 lines). It contains three public theorems and six private helpers. The official Lean 4.35 whole-source direct compile finished with exit 0 and an empty log (session 37658). The fresh author gate session 7861 finished with FINAL PASS: whole source empty diagnostics, compiled census exactly three public declarations, all three axiom queries standard only, 4,996 actual recursive source headers, 4,995 reused old objects (four accepted independent research objects), and 46,654 before/after hashes unchanged. See `evidence/verification.json`.

The namespace is `Poincare4D.ProperVerticalMorse`.

* `product_vertical_noncritical hf a ha z`: on an arbitrary charted product `X × unitInterval`, the actual smooth function `f(p) + a*t`, with `a ≠ 0`, has nonzero native manifold derivative at every point, including the two whole interval faces. There is no boundaryless-product premise.
* `capped_bottom_germ_noncritical U hg fBottom z heq`: on the literal `ProperCobordism.CappedCylinder U`, smooth `g` with a genuine neighborhood germ equal to `fBottom(z.base) + z.time` is not a native critical point at `z`.
* `capped_top_germ_noncritical U hg fTop z hzU heq`: the analogous conclusion for the literal conditional top form `if base ∈ U then fTop(base) + 1 - time else 0`, at any point with base in `U`.

The two actual-capped consumers register only the already constructed `CappedBoundary.cappedChartedSpace U` locally. Their model is `(𝓘(ℝ,E)).prod (𝓡∂ 1)`. They do not introduce a new atlas, a boundaryless instance, or a second cobordism witness. The base functions need not separately be smooth: the tested whole `g` is smooth, and the test curve keeps the base constant.

## Construction

The private curve through an actual capped point `(p,t)` is

`u ↦ (p,(t+u)/2)`, for every `u ∈ [0,1]`.

If `t < 1`, all its heights remain strictly below 1. Otherwise the actual capped-space membership forces `p ∈ U`, allowing all heights. At `u=t` it is exactly the original point. It is smooth in the genuine inherited open atlas. Pulling the two given germs along this curve gives affine functions with slopes `1/2` and `-1/2`.

The affine derivative is evaluated on Mathlib's native `One (TangentSpace (𝓡∂ 1) t)` using `mfderiv_subtypeVal_Icc_one`. In particular the proof does not identify that vector with a fixed Euclidean chart coordinate at both endpoints; Mathlib's interval atlas has an orientation reversing chart. The chain rule then contradicts a zero derivative of `g`.

## Evidence and scope

`verify.py` rebuilds the entire new module in an empty evidence object directory, excludes its existing author object from fallback, compares textual inventory with the compiled module census, and queries all three public declarations. It recursively resolves real imports (including implicit `Init`) and hashes the selected old object artifacts, exact source files, configuration files, verifier, and tool before/after. Old research prerequisites are accepted independent-review caches and are reused, not rebuilt here.

This is an author verification, not an independent review. Supported avoidance is assigned the independent review in `proper_vertical_morse_peer_review/`.

The direct consumer is root's actual `CappedGlobalMorse` construction: the cutoff seed gives genuine open bottom/top germ equalities, these theorems make their union noncritical, and relative globalization can preserve that same boundary neighborhood. This module alone does not construct a global proper Morse function, prove a handle decomposition or product, remove the compatible smoothing input on the puncture, or prove the original recognition theorem.
