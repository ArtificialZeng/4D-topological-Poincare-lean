# Actual complementary plane from injectivity

Author result for CX-INTERNAL-ACTUAL-COMPLEMENTARY-PLANE, dispatch 50da156f8d0d54896381a14e4a84c1243c8ab711. No Git operations or foreign writes were used.

The frozen original input is only `A : Complex →L[Real] EuclideanSpace Real (Fin 4)` and `Function.Injective A`. The constructed record supplies `normal : Complex →L[Real] E4`, `equiv : (Complex × Complex) ≃L[Real] E4`, both column formulas, complementary ranges, and a basis of the literal quotient E4/range A whose entries are represented by normal(1) and normal(I). The unchanged frozen rawTarget and an explicit Complex×Complex coordinate target are proved.

The generic constructor also works for `[NormedAddCommGroup V] [NormedSpace Real V] [FiniteDimensional Real V]` and `Module.finrank Real V = 4`. Its finite-dimensional hypothesis is structural; its only input concerning A is injectivity. There is no chosen complement, frame, equivalence, or quotient basis among the raw assumptions.

## Public API

Prepend this scope's `objects` directory to the inherited environment and import `ComplementaryPlane` (or only `ComplementaryPlaneExtension` for C3's derivative extension). All names below are under `Poincare4D.ActualComplementaryPlane`.

- `productExtension hV A hA : (Complex × Complex) ≃L[Real] V`
- `productExtension_left hV A hA u : productExtension hV A hA (u,0) = A u`
- `normalColumn hV A hA : Complex →L[Real] V`
- `productExtension_right hV A hA v : productExtension hV A hA (0,v) = normalColumn hV A hA v`
- `productExtension_apply hV A hA u v` gives the sum of the two columns.
- `normalColumn_isCompl hV A hA` proves complementary actual ranges.
- `actualQuotientBasis hV A hA` and its `_zero`/`_one` theorems identify the entries with B(1), B(I).
- `complementaryPlane hV A hA : ComplementaryPlane A` packages all actual data.
- `rawTarget_holds` and `ambientTarget_holds` discharge the frozen native and coordinate targets.
- `ComplementaryPlaneConsumer` exports literal existential native/coordinate consumers and linear-independence/span theorems for the actual quotient columns.

## Construction and scope

Mathlib's `Submodule.exists_isCompl A.range` chooses a genuine complement. Injectivity identifies range A with Complex, so its real finrank is 2. The complement has real finrank 2 by the direct-sum finrank formula, and is therefore linearly equivalent to Complex. Product congruence followed by `Submodule.prodEquivOfIsCompl` gives E; finite dimensionality makes it a continuous linear equivalence. The quotient equivalence and basis reuse `Poincare4D.ActualMorseSphereNormalFraming.normalQuotientEquiv` from the existing NormalQuotientAlgebra supplier, after swapping tangent and normal factors.

This is pointwise finite-dimensional linear algebra. It does not choose complements continuously as A varies, produce a global normal frame, establish Whitney framing or DET, or complete the original Freedman theorem. C3 fixes this extension at the chart center and may use it as the derivative of its genuine inverse-function construction.

## Evidence

The official Lean 4.35 compiler and the existing read-only overlay are inherited from actual_triple_master_ball/environment. No dependency rebuild was performed. The cloned wrapper preserves source snapshots, configuration snapshots, logs, actual exit codes, source/object hashes, and bounded memory/time receipts for every attempt. Earlier failed and author-terminated attempts remain under build; explanatory notes are in evidence/attempt-notes.md. Current successful receipts, the all-owned/private/generated standard-three-axiom audit, and the final host manifest are recorded in VERIFICATION.json and HOST_MANIFEST.json.
