# Actual crossing parent positive real4D determinant

The exact frozen target is proved for the actual `ThreeStageSmoothAtlas.crossParent negative q`, on precisely `q.1.im < 0` and `-q.1.im < GlobalSelfPlumbing.normalRadius`.

Import `CrossParentPositiveMain` and use:

```lean
Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget_holds :
  Poincare4D.ActualCrossParentPositiveDeterminant.crossParentCoordinateOrientationTarget
```

Raw freeze: `10868bf42`; `CrossParentPositiveTarget-001` compiled before any producer body. `environment/verify.py` checks the literal Git-frozen raw bytes against the current file.

The proof uses the original collar formula and the real basis `(1, i)` in each complex factor. `cross_parent_factorization` proves its equality with four explicit stages. The affine source stage has determinant `-2*(rightParameter-leftParameter)`. The actual base stage has determinant `-1/2` for both signs; its smooth graph derivative cancels. The actual angle stage has determinant `1`; its smooth weight derivative cancels. The radial/polar stage has determinant

```
(1-d/(2*sqrt(sigma^2+d^2))) * collarRadius1 d sigma * collarRadius2 d sigma.
```

Here `d>0` implies the square root is positive and at least `d`, making the first factor positive. `d<normalRadius` and the proved actual collar radius bounds make both radii positive. The chain rule and multiplication of determinants prove the required positive native real4D determinant. There is no inference from invertibility to determinant sign, and no extra arc, twist, orientation, or coherence premise.

Final source-bound official receipts, all exit 0 and zero warnings:

- `CrossParentPositiveTarget-001`
- `CrossParentJacobianTools-006`
- `CrossParentBaseAngleCore-004`
- `CrossParentRadialCore-004`
- `CrossParentPositiveMain-002`
- `AuditCrossParentPositive-001`

The audit enumerates all 43 owned declarations, including 11 generated declarations and 0 private declarations, and accepts only `propext`, `Classical.choice`, and `Quot.sound`. Its strict 33,018-constant producer closure contains all 41 required actual suppliers, resolves every referenced constant, and rejects unsafe declarations. It checks the producer type is literally the frozen raw constant.

`environment/verify.py` additionally checks final source/snapshot/log/object/compiler-environment/wrapper hashes; unchanged inherited provider order and aliases; 5 existing official source-bound actual model suppliers; and 5 canonical model/Mathlib source/object bindings. Existing library modules are reused from their recorded source-bound receipts. The final radial receipt contains informational normalization suggestions, with zero warnings or errors. All failed attempts, sources, and logs are retained.

The build uses the official Lean 4.35 toolchain and the inherited finite 240-second, 8-GiB, 8-million-heartbeat limits. Only the new exclusive scope is authored and committed. This is the scalar crossing-parent sign leaf; physical overlap inverses, native tangent transport, full original orientation, and the original theorem remain downstream responsibilities.
