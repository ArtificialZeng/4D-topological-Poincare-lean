# Actual corrected normal index

`CorrectedNormalIndex.lean` is a new author-verified research consumer of the actual canonical cutoff normal field `CorrectedPushOffGerms.actualNormal`. It does not modify any canonical or frozen proof. Independent review is recorded separately when completed.

For either plumbing sign and every **nonzero complex** parameter `w`, the source proves:

- the actual field is continuous on the whole complex plane;
- its entire zero set is exactly the two actual points `±(3/2) * I`;
- the radius-3 closed source disk contains those two points and has exactly that finite zero set;
- its entire boundary sphere is nonzero;
- at each actual zero, the field is differentiable and the real derivative determinant is nonzero;
- that actual determinant is `‖w‖² / 9` for `negative = true`, and its negative for `negative = false`;
- the sign of each actual determinant is accordingly `+1` or `-1`;
- the sum over the actual zero-set subtype is `+2` or `-2`.

The last calculation is proved by rewriting the actual zero-set subtype sum to the conditional sum over the actual two-point set, proving the points distinct, and evaluating both real derivative signs. No index is defined to be a stipulated integer.

The final APIs are:

```lean
normalIndex_actualNormal (negative : Bool) (w : Plane) (hw : w ≠ 0) :
  ComplexNormalIndex.normalIndex 3 (actualNormal negative w) =
    if negative then (2 : ℤ) else -2

normalIndex_normalDisk (negative : Bool) (w : NormalDisk) (hw : (w : Plane) ≠ 0) :
  ComplexNormalIndex.normalIndex 3 (actualNormal negative (w : Plane)) =
    if negative then (2 : ℤ) else -2
```

Here `ComplexNormalIndex.zeroSet`, `zeroSign` and `normalIndex` are the actual general definitions from the separately authored `ComplexNormalCoordinates`: closed-disk zeros, the integer-valued sign of `det (fderiv ℝ f z)`, and their finite sum. The last theorem is the geometric closed-normal-disk specialization. The stronger complex-parameter facts do not assert that an unbounded parameter gives a valid plumbing push-off into the original normal disk.

Only continuity everywhere and differentiability at the actual zeros are asserted. The cutoff construction is not claimed to be globally differentiable. This module does not prove general index invariance, identify a preferred longitude, supply a global relative-intersection invariant, or establish zero framing.

## Reproduction and dependency status

The raw dependency is only `research/complex_normal_index/ComplexNormalCoordinates.lean`, whose frozen body SHA is `8940362f0df4c7f971beb0cd6d3ee4ebf71534ec070bdda6345fd89e0c332253`. It is freshly recompiled by this gate before compiling the reviewed consumer. Its larger author's invariance batch is independent of this module; no proof from that later batch is used. All plumbing/germ dependencies are canonical, imported through `Poincare4D.ActualNormalFieldDerivative`.

Run from the workspace root:

```sh
python3 research/corrected_normal_index/verify.py
```

The script uses official Lean 4.35.0 and fresh research objects followed by the canonical official environment. It checks both full sources with zero diagnostics, all 16 named public declarations, the standard-three-axiom restriction, forbidden proof tokens, actual recursively parsed source import headers, all installed package/configuration files, exact frozen source hashes, and before/after hash equality. `source-freeze.json` fixes the actual source and dependency bodies. Detailed logs, declarations, environment and result are in `evidence/`; `evidence/verification.json` is the result record.
