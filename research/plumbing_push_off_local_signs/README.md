# Actual local push-off crossing signs

`PlumbingPushOffLocalSigns.lean` contains 26 public declarations, all about explicit affine maps in the existing physical local model `KinkyPlumbing.Ambient = ℂ × ℂ`. It imports the canonical local plumbing primitive and does not depend on a proposed global orientation or framing invariant.

The actual maps are:

```
leftPushOff w z = (z,w)
rightPushOff negative w z = signedSwap negative (z,w)
```

The original left and right sheets are these same maps with normal parameter zero. Their real derivatives are proved explicitly, not supplied as assumptions: `fderiv (leftPushOff w) = leftBranch` and `fderiv (rightPushOff negative w) = rightBranch negative`. Both maps are smooth.

`det_planeSwap` computes the actual matrix of the swap of two complex planes in the real basis `(1,0), (I,0), (0,1), (0,I)`, and obtains determinant `+1`. `det_signedSwap` then uses this computation and the two existing `planeTwist` determinant computations to prove that the signed ambient swap also has real determinant `+1`, for both signs.

The two ordered derivative frames retain the order requested for intersection calculations:

- `leftFrame negative w z v` is the real derivative of `leftPushOff w` at `z`, followed by that of the original `rightPushOff negative 0` at `v`.
- `rightFrame negative w z v` is the real derivative of `rightPushOff negative w` at `z`, followed by that of the original `leftPushOff 0` at `v`.

The first is proved equal to the existing actual `crossingFrame negative`. The second is proved equal to `signedSwap negative ∘ crossingFrame negative`; this follows from the actual coordinate formulas and the involutivity of `planeTwist`. Both frames are actual real linear isomorphisms and both determinants are exactly `if negative then -1 else 1`.

The opposite-sheet intersection equations are also computed directly. For each affine push-off, equality with its opposite original sheet is equivalent to `z = 0` and `v = planeTwist negative w`. The final two determinant endpoints evaluate the actual ordered derivative frames at precisely these source parameters. No nonzero-normal or chart-range hypothesis is needed for the unrestricted affine calculation. A global application must independently prove its chart germs, admissible normal size, and distinctness of global intersection points.

This batch does **not** prove or define a global orientation on a plumbing, an orientation-compatible atlas, a relative intersection invariant, an algebraic self-intersection number, a preferred longitude, or a framing integer. The two determinant equalities alone do not establish any of those statements.

## Verification

From the repository root:

```
python3 research/plumbing_push_off_local_signs/verify.py
```

The verifier uses official Lean 4.35.0, freshly compiles the complete source into its own object directory, checks all 26 public declarations with `#print axioms`, recursively resolves and hashes the actual import-header source closure, and checks all source/configuration hashes before and after. Frozen-source matching, zero source diagnostics, standard-three-only axioms, no forbidden placeholders, and no unresolved imports are required. Reproducible commands, full logs, queries, and results are under `evidence/`.

An author gate is not an independent peer review. The source is frozen at the hash recorded in `source-freeze.json` and is ready for a separate reviewer.
