# Integer-frequency actual closed patch: executable successor specification

Status: **SPECIFICATION COMPILED, NOT PROVED**. Official Lean 4.35 Target001 exited 0 with no warnings. This is a generalized geometric producer to be implemented, not evidence of a completed framing correction.

## Exact objects and targets

`source/IntegerFrequencyPatchTarget.lean` imports the existing `PatchGeometry` and defines namespace `Poincare4D.ActualIntegerFrequencyTwistPatch`:

- `angle_m (m : ℤ) u = 2 * π * (m : ℝ) * flatTime u`.
- `multiPatch m (u,v)` is **the same** old four-coordinate `completePatch`, using that angle and the same old `ClosedBoundaryTwistPatch.amplitude v`.
- `multiSheetReading m` is projection to actual coordinates 2 and 3.
- `addedSource m` is the actual sheet-hit set in the old closed rectangle, excluding bottom `v=0`.
- `integerFrequencyGeometryTarget`: whole-map smoothness, everywhere rank 2, injectivity on `v≥0`, genuine fixed outside germs, support containment, whole bottom values/tangent/inward derivative, compact rectangle embedding, and exact `m=0`/`m=1` recovery.
- `integerFrequencyIncidenceTarget`: complete sheet-incidence iff, finite added-source set, explicit added-source equality, nonzero frequency and genuine transverse derivative at **every** added point.
- `integerFrequencyPatchTarget` is the conjunction of these two checkpoints. There are no successful geometry, finite-hit, transverse, winding or framing inputs.

The requested “same support” must mean **contained in the same original closed support container**. Exact equality of supports would be false for `m=0`, whose whole map is the baseline. The frozen target uses containment, consistently with the original producer.

## Correctness check of the proposed generalization

The old `PatchEmbedding.vertical_column_nonzero`, `patch_derivative_injective` and `patch_injOn` arguments depend on `sin²+cos²=1`, the first coordinate being `u`, and the same amplitude inequalities. They do not require a particular frequency or a nonzero angular speed. Thus all integers, including zero and negative values, are faithful here. Global injectivity on negative `v` is deliberately not asserted.

Integer frequency is essential for the fixed right germ: `flatTime=1` gives sine 0 and cosine 1 at `2πm`. The left germ and `v>1` germ are unchanged. At the bottom the `u` tangent remains `(a,0,0,0)`; the inward derivative uses the actual new sine and cosine and is not asserted equal to the old one in the middle.

The old incidence proof up through `v=1/2`, `cos(angle)=0`, `sin(angle)=1` is independent of frequency. Its old final “unique τ” step must be replaced. The exact general result is

```
multiPatch m (u,v) ∈ sheet ↔
  v = 0 ∨ (v = 1/2 ∧ sin(angle_m m u) = 1).
```

At every added point this forces `m≠0` and `1/4<u<3/4`, so `flatTime'(u)>0`. The actual normal derivative is

```
(a,b) ↦ (-π*m*flatTime'(u)*a, π*m*flatTime'(u)*a/2 + b/2).
```

Its determinant is `-π*m*flatTime'(u)/2`, nonzero for either sign of `m`. This is the normal projection transversality computation, **not** a normal Euler or ambient intersection sign claim.

Finiteness is a real second checkpoint: `sin(angle_m u)=1` gives an integer level `m*flatTime u = k+1/4`. Since `flatTime∈[0,1]`, only finitely many integer `k` occur. The old strict monotonicity on `[1/4,3/4]` gives at most one `u` per level; the map `u↦(u,1/2)` gives the finite actual added-source set. No finite-preimage hypothesis is admitted.

## Smallest reusable source set and dependency DAG

1. `ClosedPatchTarget`: literal old `completePatch`, `amplitude`, rectangle and sheet target.
2. `PatchCutoff`: amplitude smoothness, bounds, low/high formulas and derivative at `v=1/2`.
3. `PatchDifferential`: transplant the actual derivative formula with angular speed `2π*m*flatTime'`.
4. `PatchEmbedding`: generalize the frequency-independent nonzero vertical column and injectivity proofs.
5. `PatchIncidence`/`PatchGeometry`: reuse the algebraic incidence part, original bottom/germ/compact embedding patterns.
6. `FlatScalar`: real flat clock derivative positivity, endpoint values, bounds and strict monotonicity.

CP1 can be accepted and used while CP2 is implemented, but the requested final packet must honestly state both statuses. `Real.sin_eq_one_iff` is in `Mathlib/Analysis/SpecialFunctions/Trigonometric/Complex.lean:327`; if that object is not already available, `Real.cos_eq_one_iff` in the already-used Basic module plus `cos_sub_pi_div_two` gives the same integer-level route. Do not rebuild foreign dependencies.

## Actual next consumer and scope limits

The next consumer will replace one original native room by **one** finite-frequency map, then construct its actual native quotient/perimeter index and original whole-boundary integer comparison. That avoids applying the old `OpenWholeCollar` repeatedly to a changed disk. The present task stops before winding/index, new normal-section zero count, room fitting/native insertion, global self-pair ledger, corrected attaching framing, DET or Casson standardness. In particular, a model sine frequency is not yet an actual prescribed Whitney integer change.

`TASK.md` is the exact bounded C2 execution contract. It is not dispatched by this specification agent. The successful target receipt, frozen source/harness and eight directly named source/object pins are in this scope. No external model, shared task database, Git index or foreign mathematical source was modified.
