# Controlled collar depth and genuine deep-relative original end pairs

Author: Codex mathematical proof subagent. Scope: a finite original one-critical-value Morse attachment, not DET or the Poincaré theorem.

## Problem actually solved

The old `selectedScales A` have an arbitrary positive auxiliary lower collar depth. Hence old comparison maps do not directly fix the particular original set `{g ≤ c − A.b}`. No old scale, old theorem or old homeomorphism is changed here.

`controlledCompactCollarScales A` clips each original interior/bottom/top depth to `min old.depth A.b`. It keeps `L`, every original chart, every original cut parameter and every physical radius. All DS073 support/base/physical inequalities survive by monotonicity. This is constructed for every existing `JointRoundings`, without a new feasibility premise, and works for empty strata.

`ControlledEndModelPair` actually instantiates `actualCutHomeomorph` and its physical restriction at those new scales. Consequently the new maps are honestly different definitions from the old maps. Source and target are independent of auxiliary collar depth, so no original cell is cut down or replaced.

## Exact native-W result

For every original bottom critical point, `controlledBottomGlobalPairHomeomorph A p` has source

```
(range (nativeBottomPoint A p) ∩ {w | g w ≤ c − A.b/4})
  ∪ range (fun x : Cell ... => bottomHalf U (closedHandle ...) ...
      (parameters (bottomCut A p) x))
```

and target

```
range (nativeBottomPoint A p) ∩ {w | normalizedFamily A (w, 0) ≤ 0}.
```

The top construction uses its literal original top half-cell. The two source/target maps are reused unchanged from `NativeEndPairTransport`; original set equalities are reused from `NativeGlobalRelative`/`NativeGlobalPair`.

For both new homeomorphisms:

* Forward and inverse fix every point of the literal original deep sublevel `g ≤ c − A.b` in their domain.
* Forward and inverse preserve membership in each of the two original physical ends (heights zero and one).
* The forward map is exactly identity on the original physical R₂ outer seam; no extra radius is supplied by a caller.
* All original cell parameters remain in the source by its literal definition and the existing complete-source range equality.

The proof uses `α = 3*A.b/4`, the genuine clipped bound `depth ≤ A.b`, and the actual rounding identity `r² + δ = 3*A.b/10`. Since the common source cut is `A.b/4`, the generic deep-fixed threshold is exactly `c − A.b`. `bottom_native_original_value` and its top counterpart identify this with the original function g, not an auxiliary model function.

## Consumer and remaining scope

This provides the end-stratum inputs for a new genuinely deep-relative finite Morse pair pasting. The old `allStrataPastingHomeomorph` is not claimed to acquire new fixed-point properties. Its consumer must be rebuilt using these new local maps and a controlled interior counterpart. Full finite repasting, relative original-F upper composition, iterated proper decomposition, 2/3-handle cancellation, product, DET, smoothing and the original Poincaré theorem are not proved by this scope.

## Reproduction

The official Lean 4.35.0 executable and dependency path are recorded in `environment.json`. Run from this directory:

```
python3 compile.py ControlledCompactScales ControlledEndModelPair ControlledNativeEndPair ControlledGlobalDeepPair Audit
```

`Audit.lean` audits every declaration owned by the four mathematical modules, including private/generated declarations, for transitive axioms and unsafe/partial/implementedBy/axiom shortcuts, and prints the exact public types. Final successful evidence and hashes are in `verification.json` and `build/`.
