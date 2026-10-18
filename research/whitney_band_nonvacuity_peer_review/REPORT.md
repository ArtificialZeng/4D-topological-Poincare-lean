# Independent review: a nonempty actual Whitney band contract

FINAL PASS. The final 278-line `Nonvacuity.lean` was read in full, including all ten private helpers. Its 21 public declarations were independently inventoried, freshly compiled from an empty peer output directory, and all queried. No mathematical defect or requested source repair was found.

The literal model is

- σ(z) = (z,0), χ(z) = (Re z, (Im z)i);
- ρ(t) = (1−bump(t))t², with the actual smooth bump's inner/outer radii 2 and 3;
- f(z) = (UpperArc.circle(Re z), Im z + iρ(Re z)).

The circle is the existing injective rational parametrization of the circle with one point removed, not a periodic map. The added second-coordinate growth prevents its limiting circle point from destroying properness.

## All original raw inputs

| Original raw fields | Actual proof in this model |
|---|---|
| `closedMap` | The explicit bound `‖z‖ ≤ 3+2‖f z‖` gives compact preimages of every compact target; actual properness implies closedness. |
| `a`, `target`, `formula` | The genuine global identity partial diffeomorphism, with full target and exact S=f formula. |
| `χ`, `S`, `smoothχ`, `smoothS` | The actual χ and f above, with full global C∞ proofs. |
| `movingClean`, `stationaryClean` | Actual three-column linear independence: two independent complex first-coordinate directions and a nonzero second-coordinate direction. The stationary case uses the proved injective radial derivative and the exact `DS(t) i=(0,1)`. |
| `cornerMinus`, `cornerPlus` | The actual existing `fourBasis` representation and determinant computation give exactly +1 at both corners. |
| `J`, `openJ`, `intervalJ`, `shared` | J=(-2,2), containing [-1,1]; the real cutoff vanishes there, giving the full shared-curve equality. |
| `fullFiber` | Equality of first coordinates recovers Re z=t by global circle injectivity; the real part of the second coordinate recovers Im z=0. No remote preimage is omitted. |
| `diameterAvoid` | Every surface point has first-coordinate norm 1, whereas an open diameter parameter has norm strictly less than 1. |

These are all 18 original raw fields. In particular, the definition `bandData` contains no desired clean-disk, capture, endpoint, homotopy or BoundaryData conclusion field.

## Critical mathematical checks

Properness is genuinely global: Re of f's second coordinate is Im z, while its imaginary part is ρ(Re z). For |Re z|≥3 the latter equals (Re z)². These control both real source coordinates and yield the stated uniform norm bound. The compact-preimage proof uses a real norm bound for an arbitrary compact target and a closed subset of the resulting closed complex disk.

The sign is computed with the actual convention

`volumeCovector u x = fourBasis.det ![x,u 0,u 1,u 2]`.

Thus the four columns are `(0,1),(1,0),(i,0),(0,i)`, or `(e₃,e₁,e₂,e₄)` in the basis `(Re first, Im first, Re second, Im second)`. This is an even three-cycle, giving +1. Treating x as the last column would incorrectly reverse the sign. The code explicitly calculates the actual basis matrix.

The full derivative of f is injective everywhere: its first coordinate detects the real source direction through nonzero circle velocity; the real part of its second coordinate detects the imaginary source direction. Global source injectivity and closed embedding are also genuinely proved.

Scope is deliberately limited. `disk_interior_clean` proves that σ's entire open unit disk already avoids f, since its first-coordinate norm is <1. Therefore this is an actual witness that the raw band assumptions are consistent, with useful proper/immersion/embedding properties. It is not evidence that an initially nonempty interior-intersection set was removed, that arbitrary Whitney boundary data can be constructed, or that a general disk-embedding theorem has been proved.

## Independent evidence

- Session 88970: fresh whole-source zero diagnostic bytes, zero warnings; all 21 public declarations checked using only the standard axioms.
- Frozen SHA `8aa5e40d7b1cea5867dcc0e24ff7bfa9c6443d4657ffdf257cfa76b8356e23ca`, unchanged.
- 17 explicit source/cache/config/toolchain hashes unchanged before/after.
- Author same-directory and author target objects were excluded; the final peer object was rebuilt in the new empty prefix.
- `evidence/verification.json`, `inventory.json`, `axioms-by-declaration.json`, source/public logs and before/after hashes preserve the result.
- Existing verified band/filling/Mathlib caches were reused and precisely recorded. The reviewer authored the earlier raw-family interface; that separately checked prerequisite is reused as an environment dependency and is not counted as newly independently reviewed source. No recursive-object rebuild is claimed.
- The author freeze snapshot's older pending-status label is preserved verbatim; the actual final author verification JSON was separately checked as PASS with matching source hash and all 21 queries before this independent gate.

The author source, its environment, canonical files, reference files and previous evidence were not edited.
