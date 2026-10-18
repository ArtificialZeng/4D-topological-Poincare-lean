# Independent audit of three official-stable compatibility repairs

Result: **pass; no defect found and no correction requested**. The reviewer did not edit any Lean source. The complete diffs against the original reference copies were inspected, and the relevant new Mathlib definitions were read. All declaration signatures, hypotheses, and mathematical statements are unchanged.

The audited isolated files are:

- `stable435/differential-geometry/DifferentialGeometry/Topology/Homotopy/ClosedCell.lean`;
- `stable435/differential-geometry/DifferentialGeometry/Bundle/TangentSpace.lean`;
- `stable435/differential-geometry/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/SmallHomology.lean`.

The original files under `differential-geometry/` remain untouched. The actual environment is official Lean `4.35.0`, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, run from `stable435/formal`.

## Closed-cell radial bound

Both changed occurrences bound `(1−t) * norm(x)` by `norm(x)` before using the closed unit-cell bound. The required scalar inequality is therefore `1−t ≤ 1`. The official Mathlib source proves exactly this as `unitInterval.one_sub_le_one`, from `0 ≤ t`.

In this stable version the deprecated spelling `one_minus_le_one` is an alias of `one_sub_nonneg`, whose conclusion is instead `0 ≤ 1−t`. That lower bound is already supplied separately by `one_minus_nonneg` when removing the absolute value in the norm formula; it cannot discharge the upper-bound argument to `mul_le_of_le_one_left`. Selecting `one_sub_le_one` is the correct repair in both the actual radial point definition and the joint-continuity subtype-membership proof. The radial map, endpoint identities, and actual strong deformation retract are unchanged.

## Tangent-space bilinear pullback

The only local-instance change is inside `tangentBilinearFormToModel`. The new `ContinuousLinearMap.flip` is defined for normable topological modules and requires an `IsNormableSpace` instance. The official `TangentSpace` is a type synonym for the model `E`, with its inherited topology and module structure; its foundational definition also derives normability. The explicit `inferInstanceAs (IsNormableSpace 𝕜 E)` therefore supplies an actual instance from the already present model normed-space assumptions. It is not a new assumption about tangent spaces or the manifold.

The old local normed-group/normed-space declarations are replaced by this weaker, directly relevant witness. The continuous-linear equivalence and the two compositions/flips are unchanged. Their pointwise action is still exactly

```
(v,w) ↦ A (modelEquiv.symm v) (modelEquiv.symm w).
```

The application theorem retains this identical statement. Replacing its `rfl` proof with `simp [tangentBilinearFormToModel]` uses the actual new flip/composition evaluation lemmas; it neither adds an extensionality premise nor asserts definitional equality that the stable implementation no longer exposes. No tangent norm, topology, field, differentiability hypothesis, or output bilinear form is changed by the public interface.

## Small-chain degree-zero proof

The only removal is the trailing `rfl` after `rw [map_zero, sub_self]` in the surjectivity part of the degree-zero quasi-isomorphism proof. At that point the explicit chain equation is `d 0 = d.val−d.val`. The two rewrites now completely solve it, so the following `rfl` reports “No goals to be solved.” Removing that already unnecessary tactic removes no mathematical argument.

The actual original small-chain inclusion, complexes, open-cover hypotheses, every-degree quasi-isomorphism, and the homology isomorphism induced by that same inclusion all retain their original statements and definitions.

## Independent verification

All three final source files were directly elaborated using official Lean `4.35.0`: exit 0 and no errors. TangentSpace and SmallHomology had empty diagnostic logs. ClosedCell emitted three deprecation warnings for the unchanged `unitInterval.one_minus_nonneg` spelling; the official replacement is `one_sub_nonneg` with the same lower-bound conclusion. These warnings do not affect the repaired upper-bound argument, and no source was edited to suppress them. Eight selected meaningful public declarations cover the repaired definitions, the radial continuity/deformation endpoint, the bilinear application identity, and the degree-zero/full small-chain quasi-isomorphism and induced homology isomorphism. Their axiom inspection exited 0 with only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurred.

The three isolated source hashes, three original reference hashes, and four relevant Mathlib API-source hashes stayed unchanged throughout. This audit does not infer any broader successful aggregate build from these direct checks. Exact commands, reviewed diff, queries, source hashes, and logs are in `research/stable_root_compatibility_semantic/`.
