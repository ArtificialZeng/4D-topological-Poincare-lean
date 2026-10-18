# Independent semantic audit: MappingCylinderFreeEndStrong

Result: **pass; no defect found and no correction requested**. The reviewer made no Lean source edits.

Frozen source: `formal435/Poincare4D/MappingCylinderFreeEndStrong.lean`, SHA-256 `e64c0fc5b237462d4156ae6177f1f7af9bcb19d52a7a0b5b552103a7b8b31e4d`. The complete source and the relevant actual compact-open and relative-homotopy definitions were read, rather than only checking the final signature.

## The parameterized ordinary extension

`exists_product_extension` takes an actual closed embedded map `f : C(A,X)`, an initial map `k : C(I × MappingCylinder f,Y)`, and prescribed side data `H : C(I × (I × A),Y)` agreeing at extension time zero. It constructs `F : C(I × (I × MappingCylinder f),Y)` with

```
F (0,(t,x)) = k (t,x)
F (u,(t,freeEnd f a)) = H (u,(t,a)).
```

Its two time variables have distinct roles. The outer variable `u` is the extension time, and `t` is the retained interval parameter. The actual proof curries `k` and `H` into maps with target `C(I,Y)`, applies the previously proved ordinary free-end HEP, and evaluates at `t`. The two product rearrangements in the source have precisely these orders. Evaluation is continuous because the interval is locally compact; no local compactness of the arbitrary spaces `A`, `X`, or `Y` is silently required. The pointwise initial and side equations follow by evaluating genuine equalities of continuous maps. The two definitions of `freeEnd` in the imported modules are definitionally identical actual cylinder-end maps.

This helper does **not** assert that the retained parameter's endpoints stay fixed during an extension. The final proof does not use such an assertion.

## Actual rectangular correction

Write `r = freeEnd ∘ freeRetraction`. The imported construction supplies an actual strict retraction and an ordinary homotopy `R : r ~ id`; the latter initially need not fix the free end. `retractMap_freeEnd` and `retractMap_idempotent` are consequences of that actual strict retraction, not assumed triangle identities.

`imageLoop(t,x) = R(t,r(x))` is a homotopy from `r` to itself. Therefore `rectangularBase = R.symm.trans imageLoop` runs from `id` to `r`. On a free-end point its actual piecewise concatenation evaluates to

```
R (|2t−1|,freeEnd a).
```

Both branches, including the join, were checked against Mathlib's actual concatenation convention. The rectangle uses the explicit interval-valued time `max (|2t−1|) u`. At `u=0` it recovers that folded base path. At `u=1`, or at either retained endpoint `t=0,1`, it is time 1 of `R`, hence the original free-end point. All four edge equalities are proved before the extension is invoked.

The extension `F` need not keep its `t=0,1` edges constant away from the free end. The proof correctly defines their actual terminal maps `g₀` and `g₁`, then constructs:

- `L : id ~ g₀` from the left edge;
- `M : g₀ ~ g₁` from the terminal horizontal edge;
- `R' : r ~ g₁` from the right edge.

Every one of these is proved to be a `HomotopyRel` on the actual range of `freeEnd`, using the established rectangle equations. Thus `L.trans M.trans R'.symm` is a relative homotopy `id ~ r`; reversing it gives the stated `r ~ id`. This explicitly compensates the two moving endpoints. Inspection of Mathlib's `HomotopyRel`, its symmetry, and its concatenation confirms that the fixed-value property has the required first-endpoint convention. `relativeHomotopy_fixed` then uses the strict retraction identity to give the original free-end point itself at every time.

## Scope and provenance

The result supplies an actual deformation of the actual mapping-cylinder quotient, pointwise fixed on its actual free end, when the given attaching map is both a homotopy equivalence and a closed embedding. It does not assume HEP, relative endpoint extension, a strong deformation, or homotopy-pushout invariance as an input field. Conversely, this module alone is not a theorem about every ordinary pushout, the actual four-dimensional attachment, a framing, or the original Poincaré benchmark.

The file credits its adapted rectangular construction to the Apache-2.0 source `SphereSixComplex/Topology/RelativeHomotopy.lean` at commit `895c0a0661501581c34d42fea3c553d4f0ee43b1`. No external project module is imported; the actual extension used in the proof is the locally established one.

## Independent verification

The frozen source was directly elaborated under Lean `4.35.0-rc3`: exit 0, empty diagnostic log. Eight selected meaningful public axiom queries also exited 0, all reporting only `propext`, `Classical.choice`, and `Quot.sound`; no `sorryAx` occurred. The source and six relevant dependency hashes remained unchanged throughout. This records an independent rc3 check; the parent's separate official stable-version migration is not being claimed as part of this audit.

Exact commands, selected declarations, pre/post hashes, logs, and machine-readable results are in `research/mapping_cylinder_free_end_strong_semantic/`.
