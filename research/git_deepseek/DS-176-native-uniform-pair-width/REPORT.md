# DS-176 report — actual finite uniform common pair-tube width

## Delivered

`source/NativeUniformPairTubeWidth.lean` proves

```
Poincare4D.NativeRelativeCriticalSwap.UniformPairTubeWidth.exists_uniform_pair_tube_width
```

Given actual `D : GradientLikeStrip fiveModel g a b crit`, `F : RelativeGradientFlow D`,
`S : Finset (CappedCylinder (U:Set P))`, `0 < ε`, and pointwise positive small-width
intervals `hpair` for every ordered pair in `S ×ˢ S`, it returns some `δ0` with
`0 < δ0`, `δ0 ≤ ε`, and the local width predicate `P` for every ordered pair in
`S ×ˢ S`.  The predicate `P` is exactly the per-pair separation plus compact-time
half-ball avoidance conclusion of `PairTubeControl.exists_pair_tube`, with `hq`,
`hq'` and `g x.1 < g x.2` quantified locally.  Empty `S` is included: the finite
induction supplies width `1`, after which the cap `min d0 ε` still gives `P` vacuously.

Because the scaffold already uses `P` as the ambient manifold type variable, the
local abbreviation is named `PairWidth` (private); its docstring identifies it as
the task's `P`.  It is not a geometric certificate and is not exported API.

## Root scaffold/context versus this proof

Root supplied the validated native context only: the `NativePairTubeControl` import,
the namespace, the ambient charted/manifold variables, the local `fiveIsManifold`
instance, and the compiled actual `D`/`F` API.  Root's compiled `exists_pair_tube`
is the actual per-pair producer that will supply `hpair`; it is not re-proved here.

The mathematical proof added in this task is:

- private `PairWidth`, the local predicate `P` from the task, written literally as
  the per-pair `Disjoint` and `halfBalls`-avoidance conclusion;
- private `exists_uniform_width`: for any finite `A` and `Q : A → ℝ → Prop`,
  pointwise positive small-width intervals uniformize by `Finset.induction_on`
  (empty width `1`; insert width `min d₁ d₂`, bounded by both), using no analytic
  or geometric hypothesis;
- `exists_uniform_pair_tube_width`: apply the finite lemma to `S ×ˢ S`, choose
  `δ0 = min d0 ε`, and finish with `lt_min`, `min_le_left`, and `min_le_right`.

No geometry, epsilon selection, shrinking, fields, or `no_ball` statement is
re-proved.  No uniform `δ` is assumed; `hpair` is the only width input.

## Compiler-first history

The actual theorem was written before any error investigation, then compiled.

- `NativeUniformPairTubeWidth-001`: exit 1.  The root API spells the chart
  coordinate map `χ` (not ASCII `.chi`), and `Finset.induction_on` leaves the
  specialized hypothesis `h` in each branch, so the branch `intro` binders were
  redundant.  Exactly those two issues were fixed.
- `NativeUniformPairTubeWidth-002`: exit 0, only an unused `[T2Space P]` warning.
- `NativeUniformPairTubeWidth-003`: exit 0, warning removed with
  `omit [T2Space P] in`.

## Audit and evidence

- main: `build/NativeUniformPairTubeWidth-003.json`, exit 0,
  source SHA-256 `f43cc1323a1e936c4540536ac59be66698ab0e72d43f19832c5daaabcf5aef68`.
- `source/Audit.lean`: one all-owned audit of module `NativeUniformPairTubeWidth`,
  updating the DS-174 strict-gate pattern to this module and terminal theorem.
  It rejects owned axioms, unsafe/partial/implementedBy declarations, and any
  dependency outside `propext`, `Classical.choice`, `Quot.sound`; it ends with
  `#check` and `#print axioms` of the exact terminal theorem.
- audit: `build/Audit-001.json`, exit 0,
  source SHA-256 `5c28e57b4eb46e4d8ef182dc0604154b0b41220cf83d5037b1173b76a5c828e7`.
  - `MODULE NativeUniformPairTubeWidth 6`
  - `COUNT 6`
  - `STD3 #[propext, Classical.choice, Quot.sound]`
  - terminal `#print axioms`: `[propext, Classical.choice, Quot.sound]`
- All six owned declarations are audited, including private `fiveIsManifold`,
  `PairWidth`, its two private proof auxiliaries, and `exists_uniform_width`.
- Only two `.lean` files exist under `source/`: the compiled main module and the
  compiled all-owned audit; both are covered by compiled receipts and the supplied
  finalizer manifest.

## Scope and honesty

This is a finite uniformization lemma, not a new geometry certificate.  `hpair`
is root's actual per-pair producer in `exists_pair_tube`; no geometric existence
is assumed beyond it.  The result is exactly finite uniform common width across
`S × S`, capped by `ε`; it is not a whole all-pairs, cancellation, or product
theorem.  The intended real consumer is the root uniform re-shrink.  No
Boundaryless API, optional control, full bank build, account/model/payment or
permission change, direct Git operation, or public push was used.  No
`sorry`/`admit`/custom axiom/unsafe/partial/implementedBy declaration is present.
