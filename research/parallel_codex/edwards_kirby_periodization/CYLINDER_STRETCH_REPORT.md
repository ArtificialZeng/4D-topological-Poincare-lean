# Explicit cylinder stretch: author FINAL PASS

2026-10-18. `CylinderStretch.lean` is a new complete Mathlib-only source. No previously frozen source or canonical file was modified. Official Lean4.35 whole-source compilation passed with zero diagnostics, followed by a fresh complete-source/all-compiled-declarations gate.

Source SHA256: `bb21a7a33f92363bd0eb663ce0188d5d1b36bf6b4a105d5fb217b3ae54a0b4f3`.
Namespace: `EdwardsKirbyPeriodization.CylinderStretch`.

## Actual constructions

Set `a0=-11/3`, `a1=13/3`, `b1=14/3`. The real homeomorphism `omega0` is constructed with the literal forward map

```
t <= a0:       t+8
a0 <= t <= b1: (t+112)/25
b1 <= t:       t
```

and explicit inverse

```
s <= a1:       s-8
a1 <= s <= b1: 25*s-112
b1 <= s:       s.
```

The two formulas agree at each shared endpoint. Both inverse identities and both continuity statements are proved, so `omega0` is a genuine `Real Homeomorph Real`, not an existence field or a guessed inverse. Public `omega0_low/middle/high` and `inverse_low/middle/high` expose all three regions, including the break points.

`w : C(Icc(-4)5,Icc(-4)5)` is its actual interval restriction. Its image lies in that same interval, it is injective, it sends -4 to4 and5 to5, and it fixes every source height at least14/3. The interval is nonempty and the map is not identity. No surjectivity of this compact interval restriction is claimed or needed.

`lambda0` is the real homeomorphism t -> t-8. The composed homeomorphisms are defined in the actual order

```
barOmega0 = lambda0 o omega0.symm o lambda0.symm,
B0        = barOmega0 o lambda0.symm.
```

Their proved pointwise formulas retain both inverse translations:

```
barOmega0(t) = omega0.symm(t+8)-8,
B0(t)        = omega0.symm(t+16)-8.
```

The following threshold conclusions are proved inclusively:

* `t <= -11/3` implies `barOmega0(t)=lambda0(t)`;
* `t >= -10/3` implies `barOmega0(t)=t`;
* `t <= -35/3` implies `B0(t)=t`.

For any topological space X, `omega`, `lambda`, `barOmega`, and `B` are the corresponding true product homeomorphisms of `Real x X`, retaining the X coordinate. Their composition identities and all three threshold formulas are proved on the full cylinder. `cylinderW` is the continuous injective self-map of `Icc(-4)5 x X`, with its whole ambient formula, both endpoint-face formulas, and the fixed high region. No compactness, connectedness, manifold, or nonemptiness premise on X is needed for these product constructions.

## Reproducible author verification

Development whole-source session73480 exited0 with an empty final log. After the body freeze, author gate **2790** exited0. Its initially empty target-object directory is `cylinder-stretch-evidence/objects/`. It freshly compiled the complete source with zero diagnostics and enumerated **all69 compiled declarations**, including private/generated constants; **43** are nonprivate/noninternal. All axiom dependencies are confined to `propext`, `Classical.choice`, and `Quot.sound`.

The actual loader and full parsed source-header closure agree on **4783 modules including Init**. All4782 non-target modules are native Mathlib/package/toolchain cache dependencies, reused read-only with exact paths and source/object/sidecar hashes. The only effective library path is the generated complete overlay. The new target cannot fall back to a development or prior author object. **49126** tracked source/cache/control/tool/config hashes were identical before and after. This is a fresh single-source author verification, not an independent review or a rebuild of Mathlib.

`cylinder-stretch-evidence/verification.json`, `runs.json`, `compiled-declarations.json`, `actual-loader.json`, `real-headers.json`, `cache-reuse.json`, and `hashes-{before,after}.json` contain the exact results. The full fresh object is ready at `cylinder-stretch-evidence/objects/CylinderStretch.olean`. `CylinderStretch-source-freeze.json` records the source freeze; its gate-pending status is the historical pre-gate record, superseded by the successful verification and final artifact freeze.

## Consumer and limits

This closes the explicit PL/homeomorphism/self-map part of the proposed E-K coupled producer. Root can now use the actual `cylinderW`, `barOmega`, and `B_fixed` together with `CompactEmbeddingFamily`/`ParametricConjugation`.

No near-identity bound for an embedding family, strip-surjectivity result, total relative-frontier fixed-point proof, actual cylinder alpha, collar identities, period-eight orbit-fibre theorem, or torus-surjectivity theorem is asserted here. Those remain the next concrete geometric obligations. This source alone does not prove E-K Lemma8.1, a deformation theorem, Lees realization, smoothing, Casson standardness, or Poincare.
