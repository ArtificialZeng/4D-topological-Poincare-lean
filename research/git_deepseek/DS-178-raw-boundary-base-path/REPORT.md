# DS178 actual finite original outside-port base path to the outer rim

## Result

`Poincare4D.FiniteRawBoundaryBasePath.exists_base_path_to_outer` is proved in
`source/NativeRawBoundaryBasePath.lean` with the exact requested statement:

```lean
{n : Nat} (a : Poincare4D.FiniteKinkPorts.Label n) :
  ∃ γ : C(I, Poincare4D.FiniteKinkPorts.Base n),
    γ 0 = (Poincare4D.FiniteKinkPorts.outsidePort
      ⟨a, (Poincare4D.ActualRawCorrectedTraceBridge.portBase,
           Poincare4D.ActualRawCorrectedTraceBridge.normalBase)⟩).1 ∧
    ‖(γ 1 : Poincare4D.GlobalSelfPlumbing.Plane)‖ =
      Poincare4D.FiniteKinkPorts.outerRadius n
```

Here `I` is Mathlib's real unit interval and `Base n` is the REAL original
`FiniteKinkPorts.outsideBase n` (closed disk of radius `outerRadius n` minus all
open radius `portRadius` port balls). No replacement space, no path-connectedness
or desired-path certificate input, and no fixed terminal point is required.

## Explicit path

Let `x = centerReal a + 1/4` and let `R = outerRadius n = 4*(n+1)`.

1. `segOne t = (x : ℂ) + 2*t*i`, from the actual port base
   `center a + portBase` to `x + 2i`. Its fixed real coordinate is at distance
   at least `1/4` from every `centerReal b`: equality `1/4` for `b = a`, and
   `|centerReal a - centerReal b| >= 2` (same index opposite sign or different
   indices) minus the `1/4` displacement otherwise. Holes are avoided by
   `|Re z - Re(center b)| <= dist z (center b)`. The norm is bounded by
   `|x| + 2 <= (4n+5/4)+2 < R`.
2. `segTwo t = ((1-t)*x : ℂ) + 2i`, from `x + 2i` to `2i`. Imaginary part is
   exactly `2`, so `|Im z - 0| <= dist z (center b)` keeps every port ball away.
   The norm is bounded by `|x| + 2 < R`.
3. `segThree t = (2 + (R-2)*t) * i`, from `2i` to `R*i`. Imaginary part is at
   least `2`, holes are avoided as above, and the norm is
   `2 + (R-2)*t <= R`, with equality at `t = 1`.

The three exact-endpoint paths are concatenated with `Path.trans` in the original
subtype `Base n`; `startPoint_eq_outsidePort` identifies the initial point with
the existing `outsidePort` value by `Subtype.ext`, and `norm_outerPoint` gives the
required terminal norm. Every segment membership is proved directly by the
closed-ball and port-ball definitions using real/imaginary norm inequalities;
there is no manifold, ODE, framing, filling, or embedded-disk API.

The statement is genuinely uniform in `n`: at `n = 0` no label `a` exists
(vacuous), and it is inhabited at `n = 1`. The constant case `n >= 1` used for
`a.1.isLt` is not needed for the geometric norm bounds, which hold for every `n`.

## Verification

- Actual main: `python3 environment/build.py NativeRawBoundaryBasePath`
  produced `build/NativeRawBoundaryBasePath-002.json`, exit code 0, empty log.
  Source SHA-256 `f6eab3737a639724b78e7194a5afc3c6991abb640cf9912b3f7955598f4b2410`.
- One all-owned audit: `python3 environment/build.py Audit` produced
  `build/Audit-001.json`, exit code 0. The audit covers 52 owned declarations in
  module `NativeRawBoundaryBasePath`; every one depends only on
  `propext`, `Classical.choice`, `Quot.sound`. Owned axioms, unsafe, partial, and
  `implementedBy` declarations were rejected by the audit. The audit's final
  `#print axioms` for `exists_base_path_to_outer` reports exactly the standard
  three.
- Source directory contains only `NativeRawBoundaryBasePath.lean` and the
  supplied `Audit.lean`; no probe files are left. No canonical source was rebuilt
  or modified.

## Scope

This is the actual continuous base path in the original punctured outside base,
supplying the geometry reserved by the finite raw boundary filling consumer. It
does not prove the boundary filling itself, an embedded/framed normal disk,
zero-framing, Casson standardness, or the Poincare theorem. Independent
substantive milestone review remains with the root.
