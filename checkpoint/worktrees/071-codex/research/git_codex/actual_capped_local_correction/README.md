# Actual bottom/top compact corrections on the original capped cylinder

Task: `CX-ACTUAL-CAPPED-LOCAL-CORRECTION`.
Author: Codex `/root/boundary_consumer_packet`.

The two modules define real functions on the unchanged original
`CappedCylinder U × ℝ`, with the existing native Icc atlas. For each original
bottom or top family member, the correction is

```
if z ∈ originalBoxCore then
  actualEndFamily(s,z) − (g(z) − criticalValue + ε*(1−2*s))
else 0.
```

The shift sign is intentional: outside the model cutoff the original family
is `g-c+ε*(1−2s)`, and its time-one value is `g-c-ε`. Thus the correction
vanishes at time one everywhere.

## Actual producers consumed

- `OriginalEndBoxCore`, root checkpoint `18be2aa1`: genuine open core contained
  in the original complete half-box.
- `OriginalEndKernels`, root checkpoint `25a12196`: the image of the original
  parameter kernel, compact and strictly contained in that core under the
  original radius/time bounds.
- Native-Icc adapters `1bd225fd`, `5bd9d4f6`: original end-family joint
  smoothness and exact original box evaluation.
- Original physical end profile `14a2801c`: `boxFamily_outside`,
  `boxFamily_one` and the original linear inward time.
- Support extension `1e7a00d2`: local joint smoothness plus uniform spatial
  support gives global joint smoothness without bounding the real parameter.

The original `B.value` / `T.value` is used only after
`originalBoxCore ⊆ range(originalHalfBox)` produces an actual old parameter.
No normal-form equality on a larger chart neighborhood is assumed. No new
cutoff is multiplied into the original correction.

## Public consumer API

Import `TopCorrection`; namespace
`Poincare4D.ActualCappedLocalCorrection`.
Both `bottomCorrection` and `topCorrection` take the original family, its
actual index and scalar profile parameters. Each has:

- `_on_core`: exact original local formula.
- `_off_kernel`: zero off the same original parameter-kernel image for every
  real parameter.
- `_one`: zero at time one everywhere.
- `_joint_smoothOn`: joint C∞ on original core × ℝ.
- `_joint_smooth`: joint C∞ on all of original W × ℝ.
- `_tsupport_subset`: joint support lies in original compact kernel × ℝ.
- `_hasCompactSupport`: compact spatial support for each time.

Global smoothness assumes the actual baseline `g` is C∞ in the same native
atlas, `T2Space P`, `0≤R₀<R₁`, `R₁<handleRadius D` and `R₁²<e`. The original
family supplies box embedding, chart data, positive `e` and exact box values.
No desired correction/smoothness/homeomorphism premise is supplied.

## Scope

These are actual producers for the already proved finite patch engine; they
do not yet assemble the whole finite bottom/top/interior family or prove
global noncriticality, the whole-upper pair comparison, an HC product or
Poincaré. Those consumers remain separate. In particular compact support
means spatial support, not compactness in the unrestricted time parameter.

Official Lean 4.35.0 build receipts and the all-owned audit are recorded in
`verification.json`. Existing producers were imported without recompilation.
Rebuild this scope with:

```
python3 compile.py BottomCorrection TopCorrection Audit
```
