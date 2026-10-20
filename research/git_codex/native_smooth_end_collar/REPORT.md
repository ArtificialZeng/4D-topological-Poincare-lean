# Native smooth collars on the SAME original W

AUTHOR_COMPILED / FROZEN. Three mathematical modules and one all-owned audit passed official Lean 4.35.0. This records author verification, not independent semantic acceptance. No Git/index/Engine, other-scope source writes or reference rebuilds were performed.

## Exact actual producers

Namespace `Poincare4D.NativeSmoothEndCollar`; `endModel := (𝓘(ℝ,Euclidean4)).prod (𝓡∂ 1)`.

```
exists_original_bottom_native_smooth_collar [CompactSpace K]
  (R : OriginalRealization U) (h : K → P) (hc : Continuous h) :
  Nonempty (BottomNativeSmoothCollar R h)

exists_original_top_native_smooth_collar [CompactSpace K]
  (R : OriginalRealization U) (h : K → U) (hc : Continuous h) :
  Nonempty (TopNativeSmoothCollar R h)
```

Both produce an actual `PartialDiffeomorph endModel endModel` from `P × unitInterval` (bottom) or `U × unitInterval` (top) into the literal SAME `CappedCylinder (U : Set P)`. The original inherited capped/product atlas is used, not a replacement product recognition. Its forward map AND inverse are genuinely C∞ on their actual open source/target.

Each output includes a produced `collar : BottomCompactCollar R h` or `TopCompactCollar R h` with `0 < collar.width < 1/2`. For ALL product parameters q, `native_coordinates` gives the actual prescribed physical base and native time `2*collar.width*q.time` at bottom / `1−2*collar.width*q.time` at top. `whole_source` covers ALL `(h z, halfClock s)`, including both ends of the whole closed compact parameter cylinder. `restriction` proves pointwise equality of the SAME native chart there with the produced complete collar map. `halfClock s` has literal real value `s/2`. Thus the whole original boundary map is preserved exactly, including normal labels whenever h is a prescribed labeled whole tube.

The actual chart is the raw native chart restricted by the ORIGINAL open NB/NT on its target. Precisely its source is the raw source `q.time < 1` intersect the true pullback of that original neighborhood; its target is the raw chart's actual target intersect NB/NT. Entire chart source image is in the corresponding original neighborhood, not only the compact restricted image. No rectangular neighborhood, desired smooth collar, width, flow or map certificate is input.

`BottomNativeSmoothCollar.height_on_source` and `TopNativeSmoothCollar.height_on_source` additionally prove, on the WHOLE actual open source, the original height readout `R.function (chart q) = R.bottom_function q.base + 2*width*q.time` / `R.top_function q.base + 2*width*q.time`. Both signs are PLUS. Top base is correctly U-valued; the actual ambient remains W.

## Genuine smooth derivation

`NativeIntervalCompression.lean` constructs `timeCompression c hc hc1 : PartialDiffeomorph (𝓡∂ 1) (𝓡∂ 1) I I ∞`, with exact source `s<1`, target `t<c`, forward `c*s`, inverse `projIcc (t/c)`, for `0<c<1`. Forward native smoothness follows from Mathlib `contMDiff_iff_comp_subtypeVal_Icc`; inverse native smoothness follows from `contMDiffOn_projIcc` composed on its TRUE target, where `0≤t/c≤1`. No false global smoothness of a real clamp is assumed.

`NativeProductEndCharts.lean` forms actual smooth products, uses DG's proved native `unitIntervalReflection` at the top, and composes the genuine capped-open inclusion partial diffeomorphism in reverse. `bottomRawChart` and `topRawChart` prove actual coordinate formulas and source iff `q.time<1`. `restrictNativeTarget` constructs the open neighborhood restriction with unchanged entire forward map and the true inverse. This is a smooth atlas construction, not a C0 map recast.

Each original-R terminal invokes the old genuine compact collar producer ONCE. To obtain a strict width margin it uses `halfBottomCollar` / `halfTopCollar`, a genuine restriction `new.map(z,s) = old.map(z,s/2)` and `new.width=old.width/2`, without repeating compact uniform-thickness selection. The physical base h is unchanged. The new collar retains all old actual-neighborhood, original-height, inverse-coordinate, physical-end and conditional closed-embedding properties; its native smooth chart has coefficient `c=old.width=2*new.width`. The theorem produces a fresh smaller collar, not an unproved smooth certificate for an arbitrary previous choice at unchanged width.

Arbitrary compact K is only a topological space and h only continuous. No smooth structure on K or C∞ of h is asserted. Instead the ambient product chart itself is native C∞ on the physical end manifold times I; composition with genuinely smooth normed parameter maps is then available through that actual chart.

## Verification and pins

| Owned module | Primary receipt | Result |
| --- | --- | --- |
| `NativeIntervalCompression` | `build/NativeIntervalCompression-002.json` | exit0, empty log |
| `NativeProductEndCharts` | `build/NativeProductEndCharts-003.json` | exit0, one unused-section-variable linter warning |
| `ActualNativeSmoothEndCollar` | `build/ActualNativeSmoothEndCollar-003.json` | exit0, empty log |
| `Audit` | `build/Audit-001.json` | exit0, ALL126/std3/safety |

Automatic audit counts: interval25 + product18 + actual83 =126 owned declarations, including generated/internal declarations. This is not 126 independent theorems. It rejects owned axioms, unsafe/partial declarations and `implementedBy`; all transitive axiom sets are contained in `{propext, Classical.choice, Quot.sound}`. Both original terminal axiom sets print exactly those standard three. No `sorry` or new axiom is used.

All primary current source-before/source-after, environment, raw-log and object hashes were verified. Raw receipt UTC start/finish times are actual process times. Failed earlier local arithmetic/name/defeq/beta-reduction builds are retained accurately; no unchanged successful module was rebuilt for cosmetic cleanup or warning removal. The audit was run once, after all mathematics passed.

Direct compact prerequisite commit: `a4a1d1c98cf6ef97304fbde70250a72c56688db3`. It is source/object-bound in `direct-source-bindings.json`, alongside the directly used DG native partial-diffeomorphism/reflection and Mathlib Icc APIs. Reference objects were reused without rebuilding the inherited library. The earlier read-only trace contract remains unchanged in its separate scope.

## Remaining true consumer

The previously open native C∞ whole-collar compatibility is now proved. The next root-owned consumer must compose the actual five-dimensional height-compensated foot parameterization with a native smooth extension while retaining its exact original-W map at normal zero. This scope does not perform the scalar calibration or identify an arbitrary existing height-compensated record with the fresh chosen collar without a genuine coordinate equality. Full relative (5,4) handle carrier/attaching faces/trace and exchange, physical-end component injection, global Whitney disk/framing, DET, cancellation, product structure and original theorem remain open. No `W ≃ P × I` is assumed or proved.

Use only `host-files.txt` for the isolated checkpoint. Local objects and `.gitignore` are excluded. Independent milestone acceptance is separate.
