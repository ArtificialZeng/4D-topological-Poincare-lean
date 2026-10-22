# Native one-chart supported smooth pasting — actual producer

This packet proves native smoothness of the actual piecewise map

    chartSupportedPatch c f g U p = if p∈U then c.symm(g p) else f p.

It retains the original source model I and original target X with native four-dimensional halfspace model JFour. It does not assume the desired paste is continuous or smooth, introduce a boundaryless instance, construct a different working space, or prove normal-rank/finite-plumbing facts.

## Frozen raw interface

`nativeChartSupportedPastingTarget` compiled as NativeChartPastingTarget-001 and was frozen before Core implementation. Inputs are open V and U with U⊆V, closed K⊆U, genuinely native-smooth f on V, coordinate-smooth g on U, explicit f(U)⊆c.source and g(U)⊆c.target, and the genuine coordinate equality g=c∘f on U\K. The source is stated for an arbitrary original model-with-corners I; finite-dimensional Euclidean sources are included without unnecessary additional assumptions.

The raw outputs are actual smoothness on V, exact inverse-chart formula inside U, exact f outside U and outside K, and genuine local equality germs inside U and at every point outside K. These conclusions are produced from the geometric/chart inputs, not supplied as success certificates.

## Proof and exact API

Import `NativeChartPasting`. Namespace `Poincare4D.NativeChartSupportedPasting`:

- `chartSupportedPatch c f g U`: actual piecewise function.
- `chart_supported_paste_inside` / `chart_supported_paste_outside`: exact pointwise branches.
- `chart_supported_paste_eqOff c f g U K hsource hmatch`: equality with f outside K. On U\K, the actual c.symm(c(f p)) cancellation uses f p∈c.source; outside U the statement is the original branch.
- `chart_supported_paste_inside_germ c f g U hU hp`: actual inverse-chart germ on the open chart room.
- `chart_supported_paste_outside_germ c f g U K hK hsource hmatch hp`: actual original-map germ, proved through the OPEN complement of closed K. This is the seam-closing ingredient.
- `chart_supported_paste_plateau_germ c f g U R hR hRU h hgh hp`: if the input coordinates g equal h on an actual open plateau R⊆U, the paste actually equals c.symm∘h in a neighborhood of each p∈R. No pasted smoothness assumption is used.
- `chart_supported_paste_smooth c f g U I V K hV hU hUV hK hKU hf hg hsource htarget hmatch`: actual ContMDiffOn I JFour ∞ of the paste on V.
- `nativeChartSupportedPastingTarget_holds`: exact complete frozen raw target.

Inside U, c.symm is genuinely smooth on c.target and g lands there, so the actual inverse-chart composition is smooth at the point. Outside U, K⊆U gives p∉K, and the paste is locally equal to smooth f because K is closed. Mathlib's actual local congruence `ContMDiffAt.congr_of_eventuallyEq` then gives smoothness of the SAME paste. No infinite intersection of open sets or unsupported boundary gluing is used.

## Actual plumbing source consumer

Import `NativeChartPastingConsumer`. `actual_product_native_chart_paste` was actually compiled with source EXACTLY `IPlane.prod IPlane` on ℂ×ℂ and target EXACTLY JFour on the same physical X. It exports smoothness, equality off K and both local germs. The generic source is not silently replaced by a self-charted Euclidean model in this consumer.

`raw_native_chart_pasting_consumer` fully expands the frozen generic quantifier/output body; verification checks textual equality after whitespace normalization. It has no extra assumption about the desired paste.

The immediate downstream consumer is the separately owned CLI1 finite actual plumbing construction: its branchCoordinateMix can use this theorem once it proves the ACTUAL chart-target containment, matching off its genuine closed support, and native smoothness of its input coordinates. Those requirements remain explicit. This packet does not grant target containment, full-rank invertibility, finite chart assembly, geometric plumbing realization or an embedded neighborhood automatically.

## Reuse and verification

The existing `ActualProtectedCurveAvoidance.curve_patch_relative_replacement` was read first. It proves a radial parameter homotopy after a joint-smoothness premise; it is not a producer of arbitrary supported chart-paste smoothness. The new proof reuses Mathlib's actual inverse-chart smoothness, composition and local congruence APIs rather than rebuilding manifold calculus.

All accepted builds use official Lean 4.35.0, the pinned readonly supplier bank, and a bounded 240-second/5-GiB wrapper. TARGET_FREEZE.json binds the before-Core target; VERIFICATION.json records actual expanded consumer and complete own public/private/generated standard-three-axiom/safety census. All failed attempts are preserved, including the first helper implicit-point compiler error; none is accepted as a proof. No foreign source, dependency object, architecture or module completion measure was edited. No Git, model invocation, dependency rebuild, broad imported declaration census or whole-library hash was used.

No original Poincaré, DET, Whitney move, prescribed framing, rank or full finite plumbing claim is made by this local theorem.
