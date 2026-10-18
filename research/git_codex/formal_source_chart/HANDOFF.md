# Actual formal source-chart transport

The complete `FormalSourceChart.lean` compiled with official Lean 4.35.0 in `build/chart-06.json`: exit 0, zero diagnostics, eight terminal queries exactly `[propext, Classical.choice, Quot.sound]`. This stage is frozen; any later differential-square consumer is a separate new source and receipt.

Namespace `LashofFormalSourceChart`:

- `sourceDomain e U` is precisely `e.source ∩ e ⁻¹' U`.
- `sourceBase e U` and `sourceTotal e U` are the actual base/physical pair `(a,x;y) ↦ (a,e x;e x,e y)`. The latter is continuous only on the explicitly proved admissible open set where y belongs to `e.source`.
- `pullbackRepresentativeTo e hX hXY` constructs an original formal representative near X from one near Y, for `hX : X ⊆ e.source` and `hXY : MapsTo e X Y`. Its source is `admissible ∩ sourceTotal ⁻¹' F.map.source`. Fibre injectivity uses the real chart's `injOn` on this same source, and the whole section is in the source.
- `pullbackRepresentative e hX` specializes to original input set `e '' X`.
- `pullbackRepresentativeTo_agrees` preserves the ORIGINAL `UniformlyAgree`, with one common spatial open neighborhood and an open source around its whole section.
- `pullbackTo e hX hXY` is an actual `Quotient.map` on the existing formal germs. `pullback e hX` is its exact image-set specialization.
- `pullbackTo_reparam` / `pullback_reparam` give arbitrary continuous parameter naturality, without compactness/injectivity assumptions on parameters or the parameter map.
- `pullbackTo_symm e hX hY hXY hYX` proves the two chart pullbacks cancel on the original germ. It uses a real whole-section open witness, the two actual original source memberships, and the chart inverse on BOTH physical points. Equality of whole representative domains is not assumed.
- `pullbackMapTo e hX hXY` is the actual morphism of the existing formal germ SSet, covering all simplex maps including degeneracies.
- `sourceIsoTo e hX hY hXY hYX` is the two-sided actual SSet isomorphism for corresponding subsets. `sourceIso e hX` produces the exact requested `formal M Q (e '' X) ≅ formal N Q X`, with image/inverse-set conditions discharged, not input.

Minimal common assumptions: E is a topological additive group; N/M/Q carry their original topology and the same-model atlas. N and M share one universe for the actual SSet morphisms; Q may be in any universe. P is arbitrary. No metric, compactness, Hausdorff, global-source-chart, desired inverse, new germ carrier, or desired realization is assumed.

Private object prefix `build/objects`, exact environment `build/environment.json`. Old sources and caches are reused read-only; no old library compilation or audit, Git/state mutation, or external worktree edit occurred. `INPUTS.json` records direct reuse bindings. Earlier successful partial builds and the namespace/elaboration failures are retained; only chart-06 accepts this complete final source.

This is source-chart transport, not yet the differential exchange square or the arbitrary-source point comparison. No global S2/whole-cell/DET/unconditional Poincaré claim is made. This is author evidence, not independent acceptance.
