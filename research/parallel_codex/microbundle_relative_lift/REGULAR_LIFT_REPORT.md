# Actual same-H closed-Z stationary microbundle-map lifting

## Final accepted author state

Official Lean 4.35.0 author session 91098 completed exit0. `regular-lift-evidence/verification.json` is **PASS**: fresh empty-object rebuild of all five complete selected sources, zero diagnostics/warnings in every whole-source compile; native `collectAxioms` checks on all 83 compiled constants including private/generated declarations, 13 public constants, only `Classical.choice`, `propext`, `Quot.sound`; 6214 actual recursive import headers including implicit Init and every selected loader object/sidecar; 61656 source/config/cache/sidecar SHA entries unchanged before/after. This is author integration with accepted native/canonical caches reused read-only, **not independent review or a full library rebuild**.

Fresh order: ConstantFamilyRaise, SupportedConstantFamilyRaise (the two previously accepted stage sources), RegularPathLocalChart, RegularIntervalLift, RegularInitialTransport. The three new files contribute 49 compiled constants / four public theorems. Per-new-module compiled census: {"RegularPathLocalChart": {"all": 21, "public": 1}, "RegularIntervalLift": {"all": 10, "public": 1}, "RegularInitialTransport": {"all": 18, "public": 2}}. The gate's `own_source_count=1` / `own_public_count=2` fields designate its final primary module; the full five-source scope and all module counts are explicitly recorded, not omitted.

## Frozen new sources

- RegularPathLocalChart: `24ac6a2ba6350cf5e54d406eeca68977b5653ccb2bcb768aae71d263d4ab9e23`.
- RegularIntervalLift: `1274229ce093417c07a884df679bf4a7560f6ffb628d65ade2efdd1844ea3668`.
- RegularInitialTransport: `1f87ab42b2806eb428f00447afe26771eb133467d3b003ebbdfca28ceca68cd6`.

`REGULAR_LIFT_SOURCE_FREEZE.json` and the per-file freeze records bind these bodies and stage dependencies. Their pending-verification text is the preserved pre-gate freeze state; the actual matching final outcome is verification.json. No frozen proof body was edited after its freeze. No canonical/reference source was edited.

## Exact terminal and hypotheses

All declarations are in `PunctureSmoothing.Microbundle`. The final theorem is `exists_closed_stationary_homotopyLift`. It takes:

- a finite-dimensional real normed model E;
- paracompact Hausdorff A, arbitrary topological B, T₀ and T;
- actual microbundles ξ over A and η over B, a continuous **same original** H:A×I→B and f₀ with H(a,0)=f₀(a);
- the actual initial representative F₀:ξ→η over f₀;
- closed Z⊂A with H(a,t)=H(a,0) for every a∈Z and every t.

It constructs F from the literal constant-in-time pullback of ξ to η covering **that same H**, and proves:

1. At every point of its actual source, its original ξ total point lies in F₀.source.
2. At every actual source point on time zero, F equals the original F₀ value.
3. There is an actual open W in the original ξ total space, containing its entire section and contained in F₀.source, whose initialTotalMap lies in F.source and has that exact F₀ value.
4. At every actual source point over Z, all times, F equals the original F₀ value.

No desired lift, local family equivalence, stationary-neighbourhood thickening, bundle representation, or extension certificate is input. Representative domains may genuinely depend on time. No claim is made that all of F₀.source, or W×I, belongs to F.source; the actual common initial W and all asserted sourcewise formulas are proved.

## Genuine proof chain

The original-chart whole-strip producer uses compact I and ζ.localChart. Equality of the two H-images and the retained normal coordinate gives physical equality by injectivity of the same original chart. The global producer uses these chart stages near Z, ordinary 6.8 neighbourhoods actually shrunk into A\Z elsewhere, genuine subordinate supported stages, true intermediate finite-word domains, and actual locally finite pasting. A second common-section-neighbourhood restriction retains the applicable words' source before transferring the endpoint and physical-point properties.

Literal time reversal retains original physical points. Controlled6.4 supplies an inverse graph on a controlled source, so the constructed initial-family equivalence retains physical points both on time zero and over Z. Finally, the actual F₀ square pullback and accepted canonical pullbackProjectionRepresentative produce F. Whole-section W is then the genuine intersection of F₀.source with the inverse image of F.source under initialTotalMap. The source and every original physical value are explicitly controlled.

## Remaining original consumer

This closes the **regular closed-set homotopy-lifting ingredient**. It is not the full original Theorem A. The actual finite-parameter horn/spatial-collar deformation and compatible given representatives on their union still must be assembled from the original data, tracking both source and target microbundle pullbacks when the spatial source moves. See `REGULAR_THEOREM_A_CONSUMER.md`. No immersion Theorem B or open smoothing S2 follows merely from this batch.
