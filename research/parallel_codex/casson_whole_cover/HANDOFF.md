# Complete actual old-disk chart cover

Two new sources, eight public declarations. Both complete sources passed official Lean 4.35 development compilation with EMPTY diagnostic logs. Proof bodies are frozen in `source-freeze.json`. The FINAL author gate now PASSES using the four independent port-review objects; the development objects were fully excluded. See `evidence/verification.json`.

## Exact output

`Poincare4D.CassonWholeCover.every_disk_point_flat sign x hx` constructs

```lean
∃ e : OpenPartialHomeomorph S3 E3, x ∈ e.source ∧
  ((∀ y ∈ e.source, y ∈ range (finiteSpanningDisk sign) ↔ e y 2 = 0) ∨
   (∀ y ∈ e.source, y ∈ range (finiteSpanningDisk sign) ↔
      e y 2 = 0 ∧ 0 ≤ e y 1))
```

for EVERY `x` in the range of the OLD `GeneratorFiniteSpanningDisk.finiteSpanningDisk sign`. There is no supplied cover, ambient chart, cleanliness condition, new disk, or disk-product hypothesis. The membership equation always concerns the ENTIRE original old disk.

The theorem is a plane/half-plane chart COVER. It does not additionally encode that the chosen disjunct is equivalent to the original D2 parameter's intrinsic interior/boundary, does not center the chart at zero, and is not being identified with a library-native local-flatness predicate that requests further trace equations. This precise distinction matters for a later general collaring consumer.

## Actual quotient classification

`DiskRegionClassification.lean` proves seven declarations:

1. `kept_closedTube_eq_keptAttach`: EVERY old kept point on the entire CLOSED radius-r attaching tube is one of the two complete original real-normal seams. Marked-page membership forces `Im normal=0`; the kept set excludes the OPEN tube, so the closed radius bound forces `norm normal=r`; hence normal is exactly +r or −r. The conclusion keeps the full original longitude, including periodic seam/port times. Adjunction coherence identifies these with old cap edges, so no hidden closed-tube residue needs an uncut chart.
2. `outside_base_regions`: the full closed outside base is exhausted by radius-three outer circle, positive/negative radius-1/4 port circles, or all-three-strict inequalities.
3. `local_parameter_regions`: the full local radial interval is strict or one of the two complete port faces. The ACTUAL convention is `portSigma false=+gap`, `portSigma true=−gap`.
4. `finite_disk_cap_or_uncut`: actual quotient induction gives an old cap parameter or a kept point in the complement of the WHOLE closed tube. No merely open-tube exclusion is passed off as the stronger uncut condition.
5. `finite_disk_representatives`: the proved old `kept_cases` turns the remaining point into an off-closed-tube old LocalKept point, old outsideKept point, or old outer-annulus point. This is a genuine full-source classification, with no abstract desired-cover field.
6. `outside_outer_eq_annulus`: every outside base point on norm=3 is exactly the old entire outer annulus at t=1, preserving its original normal-rim phase.
7. `local_port_is_outside_port`: each entire local port face is the SAME outside graph on the SAME radius-1/4 port circle; it uses the old signed full-port formula for both plumbing signs and every phase.

The complete chart consumer then uses A6 for caps; A7 for strict local/outside regions and ALL old outer-annulus points (t=0 half-plane, t>0 plane, including the closed rim t=1); and the new root `PortCoverage.outside_port_local_flat` for BOTH closed port circles. The latter takes the original outside-surface parameter, with no caller-supplied phase-graph witness.

## Same radius, quotient, and original normal edges

Throughout use exactly `r = smallRadius (FiniteSingleCancellation.tubeRadius sign)` and `Round7FiniteOuterDiskRead.radius_protected/radius_pos/radius_strip`. No source or tube is replaced by a different radius coordinate. A6/A7, the new classification, and the port consumer all use the SAME `finiteSphereCompression`, `finiteCompressionHomeomorph`, `finiteBallCoordinates` and old `finiteSpanningDisk`. `range_disk` transports intrinsic disk recognition without changing any actual point.

The original finite Filled model is still the one reached by the old explicit `finiteToSmallFilled` comparison; the separate earlier chosen cancellation coordinate is not silently equated with it. The cover retains the whole old outer annulus, including normal zero, the full old closed normal rim and all inner port and cap edges.

## Dependencies, verification and limits

Development compilation reused the accepted A7 seven-source, A6 four-source and old39 independent object directories, plus the exact old12 prerequisite whitelist inherited from the old39 review. Root PortPhase/PortSurface/PortCharts/PortCoverage were initially consumed from their frozen author objects for development only. The final author gate replaces all four by independent port-review objects, excludes both new development objects, recompiles both complete new sources into an empty object directory, queries all eight public declarations, and records actual recursive header/object/configuration hashes.

This is an author integration gate for the two new sources, not an independent review of them. No root or old source/cache was edited. No agent was spawned. No assertion of a coherent normal/product neighborhood, ambient unknotting, whole retained-solid-torus pair comparison, corrected parametrized framing, DET or original Poincare theorem follows from this chart cover alone. See `GLOBAL_PRODUCT_PLAN.md` for the exact next geometric gap and the boundary obstruction to misusing a boundaryless bicollar interface.

## Final frozen author result

Official 4.35 fresh author session **46304** completed with exit **0**: both complete source logs are empty, zero warnings, and all **8** public queries depend exactly on `propext`, `Classical.choice`, `Quot.sound`. Actual recursive closure: **6298** source headers including Init; **6296** old reused objects; **54** accepted independent research prerequisites (old39+A6 four+A7 seven+root port four), plus **12** inherited exact frozen old prerequisites. **12655** actual source/object/configuration/toolchain/control hashes are unchanged. Both new development-object fallbacks and all four root port author-object fallbacks are excluded. No prior library was rebuilt.

The first verifier preflight assumed a hash-table filename shared by older review directories; A7 used a different filename. It failed BEFORE any new source compilation. The repaired verifier tracks the actual existing hash records and its final complete run passes. `preflight-failure.json` preserves this purely mechanical failure; no Lean proof source was changed by it.

Frozen proof SHAs: `DiskRegionClassification.lean` **536c9704249b0d3cbff852b3ab498e012ccb33b27c6d0754a23c7f2fbbfa9bb4**; `WholeDiskFlatness.lean` **a964626b939dd909b937c4f1872fddee9fa9aafbf780be9261435efb93c0b114**. Author outputs are in `evidence/objects/`; `verify.py` refuses to overwrite a completed populated fresh output directory. Independent review of these two NEW sources is pending separately.
