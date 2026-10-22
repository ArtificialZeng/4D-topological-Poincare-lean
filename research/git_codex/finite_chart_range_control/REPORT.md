# Finite chart-source range control

The exact bounded task is **proved and author-compiled** on the inherited official Lean 4.35.0 C2 environment. Four current modules compile successfully. Target, Consumers and Audit have zero warnings; Main has one harmless unused-section-instance warning on its generic single-compact helper. All **11** owned logical declarations, including private/generated ones, pass the executed module-provenance standard-three axiom/safety gate.

## Actual exports

Import `FiniteChartRangeControl`, namespace `Poincare4D.ManifoldRelativeCompletion.FiniteRangeControl`.

`exists_finite_chart_margin e δ hδ B hB hchart A O hA hO hAO` proves a positive uniform ε from only the actual compact original geometry:

```lean
∃ ε > 0,
  (∀ z ∈ B, ∀ y, ‖y-e (δ z)‖ < ε → y ∈ e.target) ∧
  ∀ i z, z ∈ A i ∩ B → ∀ y,
    ‖y-e (δ z)‖ < ε → y ∈ e.target ∧ e.symm y ∈ O i
```

Inputs are the actual C2 partial diffeomorphism e, continuous δ, compact B with δ(B)⊆e.source, finite compact family A_i, open O_i, and the original MapsTo δ A_i O_i. There is no supplied margin, successful final range, or desired replacement. The extra whole-B target clause ensures the entire current chart path is meaningful, even for an empty future family.

`chartPath_preserves_finite_constraints` derives one such ε and proves that any actual C2 coordinate perturbation g, on an open V⊆B with c=e∘δ on V and ‖g-c‖<ε on all V, satisfies:

1. `coordinateSegment c g (t,z) ∈ e.target` for all z∈V and t∈I;
2. `MapsTo (fun z => chartPath e δ c g V (t,z)) (A i) (O i)` for every i and every t;
3. `MapsTo (chartPaste e δ g V) (A i) (O i)` for every i.

`preserve_future_chart_sources` in `FiniteChartRangeConsumers` specializes O_i to the ACTUAL `(future i).source` of arbitrary future partial diffeomorphisms, using their proved `open_source`. Thus C2's finite induction can keep all next-chart domains valid, rather than assuming their preservation.

## Genuine compact/finite proof

For one compact constraint C⊆δ⁻¹(e.source), use the actual open set
`T = e.target ∩ e.symm ⁻¹' O`. It is open because e.symm is continuous on its open target. The compact image `(e∘δ) '' C` is contained in T by the actual inverse law and original MapsTo δ C O. Metric `exists_cthickening_subset_open` supplies a genuine positive uniform coordinate margin. No metric or global chart is imposed on X.

For the finite family use C=A_i∩B. Each is compact, even though A_i need not lie entirely in the current source. A finite induction takes successive minima with the whole-B margin. Positivity is proved and the empty-family base retains that whole-B margin; no Nonempty-index, Nonempty-A_i or Nonempty-B assumption is added. Overlapping A_i impose compatible original open constraints and all survive the chosen common minimum.

At z∈V, the actual imported C2 `segment_norm_bound` bounds the entire coordinate segment by ‖g(z)-c(z)‖. The new margin puts its inverse chart value in every relevant O_i. At z∉V the literal chartPath definition is δ(z). Actual paste preservation follows from the imported `chartPath_endpoints` theorem at t=1, not from a postulated preservation predicate.

## Reuse and scope

C2's existing `ChartCoordinateExtension.exists_chart_margin` requires a globally continuous coordinate extension c. Under the specified raw data, e∘δ is continuous only on B/current source, so it cannot simply be passed as that c. The new single-compact theorem is the needed inverse-open/ContinuousOn extension of the same compact-image and metric-thickening argument. It reuses C2's actual partial charts, chartPath, chartPaste, coordinateSegment, segment bound and endpoint theorem without redoing any smoothing, immersion or coordinate extension construction. `SUPPLIER_REUSE.json` records the exact direct source/object hashes, observed read-only; dependencies were not rebuilt.

No global Boundaryless-X assumption is used; X retains C2's true four-dimensional half-space model. The pointwise preservation theorem needs no extra smoothness/continuity hypotheses on c,g beyond the stated norm bound: C2's existing replacement theorems separately supply continuity, relative germs and smoothness when used in the induction. This packet does not replace those requirements or prove the full manifold-valued relative immersion theorem.

## Actual verification and remaining work

The raw Target compiled before Main and remains unchanged. Exact raw consumers and an independently expanded literal requested margin compile. Actual `#print axioms` for all exported consumers is exactly `propext`, `Classical.choice`, `Quot.sound`. The executed gate covers every owned target/proof/consumer declaration by module provenance and rejects new axioms, unsafe, partial or implementedBy declarations. Initial failed elaboration/source snapshot is preserved; it concerned partial-map coercions and substitution under coordinateSegment, not a changed mathematical contract.

`FINAL_VERIFICATION.json` lists current receipts and source/object hashes; `READY_FOR_COMMIT.json` lists exact owned files. The genuine next consumer is C2's finite smoothing/immersion induction with all future source constraints retained. Global immersion, actual Whitney disks, DET, geometric cancellation and the complete Freedman theorem remain outside this packet.

No Git, model spawning, foreign write, dependency rebuild or account/provider change was performed. Root owns commit and integration; independent semantic acceptance is pending root.
