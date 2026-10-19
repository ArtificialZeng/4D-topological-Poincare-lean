# Global S2 consumer map — 2026-10-19

Scope: bounded source-level dependency mapping after the actual finite ordered low-index comparison, not an additional proof or a complete-library audit. The DS027 contract/source identity question was already resolved by `9fc90c9f`; it is deliberately not repeated. The active whole-top-cell formal consumer remains with its current author.

## Current actual producers

* `research/git_codex/finite_ordered_cell_comparison/FiniteOrderedRepresentatives.lean`, proof `1fc64736`, `LashofFiniteOrderedCellComparison.exists_original_low_index_representatives`: for the actual manifold carrier of the sorted original relative faces, supplies point-parameter regular/formal representatives and preserves the whole prescribed old formal interval homotopy. The newly attached faces have cardinality at most four. This does not attach the remaining five-vertex faces and is not yet a global realization.
* `research/git_codex/initial_carrier_representatives/InitialCarrierRepresentatives.lean`, proof `6a209cde`, `exists_initial_carrier_neighborhood`: supplies one common actual open neighborhood of the original closed carrier, allowing reinterpretation on any intermediate carrier while retaining the actual old representatives and endpoint germs.
* DS055 `2133b71a`: buffered selection supplies the actual finite complexes, sorted relative faces, whole-cell chart containment, initial-carrier containment in the prescribed open neighborhood, and avoidance of the protected closed carrier. It is selection geometry, not an infinite-stage realization.
* The original DS025–027 shell and formal homotopy producers are available. Their precise whole-cell formal consumer is being assembled separately; no duplicate shell or top-cell proof is proposed here.

## Original formal seed is available

`stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/FormalImmersionSeed.lean` proves `PunctureSmoothing.nonempty_actual_puncture_formal_immersion`, producing an actual global `Microbundle.BundleMapRepresentative` from the puncture tangent microbundle into the Euclidean tangent microbundle over any continuous base map. `FormalImmersionReverse.lean` provides `GermEquiv.fromPullbackRepresentative` and `nonempty_bundleMap_iff_pullbackGermEquiv`.

Thus the original formal premise is not merely unrelated pointwise local data. Its conversion into a point-parameter `LashofFormalSpatialGerms.FormalRepresentative` on the spatial domain `⊤` is a source-tag/parameter adapter. The directly inspected `PullbackBundleMaps` and `RebaseRepresentative` APIs provide the relevant pullback and commuting-base operations; no already-named complete adapter was located in this bounded inspection. This is an adapter obligation, not a further smoothing theorem and not permission to assume a global regular map.

## Already-proved genuine globalization consumer

`research/git_codex/partial_stage_globalization/PartialStageGlobalization.lean`, namespace `LashofSpatialPasting`:

```lean
exists_partial_limit_of_locally_finite_changes
  (V : ℕ → TopologicalSpace.Opens M)
  (f : ∀ n, RegularFamily P (V n) Q)
  (T : ℕ → Set M) (hT : LocallyFinite T)
  (hdom : ∀ n x, x ∉ T n → x ∈ V n → x ∈ V (n+1))
  (hstep : ∀ n p x (hx : x ∈ V n) (hy : x ∈ V (n+1)),
    x ∉ T n → (f (n+1)).eval (p, ⟨x,hy⟩) =
      (f n).eval (p, ⟨x,hx⟩))
  (hcover : ∀ x N, ∃ n, N ≤ n ∧ x ∈ V n)
```

The conclusion is an actual `F : RegularFamily P M Q`, locally equal to every sufficiently late partial stage on one common spatial neighborhood, uniformly in parameters. `exists_partial_limit_of_protected_exhaustion` instead accepts a monotone covering protected exhaustion `K`, with `K n ⊆ V n`, and retains the same actual change-support hypotheses. The underlying `LocallyStationaryRegularLimit.exists_of_locally_stationary` can also be consumed directly if an actual stage construction proves local stationarity by a different route.

These results should be reused, not reproved. They do not manufacture the partial stages, their compatible values, their domain persistence, or their eventual coverage.

The similarly named `ordered_protected_globalization/OrderedProtectedGlobalization.lean` theorems explicitly take a **global** `f : RegularFamily (Cube k) M Q`. Their own report identifies this limitation. That regular-front extension cannot supply absolute S2 by assuming its front; a slice already gives the sought immersion. Its reusable mechanics must be separated from that input.

## Original holes: exact existing consumer and the finite bridge

`research/git_codex/original_puncture_whole_holes/OriginalPunctureWholeHoles.lean`, proof `2da3633f`, `exists_original_puncture_whole_holes_pushoff`, works in the actual puncture `P = ({p}ᶜ : Set M)` with its original subtype topology. For a family `c : ι → OpenPartialHomeomorph Euclidean4 P`, it requires exactly:

1. every closed radius-two source ball is inside the corresponding chart source;
2. the images of those doubled balls are pairwise disjoint;
3. those doubled-ball images form a locally finite family.

It constructs a continuous isotopy from the identity through open embeddings whose endpoint range avoids the union of the **same original** closed unit-ball images. Countability, end normalization and the original-hole conjugation are already included; no new generic push-off theorem is needed.

Prepared DS056 contract: `integration/coord/dispatch/deepseek-original-topcell-hole-family/BRIEF.md`, named target `exists_original_topcell_hole_family`. It normalizes the original DS025/26 chart and original radius `ρ` by precomposition, without changing the hole. It proves the original-hole set equalities, doubled-carrier chart containment, compactness, pairwise disjointness and local finiteness for one finite actual top-face selection. The whole-cell disjointness input is genuinely available as `disjoint_derivedNeighborhoodCell_space` in the reference `Topology/PiecewiseLinear/DerivedNeighborhoodCells.lean:245`; equal cardinality and distinctness rule out comparability. The prepared official Lean 4.35 type smoke passed (exit 0, no warnings; receipt in that packet). This is not yet the all-stage family.

## First real unclosed producer

After the active whole-cell formal consumer, the next substantive producer is an **actual finite perforated extension** on the selected original cells, retaining the old regular representative on a protected open neighborhood and preserving the prescribed whole formal homotopy. Its new holes must be precisely the charts/radii chosen by the shell construction. The finite comparison, buffered selection, top-cell formal consumer and DS056 provide inputs, but their joint existence with compatible representatives is not obtained by a generic wrapper.

The subsequent countable construction on the actual puncture must additionally produce:

* chartwise stages and protected neighborhoods, with actual representative agreement;
* newly chosen doubled hole carriers disjoint from all earlier doubled hole carriers, and a locally finite all-stage carrier family;
* partial domains covering every point of the perforated puncture arbitrarily late;
* actual persistent domains and values outside locally finite change supports, or an equivalent direct local-stationarity certificate.

DS056 settles within-batch separation only. DS055 protects the supplied closed carrier `D`; if `D` is an already regular compact core with old holes removed, avoiding `D` does **not** imply avoiding those old holes. The next stage selection must place its actual new selection region outside the previous doubled-hole carriers and inside a controlled exhaustion band, with the openness/compactness and chart hypotheses needed by selection proved on that region. It must then supply the protected-exhaustion partial-limit invariants even when representative domains shrink while retaining only a neighborhood of `D`. These conditions are not outputs of DS055 alone. A countable list of centers is insufficient for the all-stage separation/local-finiteness conditions. Agreement near an old closed carrier at each individual step also does not by itself give one neighborhood surviving infinitely many steps. The available partial-limit theorem makes the needed invariant precise.

On obtaining an actual local homeomorphism on the perforated open source, compose it with the already-produced endpoint open embedding avoiding those very same holes. This gives the desired map on all of `P`; endpoint surjectivity or an ambient homeomorphism is unnecessary.

## Final boundary

`stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean` defines `PunctureSmoothing.ActualPunctureOpenImmersionInput`. Its formal premise is a global tangent germ equivalence over a continuous `f`; its conclusion is `∃ g : P → Euclidean4, IsLocalHomeomorph g`. The existing `exists_actual_puncture_smoothing_of_open_immersion` then consumes that realization. It does not require the realized map to keep the original base map `f`.

This report closes no new theorem. It identifies available consumers and the remaining actual stage-geometry obligations, without claiming that S2 or the Freedman theorem has been completed. No full-library search, rebuild or independent mathematical acceptance of the active top-cell proof was performed.
