# Strict radii for the SAME actual realized cut

**Author-compiled PASS: ALL15, official Lean 4.35.0.** Four proof modules, four internal/generated declarations, zero private declarations; all owned declarations use only `propext`, `Classical.choice`, and `Quot.sound`. Exact frozen types and expanded original input consumer pass. The declaration-free audit has zero warnings. The five accepted builds have 13 style/unused-variable warning diagnostics in total. One failed core elaboration attempt is preserved with its original source snapshot and log.

## The missing exported fact

The original sealed `ActualRealizedPlumbingCut.actualRealizedCutTarget` at author `3e2a1d50e3ae9ad38d8df491de16931bdf849dd9` does **not** export `r/2<a`. Its actual confinement supplier, C1 `OriginalCutConfinement.lean:85`, chooses `a=G.delta/2`, obtains a positive operator bound `M`, and sets

```text
r = min ((min rmax G.rho)/2) (a/(2*M)).
```

The operator-bound implementation constructs `M=1+Σ(nonnegative operator norms)`, but its public theorem only exports `0<M` and the bounds. Neither the final cut target nor the realized-cut target exports the radius inequality. It must not be inferred from confinement: when `P.representatives` is empty, that condition is a vacuous universal statement.

No sealed target or source was modified. This new scope adds an explicit producer-level strengthening.

## Actual proved producer

Namespace `Poincare4D.ActualCutRadiusStrictBridge`:

* `strict_confinement_at_radius`: for **any supplied genuine** `a` and `ha : CutRadius G a`, produces `r>0`, `r<min rmax G.rho`, `r/2<a`, and actual `Confined G a r`.
* `strictCutAtRadiusTarget_holds`: the full SAME-`G` realized cut for that prescribed `a`, including the strict radius, both closed port embeddings, both pairwise port-disjointness families, and `Nonempty (RealizedCut G a r ha)`.
* `strictRealizedCutTarget_holds`: the original existential `a,r` shape, with `r/2<a` added, by choosing `a=G.delta/2`.
* `expanded_original_strict_cut_consumer`: starts from the original smooth `d`, compact contractible `S`, actual rank/interiority, isolated double-point packet, and interior centers. It constructs `G` once internally and retains it through the actual realized cut; no desired radius/embedding/normalization assumption.
* `empty_representatives_still_strict`: an explicit consumer with `[IsEmpty P.representatives]` retains a positive strict radius and the actual SAME-`H` realization.

For a fixed `a`, the new numeric choice is

```text
cap = min rmax G.rho,
r = min (cap/2) (min (a/2) (a/(2*M))).
```

The extra `a/2` factor directly proves `r/2<a`, independently of the number of representatives. The old quantitative bound proves confinement. There is no nonempty representative assumption and no case that infers a numerical inequality from a vacuous condition.

For the actual embedding, the proof first obtains the SAME `G.H` collision radius `R`, then applies the fixed-`a` radius construction with `min rmax R`. On the resulting compact original `S × closedBall 0 (r/2)`, it reuses the original kernel characterization and cut maps. It produces the original `RealizedCut` output record, preserving its literal outside/local generator, full original frontier, and zero-section equations. The compact radius is `r/2`, not `r`.

This is useful after finite source-germ work: choose an arbitrarily smaller source radius `a` satisfying `CutRadius G a`, then obtain a compatible normal radius and actual realization without selecting another packet or silently changing a fixed existing image.

## Direct use by the radial/local quotient consumers

Import `StrictCutCore` (or `StrictCutConsumers`) and call:

```lean
strictCutAtRadiusTarget_holds X d S hS P G a ha rmax hrmax
```

The output is, literally:

```text
∃ r, 0<r ∧ r<min rmax G.rho ∧ r/2<a ∧
  actual confinement ∧ both port closed embeddings ∧
  both disjointness families ∧ Nonempty (RealizedCut G a r ha).
```

Set `b=r/2`; positivity follows from `0<r`, and `b<a` is now an actual exported proof. Root's one-plane radial producer may consume these facts to map the two radii to `1/8` and `1/4`. CLI1's local signed quotient may consume the same `G,a,r,ha`, together with its separately proved canonical signed transition. This scope does not assume or prove that transition or radial map.

## Evidence and limits

`StrictCutTarget-001` and `StrictCutRawTarget-001` were compiled and recorded in `TARGET_FREEZE.json` before core source was written. Their final bytes are unchanged. Accepted main receipts: `StrictCutCore-002`, `StrictCutConsumers-001`, `StrictCutAudit-001`. The audit checks all 15 owned declarations, including all four internal/generated declarations, and five proof/consumer equalities against the three exact target definitions. `StrictCutCore-001` failed only at a frontier `change` elaboration; the correction used the already proved exact frontier equality and `congrArg`, with no contract change.

Seven selected upstream source/object/receipt/log bindings were checked against the **first** object resolved by the reused successful environment; see `environment/supplier-bindings.json`. The source hashes, successful proof objects, logs, target freeze, and full accepted/failed attempt inventory are in `SOURCE_PINS.json` and `VERIFICATION.json`. No dependency bank was rebuilt or fully rehashed. Each compiler invocation had a 240-second timeout; accepted post-exit Darwin RSS measurements were below 5 GiB. There was no live RSS enforcement claim.

This packet only closes the missing strict-radius export and fixed-source-radius realization producer. It does not close full marked standard plumbing, corrected attaching framing, Whitney obstruction vanishing, DET, Casson standardness/shrinking, or actual cancellation. Independent semantic review and original full Freedman expert semantics are **NOT_REVIEWED**. The full theorem remains **INCOMPLETE**.
