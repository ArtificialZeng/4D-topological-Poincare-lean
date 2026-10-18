# Proper-line completion diagnosis: a scoring correction, not a new proof

2026-10-19. Scope: bounded reading of the exact original-input proper/PHE/W/end terminals, their existing independent receipts, and the current allocation records. No old library was recompiled or re-audited; no theorem/source/Git/task state outside this new scope was changed. No new Lean wrapper is added.

**Disposition: the pure topological proper-homotopy / actual five-dimensional capped cobordism / SC–SCI and native-end-control package is already closed for its stated original inputs. The old “90%” reserves the last 10% for smoothing and the final product, which are separately counted in the smoothing and Morse/HC/product work packages. Relabeling this narrowly defined row 100% is a bookkeeping correction, not mathematical progress and not a claim that W is already a product.**

## 1. The original input is unchanged

The actual terminals use exactly

```lean
{M : Type u} [TopologicalSpace M] [T2Space M]
[ChartedSpace Poincare4D.Euclidean4 M]
(h : M ≃ₕ Poincare4D.Sphere4) (p : M)
```

and the original puncture `P := ({p}ᶜ : Set M)` with its original subtype topology. They do not assume a homeomorphism `P ≃ₜ ℝ⁴`, a desired W, a proper equivalence certificate, compatible smoothing, or a product theorem. Compactness, contractibility of this puncture and the relevant end properties are derived from the original h,p. In particular, `U ≃ₜ ℝ⁴` is a constructed proper open cap inside P, not a proof that P itself is Euclidean.

Canonical source prefix below:
`/Users/zeng/Lean4D-worktrees/codex/stable435/formal/Poincare4D/Freedman/Proper/`.

## 2. Already compiled, original-input terminal obligations

| Actual theorem/source | Exact achieved output | Residual premise |
|---|---|---|
| `Poincare4D.ProperRecognition.exists_proper_homotopy_equivalence_puncture`, `ActualProperEquivalence.lean:25` | Produces actual continuous `F : P→ℝ⁴`, `G : ℝ⁴→P`; both are proper; actual inverse homotopies `GF~idP`, `FG~idℝ⁴` are proper maps on the **whole closed time cylinders**. | Only original h,p and listed topological-manifold hypotheses; no recognition/product. |
| `Poincare4D.ProperCobordism.exists_actual_proper_capped_cobordism`, `ActualProperCobordism.lean:40` | Produces nonempty open U in P as the interior of an actual closed embedded disk, an actual partial chart to the unit cap, and the literal `W=CappedCylinder U`. Both original inclusions `bottom : P→W`, `top : U→W` have actual proper inverses and both full inverse homotopies proper. | Only original h,p; no supplied U or W. |
| `Poincare4D.ActualProductConsumer.exists_actual_W_package`, `ActualWPackage.lean:41` | The **same** U/W, `U ≃ₜ ℝ⁴`, `ContractibleSpace W`, `SimplyConnectedSpace W`, `SimplyConnectedAtInfinity W`, both proper end equivalences, and the actual original closed-disk witness. | Only original h,p; no smoothness/product. |
| `Poincare4D.CappedBoundary.cappedChartedSpace`, `.boundary_eq_ends`, `.disjoint_ends`, `.side_boundary_empty`, `.four_dimensional_model_finrank`, `CappedBoundary.lean` | Actual original capped subspace has its inherited five-dimensional half-space atlas; its native boundary is precisely the two entire end ranges, with no extra side boundary; model real dimension is five. | Open U and original puncture atlas; smooth `IsManifold` is separately conditional on a smooth P atlas. |
| `Poincare4D.ActualProductConsumer.capped_homeomorph_boundary`, `.capped_homeomorph_end_permutation`, `.endRespectingProduct_of_unmarked`, `BoundaryEndAdapter.lean` | Any actual **given** unmarked `W ≃ₜ P×I` preserves the native boundary; connectedness and boundary surjectivity give the two whole setwise end equations, correcting any swap by interval reflection. | A product homeomorphism is still a premise. On the original package P/U connectedness is already available; a separate end-marking certificate is not missing. |

The identity of the underlying capped space is not abstract: `ProperCobordism.capped_eq_union` gives
`W = (P×[0,1)) ∪ (U×{1})` as the actual subset of P×I.

The SCI input has genuine compact-set/loop quantifiers: `EndNeighborhoods.lean:117` defines `SimplyConnectedAtInfinity`; `.simplyConnectedAtInfinity_compl_singleton_of_homotopyEquiv_sphere4` at line159 supplies it on the original P. `ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination` transports it to the same W using compact preimages under **whole** proper homotopies, rather than an assumed end label or only time-slice properness.

## 3. Existing receipts actually read, without rerunning their gates

All receipts are under the original read-only project mirror:
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/`.

| Existing independent receipt | Recorded result, official Lean 4.35.0 | Explicit scope boundary |
|---|---|---|
| `proper_equivalence_peer_review/evidence/verification.json`, 2026-10-17 10:32:37Z | `pass=true`; six fresh sources, 39 public declarations; full original puncture PHE and both whole-cylinder proper homotopies recorded true. | `recognition_or_poincare_proved=false`; reused prior library objects were not rebuilt. |
| `actual_proper_cobordism_peer_review/evidence/verification.json`, 10:55:18Z | `pass=true`; four fresh sources, 19 public declarations; original h,p only, actual cap and both proper end inverses/full homotopies recorded true. | No smoothing, product or unconditional original endpoint proved. |
| `actual_product_consumer_peer_review/evidence/verification.json`, 11:14:17Z | `pass=true`; two fresh sources, six public declarations; same W contractibility/SC/SCI derived from h,p. | Its earlier conditional endpoint still required explicit smoothing and end-respecting product. |
| `actual_bare_product_peer_review/evidence/verification.json`, 11:21:46Z | `pass=true`; two fresh sources, four public declarations plus two private helpers; actual native boundary preservation/whole-end permutation/reflection recorded true. | Only the **conditional** original endpoint is closed; smoothing/product themselves recorded false. |

`receipt-links.json` records the exact receipt and canonical-source hashes checked in this bounded task. For the five relevant terminal files (`ActualProperEquivalence`, `ActualProperCobordism`, `ActualWPackage`, `BoundaryEndAdapter`, `ActualBareProductConsumer`):

- the retained historical source SHA still equals its existing independent receipt;
- each canonical body is byte-identical after removing import lines to its reviewed historical body.

This is a narrow source/receipt linkage, not a new canonical compile, repeated all-owned census, or fresh acceptance claim. The original canonical integration evidence remains inherited. The 2026-10-18 baseline commit `611ef5cffea2c42b666ac9d690cf3b0d47e70126` preserves these canonical files; no separate current proper/Morse branch ref was found. Current task-state records inspected did not expose an uncompleted pure PHE/W/end-control target. The independent same-W Morse/HC work is not claimed or touched here.

## 4. The two genuine remaining original endpoint inputs

`Poincare4D.ActualProductConsumer.poincare_of_actual_smoothing_and_bare_proper_product` in `ActualBareProductConsumer.lean:22` is an explicitly **conditional** theorem. Its two supplied inputs remain:

1. `smoothing`: there exists a `ChartedSpace Euclidean4 P` on the same original topology making `IsManifold (𝓘(ℝ,Euclidean4)) ∞ P` true. Existence is not proved by the proper package. Given it, the actual U and literal W inherit the compatible smooth structures; this transport is already implemented.
2. `product`: under that compatible atlas and its stated smoothness, second-countability, SC/SCI, actual proper end-equivalence, native two-end boundary, empty side-boundary and dimension-five hypotheses, produce **an actual** `Nonempty (CappedCylinder U ≃ₜ P × unitInterval)`.

The source really accepts a `product` function providing that homeomorphism; it does not derive it by renaming the end equivalences. `BoundaryEndAdapter` removes only the extra end-marking assumption **after** a product is supplied. Homotopy equivalence, contractibility, SC/SCI, properness and a two-ended native boundary do not become a homeomorphism/product merely by collecting them into another structure.

The final source derives the actual cap-to-base Euclidean identification and original `M ≃ₜ Sphere4` only after both inputs. Therefore no unconditional product, original puncture Euclidean recognition, full smooth proper h-cobordism theorem, S2, or original Poincare theorem is claimed in this correction.

## 5. Why the “remaining 10%” is double-counted, and action

The exact earlier tables were located in integration:

- `docs/PROGRESS_20261019_0015.md:8`: the proper row is 90%, with “与光滑/最终乘积的整体消费仍待补” as the tail;
- `docs/PROGRESS_20261019_0035.md:10`: the proper row is 90%, with “光滑及最终乘积的完整消费仍待补”.

Those same tables separately reserve smoothing S and Morse/proper-handle-cancellation/product work. The actual final **conditional consumption** is already compiled; the missing pieces are the two mathematical inputs above. Leaving an additional unexplained 10% in the pure proper row repeats them.

Recommended precise label:

> **proper同伦 / 同一实际topological W / SC–SCI / native边界与端匹配适配：限定范围100%（已证）；compatible smoothing与实际W product分别仍开放，不在本行重复计分。**

If the old fixed row weight is retained at 10%, its displayed contribution changes from9 to10 bookkeeping points. That **must not** be presented as one new point of mathematical progress, a newly solved theorem, a newly completed smooth h-cobordism, or an improved probability of finishing the whole project. The definition of the row is being corrected. If instead the row is intended to include actual W-product existence, it cannot honestly be set to100%, and the product must not also be counted in the separate Morse/HC row.

No genuinely unproved terminal **within this narrowed pure proper scope** was found. Accordingly no new Lean theorem was manufactured. A productive new proof allocation belongs to one of the actual remaining S2/formal-realization or same-W Morse/HC/product obligations; those are already independently owned and were explicitly excluded from this task. Root should decide any later disjoint substantive assignment rather than dispatching another PHE/W package wrapper.
