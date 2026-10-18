# Independent review of actual relative self-position

**FINAL PASS.** Reviewer: `cell_stretching`, independent of both reviewed author source bodies. No author/canonical/reference/configuration source was changed. No mathematical blocker or required proof repair was found for the stated conclusions.

## Frozen sources and verification

| Source under `research/core_reembedding/` | Public declarations | SHA256 |
|---|---:|---|
| `WhitneySelfPosition.lean` | 12 | `130d9a41a52608e53ca640377b272ccfb3bc32543105606bf3bb230fe24608e6` |
| `FiniteWhitneySelfPosition.lean` | 1 | `05580e851f9c4aa4161a01563a945cc30848f1878cd3863197e7f3574fe15191` |

Both complete final sources were read. The actually consumed preceding Sard, finite regular fibre, immersion stability, compact support and near-diagonal separation proofs were also read. In particular this review does not assume that pointwise choices of generic perturbations assemble to one map.

Independent session **83197 completed with exit 0**. `verify.py` freshly compiled seven frozen prerequisite modules, followed by both complete reviewed source modules, into a new peer overlay. The prerequisite builds include the reviewer's own two separation/finite-`E` bridge modules strictly as **dependencies**, not as an independent review claim. No author's existing object for any of these nine builds is used.

All nine full builds have zero diagnostics. Every one of the **13** explicit public declarations was queried; their transitive axioms are only `propext`, `Classical.choice`, and `Quot.sound`. The actual recursively resolved header closure has **5,322** sources. All **5,360** tracked source/configuration/checker hashes are unchanged; exact two-source freeze agreement holds; forbidden tokens and unresolved imports are empty.

Evidence: `evidence/verification.json`, `reviewed-source-freeze.json`, all nine source logs, `AxiomAudit.lean/.log`, declaration list, environment, fresh-object hashes and before/after source hashes. Other raw prerequisites are recorded cached dependencies, not claimed freshly compiled. Reproduce:

```text
python3 research/whitney_self_position_peer_review/verify.py
```

## Mathematical contract review, including all helpers

### Actual same-map coincidence and swapped pairs

`SelfTransverseOn δ T` asks for bijectivity of the actual derivative of `(z,w) ↦ δ z - δ w` at each coincident pair in `T`. It is not an abstract genericity field attached to an unspecified output. `difference_perturb` establishes the literal formula for **both evaluations of the same perturbed map**:

```text
D(δ - ρ·v)(z,w) = Dδ(z,w) - (ρ(z)-ρ(w))·v.
```

`self_transverse_swap` derives swapped-pair regularity by differentiating `Dδ ∘ swap = -Dδ` and composing with the actual linear coordinate swap. Thus reversed pair regions are not silently discarded or treated as different maps.

### Compact preservation of previously good pairs

`goodPairs δ` is the union of the nonzero coincidence-map locus and its injective-derivative locus. It is actually open because the map and its derivative are continuous. `selfTransverseOn_of_subset_goodPairs` uses equality of the two images to eliminate the first alternative; in the four-dimensional endomorphism case injectivity then implies surjectivity.

`exists_small_preserving_self_transversality` constructs an open subset in perturbation-parameter × pair space from the same nonzero-value / injective-derivative alternatives. `{0} × T` lies in it, and compactness supplies one uniform perturbation bound. At any newly coincident pair the nonzero-value alternative is impossible, so the actual new derivative is injective and hence bijective. This also protects pairs that initially had unequal images; they are not ignored when new intersections are created.

### New separated pair regions are genuinely made transverse

`exists_self_perturbation_on_pair_region` uses a real smooth compactly supported cutoff with value one on the left source neighborhood and zero on the right one. On the entire supplied open pair region the actual same-map difference is a translation `Dδ - v`, including as a germ. A regular value of the already proved equal-dimensional Sard theorem is chosen inside the intersection of four genuine small balls: value error, derivative error, prior-pair stability and immersion stability.

The full derivative error includes `(Dρ).smulRight v`; its uniform norm bound is derived from compact support and smoothness of the actual cutoff, not omitted from the estimate. Immersion is preserved on the working source set, including cutoff transition regions. The result is one smooth map, fixed as a germ outside that cutoff's compact source support.

### Finite induction and construction of cutoffs / finite cover

`exists_self_position_on_finite_regions` retains prior transversality on the actual compact union of the base region and all earlier closed pair regions. The new map stays arbitrarily small in both value and first derivative relative to the **original** input map; error budgets split by halves at each finite induction step. The support is a finite union of actual compact source supports inside the allowed modification region.

`exists_separating_pair_cutoff` constructs its cutoff from `p.1 ∈ W` and `p.1 ≠ p.2`, applying the proved interior cutoff theorem to `{p.1} ⊆ W \ {p.2}`. Its open region is the actual product of a plateau neighborhood and the complement of the cutoff's topological support. Cutoff existence, compact support, separated values, and open neighborhoods are therefore derived rather than supplied by the final consumer.

`exists_self_position_on_compact_pairs` applies those actual cutoffs to all points of a compact distinct pair set whose first coordinate is allowed to move. It chooses smaller closed pair balls inside the open regions; compactness supplies the finite subcover. It invokes the real finite induction, not a separately assumed global perturbation.

### Fully protected pairs are the only initial relative restriction

`exists_relative_self_position_on_compact_pairs` does **not** assume initial self-transversality on all requested pairs. Its only initial derivative requirement concerns coincident pairs with both source points outside `W`, where no allowed perturbation can change the map.

The initially bad set is the actual compact set `T \ goodPairs δ`. Every such pair must have at least one allowed coordinate, by the protected-pair hypothesis. If the second coordinate is the movable one, the source pair is reversed. The open cover uses both a pair ball and its swap-preimage, and each closed region lies in `T ∪ swap '' T`. A finite cover of the bad set is selected. The residual compact base `B = T \ union selected open regions` is proved to lie in the original `goodPairs`, and is protected by the compact-preservation theorem throughout the induction. Finally the direct or swapped region conclusion covers each pair in `T`; no unexamined interval between the finite regions and the protected region remains.

This protected-pair hypothesis is mathematically necessary for a theorem that fixes those germs. It is not the desired final self-transversality conclusion on movable pairs disguised as an input.

## Actual finite-self-intersection consumer

`FiniteWhitneySelfPosition.exists_relative_finite_self_position` first obtains a positive separation radius `r` and derivative tolerance `η` from the **initial actual compact-ball immersion**. It defines the fixed compact pair domain

```text
T = (S × S) ∩ {p | r ≤ dist p.1 p.2},  S = closedBall 0 R.
```

Thus `T` really excludes the diagonal. The constructed relative perturbation has derivative error smaller than `min ε η`. The proved uniform separation theorem consequently forces **all distinct coincident pairs of the final map** into that same fixed `T`; the compact-pair self-transversality result therefore applies to every actual distinct coincidence on the disk, not only to a chosen subset.

It then consumes the proved `exists_finite_exceptionalSet` with that actual final map and full actual derivative condition. The resulting set `E` is constructed from the first projection of the actual ordered self-pair set; its finiteness and the unique-fibre property outside `E` are conclusions. No `E.Finite`, protected endpoint uniqueness, initial self-pair finiteness, or final self-transverse map is supplied as an assumption. The original compact-disk immersion and fully protected coincidence regularity remain explicit genuine inputs. Empty or degenerate source balls introduce no gap.

## Scope and next-consumer caution

These results concern a globally smooth Euclidean-chart map `ℂ → ℂ × ℂ`, immersed on a specified working source set / closed disk. They do not construct an arbitrary Whitney filling in an arbitrary ambient topological four-manifold, smooth an arbitrary four-manifold, yield an ambient isotopy, prove injectivity, exclude triple points, or limit multiplicity to two. Compact support is in the source; no ambient-support theorem is inferred.

The finite endpoint does **not directly carry preservation of transversality against a previously positioned separate family of surface patches**. If it follows `RelativeWhitneyFilling` in a caller, its global C1 smallness can be used with a separately proved compact-pair openness/stability threshold to retain that earlier property. That threshold must actually be selected and consumed; smallness alone is not a previously proved combined endpoint. The author has been notified and agreed to preserve this scope distinction.

Likewise no regular-homotopy conclusion for every intermediate map is asserted by these two endpoints. Their stated map, derivative, relative germ, self-position and finite-exception conclusions are consistent and supported by the complete proofs. No repair suggestion is required for these stated contracts.
