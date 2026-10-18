# Numerable bundle reuse: independent semantic pre-review

Status: **pre-review only; author sources are not frozen and no independent compilation has started**. The fourteen complete port files and their current original/port diffs have been read. Exact current hashes and full diffs are in `pre-review-source-snapshot.json` and `pre-review-diffs/`; they must be regenerated and differences re-read against the final author freeze.

## Main mathematical contract

`Bundle.IsTrivial.of_contractibleSpace` requires a genuine `IsFiberBundle F E`, compatible fibre topologies, `NumerableBundle F E`, and a contractible base. Paracompact Hausdorff bases supply numerability by an actual subordinate partition of unity on the cover of locally trivial sets. The native `FiberBundle` class implies the new Prop-valued `IsFiberBundle`. No result states that a microbundle is already an ordinary fibre bundle.

The main proof chain is substantive: cozero supports and positive partitions give countable locally finite stacked covers; local interval trivializations are glued by actual coordinate changes; `coveringHomotopyLemma_of_prop` builds finite fibre bijections over `t ↦ max(t,fₙ(b))`, preserves inducing topology, and stabilizes on an actual open cover. The locally stable value defines the whole map. Fibrewise bijectivity and inducing topology then give the bundle isomorphism, rather than being input certificates. The transition predicate `P` has an actual composition premise and is verified from each local transition. The unrestricted consumer takes `P=True`; this does **not** preserve an arbitrary linear structure, section, or group action.

The empty-model-fibre case is handled explicitly by empty total spaces. The temporary zero on each nonempty fibre is a choice for inverse formulas, not a supplied vector-bundle structure. Pullback-isomorphism/numerability and the contractible-base conclusion use actual base homotopies and actual total-space topology.

## Complete support files read

`IsFiberBundle`, `ContinuousSection`, `Equiv`, `ContinuousBundleHom`, `ContinuousBundleIso`, `IsContractibleIn`, `OpenPartialHomeomorph`, `RealInduction`, `IsTrivialOn`, `PositivePartition`, `PartitionOfUnity`, `IsCozeroSet`, `NumerableCover`, and `NumerableBundle`.

Particular checks: fibre topology inducing requirement is retained; pullback total-space topology is used; disjoint unions require a neighbourhood separating an entire summand from the others; cozero coimages account for empty fibres; interval endpoint cases in stacking are handled; local finiteness is stronger than mere point finiteness where the construction needs it; topological supports rather than plain supports control the piecewise gluing. The infinite covering-homotopy construction stabilizes locally and does not average homeomorphisms.

## Compatibility diffs

These are **not** advertised as import-only ports. The current diff removes definitions now supplied natively, adapts the explicit subtype-value API, reconstructs coercion-dependent proof steps, and makes the same piecewise source/target fields explicit. `NumerableCover` changes two existential Prop-valued declarations from `def` to `theorem`; no mathematical hypothesis is weakened by that keyword change. Current TFAE indices are adapted to the pinned API. Added union/source/target auxiliary lemmas prove the actual old formulas. Final source/statement comparison and all generated/private declarations still require the frozen fresh gate.

The exact upstream archive/commit is recorded by the author. Upstream headers retain Ben Eltschig attribution and Apache-2 notices. The supplied standalone license text is clearly labelled as standard Apache text copied from pinned Mathlib, not a nonexistent upstream archive file.

## New section normalization bridge

The current `SectionPreservingTrivialization.lean` has been fully read. Given an actual product on an open neighbourhood of the whole section, it defines the continuous section coordinate `s(b)=snd(h(section b))` and the genuine fibrewise translation `(b,v) ↦ (b,v-s(b))` with continuous inverse. The actual normalized product map takes the complete section to `(b,0)`. The inverse open embedding then gives the required `Microbundle.GermEquiv` with a source containing the entire section and a proved projection equation. The empty-base case is valid because the microbundle projection forces its total space to be empty.

The current `ContractibleEuclideanBundle` consumer only asserts ordinary-bundle triviality over a contractible paracompact Hausdorff base, in particular real four-space. This scope is sound. A final microbundle consumer must still retain or prove a genuine ordinary-bundle **representation near the section**; contractibility alone cannot provide it. The final representation consumer has not yet been delivered at this pre-review point.

No mathematical blocker has been found in the currently read source. This is not a final independent PASS and not a proof of Kister–Mazur, rank-four smoothing, Casson standardness or the original four-dimensional theorem.

## Subsequent pre-freeze consumer read

`MicrobundleBundleReduction.lean` has now arrived and its complete two proofs have been read. The generic theorem retains a genuine ordinary `FiberBundle` on a family over the same base and an actual fibre-preserving homeomorphism from the open section neighbourhood into its total space. Its product structure is derived using the covering-homotopy consumer, and its section is then normalized by the proved translation bridge. The actual theorem uses the literal puncture of the original Hausdorff charted homotopy four-sphere: contractibility and second countability come from the accepted canonical producers, its atlas is the existing open-submanifold atlas, and local compactness/metrizability supply paracompactness. It does not assume the puncture Euclidean or globally smooth. The ordinary-bundle neighbourhood representation remains an explicit, substantial Kister-style geometric premise. The complete theorem is therefore a sound conditional reduction, not a proof of that representation or of four-dimensional smoothing.
