# CompactLocalHomeomorph: independent FINAL PASS

The complete 58-line frozen source and all three proof bodies were read independently. No mathematical blocker, missing separation assumption, or source correction was found. The reviewer is not the author; no author, reference, canonical, or frozen file was modified.

Source SHA256: `3c25a86d565dc1c51a6ca408ba2d29caab2a2348ceba0780a123fe1a68a39fa0`.

## The three actual claims

1. **`IsLocallyInjective.isOpen_eq_imp_eq`.** For continuous, locally injective `f:X→Y` with Hausdorff target, the set
   `{(x,z) | f x=f z → x=z}` is open. At a point with equal images its membership forces equality of the original points; a single actual local injectivity neighbourhood `U` gives the product neighbourhood `U×U`. At unequal images, continuity and target Hausdorffness give the open complement of the equal-image set. The proof correctly treats the implication as membership, rather than declaring the whole equal-image relation open. No Hausdorff or regularity assumption on `X` is needed.
2. **`IsLocallyInjective.exists_open_injOn_of_isCompact`.** If additionally `K` is compact and `f` is injective on `K`, then `K×K` lies in the preceding open relation. The native `generalized_tube_lemma` gives open `U,V` containing `K` with `U×V` in that relation. The actual single neighbourhood is `U∩V`, so every pair of its points has the required equality implication. This is not an invalid union of pointwise injectivity neighbourhoods. The tube lemma used here requires compactness but no closedness or separation of `K` or `X`.
3. **`IsLocalHomeomorph.exists_open_isOpenEmbedding_of_isCompact`.** A local homeomorphism supplies continuity, local injectivity, and an open map. On the actual open injectivity neighbourhood, its domain restriction is continuous and injective; the open subtype inclusion composed with the original open map makes it an open map. The native continuous+injective+open criterion then yields an actual `IsOpenEmbedding`, including its original subspace topology. Global injectivity, global properness, a metric, smoothness, domain regularity and a supplied inverse branch are not inputs.

For `K=∅`, an empty neighbourhood is permitted and the statement is correct. For nonempty `K`, the explicit containment makes the neighbourhood nonempty. A local homeomorphism need not be globally injective; the second theorem only assumes injectivity on the named compact set. Target Hausdorffness is used exactly in the first theorem's unequal-image case and remains explicit throughout.

## Fit to the assigned actual factorization

For the actual Hausdorff manifolds `M,Q` and an actual local homeomorphism `f:M→Q`, take

```text
J : M×M → M×Q,       J(x,y)=(x,f(y)),
ΔK = {(x,x) | x∈K}.
```

`J` is the product of the identity with `f`, hence is a local homeomorphism. `ΔK` is compact as the continuous diagonal image of compact `K`. `J` is injective on `ΔK` solely because its first coordinate retains `x`, irrespective of global fibres of `f`. The target `M×Q` is Hausdorff from the actual `M,Q`; the generic theorem does not silently create this hypothesis. The terminal therefore supplies one actual open neighbourhood `W` of `ΔK` on which `J` is an open embedding. Its inverse is legitimate on the actual open image `J''W`.

This is the precise compact inverse-branch step in Lashof's Aarhus pp.310–311. To complete the nearby-family factorization, the consumer must still place `(x,g_p(x))` in that actual open image on a common parameter/spatial neighbourhood, evaluate its inverse, and prove the resulting map is a regular local-homeomorphism family. Compactness can be applied to that actual open graph condition; it is not assumed by the present lemma. Nothing here supplies a desired global immersion, a global inverse for `f`, a regular homotopy, or Lees' global theorem.

## Independent verification

Official Lean 4.35.0 session **51444 DONE0** rebuilt the entire source into a new, initially empty `independent/objects` directory. The complete source log is **zero bytes**, with zero warnings/errors. All **3 compiled declarations**, also the full public census, were enumerated by native defining-module ownership and checked with `Lean.collectAxioms`; each uses only `propext`, `Classical.choice`, and `Quot.sound`. Own axioms and unsafe declarations are rejected. There are no omitted private/generated target constants and no research prerequisites.

The independent actual loader resolves the target to its fresh nonsymlink object; author/development target prefixes are absent and every old search prefix is checked not to contain this target. **2,559 actual modules including Init** were loaded: one fresh target and **2,558 native package/toolchain modules** reused read-only. Recursive source headers agree with the actual loader set. **22,779 source/cache/loader-sidecar/compiler/config/control hashes** are identical before and after the build. No full rebuild of the old native libraries is claimed.

The root's immutable source SHA and explicit permission to start the independent gate were received while its separate author all-declaration audit was running. This PASS is based on the independent build and census, not that pending receipt. `verification.json`, `runs.json`, `actual-loader.json`, `cache-reuse.json`, source freeze and before/after hash records retain the precise evidence. Loader/census logs contain structured successful stdout; only the actual whole-source log is described as zero-diagnostic.
