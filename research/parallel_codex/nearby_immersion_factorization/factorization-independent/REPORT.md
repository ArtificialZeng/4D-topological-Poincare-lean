# Nearby regular-immersion factorization: independent FINAL PASS

The entire frozen `NearbyRegularImmersion.lean`, its private helper and both public theorem bodies were read independently, together with the exact accepted `CompactLocalHomeomorph` prerequisite and the native local-homeomorphism cancellation APIs used. No mathematical blocker or requested source correction was found. The reviewer is an author of neither source. No author/reference/canonical/frozen file was changed.

| Fresh complete source | SHA256 | All compiled | Public |
| --- | --- | ---: | ---: |
| `CompactLocalHomeomorph.lean` | `3c25a86d565dc1c51a6ca408ba2d29caab2a2348ceba0780a123fe1a68a39fa0` | 3 | 3 |
| `NearbyRegularImmersion.lean` | `f0a40a157af562e8707b9a4566687336e5c13be932f241905c53ddd5113de19d` | 3 | 2 |

Official Lean 4.35.0 independent session **80197 DONE0**: both complete source logs are empty; **all6 compiled declarations/public5**, including the new source's private product-local-homeomorphism helper, use only `Classical.choice`, `Quot.sound`, and `propext`. Defining-module enumeration uses the non-exporting native environment and rejects own axioms, unsafe/partial declarations and `implemented_by`. This is independent verification of the new consumer, not reuse of its author object or author audit as a substitute.

## 1. Actual statement and original spaces

The final theorem `NearbyImmersionFactorization.exists_nearby_regular_factorization` inputs the original Hausdorff spaces `P,M,N`, a local homeomorphism `f:M→N`, `p₀:P`, compact `K⊆M`, jointly continuous `g:P×M→N`, the exact base-slice identity `g(p₀,x)=f(x)`, and actual regularity

```text
IsLocalHomeomorph (fun (p,x) => (p,g(p,x))).
```

It constructs original opens `V⊂P`, `L⊂M`, `p₀∈V`, `K⊆L`, and an actual `h:C(V×L,M)` such that `h(p₀,x)=x` on all of `L`, `f(h(p,x))=g(p,x)` on all of `V×L`, and `(p,x)↦(p,h(p,x))` is an **open embedding into the original `P×M`**. No source topology is changed. `h` need not map `L` into itself: its correct target is `M`.

There is no input inverse branch, lift, immersion of the desired result, global injectivity/properness of `f`, manifold/smooth chart, metric tolerance, or nonempty-`K`/`M` premise. Genuine total-space regularity is deliberately supplied; pointwise immersion of each slice plus joint continuity is not silently treated as that premise. The separate explicit `hg` premise is natural for the continuous intermediate and follows from total regularity in the final theorem; it does not introduce geometric strength beyond regularity.

## 2. The first actual inverse branch

The private helper explicitly products a local chart of `f` with the identity on the other factor, producing a true local homeomorphism. For

```text
J(x,y)=(x,f(y)),
ΔK = {(x,x) | x∈K},
```

`ΔK` is compact and `J` is injective there because its first coordinate retains `x`; `f` can have arbitrarily many global fibres. The accepted compact lemma yields an actual open neighbourhood `U⊃ΔK` on which `J` is an open embedding. Its homeomorphism to its **actual range subtype** supplies the inverse, with no invented global inverse extension or hidden `Nonempty M` assumption.

For the near graph `a(p,x)=(x,g(p,x))`, the source defines the actual open set

```text
W = a⁻¹(range(J|U)) ∩ {(p,x) | (x,x)∈U}.
```

Both conjuncts matter. The first legitimizes every inverse evaluation. The second ensures that the diagonal remains a permitted inverse point throughout the output source neighbourhood, not just on `K`. The exact original base slice gives `{p₀}×K⊂W`. A generalized tube lemma produces one rectangular neighbourhood `V×L⊂W`, not merely pointwise radii.

`h` is the second coordinate of that actual inverse at `a(p,x)`. Joint continuity follows by composition through the range subtype. At `p₀` the inverse is applied to exactly `J(x,x)`, so the homeomorphism inverse identity proves `h(p₀,x)=x` for **every `x∈L`**. Its forward identity proves the factorization through the unchanged original `f` and `g`. The intermediate theorem correctly makes no regularity or isotopy claim from continuity alone.

## 3. Regularity and the second genuine rectangular shrink

On the first output domain put `H(p,x)=(p,h(p,x))` and let `i` be its actual open subtype inclusion into `P×M`. The proof establishes the literal equality

```text
(id×f) ∘ H = G ∘ i,       G(p,x)=(p,g(p,x)).
```

`G` is the actual supplied regular total map. Thus the right side is a local homeomorphism. The native `IsLocalHomeomorph.of_comp` applies to the left side because `id×f` is itself a local homeomorphism and `H` is continuous. This legitimately obtains total-space regularity; no global cancellation of `f` or pointwise-only criterion is used.

The compact base face is `{pbase}×range(K→L)`. Its image under `H` retains the parameter and, by the full normalization, the original source point, so `H` is genuinely injective on that compact set. Applying the accepted compact lemma a **second time** supplies a true open neighbourhood of this whole face on which `H` is an open embedding. A second tube lemma gives a rectangular `A×B` within it.

The images of `A,B` under the original open subtype inclusions are the final opens `V₁⊂P`, `L₁⊂M`; their containment, `p₀` membership and complete `K` coverage are proved. The actual retyping map `j:V₁×L₁→V×L` is continuous and open embedding. The proof verifies every point of `j` lies in the chosen neighbourhood before restricting through it. Composing these genuine open embeddings proves the advertised total open embedding. The restricted **same** `h` keeps the same base-slice identity and factorization.

All three separation assumptions in the final statement are adequate and honest: `M,N` make the first target `M×N` Hausdorff; `P,M` make the second target `P×M` Hausdorff. No domain regularity, second countability, compactness of `P`, properness or global injectivity is assumed. `p₀` guarantees a nonempty parameter neighbourhood. Empty `K` and even empty `M` cause no false nonemptiness claim; for nonempty `K`, `K⊆L₁` gives actual nonempty source coverage.

## 4. Primary consumer and limits

The retained primary Aarhus printed **pp.310–311 were actually viewed** for this review. The theorem closes the compact-neighbourhood **corollary on p.311**: a regular family near a compact source factors through a local isotopy around the reference parameter, with the reference branch inclusion. It does so by an explicit joint graph inverse and compact injectivity shrink, rather than assuming the isotopy or the desired branch.

It does not claim the full p.310 proposition with a globally assigned positive metric tolerance on all of `M`. Nor does it prove the ambient extension required next in the proof of Theorem B, the attaching-side-relative periodization, the lower-index handle induction, global formal-to-actual open-immersion realization, S2, or the original Poincaré theorem. Those limitations do not weaken the actual named compact factorization consumer just proved.

## 5. Independent build/provenance

The exact root prerequisite was freshly rebuilt along with the new target; no accepted peer target object was needed as fallback. The new empty object prefix plus native library paths is the complete `LEAN_PATH`; author `resume-004/fresh/objects`, development, and other research object prefixes are absent. Both targets must load their fresh nonsymlink independent objects and are checked absent from every native prefix.

The recursive source header closure equals the native loader set: **2,561 actual modules including Init**, of which two are fresh and **2,559 native toolchain/package/reference objects** are read-only reuse. There are **22,800 unchanged before/after hashes**, including actual source bytes, library objects/loader sidecars, compiler/configuration controls, exact root prior acceptance, the author verification snapshot, canonical smoothing consumer and primary text/PDF. Old libraries were not freshly rebuilt or credited as new research proofs.

`verification.json`, `runs.json`, `compiled-declarations.json`, `actual-loader.json`, cache provenance and before/after hashes retain the exact independent records. Loader/census stdout is structured inventory, not warnings; both actual whole-source logs are zero bytes. No source change is needed for acceptance.
