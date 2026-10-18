# Compact nearby regular-immersion factorization

`NearbyRegularImmersion.lean` proves the actual compact-neighbourhood corollary of Lashof, Aarhus 1970, pp.310–311. The final whole source and its exact root prerequisite were freshly compiled with official Lean 4.35.0, with zero diagnostics. All six compiled declarations, including the consumer's private helper, passed native `Lean.collectAxioms` with only `propext`, `Classical.choice`, and `Quot.sound`.

## Exact usable theorem

`NearbyImmersionFactorization.exists_nearby_regular_factorization` assumes the original Hausdorff topologies on `P`, `M`, and `N`, an actual point `p₀ : P`, an actual compact set `K ⊆ M`, an actual local homeomorphism `f : M → N`, an actual jointly continuous `g : P × M → N`, base-slice equality `g (p₀,x) = f x`, and genuine regularity:

```lean
IsLocalHomeomorph (fun q : P × M => (q.1, g q))
```

It constructs actual opens `V : TopologicalSpace.Opens P` and `L : TopologicalSpace.Opens M`, with `p₀ ∈ V` and `K ⊆ L`, and an actual continuous map `h : C(V × L, M)` satisfying

```text
h(p₀,x) = x                  for every x in L,
f(h(p,x)) = g(p,x)           for every (p,x) in V × L,
(p,x) ↦ (p,h(p,x))           is an open embedding into P × M.
```

No lift, inverse neighbourhood, injectivity certificate for `f` on `K`, global injectivity/properness, metric, manifold chart, modified source topology, or nonemptiness of `M` or `K` is an input. The factorization and normalization hold on the full actual open `L`, not just on `K`.

The weaker, used intermediate `NearbyImmersionFactorization.exists_continuous_factorization_near_compact` constructs the continuous normalized branch from joint continuity alone; it makes no local-homeomorphism or isotopy claim about that branch without regularity. The final proof uses the supplied local-homeomorphism property of the total map. It never identifies pointwise local homeomorphisms plus joint continuity with regularity.

## Actual construction

The exact root `CompactLocalHomeomorph.lean` is imported unchanged, SHA256 `3c25a86d565dc1c51a6ca408ba2d29caab2a2348ceba0780a123fe1a68a39fa0`. Its independent review is PASS and is pinned by hash in the fresh source freeze. Its mathematical statements were read; this worker did not duplicate or edit its proof.

1. The genuine map `J(x,y)=(x,f y)` is a local homeomorphism and injective on the compact diagonal image of `K` because of its first coordinate. The root lemma supplies an actual open `U` containing that diagonal on which `J` is an open embedding.
2. Its homeomorphism to its actual range supplies the inverse branch. Using a range subtype avoids any hidden nonemptiness requirement. The generalized tube lemma applied to the actual open neargraph domain gives one rectangular open `V × L`, also ensuring `(x,x) ∈ U` throughout `L`. This yields joint continuity, factorization, and literal inclusion normalization.
3. For the total branch `H`, the identity `(id × f) ∘ H = G ∘ inclusion` and `IsLocalHomeomorph.of_comp` derive local-homeomorphism regularity from the actual total `G`.
4. Normalization makes `H` injective on `{p₀} × K` in its actual domain. The root compact lemma and a second generalized tube lemma produce a smaller rectangular neighbourhood. Open subtype inclusions transport that actual restriction back to opens of the original `P` and `M`, yielding the stated total open embedding.

The three consumer declarations are two public theorems and one private product-local-homeomorphism helper. Every helper is used by this one coherent consumer.

## Clear Lean consumer

For a genuine regular parameter family near a compact handle/source piece, use:

```lean
obtain ⟨V, hp₀, L, hKL, h, h₀, hfactor, hopen⟩ :=
  NearbyImmersionFactorization.exists_nearby_regular_factorization
    hf p₀ hK g hg hg₀ hreg
```

This supplies the actual neighbourhood isotopy used to convert nearby regular-immersion extension into an isotopy extension problem in Lashof's proof of Theorem B. The original base immersion remains the same `f`.

The canonical `OpenImmersionConsumer.lean` was read at its exact current bytes. Its `ActualPunctureOpenImmersionInput` still asks for realization of a formal germ by a whole-source local homeomorphism on the original puncture topology. The present compact factorization is a substantive intermediate for that Lees/S2 proof. It does not discharge that realization input, the full metric-tolerance proposition on all of `M`, Theorem B, the spatially relative E–K extension, or the original topological four-dimensional Poincare theorem.

## Native verification and prior coverage

- New source: `NearbyRegularImmersion.lean`, SHA256 `f0a40a157af562e8707b9a4566687336e5c13be932f241905c53ddd5113de19d`.
- Fresh complete sources: exactly two, the root prerequisite and this consumer. Both output objects are regular files in `resume-004/fresh/objects`; neither development nor independent-review target objects are fallback imports.
- Compiled census: prerequisite 3 public declarations; consumer 2 public declarations and 1 private helper. All 6 are std3; unsafe/partial declarations, new axioms, and `implemented_by` are rejected.
- Actual source/header/loader closure: 2,561 modules. Exactly 2,559 previously built native toolchain/package/reference-cache modules were reused read-only, with explicit selected/resolved paths. They were not freshly rebuilt by this gate.
- Exactly 22,798 source, toolchain, configuration, evidence, and native object/sidecar hashes were locked before the two-source build and unchanged afterward. The original primary PDF/text and consumer review/canonical consumer are included among the locked controls.
- No canonical promotion or full project Lake build was performed in this author task. This is author verification of the new consumer, with an independently reviewed root prerequisite. Root retains independent review, acceptance, and canonical integration.

`verification-004.json`, `resume-004/fresh/verification.json`, `compiled-declarations.json`, `actual-loader.json`, `cache-reuse.json`, and the before/after hash snapshots contain the exact machine-readable evidence. Failed and final development logs, the complete fresh source logs, and the native audit log are retained. `resume-004/primary/aarhus-p311.png` was rendered from the primary PDF and inspected alongside the existing p.310 image; both printed labels were verified.

The fresh runner deliberately starts from an empty `objects` directory. Reproduction should use a new evidence directory with the same frozen sources and runner, rather than overwrite this completed evidence. No prior worker sources/evidence, root lemma, canonical source, vendor source, configuration, toolchain, or other worker directory was modified. No agents or external messages were used. Model: `gpt-6.1-sol`, reasoning effort `max`.
