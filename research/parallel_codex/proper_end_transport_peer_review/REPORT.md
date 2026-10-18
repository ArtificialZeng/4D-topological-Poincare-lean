# Independent review: proper domination transports SCI

**FINAL PASS.** The complete 104-line source `../proper_end_transport/ProperEndTransport.lean` was mathematically reviewed and independently rebuilt with official Lean 4.35.0. Both public declarations individually use exactly `Classical.choice`, `Quot.sound`, and `propext`. No correction is requested.

Frozen SHA-256: `684c9f8d4a69a5c3f0f0a330d812a1906207ec1ec5a3f80955dec06c5b447593`.

## Contract and scope

The endpoint `Poincare4D.ProperEndTransport.simplyConnectedAtInfinity_of_proper_domination` has continuous maps `f : X → Y` and `g : Y → X`, both proper, an actual homotopy `H : g ∘ f ~ id X` proper **as a whole closed-cylinder map**, and the existing `SimplyConnectedAtInfinity Y` hypothesis. It proves the existing `SimplyConnectedAtInfinity X` definition. No second inverse homotopy is needed for this direction.

The canonical definition in `Poincare4D/EndNeighborhoods.lean` was read: for every compact `K`, there is a larger compact `L` such that every based loop outside `L` contracts while avoiding `K`. This theorem transports exactly that loop-avoidance property. It neither asserts an additional one-endedness conclusion nor constructs the intended cobordism `W` or a recognition theorem.

## Mathematical checks

1. **Moving basepoint.** `map_nullhomotopic_of_homotopy` proves the required unbased-homotopy invariance rather than treating `H.evalAt x` as a constant path. For the source loop it uses the native naturality relation `a.trans c = c.trans b`, where `c` is the basepoint track. Nullity of `a` and precomposition by `c.symm` then give nullity of `b`. The path-homotopy quotient's inverse and associativity identities justify the cancellation.

2. **Correct compact enlargement.** For compact `K ⊆ X`, properness of `g` makes `g ⁻¹' K` compact. SCI in `Y` supplies compact `L` and the actual loop contraction `J` avoiding `g ⁻¹' K`. Properness of `f` makes `f ⁻¹' L` compact. Whole-cylinder properness of `H` makes `H ⁻¹' K` compact; its projection `T = Prod.snd '' (H ⁻¹' K)` is therefore compact. Thus `B = K ∪ f ⁻¹' L ∪ T` is a genuine compact enlargement of `K`.

3. **All-time avoidance.** A loop outside `B` has its `f` image outside `L`, and every point of that loop has its entire `H` track outside `K`. The latter is obtained from exclusion from `T`, with two independent time parameters. Properness of individual time slices would not suffice; the proof uses the compact preimage of the full-cylinder map as stated.

4. **Actual complement-valued constructions.** The subtype `S = {z | ∀ t, H(t,z) ∉ K}` contains the entire loop and its basepoint. The maps `f₀ = g ∘ f` and `f₁ = id` from `S` both land in the literal subtype `Kᶜ`, and `H` restricts to a continuous homotopy between them in that same complement. Composing `J` with `g` produces a genuine nullhomotopy of the `f₀` loop in `Kᶜ`; its endpoints and its fixed based-loop edge are checked explicitly. The moving-basepoint lemma then applies within `Kᶜ`.

5. **Final subtype transport.** Mapping the resulting homotopy by `Subtype.val` recovers the original loop `γ` and the constant loop at the original basepoint `x` by exact pointwise casts. The complement subtype's membership supplies avoidance of `K` for the entire homotopy square. No loop-nullity, homotopy-avoidance, or SCI conclusion is inserted as a premise.

## Independent fresh check

The author's `bundle-evidence/verification.json` was personally checked to be `PASS` before the independent run. The independent checker `verify.py` was run in session **28454**, exit `0`, from an initially empty `evidence/objects` prefix.

- The entire source was freshly compiled: exit `0`, zero diagnostic bytes, no warnings.
- The public inventory is exactly two theorems; all two were queried separately and each reports exactly the standard three axioms. No new private declarations or named instances occur.
- No forbidden proof tokens occur in the comment-stripped source.
- **4838** actual recursive source headers and **4837** selected existing dependency objects were resolved, with no missing source or object.
- **9719** source, selected reused-object, configuration, toolchain and review-control hashes are unchanged before/after. The source retains its frozen hash.
- All author research-object paths were removed. No research dependency object is reused and there is no fallback for the new module. Package/reference/canonical/toolchain objects are reused read-only, not claimed to have been freshly rebuilt.

Reproduction: `python3 research/parallel_codex/proper_end_transport_peer_review/verify.py` from the repository root, with a new empty output prefix. The checker refuses to overwrite a completed prefix.

Machine records are `evidence/verification.json`, the public inventory and per-declaration axiom records, actual resolved headers/cache selections, environment, before/after hashes, and the compilation/query logs.

Only this review directory was written. No author source, freeze, canonical/reference source, package or project configuration was changed. No agent was spawned. Review complete; no further proof work initiated.
