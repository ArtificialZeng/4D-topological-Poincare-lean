# Root formal-immersion input batch: independent review

**FINAL PASS.** Session5153 completed exit0. All three frozen root sources were read completely and rebuilt in a new independent prefix on official Lean4.35.0, each with zero diagnostics. Native enumeration found 11 public constants (10 handwritten plus generated `BundleMapRepresentative.mk.congr_simp`) and all24 compiled constants, including internal/generated proofs; their complete transitive axiom dependencies are limited to propext, Classical.choice and Quot.sound. All21 tracked source/control/direct-prerequisite hashes and the shallow cache-overlay links remained unchanged.

## Mathematical review

`FormalImmersionSeed.lean` constructs the literal map `(b,v) ↦ (f b,f b+v)`. It takes the actual zero section to the target diagonal section, covers the prescribed continuous f, and is injective on each fixed-b fibre by additive cancellation. This does not assert global injectivity for a constant or noninjective f. Composition with a genuine germ trivialization gives a representative on exactly that germ's open chart source, around its entire section. The actual puncture supplies the germ trivialization from accepted S1. No source smoothing or base local homeomorphism is assumed or produced here.

`FormalImmersionPullback.lean` applies the representative pullback to the actual commuting square `(id_B,f)`. The pulled map covers the identity, so the proved Milnor6.4 producer gives a germ equivalence; composing with the genuine identity-pullback equivalence gives `GermEquiv ξ (Microbundle.pullback η f)`. The original f and the literal subtype fibre product are retained. The final corrected source qualifies `Microbundle.pullback`; the earlier name-resolution error is absent. No openness, inverse, or germ isomorphism is added as an unproved hypothesis to this conversion.

`OpenImmersionConsumer.lean` is correctly CONDITIONAL. `ActualPunctureOpenImmersionInput` at lines24–32 is a definition of the substantive, unproved realization principle. It asks for some actual g with `IsLocalHomeomorph g` given the formal data and the explicit open-source soft hypotheses. It does not demand g=f. The theorem at lines36–50 chooses a constant-zero f only for the formal seed, constructs its true tangent-pullback germ, invokes the explicit realization argument to obtain g, and then applies the accepted source-atlas construction to this g. The resulting ChartedSpace uses exactly the original puncture type and topology. The terminal at lines54–61 derives its soft hypotheses and S1 input from the original h,p via the previously accepted canonical consumer. There is no circular invocation of S2, no assumption that the original source atlas is already smooth, and no newly proved realization theorem claimed.

The new input is NOT discharged. These sources prove actual formal-input production and the exact implication from a still-unproved open-immersion principle to S2. The final product theorem and the original Poincare conclusion remain unproved. Matching this explicit principle to the full primary Lees/Lashof theorem is a separate source-to-theorem formalization task; this code review does not certify that missing theorem by giving it a name.

## Mechanical provenance and role

Only the three root sources are new independent targets. This reviewer did not author them. The atlas consumer `LocalHomeomorphSmoothing` WAS authored by this reviewer; it and the unchanged reference `CoveringAtlas` are reused from the separate accepted author-fresh evidence in `local_homeomorph_smoothing/evidence`. They are not counted as two newly non-author-independent targets.

The root's entire old `formal_immersion_seed/objects` directory is excluded. The independent prefix initially held no root target objects. A shallow read-only DifferentialGeometry cache overlay resolves Lean's namespace-root search rule, overriding only the accepted CoveringAtlas leaf; the accepted atlas consumer is linked explicitly. All three root objects are newly compiled regular files. Native loader resolution confirms their fresh paths, the two exact reused atlas paths, and the three selected direct canonical prerequisite paths. None of the6207 actual loaded module paths resolves to the root author-object directory.

Old native, canonical and reference caches are reused read-only. The evidence freezes only the actual new sources, build controls, two accepted atlas sources/objects/evidence, and the three directly imported canonical source/main-object pairs. It records actual loader provenance for the rest. No70k-artifact scan, exhaustive old-cache hash audit, or old-library rebuild is claimed.

## Files and inventories

| Frozen source | SHA256 | Public | All compiled |
|---|---|---:|---:|
| FormalImmersionSeed.lean | `7781b7c20630fe87945d79500e90be5ac1a1e379ef4eb36f218b00612d06c2f9` | 6 | 17 |
| FormalImmersionPullback.lean | `abd12c2b3e4d6a409d3995211fa53067dd628bd516cedd679e9e50e1cb50bdc8` | 2 | 3 |
| OpenImmersionConsumer.lean | `fb7b2f28c50a0318204839f181cdc24e859a1c7a624a5f577361f46f9fe78987` | 3 | 4 |

Reproduction and evidence: `verify.py`, `environment.json`, `runs.json`, three empty whole-source logs, `AllDeclarations.lean`, `all-declarations.log`, `compiled-declarations.json`, `public-declarations.json`, `actual-loader.json`, `direct-canonical-prerequisites.json`, `overlay-links.json`, both hash snapshots and `verification.json`. Frozen source, canonical/reference source and old caches were not modified. All review outputs are confined to this `evidence-independent/` directory.
