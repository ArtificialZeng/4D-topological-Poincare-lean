# Independent review: compact-family inversion and pasted conjugation

**FINAL PASS, official Lean 4.35.0.** This reviewer authored neither target source. Both complete source files, including every proof, were read independently. There are no mathematical corrections requested within their stated scope. The frozen author sources and evidence were not modified.

## Frozen targets and actual verification

| Source | SHA256 |
|---|---|
| `CompactEmbeddingFamily.lean` | `26357402a845fd410f32eacd5293e68c4bb8caad3d6e2147598f3b4478a72ec2` |
| `ParametricConjugation.lean` | `637998e5e887315a781c088d0cab741596a7cd0a1a7b0c0eca2d6625c56139d6` |

Independent session **70533** terminated with exit0. The initially empty `evidence/objects/` contains both freshly compiled objects. Both whole-source logs are empty. Native compiled-module ownership enumeration checked **all15 constants**, including generated/internal declarations; **12** are nonprivate/noninternal. This is a compiled census, not a claim of twelve manually written theorems. Every axiom dependency is among `propext`, `Classical.choice`, and `Quot.sound`.

`evidence/verification.json`, `runs.json`, `compiled-declarations.json`, and `actual-loader.json` record the result. The actual loader selected both targets from the independent object directory. All other **2540** loaded modules were native Mathlib/package/toolchain cache modules; the total census is **2542**, including `Init`. Their paths and object hashes were compared with the recorded author dependency snapshot. The independent search path contains no author target directory, differential-geometry directory, or project object directory.

The before/after checks preserved the two source hashes and source-freeze manifest; **21880** native cache/sidecar/tool/config hashes; **2535** associated native source hashes found at the corresponding package/toolchain locations; and the recorded review controls. The source count is reported separately from the loader count because not every loaded module has an adjacent distributed source at that conventionally derived path. This was a fresh build of the **two target sources**, reusing the recorded native dependency cache read-only. It was not a rebuild or a new mathematical audit of all Mathlib.

## Mathematical verification

### Compact embedding family

For `f : C(P × K,Y)`, compact `K`, Hausdorff `P,Y`, and each `f(p,·)` injective, the source proves that `(p,x) ↦ (p,f(p,x))` is a closed embedding. It does not assume the parameter space `P` compact. The proper-map argument uses the compact-factor projection and its actual factorization through the total graph. Injectivity recovers `p` first, then applies the fibre hypothesis. Empty parameter/source spaces cause no exception to the argument.

`Image f` is the actual range of that graph. `inverse f hf` is the second coordinate of the inverse homeomorphism **on this range**. Both inverse identities are proved on their genuine domains. No extension or arbitrary inverse value on an ambient complement is used. The declaration `inverse.congr_simp` and generated proof constants are included in the compiled audit.

### Continuous pasted conjugation

For an actual subset `D ⊆ P × Y`, the function is `f_p ∘ w ∘ f_p⁻¹` at points of `D` in `Image f`, and the original ambient point elsewhere in `D`. The subspace topology of this same `D` is used throughout; neither openness nor compactness of `D` is assumed.

The hypothesis is a fixed-point condition on

```
frontier (Subtype.val ⁻¹' Image f : Set D).
```

This is the **joint total-family relative frontier**, not a collection of fibrewise frontiers. The proof sets `A := D ∩ Image f` intrinsically as a subset of `D`. Its closedness follows from the proved closed total image. The inside branch is continuous by the actual jointly continuous inverse. The other closed piece is `closure(Aᶜ)`. At any overlap point, membership in `A` and this closure imply the actual relative-frontier condition; the fixed-point hypothesis and `apply_inverse` give precisely the identity value. These two closed pieces cover all of `D`, so native closed-set pasting gives joint continuity. No unproved frontier estimate is inserted into the proof.

### Injectivity and the compact-source family consumer

Injectivity of the parameter-retaining pasted map is proved for all four inside/outside combinations. For two inside points, the retained parameter, fibre injectivity of `f`, and injectivity of `w` recover their inverse coordinates. In a mixed case the conjugated point remains in the same actual family image, while the fixed outside point remains outside; this produces a contradiction. For two outside points the map is literally identity in the ambient coordinate. There is no assumption that `w` is onto, and no claim that the pasted map is a homeomorphism onto `D`.

The final theorem takes a **given unmodified** continuous family `g : C(P × L,D)` with compact `L`, retained parameter, and fibrewise injectivity. This is genuine input data from the proposed pre-conjugation family, not an embedding certificate for the desired pasted output. Joint continuity and the proved injectivity produce the output family. Applying the compact-family theorem gives its closed total embedding. The proof does not silently assume an ambient closed inclusion of `D`.

## Exact remaining scope

This is a correct generic implementation of actual-image conjugation pasted with identity. It is a usable prerequisite for the E–K cylinder formula described in `CONSUMER.md`.

It does **not** construct the actual cylinder, the PL map `omega`, or its restriction to the compact cylinder. It does not derive the total-frontier fixed-point condition from near-identity estimates. In particular, fibrewise boundary control cannot be substituted for that remaining joint condition. The lower-face neighbourhood coincidence, upper fixed region, both collar identities, period-eight orbit-fibre control, and surjectivity of the torus map remain separate obligations. The theorem does not prove E–K Lemma8.1, Lees realization, open smoothing, Casson standardness, or the original Poincare theorem.

No further compilation or mathematical extension is needed to accept these two sources within the scope above.
