# LOCAL-SPATIAL-FIELD-NORMALIZATION

- Owner: Codex `/root/progress_mainline`.
- Proof commit: `34d7587961d9971d886092c611f4affaf11cd4d7`.
- Scope: this directory only; author verified, not independent acceptance.
- Import: `LocalSpatialNormalization`; objects/environment in this directory.
- Namespace: `Poincare4D.LocalSpatialFieldNormalization`.

## Actual consumer API

```lean
exists_local_normalization I F hF V O hO hV z₀ hz₀ hr₀
exists_local_horizontal_normalization I F hF V O hO hV z₀ hz₀ hr₀
```

I is any real model with corners and `[IsManifold I ∞ X]`.
F is jointly C∞ on X×ℝ. V is a genuinely parameter-dependent spatial seed
whose bundle section `fun z => ⟨z.1,V z⟩` is jointly C∞ only on original O.
The sole rate assumption is `hr₀ : spatialRate I F V z₀ ≠ 0` at original z₀.

Both theorems produce `∃ O', z₀∈O' ∧ IsOpen O' ∧ O'⊆O ∧ ...`.
The first proves joint C∞ of the spatial normalized section on O';
the second proves it directly for the product tangent section
`fun z => ⟨z,(normalizedField I F V z,0)⟩`.
Both give spatial rate exactly -1 throughout O'. The time component is
literally zero. `normalizedField` is exactly `−(spatialRate I F V z)⁻¹ • V z`;
the actual O' is `O ∩ spatialRate ⁻¹' ({0}ᶜ)`.

For arbitrary height and boundary set B:

```lean
normalizedField_height_zero_on I F V height O O' B hsub ht
```

transfers height derivative zero from O∩B to O'∩B. No smoothness of height is
needed for this stronger linearity statement, so any smooth height qualifies.
No boundaryless/interior-point or global-smooth-seed assumption was added.
No whole-neighborhood rate assumption was added to the existence consumer.

## Smooth differential evaluation really proved

`spatialRate_smoothOn` derives smoothness via the actual tangent product
equivalence, `ContMDiff.contMDiff_tangentMap`,
`contMDiff_snd_tangentBundle_modelSpace`, and the already proved chain-rule
identity `NativeComparisonTransport.spatial_rate`. The derivative-evaluation
regularity is not an input. Scaling uses Mathlib's actual smooth section
operation, followed by the actual spatial bundle projection.

## Actual verification

Official Lean4.35.0 release `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.
The final saved two mathematical sources and Audit all compiled exit 0 with
zero warnings. All **11** owned declarations (generated/private enumerated)
have only propext/Classical.choice/Quot.sound and pass rejection of custom
axiom, sorryAx, unsafe, partial and implementedBy. Receipts, exact source
hashes, commands and outputs are committed in `verification.json`, `build/`
and `all-owned-axioms.txt`. Development failures are retained.

Root's independent actual endpoint seed plus its single-point rate can now
instantiate this result, then feed the actual global spatial-family-field
assembly. This package does not prove that endpoint seed, global gluing,
completeness/flow, upper crossing, cancellation or final Freedman product.
No architecture, completion percentage, other worker source or public remote
was changed.
