# Parametric handle-slab identity extension

`HandleSlabIdentityExtension.lean` constructs the actual `h₄ → h₄'` extension by the identity in Edwards–Kirby, printed p.69. The source's native sup-norm model is `E4 := Fin 4 → ℝ`; the closed slab is `Slab := {x : E4 // |x 0| ≤ 1}`. All new work is confined to this worker directory and `resume-005`; prior sources and evidence remain frozen.

## Actual slab construction

`HandleSlabIdentityExtension.identityExtension h hfix` is an actual `E4 ≃ₜ E4`, constructed from the given `h : Slab ≃ₜ Slab` and literal fixation of the two faces `|x₀|=1`. Its forward map is

```text
x ↦ if |x₀| ≤ 1 then h(clamp(x)) else x,
```

where `slabClamp` genuinely replaces `x₀` by `max (-1) (min 1 x₀)` and leaves the three tail coordinates unchanged. The inverse is the same formula using the actual `h.symm`. The inverse identities are proved from the given homeomorphism and the exact clamp retraction law; no invariance-of-domain, extension homeomorphism, or certificate is assumed.

For any topological parameter space `P`, `continuous_identityExtension_family` proves joint forward and inverse continuity of this same explicit construction from the actual two joint continuities of `h`. The closed-piece `Continuous.if_le` proof is on `P × E4` itself. At the level `|x₀|=1` its two branches agree by literal boundary fixation, covering both parameterized seams at once. There is no compactness or Hausdorff assumption on `P`.

The retained properties are:

- `identityExtension_apply_mem` and `identityExtension_symm_apply_mem`: exact agreement with the given forward/inverse homeomorphism on **all** of the closed slab;
- `identityExtension_exterior`: both directions are the identity on the **entire** exterior `|x₀| ≥ 1`, including both attaching faces and every tail coordinate;
- `identityExtension_bound`: the same `C` controlling the actual slab displacement bounds both full-space displacements. The inverse bound is derived from the forward slab bound. No bound on the desired output is an input;
- `identityExtension_eq_refl`: any actual identity parameter gives exactly `Homeomorph.refl E4`.

The homeomorphism construction itself requires only boundary fixation. Its bound is a proved consequence when the supplied slab family is uniformly bounded.

## Exact native `Side × R3` bridge

`Side := Set.Icc (-1 : ℝ) 1` and `R3 := Fin 3 → ℝ`, with their existing subspace and product topology/metric. `headTail` is Mathlib's **actual** `Fin.consLinearEquiv`, bundled with the proved product sup-norm isometry. `coordinateImage (s,z)` is exactly `Fin.cons s.val z`. `isometry_coordinateImage` proves literal equality of distances, and `slabCoordinates : (Side × R3) ≃ₜ Slab` is the corresponding genuine homeomorphism. No topology is changed and no constant factor is lost in the bound.

`HandleSlabIdentityExtension.exists_sideSlab_identityExtension` takes:

```text
h : P → ((Side × R3) ≃ₜ (Side × R3)),
joint forward continuity,
joint inverse continuity,
∀ p z, |z.first.val|=1 → h p z=z,
∀ p z, dist (h p z) z ≤ C.
```

It constructs an actual family `H : P → (E4 ≃ₜ E4)` with both joint continuities, exact forward/inverse agreement on every `coordinateImage z`, both complete exterior-fixation laws, both global displacement bounds with the **same C**, and preservation of every identity parameter. The given maps may mix all coordinates. First-coordinate preservation in the interior is not assumed.

## Existing next consumer

The root's frozen `RadialFixedExterior.lean`, SHA256 `6b2f5a42328b307185dfaab4f7c7057a774fcbaf6049af1c0fcdea993d34a6bd`, was fully read and imported unchanged. It has an independent PASS on those exact bytes. The new source uses its actual inverse fixed-set lemma. After destructuring this producer, the actual further radial/Alexander consumer is:

```lean
obtain ⟨H, hH, hHi, hagree, hfixH, hboundH, hidH⟩ :=
  HandleSlabIdentityExtension.exists_sideSlab_identityExtension
    h hh hhi hfix hbound

-- For each actual parameter p:
have hnext := (H p).scaled_radial_alexander_coordinate_exterior
  (fun x => (hboundH p x).1) (0 : Fin 4) (1 : ℝ) (hfixH p).1
```

This supplies the exact whole-`R4` bounded map and fixed exterior required by the root's full-dimensional radial compactification and actual Alexander construction. The construction of `h₄` by SideDoubling/relative periodization remains the separately owned geometric producer. This result does not construct `h₄`, all of Lemma 4.1, S2, or the original Poincare theorem.

## Source and evidence

The actual primary p.69 image `next-global-consumer-review/ek-p69.png` was visually inspected before coding, including the paragraph explicitly extending `h₄` by the identity to `h₄'`. The complete root radial-exterior source was read before coding. Exact source and input hashes, final whole-source runs, native compiled/private/generated census, actual loader paths, native cache reuse and unchanged before/after hashes are in `verification-005.json` and `resume-005/fresh`.

This is author verification of the new producer. Root retains independent review, acceptance, and canonical integration. The root prerequisite's independent review is separately identified and hash-pinned. Full source logs and failed/final development attempts are retained. No other worker files, canonical or vendor sources, toolchain/configuration, or prior frozen artifacts were edited; no sandbox widening, external messages, or nested workers were used. Model: `gpt-6.1-sol`; reasoning effort `max`.

Final native evidence: exactly two whole sources were freshly compiled from an empty own object directory, with zero diagnostics. RadialFixedExterior contributes 9 compiled declarations; HandleSlabIdentityExtension contributes 40 (19 public). All 49 declarations, including every private/generated constant, passed std3. The actual loader contains 4814 modules; 4812 native library modules were reused read-only. All 49466 locked hashes remained unchanged. New source SHA256: `31273858a792aac119994c6017f96bd2d2c73e5b6b566ba51d8f1fab0bd24442`.
