# Independent review: actual upper-arc parameter and band exit tangent

**FINAL PASS.** Both frozen sources were read in full, then independently rebuilt with official Lean 4.35.0 into an initially empty review object directory. Both whole-source logs are empty. All seven public declarations, including the parameter definition, were queried; their transitive axiom sets contain only `propext`, `Classical.choice`, and `Quot.sound`. No source changes or mathematical repair were needed.

The reproducible result is `evidence/verification.json`, produced by `verify.py`. The actual run completed with exit code 0. The 34 explicitly tracked source/object/configuration hashes agree before and after. This is a focused own-two-source review using recorded earlier checked prerequisite caches; it is not a rebuild or independent audit of the complete transitive dependency tree.

## Frozen scope

| Source | Public queries | SHA-256 |
| --- | ---: | --- |
| `UpperArcExitParameter.lean` | 4 | `aa6654395f5548cc465374aa895cd25ee7a5cf2c405ad11ff3eb69c4865645a9` |
| `BandExitTangent.lean` | 3 | `25869721ea9e5545502c8fe04a2227d0abae0c1ec32507cc1bbf33902fcd3b4d` |

The queried declarations are `circle_data`, `exitParameter`, `exitParameter_data`, `exists_avoiding_exceptional`, `third_column_not_mem_derivative_range`, `parametrization_tangentPlane_at`, and `band_exit_tangent_noncontainment`, with their full namespaces recorded in the verification file. The two private helpers are checked by the complete source recompilations. The source inventory contains no unproved declaration or unsafe implementation token.

## Parameter construction

`circle_data` uses the actual rational upper-circle parametrization. For every parameter strictly between -1 and 1 its imaginary coordinate is positive, its norm is one, and it is neither corner. The proofs that `phi` and `psi` fix it use the actual height/square-root formula and the already proved restricted inverse, rather than global injectivity of `phi`.

`exitParameter` is the literal rational inverse coordinate of the rotated boundary curve. `exitParameter_data` constructs the genuine open set on which its denominator is nonzero and proves smoothness on that single fixed open neighborhood of zero. Its value at zero is the original parameter. The derivative cannot vanish: the actual circle-composition germ would otherwise force the nonzero boundary velocity `q * I` to vanish. The same germ yields the exact `phi` boundary formula and parameters remaining in the open interval. No assertion of global smoothness of the rational inverse, global regularity of the lifted curve, or global injectivity of `phi` is used.

`exists_avoiding_exceptional` avoids the complete finite set `corners ∪ psi '' E`. It takes its finite preimage under the already proved injective rational circle parametrization and removes that finite set from the genuinely infinite open interval. Thus the existence statement is not vacuous and does not silently replace the exceptional set with a smaller set.

## Tangent comparison

The three-column lemma is the precise finite-dimensional argument: independence of `A 1`, `A I`, and `B I` puts the third vector outside the span of the first two, while every `A z` belongs to that span by the real/imaginary decomposition of `z`.

`parametrization_tangentPlane_at` derives its tangent-range identity from the actual whole source-chart formula on the open target. The inverse chart derivative is surjective, the manifold chain rule identifies the range, and the canonical tangent-space equivalences convert it to the Euclidean range. The requested tangent-range equality is not assumed as input, nor is separate global smoothness of the auxiliary parametrization required.

`band_exit_tangent_noncontainment` uses the real stationary-band three-column independence. The actual radial derivative is injective, hence surjective in real dimension two, so composing by it does not change the disk tangent range. At the selected noncorner upper-circle point the same is true for the actual derivative of `phi`; the pointwise fixed-point identity and the genuine ambient germ `g = sigma` then identify the reparameterized disk range. The stationary third column belongs to the actual surface tangent plane but not to that disk range, proving noncontainment.

The two explicit parameter facts supplied to this last theorem are already constructed by `circle_data`. Their use does not assume the desired noncontainment, a whole-chart normal form, or a full-fiber conclusion. The raw `PreClearingBandData` remains a real geometric input; these two modules do not construct such a band from an arbitrary Whitney loop or prove that arbitrary input surfaces satisfy its hypotheses.

## Environment and limits

Every directory containing an author object for either reviewed module was excluded from the effective search path. The two fresh objects are in `evidence/objects`; the seven-query audit imports those objects. Previously independently checked family, half-disk geometry, and parameter caches are preferred. The legacy `RelativeSmoothGerm` resolves to the intended boundary-realization object, with its source/object hashes recorded.

The earlier `HalfDiskParameterDerivative` is an authored prerequisite of this reviewer and is only a recorded cached dependency here; this report does not claim to independently re-review it. No canonical, reference, author proof, author environment, or frozen manifest was edited.

Separately, the parent-requested normal import of `LocalBoundaryLift` is available at `research/whitney_exit/LocalBoundaryLift.olean`. It is an exact byte copy of its already fresh author object (`149d312e192bba544ba16cdacdcc3311fbf9e9038e0603a0aacaa3c2a5b3f09e`); its source remains frozen at `28ef9e3ac75441786308eccc938cc7467f3d6331da9f4a1d76d5c98ac5575469`. It is not part of the two-source independent-review claim.

This result supplies actual local exit parameters and the required tangent noncontainment under the stated band geometry. It does not by itself assemble `ExitData`, construct arbitrary Whitney boundary bands, perform cancellation, or close the disk embedding theorem.
