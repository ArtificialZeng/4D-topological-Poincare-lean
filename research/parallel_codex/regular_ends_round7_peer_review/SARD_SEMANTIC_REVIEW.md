# Independent semantic review of the full reference Sard source

**Semantic review PASS; no correction requested.** I read **all lines 1–913**, including every private proof and the final locally-Lipschitz corollary, of

`stable435/differential-geometry/DifferentialGeometry/Analysis/Calculus/Sard.lean`.

Reviewed SHA-256: `c2065cbc596ce050669c14bfcf00877984007c075f5aa49d9f593f4bef8802d1`.

I additionally read the complete short `Inverse/LocalSubmersion.lean` used by the two dimension-reduction steps, to check the actual source/target, smooth inverse and first-coordinate conclusions. This note is a mathematical statement/proof audit, **not a new compiler or axiom gate**. I did not run a build, edit a reference/proof source, inspect live B7 work, or alter the other reviewer's scripts, evidence or REPORT. The separate fresh dependency/bundle check remains that reviewer's task. Imported foundational theorems are checked at the contracts used here, not all recursively re-proved in this note.

## Exact final statement and quantifiers

`ContDiffOn.sard`, lines **848–868**, is:

```lean
theorem ContDiffOn.sard
    {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
    [MeasurableSpace F] [BorelSpace F] {f : E → F} {U : Set E}
    (hf : ContDiffOn ℝ ∞ f U) (hU : IsOpen U) (μ : Measure F) [μ.IsAddHaarMeasure] :
    μ (f '' {x | x ∈ U ∧ ¬ Function.Surjective (fderiv ℝ f x)}) = 0
```

Both spaces are arbitrary finite-dimensional **real normed** spaces. The source set U must be open and f must be **C∞ on U**. There is no source/target dimension inequality, rank-constancy assumption, properness, compactness of U, or given nullity/regular-value conclusion. There is no separately supplied complete-space assumption at this endpoint; finite dimensionality supplies the completeness needed in the Euclidean/Taylor stages. The target measurable structure is explicitly Borel and μ is an additive Haar measure.

The derivative is the ambient `fderiv`, justified at every relevant point by the open-domain smoothness. The null set is the image of **all** non-surjective derivative points in U. Thus the corresponding almost-everywhere regular-value statement quantifies every preimage x in U of the same value, not one chosen preimage. Unattained values are regular in the usual vacuous sense. This statement is not the sharp finite-Ck version of Sard and does not itself assert a manifold, boundary, or common-family regular-value theorem. Such consumers must supply their chart/countability or finite-union steps separately.

## High-order flat sets: Taylor really gives a stronger Hölder exponent

Lines **244–258** establish smoothness of the iterated derivative field and its precise evaluation derivative. The scalar detector in **323–346** takes a nonzero `(j+1)`-jet, evaluates it on an actual tuple, and applies a real continuous linear functional which is nonzero on that vector. Its resulting smooth scalar h vanishes wherever the j-jet vanishes and has `Dh(x) ≠ 0`. Neither a transverse scalar function nor a hypersurface chart is inserted as a desired input.

`flat_taylor_bound`, **350–395**, uses the actual integral Taylor formula. Jets of orders 1 through k vanish at the expansion point, so the Taylor sum reduces to f(x). The norm bound on the `(k+1)`-jet controls the integral remainder by

```text
(k!)⁻¹ B ‖y‖^(k+1).
```

The estimate deliberately bounds the integral weight by one rather than integrating it sharply. This is a valid weaker constant, not a missing factorial. It includes k = 0. Completeness of F is present at this helper because it uses the vector-valued integral.

In **398–420**, continuity on a genuine compact convex K gives a uniform derivative bound. Convexity is used to keep the entire connecting segment in K⊆U; smoothness is then available on that full segment. Taking the maximum of the bound with zero gives a legitimate nonnegative Hölder constant. The resulting exponent k+1 is on the actual flat subset of K, which may be disconnected; no unjustified global high-exponent Hölder condition on an open set is presumed.

For source dimension m, **266–283** applies the Hausdorff-dimension bound for an `(m+1)`-Hölder map:

```text
dimH(image) ≤ dimH(source)/(m+1) ≤ m/(m+1) < 1 ≤ n.
```

The target dimension n is explicitly positive here. Haar nullity follows from this strict dimension bound. No measurability assumption on the arbitrary flat subset is needed for that outer-measure conclusion. Lines **432–449** use genuine smaller closed balls inside U and countable local-to-global nullity to apply this estimate to all m-flat points. Finite-dimensional E supplies the locally compact/second-countable facts used by that countable covering argument; U is not assumed compact.

## The zero-derivative higher-jet strata genuinely lower source dimension

`volume_image_stratum_eq_zero`, **683–715**, considers points with Df=0, j-jet zero and `(j+1)`-jet nonzero. The actual scalar detector supplies a nonzero scalar derivative L. The elementary scalar-surjectivity and rank-nullity lemmas, **630–643**, prove L is onto ℝ and `finrank ker L < finrank E`.

The imported `exists_localProjection_of_hasRightInverse` is an actual inverse-function construction of `(h, projection-to-ker-L)`. It returns an open partial homeomorphism with source contained in U, both directions C∞, and first coordinate exactly h. It is not a local-projection or constant-rank oracle added to the Sard statement.

The stratum in this source chart lies on first-coordinate zero. Since Df=0 there, the restricted map on the zero slice has zero derivative. For a positive-dimensional target this is non-surjective, as checked in **596–621**. Its critical image is null by the strong induction hypothesis in the strictly smaller source dimension, with the target dimension unchanged. Full original stratum images are included in that slice critical image. The local images are then combined using the proved countable neighborhood-cover lemma, **422–430**.

## Nonzero-derivative critical points: no false rank-constancy premise

For the remaining critical points, **645–665** chooses an actual nonzero output coordinate of Df and uses only a coordinate permutation plus the real/Euclidean product split. The selected target map T is proved measure-preserving by the explicit finite-product volume identities, **484–503**. It is not an arbitrary linear isomorphism incorrectly declared measure-preserving.

At **721–778**, the chosen nonzero scalar component h of Tf gives the actual local projection chart. In these coordinates the full transformed map has first component equal to the first source coordinate:

```text
G(t,z) = (t, G₂(t,z)).
```

This requires only one nonzero derivative component near the selected point, not constant rank of Df on a neighborhood. The proof of **539–577** differentiates that actual first-coordinate identity and proves the block-map fact

```text
DG(t,z) onto  ↔  D_z G₂(t,z) onto.
```

Both implications are explicitly proved, including the correction for the first-coordinate contribution to the second component. `critical_image_slice_eq`, **579–594**, is consequently an equality for each real t between the full critical-value image's vertical section and the critical-value image of the corresponding reduced map. The induction lowers source dimension and target dimension by one. The slice domains are genuinely open, and smoothness is asserted only where the inverse chart is valid; no global smooth extension of that inverse is used.

`surjective_fderiv_comp_symm_iff`, **511–537**, verifies the derivative transport by differentiating the actual local inverse identities. The inverse-chart derivative is shown surjective from its left-inverse formula. Postcomposition with a target linear equivalence preserves surjectivity by **670–681**. These are sufficient to transfer every original local critical point into the larger transformed critical set used for the measure bound.

## Sigma compactness, measurability and Fubini are actually supplied

Fubini is applied to the **whole transformed critical-value image**, not merely to a possibly nonmeasurable union of sections. At **301–321**, surjective continuous linear maps form an open set: a right inverse for a surjective map and openness of invertible endomorphisms give the actual operator-neighborhood argument. Finite-dimensional target is used to obtain the right inverse.

On the open source subtype, Df is continuous. The critical set is therefore closed in a locally compact second-countable, hence sigma-compact, source. Its image under the continuous f is sigma compact, **453–474**. In the Hausdorff Borel target, **476–481** proves that a sigma-compact set is measurable by writing it as a countable union of compact sets. This is the measurable set hS used before the product-measure theorem at **752–767**.

Each section has zero measure by the strictly lower-dimensional induction. `measure_prod_eq_zero_of_sections`, **260–264**, then invokes the measurable-set/SFinite product-nullity theorem with those actual null sections. The real/Euclidean volume product has the needed SFinite instances. No Fubini statement for arbitrary nonmeasurable sets, nor an implicit analytic-set assumption, is being used.

## Full induction, degenerate dimensions and arbitrary target transport

The strong induction in **787–844** is on source dimension. Target dimension zero is treated explicitly: every derivative is surjective, so the critical set is empty. For positive target dimension the critical set is covered by the nonzero-derivative part, the m-flat part, and the countable family of higher-jet strata. If Df=0 and a point lies in none of the strata, an explicit jet induction proves every successive jet vanishes; in particular it lies in the required m-flat set. The countable union and two finite unions are null. These are actual covering and induction arguments, not a critical-set classification hypothesis.

Source dimension zero is consistent with the same proof: a nonzero scalar derivative cannot occur, and the flat-image Hausdorff estimate gives nullity in a positive-dimensional target. No positive source dimension is silently assumed.

Finally **848–868** chooses a continuous linear equivalence from arbitrary F to the Euclidean space of its actual finrank. It does **not** require that map to preserve the selected Haar measure. Its pushforward is an additive Haar measure, absolutely continuous with respect to Euclidean volume. Euclidean nullity therefore transfers to the pushforward measure, and the measurable embedding plus the exact derivative-surjectivity transport gives μ-nullity of the original critical image. This correctly handles arbitrary finite-dimensional target norms and Haar normalizations.

## Other proofs in the file

The equal-dimension differentiable dense-regular-values result, **34–80**, removes the image of the determinant-zero locus using the imported equal-dimension null-image theorem, then transports through an actual target equivalence. The lower-source-dimension C1 null-image result, **82–98**, derives local Lipschitzness and a strict Hausdorff-dimension bound. Neither is used as a circular assumption of the new general Sard induction.

The complete slab estimate, **100–232**, was also read: it selects a unit normal to a proper subspace, extends it to an orthonormal basis, bounds one box coordinate by B and the others by A, and computes the product box volume after orthonormal and translation transport. A negative B is harmless because the pointwise norm bound then forces the set empty; the interval volume uses its nonnegative part. Its zero-dimensional exceptional case is precluded by the proper-subspace premise. This auxiliary estimate is not a missing step of the Hausdorff/Taylor Sard argument.

The final **873–913** locally-Lipschitz equal-dimension corollary was read as well. It removes the images of nondifferentiability points using Rademacher plus the local-Lipschitz null-image property, and of differentiable nonsurjective points using the equal-dimension critical-image result. For every remaining value, **all** its preimages in Ω are differentiability points with bijective derivative, yielding the actual continuous linear equivalence and derivative witness. It is not asserting differentiability at every source point or global injectivity.

## Verdict and scope boundary

No vacuous dimension condition, assumed null critical image, unsupported rank-constancy assumption, or hidden desired regular-value conclusion was found. The proof is a substantive C∞ Sard argument with the required local inverses, flat-jet estimate, countable reduction, measurable critical images and Haar transport.

This semantic acceptance is limited to the exact frozen source and the stated imported contracts. It does not itself certify the separate kernel/axiom results or the correctness of the B7 common-value/manifold consumer. Those checks are being done independently. It does not supply compatible smoothing, regular boundary gluing, Morse handle cancellation, a product theorem, DET or the original recognition endpoint.
