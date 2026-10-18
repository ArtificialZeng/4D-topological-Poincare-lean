# Good-position regular-family gluing: scope and proof

The mathematical input is the actual data in Lashof, printed pp.315–316, beginning “Definition. We will say that f is in good position”. Local source maps, ambient maps, their factorization, and overlap avoidance are supplied; the wanted global family and its regularity are constructed. This is the conclusion-of-proof-under-good-position paragraph, not the subsequent production of good position.

Primary text: `research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt`, lines 1043–1117 (the corresponding PDF is stored beside it). The old exact Lean contract is `LashofHandleContract.RegularFamily` in the ROOT_ACCEPTED bounded contract review. Its regularity means that the actual total map `(p,x) ↦ (p,f(p,x))` is a local homeomorphism. No claim about arbitrary parameter precomposition preserving regularity is used.

## Exact data and result

For arbitrary topological spaces P, M, Q, U, open V and O covering M, input actual regular families f on M and h on V, an actual local homeomorphism τ:U→Q, and the full factorization f(p,x)=τ(h(p,x)) on V. Input an actual homeomorphism K of ((P×I)×U) preserving (p,t), a subset D of U outside which all K fibres fix points, and h(p,x)∉D on the entire overlap V∩O.

`exists_good_position_extension` produces one F:RegularFamily (P×I) M Q with:

* its whole time-zero face equal to f;
* on all V, the literal formula τ(K_(p,t)(K_(p,0)⁻¹(h(p,x))));
* on all O, the original f(p,x);
* for every open V₁⊆V and actual j,g satisfying the two specified full pointwise formulas, equality with g on the entire (P×I)×V₁.

The direct-agreement output is a universal property of the same F, not a second existential choice. The input g need only be continuous; no regularity certificate for g or the wanted F is assumed. Equality on the actual open V₁ immediately gives common-neighborhood agreement for any subset contained in V₁.

No Hausdorff, compactness, closedness of D, manifold structure, or dimension hypothesis is needed for this pasting consumer. The theorem is not empty: identity regular families, τ=id and K=id satisfy its hypotheses on any open cover with D=∅.

## Actual proof

`RegularFamilyOperations` proves products of local homeomorphisms using actual product open partial homeomorphisms. Constant-time parameter extension is conjugate, by explicit product-shuffle homeomorphisms, to identity×the original total regular map. Postcomposition is identity×τ composed with the total map. This addresses the fact that old `RegularFamily.along` itself returns only a continuous map.

`ParameterHomeomorph.fiber` extracts the genuine fibre homeomorphisms of K. Their normalization at time zero gives a jointly continuous family with jointly continuous inverse and therefore an actual total homeomorphism. If K fixes x outside D, its inverse at time zero fixes x by the inverse laws; this is proved rather than separately assumed.

The moved regular family is the composition of that total homeomorphism, the constant-time extension of h, and identity×τ. On V∩O support avoidance proves the moved and original formulas equal. A pointwise conditional defines the global function. On each actual open piece its total map is locally homeomorphic: the proof cancels the open subtype inclusion using `IsLocalHomeomorphOn.of_comp_right`. Covering M gives global total regularity, whose continuity supplies continuity of F. Neither continuity nor regularity of the pasted function is an input. Whole time-zero equality and direct agreement are then homeomorphism inverse-law calculations.

## Remaining scope

This batch does not produce τ, h, K, the open good-position cover or its overlap avoidance from arbitrary original regular homotopy data. It proves neither Lashof Theorem B nor a squeeze/subdivision theorem, and it imports neither the new cubical Theorem C producer nor a desired extension proposition. Existing canonical/reference/native objects are reused read-only, not rebuilt in this batch.
