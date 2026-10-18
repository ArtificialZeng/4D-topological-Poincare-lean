# Compact-source Whitney self-position

Author: `cell_stretching`. Official 4.35 author FINAL PASS, 2026-10-17.

Frozen source: `CompactWhitneySelfPosition.lean`, SHA
`b41e4e77bd1d2ad049a7237765269a52cd0fa6792a41ee10686a3b5acb2561ae`.

The complete source has 2 public theorems and no private declarations. Fresh whole-source compilation produced no diagnostics or warnings; both public axiom queries depend only on `propext`, `Classical.choice`, `Quot.sound`. All 13 explicit source/object/config/checker hashes stayed fixed. Evidence: `compact-self-evidence/verification.json`. The normal same-directory object is available. This is a deliberately short author gate using cached prior dependencies; it is not a transitive closure or full-project rebuild.

## Actual signatures

Namespace `Poincare4D.CoreReembedding.CompactWhitneySelfPosition`:

- `exists_uniform_self_separation δ hδ hS himm` requires global `ContDiff ℝ 1 δ`, an arbitrary compact `S : Set ℂ`, and injective derivatives at every point of S. It constructs η>0 and r>0 such that every global C¹ g with global derivative error <η remains immersed on S and every distinct coincident pair in S is separated by r.
- `exists_relative_finite_self_position δ hδ hS hW hWS himm hprotected hε` takes global smooth δ, compact S, open W⊆S, immersion on S, initial self-transversality of every distinct fully protected coincident pair, and ε>0. It constructs a global smooth g, immersion on S, global value/derivative error <ε, actual self-transversality on all distinct pairs of S, an actual finite E⊆S outside which all S-fibres are unique, and compact support C⊆W outside which g and δ agree as germs.

No convexity, radius, preselected separation, finite exceptional set, or already generic final perturbation is an input. Empty compact sources are allowed.

## Proof reuse and mathematical scope

The original `FiniteWhitneySelfPosition` and `ReusableFiniteWhitneySelfPosition` use a closed ball only to get the uniform near-diagonal separation and source compactness. The finite-region Sard construction `WhitneySelfPosition.exists_relative_self_position_on_compact_pairs` already allows arbitrary S. The foundation `CompactSelfIntersections` already gives finite self-pairs on arbitrary compact S once the actual self-difference derivative is injective.

The old `CompactImmersion.exists_pos_self_separation_of_fderiv_injective` requires a convex set. It is not applied to a nonconvex S. Instead the new proof first constructs a genuine compact regular buffer `B=cthickening a S` inside the open injective-derivative locus. The proved `RelativeSelfSeparation` theorem with protected set empty yields a uniform separation on S, using derivative control on B; global derivative error supplies this buffer control. A separate compact injectivity bound preserves immersion on S. The two thresholds are combined. This is why the new stability interface uses global derivative error, rather than claiming error only on an arbitrary nonconvex S is sufficient.

The second theorem constructs a compact off-diagonal pair region from the new separation radius and directly consumes the old relative pair-position producer. All final self-coincidences are shown to lie in that region. The actual finite exceptional set then comes from the already proved compact self-pair theorem.

This source is for the smooth half-disk filling **before** composing with the corner parameter map. It does not prove an initial Whitney filling, boundary germ realization, ordinary external intersections, or protected-pair transversality from actual boundary data. The latter hypothesis remains explicit for the downstream half-disk producer to discharge. No smoothness at the two later corner points is inferred from this result.

## Reproduction

`python3 research/whitney_filling_position/verify_compact_self.py`

The isolated author environment is `compact-self-environment.json`. The shared `environment.json` belongs to the developing downstream assembly and was not used or modified by the final gate. The prior `RelativeSelfSeparation` object is loaded from its official 4.35 evidence object directory. Frozen old sources, canonical modules, and reference sources were not changed.
