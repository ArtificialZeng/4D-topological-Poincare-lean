> Historical next-step note. Update 2026-10-19: actual formal Kan and closed restriction fibration are integrated at 8a0c2ee6; actual two-sided point differential homotopy equivalence, source E at {0} with arbitrary same-model target Q, is integrated at d9a5ab86. Do not implement those producers again. See coord/handoffs/CX-MANIFOLD-TARGET-POINT-EQUIVALENCE.md and docs/CURRENT_DISPATCH.md. Full spatial disk/cell/trace comparison and global S2 remain pending. The original dated reasoning below is preserved.

# Next actual differential-comparison obligation

Specification only; no new proof, carrier, equivalence assumption, compilation,
or task dispatch. Read scope: the three requested sources, then exactly four
direct dependencies: `ActualRegularDifferential.lean`,
`LocalFormalRegularRealization.lean`, `RegularDifferential.lean`, and
`GeneralComparison.lean`. No repository-wide search or library re-review.

## Exact remaining boundary

`ActualFormalMilestone.lean` now imports the actual regular/formal simplicial
sets, their differential and commuting restriction square, Kan properties,
and the formal restriction fibration. It does **not** prove that either
horizontal differential has a simplicial homotopy inverse.

The actual comparison consumer is
`LashofComparison.exists_comparison_of_homotopy_equivalences`. For each
horizontal `d : A ⟶ B` it requires a genuine `r : B ⟶ A` and actual
`SSet.Homotopy (d ≫ r) (𝟙 A)` and `SSet.Homotopy (r ≫ d) (𝟙 B)`.
For the present objects d is exactly
`LashofFormalGermSSet.differential (E := E) M Q X`, with degree maps
`LashofFormalSpatialGerms.regularDifferential`. Neither Kan nor fibration
supplies these horizontal inverse homotopies automatically.

## Recommended next producer: a uniform spatial point comparison

First close the Euclidean point instance, where the existing realization
actually applies. Use `[NormedAddCommGroup E] [InnerProductSpace ℝ E]
[FiniteDimensional ℝ E]`, and arbitrary original compact Hausdorff parameter
`A`. The proposed terminal, in existing carriers, is:

```lean
-- atTime t : C(A, A × unitInterval), a ↦ (a,t)
-- This is a proposed signature, not a declaration claimed elaborated/proved.
(F : LashofFormalSpatialGerms.FormalGerm (E := E) A E E ({0} : Set E))
  → ∃ g : LashofRegularGerms.Germ A E E ({0} : Set E),
    ∃ H : LashofFormalSpatialGerms.FormalGerm
        (E := E) (A × unitInterval) E E ({0} : Set E),
      LashofFormalSpatialGerms.reparam H (atTime 0) = F ∧
      LashofFormalSpatialGerms.reparam H (atTime 1) =
        LashofFormalSpatialGerms.regularDifferential (E := E) g
```

`atTime t` is just the continuous map
`⟨fun a => (a,t), continuous_id.prodMk continuous_const⟩`.
The original target is E, as in the actual point-realization theorem; do not
silently generalize its result to arbitrary Q. The distinguished set is the
actual singleton in the ambient E and the quotient is the existing
`UniformlyAgree` quotient. No g, H, fixed-fibre agreement, desired inverse,
or arbitrary global realization is an input.

This is a substantive missing bridge: an actual formal deformation on one
spatial neighborhood, uniformly in A and time, from an arbitrary original
formal germ to the differential of a produced regular germ. A representative
version may be implemented first, but its terminal must accept the original
F above, selecting/shrinking its representative rather than assuming a fitted
convex domain or a global representative over all E.

## Reuse and the precise mathematical work

1. `LocalFormalRegularRealization.exists_uniform_local_regular_family` produces
   a genuine total-regular family from the original fixed fibre. Its source
   membership and formula are actual outputs. For an input spatial
   representative on U, first restrict its ambient BMR to the intrinsic U
   tangent pair by `(x,y) ↦ (x.val,y.val)` and its exact inverse-image source;
   do not assume the original formal base/map extends outside U. Applying the
   theorem to the actual point `0 : U` and transferring the open subdomain
   back to E gives a regular representative in the required existing carrier.
2. `LashofActualPointGerm.exists_fixed_point_derivative_inverse` gives one
   uniform smaller neighborhood and BOTH source memberships, but its equality
   fixes the first physical point at p. In the Euclidean p=0 instance it says
   `Dg(a,0;0,y)=F(a,0;0,y)` for all original a and sufficiently small y.
   It does **not** say `Dg(a,x;x,y)=F(a,x;x,y)` near the whole diagonal.
   Consequently it cannot by itself discharge `UniformlyAgree` or
   `germ_eq_iff`, even though the distinguished spatial set is `{0}`.
3. Reuse `LashofFormalDiskComparison.contractRepresentative` on a genuinely
   chosen common convex ball around 0 inside the two actual domains. Its t=1
   value is `F(a,0;0,y-x)`, with the exact conditions `y-x∈U` and membership
   in the original F.source. Its t=0 value/source are the original ones.
   Contract **both** F and the actual Dg. The produced fixed-fibre equality
   makes their normalized t=1 endpoints agree on a genuine open neighborhood
   of the whole section (require `y-x` to lie in the common fixed-fibre
   neighborhood). Then follow F's contraction and the reverse contraction
   of Dg. The endpoint of F's contraction alone is not Dg at moving x.
4. The existing disk construction uses intrinsic `τU`; the new terminal uses
   ambient `τE`. Preserve the actual internal-point condition when adapting
   the BMR back to `FormalRepresentative`, as the inspected
   `RegularDifferential.ambientDifferential` does. In particular its arbitrary
   off-source default is never an equality witness. Select one spatial domain
   and actual open section sources for the entire parameter/time family, and
   prove endpoint equalities through the literal `UniformlyAgree` relation.
   The two homotopy pieces must be joined at their actual common germ; a list
   of pointwise paths or bare fixed-fibre equations is insufficient.

The formulas and the needed source conditions are already proved in
`contract_source_zero_iff`, `contract_apply_zero`, `contract_source_one_iff`,
`contract_apply_one`, `contract_source_origin_iff`, and `contract_apply_origin`.
Re-proving their fibre injectivity or inventing a new disk carrier is unnecessary.

## What this supplies, and what still must be supplied to the consumer

The proposed terminal gives the missing parametric **spatial** comparison at
the Euclidean point. It is useful input for the point horizontal equivalence;
it is not yet the equivalence required by `GeneralComparison`.
One must still descend the canonical fixed-fibre realization to an actual
simplicial inverse, proving independence of representative/shrinking and
naturality under every original parameter map. The existing
`LashofActualDifferential.exists_fixed_fibre_recovery` is the precise reuse for
the regular-side identity: when started from Dg it recovers the SAME g on one
uniform spatial neighborhood. On the formal side, the deformation must be
natural enough to yield `SSet.Homotopy`, not merely a separate existential H
for each F. These requirements must remain explicit in the later terminal.

Nor does a singleton comparison automatically give the horizontals for an
entire original cell/attaching region or X=univ. Such a step needs its actual
domain-contraction/restriction comparison. The read sources provide no license
to replace that original spatial set by `{0}` in the final application.

This task does not duplicate DS027: here the base contraction collapses to 0
and is not an ambient homeomorphism; only the translated physical fibre is
injective. DS027 transports both physical points through a supported ambient
isotopy and fixes the original trace. No intermediate regular evaluation
outside its real domain is justified by either construction.
