# Actual Euclidean point comparison: root assembly review

Verdict: no semantic defect found in the frozen root assembly or the
independently authored simplicial inverse. The final theorem supplies
actual two-sided simplicial homotopy inverse data for the original
differential on germs at `{0}`, with source and target both `E`.

## Reviewed source and execution evidence

- `actual_equivalence/ActualPointHomotopyEquivalence.lean`:
  SHA-256 `97cf78ac930661c42b55c24c4da4b84dcf2ddb7637d3d1a1f58b392d30972b5d`.
  The current source matches `build/ActualPointHomotopyEquivalence-003.json`.
  Official Lean 4.35.0 exit 0, 3.24 seconds, no warning/error diagnostics;
  all four printed terminals use only the standard three axioms.
- `simplicial_inverse/SimplicialPointInverse.lean`:
  SHA-256 `1eb7b0e05529cf07552bc817eef947bb09f81febdda576265086dbcfd4416173`.
  It matches `build/simplicial-01.json`: official Lean 4.35.0 exit 0,
  no warning/error diagnostics; both printed terminals use the standard
  three axioms.

Here “standard three” means `propext`, `Classical.choice`, `Quot.sound`.
The earlier assembly-001 proved only its then-current first two terminals;
the final review uses assembly-003. No Lean rerun or library audit was made.
The additional `actual_equivalence/EuclideanFourPointCheck.lean` reader,
hash `57ace6a48ad7362b676e6412eab9b544a30850896eeb15d028e1eeddb9bd0a3d`,
instantiates the actual theorem at `EuclideanSpace ℝ (Fin 4)`. Its matching
`build/EuclideanFourPointCheck-001.json` and `.log` record official 4.35
exit 0, no diagnostics, and the standard three axioms. This checks the
intended nonempty four-dimensional model, not a general target or spatial cell.

## Mathematical assembly

`pointInverseMap` has the original formal simplicial set as domain and
the original regular simplicial set as codomain. Its components are the
quotient-defined `pointInverse`; naturality uses its proved continuous
parameter naturality on every simplex-category map, including degeneracies.
`differential_comp_pointInverse` is the literal identity on the original
regular complex, with no inverse or naturality certificate supplied.

The root's `inverse_differential_normalizer` applies the actual canonical
normalized-endpoint equality componentwise. This relates the normalizer
of an arbitrary original formal germ to the normalizer of the differential
of its canonical regular inverse, not a newly chosen unrelated witness.

The regular-side homotopy is constant after rewriting by the strict
retraction. For the formal side, write `a = pointInverseMap ≫ differential`.
Precomposing the actual `id → normalizer` homotopy by `a` gives
`a → a ≫ normalizer`. The proved equality identifies this target with
`normalizer`. `KanHomotopyJoin.join` then joins it to the original
`id → normalizer`, with exact final orientation `a → id`.

The joining step produces a genuine homotopy: the common-target
homotopies become actual edges of the internal mapping simplicial set;
an outer Kan horn produces the reverse edge and an inner horn their
composite. `edgeHomotopy` returns a map on the original simplicial cylinder
with the exact endpoints. Only the target's Kan property is required;
here it is the existing actual `formal_kan` instance, not a supplied filler
or inverse assumption. No arbitrary collection of parameter paths is
substituted for this simplicial homotopy.

Consequently `actual_point_differential_homotopy_equivalence` explicitly
produces the inverse map and inhabitants of both required homotopy types.
Its assumptions are finite-dimensional real inner-product `E`; its spatial
set is exactly `{0}` and its target is exactly `E`. It has no desired
equivalence, inverse, or homotopy premise.

Supporting source/interface checks used:
`canonical_normalization/CanonicalNormalization.lean`, hash
`010e9802ae620343a635f41bf1b4abf864a6ac9983c72c5b5018f6714b728d34`, and
`kan_homotopy_join/KanHomotopyJoin.lean`, hash
`12216492d753c9e4ff0140087172e8617809a96e8aef1f763c027a2df61dc0c3`;
their matching successful records are
`canonical_normalization/build/CanonicalNormalization-001.json` and
`kan_homotopy_join/build/join-01.json`. The actual Kan
instance and the mapping-edge conversion endpoints were also checked as
interfaces; their old proofs were not re-audited.

## Exact general-target boundary

This does **not** yet prove the point comparison for arbitrary charted
target `Q`. `LocalPointInverse`, its uniqueness/canonical inverse, and
`pointInverseMap` currently have target `E`. The already general-target
ambient contraction cannot remove that restriction by itself.

The smallest missing producer is the general-target version of
`exists_regular_point_inverse`: from original
`F : FormalRepresentative (E := E) A E Q {0}`, produce an actual regular
representative `g : LashofRegularGerms.Representative A E Q {0}` and one
open `W` containing zero, contained in both domains, with original center
values and **both** source memberships plus equality of the original
formal value and the selected ambient differential at every `(a,0;0,y)`
for `y ∈ W`. Retain compact Hausdorff `A`, finite-dimensional real
inner-product `E`, and `TopologicalSpace Q` / `ChartedSpace E Q`.

A concrete reusable route exists: the original source tube gives the
jointly continuous map `g(a,y) = (F(a,0;0,y)).2`; fibre injectivity gives
slice injectivity. The existing
`ParametricManifoldEmbedding.regularFamily` already handles an arbitrary
same-model target manifold, so no common target chart or global base-map
extension needs to be assumed. A second actual tube for the selected
ambient differential supplies its source membership. This is an interface
and source-backed implementation route, not a proved general-target result
in this review. No new branch or proof was started.

The reviewer authored the consumed ambient contraction, descent, and
simplicial contraction; none is independently reviewed here. Their root
review is separate. This report covers the new assembly and inverse use,
not a full independent audit of all prerequisites. No global smoothing,
larger spatial-set comparison, or full original theorem is claimed.
