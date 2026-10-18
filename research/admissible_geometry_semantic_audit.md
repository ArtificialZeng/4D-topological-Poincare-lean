# Semantic audit: actual cell maps and admissible shrinking-cell selection

Date: 2026-10-16. Source-contract and proof-logic review; no repeated large build.
The root-authored modules listed below were read against their actual dependencies.
The quantitative-cover dependencies were authored by this auditor, so this is
not a claim of a wholly independent audit of that entire dependency chain.

## Verdict

No blocking mathematical/semantic error was found in the inspected contracts
or proof logic. In particular, the new admissible cell-selection theorem gives
**actual tiny pairwise-disjoint flat closed cells** and whole-cell regularity /
whole-cell fiber-rectangle control. It no longer substitutes arbitrary disjoint
open regions for cells or tests regularity only at a center point.

This is not a completion claim for the full global shrinking step, its alternating
iteration, sphere-shrinking Theorem 9.1, or the Poincare benchmark. The inspected
local-replacement API still takes an actual stretching map and its geometric
containment/separation properties; any separate construction and global joining
of those inputs require their own current-state audit.

## 1. Actual inverse-image-cell map and boundary direction

`FlatReplacementCellMap.exists_localReplacement_map_of_flat_geometry` makes
all substantive source/target assumptions explicit:

- X has an actual homeomorphism to S4 and is compact metric;
- r and s are actual continuous surjections;
- the base cell is the image of a full R4 chart's closed unit ball;
- **the entire target base cell** is disjoint from Sing(s);
- the actual expanded boundary i(φ(sphere)) misses closure(Sing(r)).

The source parameterization of r^{-1}(i(B)) is constructed by the proved
narrow-collar / regular-preimage / Schoenflies chain. It is not inferred merely
from regularity of the boundary and is not assumed as a disk-recognition field.
The ambient source-sphere hypothesis needed by Schoenflies is passed as the
actual `eX` homeomorphism. The target parameterization is constructed by compact
continuous-bijection recognition over the whole closed regular base cell.
No Hausdorffness of a non-Hausdorff compact source is being silently substituted:
the continuous bijection to the Hausdorff regular base set itself supplies the
needed inverse continuity in that target-preimage theorem.

The boundary coordinates are compared with actual inverse-image boundary sets
using the established sphere-image formulas. The base boundary map goes in the
correct direction: source boundary to target boundary is
`s^{-1} ∘ i^{-1} ∘ r`. Consequently its inverse satisfies
`r(g^{-1}(y)) = i(s(y))`, which is exactly the identity needed by the local
replacement's piecewise base map. The existing radial extension then constructs
j and preserves these boundary values. There is no reversal of i and i^{-1}.

The target exterior-edge condition is proved from actual chart interior
containment and norm ≤1; it is not assumed to be the parameterized sphere without
proof. Full exterior collar data exclude extra ambient frontier components.

## 2. InnerFlatCell and retention of the outer chart

A positive radius ρ<1 is chosen from the compact coordinate preimage of the
actual compact core C. The radius sphere is disjoint from C because C already
lies strictly inside its radius-ρ ball. Supported avoidance is applied in the
open region φ(ball(0,1))\C. Hence the constructed H fixes all of C and the whole
complement of the outer open cell.

Injectivity plus fixing a region's complement proves that H preserves that
region as a set. Applying this to the outer closed cell and the whole chart
range justifies both retention equalities. The actual new chart H∘φ retains the
outer closed cell, while its radius-ρ sphere has boundary disjoint from the whole
obstacle A. Neither flatness nor zero-dimensionality of closure(A) is assumed.
The companion smaller-flat-cell theorem has the stated genuine ambient interior
and frontier formulas from `FlatCellTopology`.

## 3. AdmissibleDiameter and transposition

For a common singular value, equal-base compatibility forces every relation
point over it into the actual common inverse-image subspaces. The exact common
graph then identifies the right fiber with an actual singleton using the inverse
common-part homeomorphism. This is not an inference from small base fibers.

Away from the common part, failure of a strict point-pair distance bound at
positive δ creates an actual large r-fiber value. If the value is singular for r
but not common, it lies in the left-only part and contradicts the assumed
large-value exclusion. The proof obtains diameter ≤δ and uses δ<ε for a strict
final margin. It does not rely on an unbounded set's real-valued diameter being
an informative bound. The half-scale corollary preserves this positive margin.

Transposition swaps both actual sphere spaces, the base maps, full projections,
and the relation. Its common map is the actual inverse common map, transported
through the reversed intersection-order subtype equalities. Its graph proof is
correct in both directions. No future shrinking step is a transposition field.

## 4. AdmissibleTopology and compactness

The diagram structure contains actual sphere homeomorphisms; compact source and
target instances are derived from them where needed. Compactness is not being
assumed solely because the types are named sphere-like. The compact large-left
value set is obtained from the proved large-fiber compactness plus mutual closure
separation of the left and common singular parts. The left-only singular part
need not itself be ambient closed.

The argument establishing that a left-only value lies outside closure(Sing(s))
uses **both** primitive closure-separation conditions after decomposing Sing(s)
into right-only and common parts. Thus the subsequent regular neighborhood is
stronger than center-point nonsingularity for a reason explicitly present in
the hypotheses.

The open rectangle V_a is the compactness-derived rectangle neighborhood
intersected with the complement of closure(Sing(s)). Its entire inverse-image
product lies in N. No local trivialization of the singular r-map is used.

## 5. AdmissibleCellCover, including empty-index cases

The set C of positive-scale large left-only values is proved compact. The chosen
open cover is indexed by the **actual subtype C**, with each V_a obtained from
the previous theorem. The quantitative concrete-grid theorem is used to refine
that entire open cover. Therefore each final **closed** cell B_i is contained in
some V_a, giving both:

- B_i disjoint from closure(Sing(s)), hence whole-cell regularity;
- r^{-1}(B_i) × s^{-1}(B_i) contained in the original N.

The proof never replaces closed-cell containment by “its center is in V_a”.
The boundary avoids the whole singular union, not just the compact large subset.
The large trace in each cell is compact by intersecting the actual compact C
with the compact/closed chart cell. Its containment in the open cell follows
from the exact ambient frontier identity and boundary avoidance.

When C is empty, its subtype index may be empty. The choice of V_a is then an
empty function and the covering assertion is vacuous. The quantitative grid
proof filters to tiles actually meeting C, so the final finite family is empty;
all `Fin 0` conclusions are vacuous. No step assumes a point of C or chooses an
α from an empty open-cover index without a point requiring it.

For the nonempty case, the quantitative dependencies genuinely derive mesh and
movement tolerances from compact preimage boundedness, a positive image-thickening
margin, and continuity on a larger **compact coordinate ball**. They do not use
uniform continuity of the whole noncompact chart. Inverse displacement controls
which coordinate tiles can meet C after perturbation; forward displacement then
controls their images. The finite selected tiles all have explicit hit points.
The inward/second-avoidance step stays inside these already controlled tiles.

## 6. Honest remaining joining boundary

The primitive admissible structure records maps, closed full relation, intrinsic
regular singular parts, mutual closure separation, and an actual common graph.
Its initial graph diagram is constructed from a continuous sphere surjection;
empty initial common subspaces use their actual empty homeomorphism. It contains
no future replacement/shrinking/limit-existence field.

The local replacement constructs a new primitive admissible diagram from actual
flat-cell and stretching geometry. Its source r is unchanged and its left-only
part loses the retained core U. This is exactly the invariant relevant to a finite
sequence, but a **global finite patch sequence still has to be built and checked**:
protected regions, later cells' hypotheses, containment in N, and removal of the
entire original large-left set cannot be replaced by the existence of an
individual local operation. Alternating transposed shrinking and the eventual
closed-relation limit are further obligations. Nothing in the inspected source
claims that those steps or the original Poincare goal are already complete.

## Source fingerprints at audit snapshot

| Module under `formal435/Poincare4D/` | SHA-256 |
|---|---|
| `FlatReplacementCellMap.lean` | `26ed4c00df8f9a144d34a4e96f04a5b077e75e14a11d37ba12262037eb00f7dd` |
| `InnerFlatCell.lean` | `ec2f8618cf941764f3cae56fe40f0e127994e9d597c2e0adb35a652cbbaf4153` |
| `AdmissibleDiameter.lean` | `26290f4638af3f18762424b09d04fd0d939ca0e5957a9ffa2564e58a2a58725a` |
| `AdmissibleTranspose.lean` | `ef4be518ddbd4cbd8e01ae7d9d8bb254b504452fef80df646718d83d42793028` |
| `AdmissibleTopology.lean` | `64d143dd1b94d8381630fcfe47b6819e3195bf9d9437eedafff85c22544bf256` |
| `AdmissibleCellCover.lean` | `7592746dbd2626907fb4dd75b4a5fe5602e680ccf5a24e62b684651ab3599fe4` |
| `AdmissibleDiagram.lean` | `c1571bb6a91cd3a57482332ec5b033ef42f10e33adfa5e6ea9d80e74bbbe668c` |
| `AdmissibleLocalReplacement.lean` | `38babba87259407d193293b651cab4f9af20a56cf59befda6cb1974764ae1872` |
| `FlatCellTopology.lean` | `3137b0d2b51611169c4a12d55abc5d11ab34bd8b4af7fe2720dfb8c1f7bf775d` |
| `FlatCellPreimage.lean` | `48e8dfa17009a0f92e83c66d15432b5c6bed1793f2eccc67c9f1e708dfa4a67f` |
