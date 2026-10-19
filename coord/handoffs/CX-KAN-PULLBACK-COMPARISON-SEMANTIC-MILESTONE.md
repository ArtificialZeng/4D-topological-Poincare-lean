# CX-KAN-PULLBACK-COMPARISON: semantic milestone review

**Verdict: PASS for the stated generic strict Kan-pullback comparison theorem.**
No mathematical objection was found within this bounded review. This does not
mark the higher-handle application, smoothing, or Freedman theorem proved.

Reviewed proof commit:
`f5c4cd909a4261f6d9ba12d3b05eac288da1804b`.
Reviewer: Codex subagent `/root/claude_next_geometry` (not the proof author).
Date: 2026-10-19. No source edits, state changes, rebuilds, or Git commits were
performed for this review. The five reviewed Lean sources in the current
worktree have no diff against that proof commit.

## 1. Contract and terminal agree

`PullbackComparisonContract.lean` defines `InverseData f` by an actual inverse
morphism plus two original `SSet.Homotopy` values, with composites `f ≫ inv`
and `inv ≫ f` homotopic to the respective identities. It is not a renamed
weak-equivalence predicate or an assumed pullback inverse.

`ComparisonGoal` quantifies the original spans `p,g` and `p',g'`, all six Kan
objects, fibrations on exactly `p` and `p'`, three inverse-data packages for
`a,b,c`, and the two strict commuting squares. Its conclusion is inverse data
for Mathlib's literal `pullback.map p g p' g' a b c sqA sqB`.

`KanPullbackComparison.exists_pullback_inverse` (lines 17–34) matches all of
those inputs and that exact conclusion. `comparisonGoal` (line 37) is the
direct assignment `@exists_pullback_inverse`, so there is no changed target.
The unpacked terminal (lines 41–56) retains that same literal map, and returns
both original interval homotopies with the correct source/target identities.

No fibration on `g` or `g'`, preexisting pullback inverse, Kan hypothesis on
the pullbacks, global ModelCategory structure, or right-properness theorem
has been added. Some intermediate lemmas need fewer Kan hypotheses; the final
contract deliberately retains the original six-Kan specification.

## 2. Construction of the right inverse is exact

`PullbackRightInverse.exists_right_inverse` sets
`b₀ := pullback.snd p' g' ≫ hb.inv`, giving an actual B-component and its
chosen homotopy `HB` after applying `b`. `sqB` and the target pullback equation
supply the base homotopy with the required endpoints.

The consumed `LashofComparison.exists_comparison_of_homotopy_equivalences`
interface takes the actual fibrations `p,p'`, inverse data on `a,c`, the
strict square, arbitrary parameter `K`, and this chosen base homotopy. It
returns an A-component `a₀` with the literal equation `a₀ ≫ p = b₀ ≫ g`,
and an actual A'-homotopy whose projection is exactly the chosen base
homotopy. Thus `pullback.lift a₀ b₀ ha₀` is justified. The two projected
homotopies satisfy the literal compatibility equation required by
`pullbackHomotopy`; gluing supplies `r ≫ F ~ id`, not only a class-level
or pointwise inverse statement.

## 3. Homotopy reflection does not confuse classes with maps

`PullbackHomotopyReflection.reflects_homotopy` allows an arbitrary original
simplicial parameter `K`. The image homotopy is projected to A' and B'.
Actual inverse homotopies induce equivalences of the actual mapping
fundamental groupoids. Fullness and the existing Kan single-edge
representative theorem give source component homotopies `HA,HB` with the
prescribed image classes. They are not yet treated as strictly compatible.

The two squares and target pullback equation identify their projected classes.
`pathArrow` retains endpoints while transporting these equalities. Faithfulness
for the mapping-groupoid functor induced by `c` then gives equality of base
path classes with the original source endpoints (lines 75–90).

The decisive step is lines 91–97: `KanExactEdge.exists_exact_edge_lift` is
applied to the actual map `(ihom K).map p`. It retains both endpoints and
produces an edge whose projection is **literally** the chosen base edge.
`homotopyEdge_map_edge_eq_iff` turns this literal edge equality into the
whole-homotopy equation. Only after this correction is the strict pullback
homotopy formed. This closes the class-versus-map issue.

The needed internal-Hom fibration and Kan instances are Mathlib's actual
instances in `AnodyneExtensions/PushoutProduct.lean` lines 143–160. They need
only the stated fibration and target Kan assumptions, not extra restrictions
on the parameter object.

## 4. The left inverse and absence of a circular input

With the constructed `r` and `Hr : r ≫ F ~ id`, precomposition by `F`
gives `(F ≫ r) ≫ F ~ id ≫ F`. Applying the independently proved reflection
lemma to `F ≫ r` and `id` gives `Hl : F ≫ r ~ id`.
`InverseData.mk r Hl Hr` therefore has both required directions. The final
step does not assume injectivity on homotopy classes: reflection was proved
in the preceding module from the original three inverse-data packages.

The reviewed import chain is contract → tools → right inverse/reflection →
terminal. The consumed GeneralComparison and KanExactEdge sources do not
import this new module or its contract; their inspected signatures do not
include the desired pullback-equivalence conclusion. No cycle or hidden
instance supplying that conclusion was found.

The `False.elim` terms in `rel` fields discharge only the empty bottom
subcomplex: Mathlib `SSet.Homotopy` is the relative homotopy construction for
`⊥`, with actual map `X ⊗ Δ[1] → Y` and the two actual endpoint equations.
They are not contradictions in the six-object hypotheses.

## 5. Evidence and independence limits

Read: all five new mathematical modules; the exact consumed GeneralComparison,
KanExactEdge, mapping-edge, Kan representative, and groupoid-equivalence
interfaces; the relevant Mathlib Homotopy/Fibration/internal-Hom definitions;
the final successful author receipts and all 14 recorded axiom-query outputs.
Those outputs list only `propext`, `Classical.choice`, `Quot.sound`.
No duplicate compilation, inherited-library audit, or whole-project scan was
performed. Kernel success is the author's recorded verification, not a fresh
independent rebuild attributed to this reviewer.

This is a separately executed semantic review by another subagent, not an
independent human-expert endorsement or a different-model experiment. The
reviewer shares project/team context and model provenance with the author,
but did not participate in writing this pullback comparison proof. Its
recent ambient-unit-ball lemma is unrelated and is not an imported premise.
The earlier comparison machinery was checked at the interfaces actually
consumed here; this review does not claim a fresh reconstruction of its
entire transitive proof library or an independent textual audit of Lashof.

## 6. Boundary of the accepted mathematical claim

The generic theorem is closed under its explicit ordinary categorical inputs.
To apply it to the original higher-handle problem, the project must still
supply the actual regular/formal complexes, the six Kan instances, the two
same-side geometric restriction fibrations, the three genuine differential
homotopy equivalences, the commuting squares, and the identifications with
the actual strict pullbacks. This theorem supplies none of those geometric
premises merely by having compiled. It also does not turn arbitrary weak
equivalences into supplied simplicial inverse data.

Recommendation: accept this generic comparison as a semantic milestone and
use it immediately at the existing higher-handle consumer. Record that
consumer separately once its actual geometric inputs are supplied; do not
count this generic result as full S2, smoothing, DET, or Poincare completion.
