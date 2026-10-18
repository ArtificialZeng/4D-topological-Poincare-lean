# Independent review: actual fold and whole-boundary restriction — PASS

Reviewer: `supported_avoidance`. Author: `geometry_replacement`.
New source order: `CutFoldAway`, `HalfRoofBoundary`,
`FoldBoundaryRecognition`, `FoldBoundaryHomeomorph` in
`research/cut_fold_boundary_homeomorph/`. The final manifest has 4 sources and
48 public declarations (18 + 3 + 7 + 20). This is an independent review of those
four sources; canonical prerequisite results are reused dependencies.

## Full-source semantic review

I read all four complete proofs before freeze, then re-read the final changed
last source. The first three match their pre-read hashes. During pre-freeze
review I pointed out the actual canonical import filename and the fold/ballFold
wrapper elaboration issue. The author made those fixes; I did not edit or
write any of these proof sources. The final source additionally records the
same-fold inverse formula. None of these changes weakens a geometric premise.

### The actual fold away from its complete cut

`parentAway` is the complement of the actual `cutSet`; `cutAway` is its full
preimage under the original `fold`. `cutAway_eq_compl_cocores` uses the complete
existing preimage theorem, so both **entire** co-core products are removed.

`foldAway` is literally the original fold restricted to these subsets. It is
a quotient map by restricting a proved quotient map over an actual open set.
Its injectivity is derived from `fold_eq_iff`: every alternative nontrivial
fiber has a co-core point in the removed preimage. A quotient map plus
injectivity yields the homeomorphism. No erroneous compact-bijection argument
on the noncompact away subsets is used, and no desired homeomorphism is an
input. The ball version composes with the same previously constructed
`CutParentBall.homeomorph`; its forward value is exactly `ballFold`.

### Roof and all half-outside points

`HalfRoofBoundary` proves the actual interior of the translated convex half
disk. Its private half-plane lemma uses a genuine open real projection after
translation, so the two weak side inequalities become the correct strict
ones in the interior. The gauge identity then gives
`time < 1 ↔ radial point ∈ interior shiftedHalf` for the actual roof, not a
prescribed endpoint value. Positivity and the strict upper bound for the
gauge are proved from the port radius and the real shifted half-disk.

`halfCollar_time_one_iff_outer` uses the necessary `base.re ≠ 0` condition.
It excludes the imaginary cut part of the roof and proves that time one is
exactly the original base-radius-three boundary. Without that off-cut
condition the statement would be false at the new cut face; the proof does
not silently omit it. The whole original normal disk, including zero and its
edge, remains in the statement, and neither Bool half is dropped.

### Whole quotient boundary recognition

`cutBall_mem_sphere_iff_gauge` refers to the same actual cut-ball homeomorphism.
On an arbitrary local-patch representative, both realized complex norms are
at most the original port radius R<1. Thus extended-cross gauge<1 is exactly
`norm first < r ∨ norm second < r`, the actual local interior predicate. Its
complement gives the whole local boundary equivalence, including signed
realization and outer ports.

On an arbitrary half-outside collar representative, the gauge of the actual
straight arm is
`max ((1+3*time)/4) (norm normal/r)`. Both entries are at most one, so gauge=1
means time one or normal norm r. The signed right arm uses the proved actual
signedSwap gauge invariance, retaining its complete complex coordinates.
The physical outside boundary is independently proved equivalent to original
base norm three or normal norm r. The roof lemma equates the two alternatives
under the genuinely required off-cut condition.

The terminal `cutBall_boundary_iff` uses `Quot.ind` on **any** CutSpace point,
with both local and Sigma half-outside branches. The latter is represented
through the full actual collar homeomorphism and its inverse. This is not a
theorem restricted to `cutFamily`, `cutTube`, central points, or selected arcs.
There is no atlas, manifold, collar-existence, or boundary-compatibility goal
provided as a new hypothesis.

### Actual S3 minus the two entire feet

`boundaryHomeomorph` restricts the already constructed actual ball-fold away
homeomorphism using the whole boundary iff above. Its source and target are
literal nested subspaces, and the explicit coordinate homeomorphisms only
exchange their subtype order. Continuity is for their actual inherited
topologies, not a newly assigned convenient topology.

`sphereFold : S3 → Space negative` is deliberately Space-valued. On the removed
feet it need not lie in the original physical boundary. The source does not
incorrectly make it BoundarySpace-valued on all of S3.
`preimage_sphereFold_cutSet` identifies the **full** preimage with the two
`sphereCocore` ranges. Those range over the complete `Cocore` product, not just
the smaller attaching disks or their boundary circles. Thus `sphereAway` is
the actual open S3 complement of both entire feet. `boundarySpaceAway` is the
actual open physical boundary with its whole cut removed.

`foldAwayBoundaryHomeomorph` composes these genuine homeomorphisms. The forward
value is the original `sphereFold` by the public exact formula. The final
inverse theorem proves that folding its inverse gives every original target
point. Both directions preserve the same whole fold; the result is not an
unmarked existence of some unrelated homeomorphism.

No mathematical blocker or correction is identified in the final source.
The scope is an off-cut boundary homeomorphism. It does not extend across the
removed feet, give whole-dumbbell membership in a chart, establish a global
bicollar or ambient standardness, or supply a preferred/Kirby framing.

## Independent kernel/axiom verification: PASS

The independent gate ran after I personally checked the author's actual final
PASS and matching frozen manifest. It cleared its own short-module object
directory and compiled all four sources in dependency order, without using the author's objects.
All 48 public declarations are queried from these fresh objects. Actual
recursive import headers, ordinary visible package sources, configuration,
checker, final-read hashes, and frozen manifest are recorded before/after.
The terminal `evidence/verification.json` is complete and **true**. Official
Lean 4.35.0 compiled all four complete sources with exit 0, zero warnings, and
empty diagnostic logs. All **48/48** public axiom queries resolve using only
`propext`, `Classical.choice`, and `Quot.sound`. The actual recursive import
closure has **5044 sources**, and **5082 total tracked hashes** are unchanged
before and after. All four final source hashes match the frozen manifest;
forbidden tokens and unresolved imports are both zero. No repair is requested.

No canonical, reference, author proof, configuration, or main audit source was
changed by this review.
