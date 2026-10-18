# Independent review: compact triple and self-coincidence stability

**PASS; no correctness blocker or required source change.** I read all of
`CompactTripleAvoidance.lean` (84 lines) and `SelfCoincidenceStability.lean`
(104 lines), including all four public statements and proofs. The frozen
source hashes are respectively
`5c8fc63483a7e6870977b3af7785a2f82582dbb624f10070bd4ab5105b0f95ba`
and `d3ea01e50e3e3e5265f6748afc709a480913fa79c43541322f279d8232929018`.
No author, canonical or reference source was changed.

## Mathematical and interface review

`IsCompact.exists_pos_forall_ne_zero_of_norm_sub_lt` in
`CompactTripleAvoidance.lean:27` is valid for an arbitrary topological
parameter space and normed additive target. The continuous compact image lies
in the open complement of `{0}`; native compact thickening gives a uniform
positive margin. Only the original field needs continuity. The perturbed
field may be arbitrary, and an empty compact set causes no problem.

`IsCompact.exists_pos_forall_not_coincidence_triple_of_norm_sub_lt` at line 48
uses the actual pair of differences
`(δ z-f u, δ w-f u)`. With the ordinary maximum product norm, its perturbation
error is precisely bounded by the maximum of the two value errors, so the same
epsilon works. It changes both evaluations of the **same** map `g`. It
correctly preserves pre-existing avoidance on the specified compact triple
region; it does not produce initial avoidance, exclude mixed protected triples,
or assert a conclusion outside that region. No derivative, finite-dimensional,
or perturbed-map continuity assumption is hidden.

`norm_fderiv_prod_self_sub_self_le` in `SelfCoincidenceStability.lean:31`
computes the real difference of the two coincidence derivatives as
`(Dg_z-Df_z) ∘ fst - (Dg_w-Df_w) ∘ snd`. Both coordinate projections have
operator norm at most one. The sum bound is correct for the product maximum
norm, and it needs neither finite-dimensionality nor completeness.

`IsCompact.exists_pos_forall_injective_fderiv_self_coincidence_of_norm_sub_lt`
at line 74 applies compact regular-zero stability to the actual difference
map on `E × E`. Value error and derivative error are each bounded by the sum
of the corresponding two errors, so choosing half the original tolerance is
correct. The perturbation is only required to be differentiable at the two
projections of the compact pair set. Global `C¹` regularity is required only
for the old map; the target may be infinite-dimensional and incomplete.

The conclusion is injectivity of the coincidence differential at new zeros,
not generic surjectivity onto an arbitrary target. In the intended equal
dimension setting these coincide. If `E` is nontrivial, the old-regularity
premise cannot hold at a diagonal pair: the self-difference differential kills
the diagonal tangent space. Hence the actual consumer still needs its
previously established uniform separation to select an off-diagonal compact
pair region. This is a scope observation, not a defect. Both value and
derivative closeness are present; derivative closeness alone would not control
new zeros near previously nonzero values.

## Native reuse and contribution size

The targeted duplicate audit used both the pinned Mathlib commit
`56a005855ea17e0b0958f73ec801ae140b0a1679` and the read-only latest checkout
`fbc1661a327737928fe9d69b74f7deaa09eecfbc`. No exact packaged nonzero-field,
triple-stability or self-coincidence-stability statement was found in the
searched normed, compact, continuous-map and calculus sources.

The key existing results already supply nearly all the arguments:

* `Mathlib/Topology/MetricSpace/Thickening.lean:426`,
  `IsCompact.exists_cthickening_subset_open`, is directly used by the first
  helper. `IsCompact.exists_isMinOn` at
  `Mathlib/Topology/Order/Compact.lean:228` gives an alternative positive-norm
  minimum proof, with a separate empty-set case.
* `ContinuousLinearMap.opNorm_comp_le` at
  `Mathlib/Analysis/Normed/Operator/Basic.lean:408`, together with
  `ContinuousLinearMap.norm_fst_le` and `norm_snd_le` at
  `Mathlib/Analysis/Normed/Operator/Prod.lean:36,41`, could shorten the
  derivative-bound proof. Its current explicit pointwise bound is correct.
* The second self-coincidence theorem genuinely consumes
  `CompactRegularStability` instead of reproving compact injectivity openness.

These are useful small consumer APIs for finite compact-region perturbation
arguments. They should be presented as corollaries and estimates rather than
new Sard or transversality infrastructure. The mathematical audit does not
establish novelty beyond this bounded exact-API search.

## Independent small fresh gate

Session **68349** terminated with exit code 0. The verifier freshly compiled
`CompactRegularStability` as a prerequisite, then both reviewed sources into
an independent object directory, and queried all four reviewed public
declarations plus their complete types. All three source logs are empty;
all four declarations use only `propext`, `Classical.choice`, `Quot.sound`.
The reviewer authored `CompactRegularStability`; its fresh rebuild is an
explicitly separated prerequisite, not an independent self-review claim.

The environment removes the author research object directory and contains
only fresh peer objects, ordinary Mathlib/package objects, and the official
Lean 4.35 standard library. Frozen-source hashes match before and after. The
small evidence records the exact environment, configuration and direct native
import source/object bundles; it deliberately does not claim a new recursive
Mathlib build or a 4.36 independent review.

Evidence: `evidence_triple_self_stability_435/verification.json`,
`AxiomAudit.lean`, `AxiomAudit.log` and the three fresh source logs.
Reproducer: `verify_triple_self_stability.py`.
