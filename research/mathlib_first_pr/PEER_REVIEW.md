# Independent AI semantic review — first Mathlib PR

Verdict: **semantic PASS, no correctness blocker or required source change found**, for the exact final source SHA-256
`55e29387fe086cfb699af2f1210fab50edf613760aacbb6e28015b78207867fb`.
The author independently confirmed this final hash and that the proof source is frozen. The same hash was read before and after this review. Base checkout: `4c71e7e7e5f99e938e520c4242aaf2522a594953`.

This is a separate AI mathematical/API review, **not a human review**, fresh kernel build, linter run, cache validation, PR-overlap search, or upstream acceptance. I did not run Lake/cache or edit the author source. The root is separately checking complete-source compilation and actual consumers against the current-base official cache. Those results must remain distinct from this semantic verdict.

## Exact inspected change and inherited assumptions

The diff adds57 lines containing exactly two declarations after `ContinuousLinearMap.isOpen_injective` in `Mathlib/Analysis/Normed/Module/FiniteDimension.lean` (current lines277–332). It removes no existing statement, proof, import, or attribute and adds no new import, option, axiom, definition, or instance.

I read both complete new proofs, the enclosing `CompleteField` variables, the original single-map anti-Lipschitz and openness proofs, the actual `IsCompact.induction_on` contract, and the operator-norm/anti-Lipschitz interfaces used. I also read the proposed Smoke examples and HUMAN_REVIEW_GUIDE, but reconstructed the proof independently rather than relying on the guide's verdict.

The full scalar/space assumptions inherited by both new declarations are:

- `𝕜` is a `NontriviallyNormedField` with `CompleteSpace 𝕜`;
- E and F are arbitrary-universe normed additive commutative groups and normed spaces over that same field;
- E is finite-dimensional over 𝕜;
- the parameter X is an arbitrary topological space, s is compact, A is operator-norm continuous only on s, and each A(x) for x in s is injective.

There is no target completeness, target finite-dimensionality, scalar Archimedean/properness/local-compactness assumption, parameter separation/metrizability assumption, nonempty-set assumption, or separate nontrivial-source assumption. Source completeness follows from the inherited complete-field finite-dimensional setup, rather than being silently demanded as an extra parameter. In particular the proof does not incorrectly use compactness of a unit sphere over an arbitrary complete field.

## First theorem: actual compact-family uniform lower bound

`IsCompact.exists_pos_le_norm_apply` states
`∃ m > 0, ∀ x ∈ s, ∀ u, m * ‖u‖ ≤ ‖A x u‖`.
The quantifiers put the same real m before every parameter and vector.

At a fixed x, the existing `LinearMap.exists_antilipschitzWith` supplies a positive NNReal K, including the subsingleton-source case. Its actual anti-Lipschitz bound gives `K⁻¹ * ‖u‖ ≤ ‖A(x)u‖`; positivity of K justifies the inverse. Set the local constant to `m_x = K⁻¹ / 2`.

For every y with `‖A(y) - A(x)‖ < m_x`, the operator-norm estimate and the triangle inequality give
`‖A(y)u‖ ≥ ‖A(x)u‖ - ‖(A(x)-A(y))u‖ ≥ (K⁻¹ - m_x)‖u‖ = m_x‖u‖`.
The code only weakens the strict error to a non-strict inequality here, which is sufficient for the claimed lower bound, including u=0. `ContinuousOn` produces that set as an actual `nhdsWithin s x` neighbourhood.

The precise native compact induction requires restriction stability, finite-union stability and such within-neighbourhood witnesses. Restriction retains a constant; union uses the minimum of two positive constants; the empty case explicitly takes1. Thus it correctly obtains a single positive lower bound without a hidden global-continuity or nonempty-set assumption. The local estimate holds even for y outside s when the displayed operator-norm condition happens to hold, so its neighbourhood witness does not improperly use injectivity of A outside s.

## Second theorem: a uniform perturbation threshold before B

`IsCompact.exists_pos_forall_injective_of_norm_sub_lt` states
`∃ ε > 0, ∀ B, (∀ x ∈ s, ‖B x - A x‖ < ε) → ∀ x ∈ s, Function.Injective (B x)`.
The threshold is selected before the whole perturbing family B. B is not assumed continuous, and the proof does not use continuity of B.

Take ε to be the first theorem's m. If B(x)u=B(x)v and u≠v, then w=u-v has positive norm, B(x)w=0, and
`m‖w‖ ≤ ‖A(x)w‖ = ‖(B(x)-A(x))w‖ ≤ ‖B(x)-A(x)‖‖w‖ < m‖w‖`,
a contradiction. The two existing linear-map norm identities are used in the correct direction. Strict `< ε` is essential to this argument and is actually present in the statement. The result does not overclaim a new uniform lower bound for every discontinuous B from these pointwise strict margins; it claims only injectivity, exactly as proved.

## Degenerate cases and assumption audit

- Empty s or empty X: the first proof's explicit empty witness1 works, and both conclusions outside s are vacuous. No arbitrary point is selected.
- Zero-dimensional/subsingleton E: the reused anti-Lipschitz theorem explicitly handles that case with K=1. The zero map is allowed and injective when its domain is subsingleton. No illegal use of a nonzero unit vector occurs.
- Zero/subsingleton target F: allowed; a nonempty injective family then forces a subsingleton source as expected. No `Nontrivial F` is smuggled in.
- Vectors of norm zero: E is genuinely normed, so the second proof invokes positivity only after u≠v; the first estimate also covers zero vectors.
- Infinite-dimensional or incomplete F: the proof uses neither a target inverse on all F nor a completeness/finite-dimensionality theorem for F. It uses the actual finite-dimensional range of each injective map, as supplied by the existing Mathlib theorem.
- Scalar completeness is meaningful, not an obviously dispensable accident of the section. For example over the incomplete field Q, the bounded injective Q-linear map `(x,y) ↦ x + sqrt(2)y` from Q² with its usual norm into R has no positive lower norm bound: rational approximations to `-sqrt(2)` applied to `(q,1)` contradict one. This is a mathematical scope check, not an additional Lean theorem or new formal counterexample in this PR.

No unnecessary correctness hypothesis was identified within the requested standard normed-space API. More general seminormed/source formulations would need separate care and are not required for this small contribution.

## Reuse, duplicates and API judgement

The original library already supplies the single-map positive anti-Lipschitz bound, the injective iff anti-Lipschitz theorem, and openness of the injective continuous-linear-map locus. The new proof actually reuses the first of these; it does not recreate the finite-dimensional norm-equivalence argument. The second result is a compact-family uniform specialization of that open-locus phenomenon. It could alternatively be obtained through compact image plus a uniform neighbourhood inside the open injective locus; the present short proof economically reuses the new quantitative lower-bound result.

Read-only `rg` searches covered the current FiniteDimension file, normed module/operator areas, topological finite-dimensional module area, and compact-neighbourhood/thickening APIs. They found no existing direct compact-family theorem with either new statement. The existing general norm/anti-Lipschitz equivalence and compact thickening tools are related lower-level ingredients, not a duplicate uniform-family interface. This is a bounded local duplication check, not a mathematical novelty claim or a search of every open PR; the separate PR search remains authoritative for overlap.

Placement immediately after the injective-locus openness theorem is coherent with the inherited assumptions and the intended uses. The names expose compact uniform estimates and fit the present namespace style. No new import is required. Upstream maintainers can reasonably prefer a different name, a more quantitative follow-up, or a compact-open-set proof for the second lemma; none is a mathematical blocker. This review does not promise merge or substitute for the human submitter's understanding of the proof and design.

## Acceptance boundary

The semantic PASS is bound only to the frozen hash above. Any mathematical source change invalidates this exact verdict until its diff is reread. Source/build/linter/consumer success and publication readiness are separate root/author obligations. The source is a classical compact-family functional-analysis API contribution, not evidence that the original Poincare/Casson/DET problem is solved.
