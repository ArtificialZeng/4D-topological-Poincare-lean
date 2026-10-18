# Independent mathematical audit of `FiniteShrinking.lean`

Audit performed read-only on the 345-line source present on 2026-10-16.
The author agent is separately responsible for compiling the file and repairing
Lean API/elaboration errors. This note does not claim that source inspection is
a replacement for compilation or the kernel axiom audit.

## Exact scope

`nearHomeomorphism_of_finite_singularValues` concerns continuous surjections
`f : S⁴ → S⁴` for which the set of target values having two distinct preimages
is finite. Its conclusion is uniform approximation, to every positive error,
by actual homeomorphisms `S⁴ ≃ₜ S⁴`.

This is a finite shrinking theorem. Both its domain and its codomain are
already the standard sphere. It does not identify an arbitrary homotopy
4-sphere with `S⁴`, does not establish that a general map has finitely many
singular values, and does not handle an infinite tame zero-dimensional set of
singular values. Those larger claims cannot be inferred from this theorem.

## Definition and surjectivity

`SingularValues f` is exactly `{y | ∃ x x', x ≠ x' ∧ f x = y ∧ f x' = y}`.
There is no surjectivity hidden in this definition. Surjectivity of `f`, of its
post-compositions, of the collapse map, and of the residual factor is supplied
or explicitly derived at each use. No custom proposition storing the desired
final theorem is passed as an input.

## Fiber cellularity from two-fiber recognition

For a chosen value `p`, finiteness makes the complement of
`SingularValues f \ {p}` an open neighborhood of `p`. A Euclidean chart is
chosen inside that neighborhood. Its range is proper because `ℝ⁴` is
noncompact and the sphere is compact. Collapsing the complement of the chart
produces a sphere self-surjection whose fibers have the explicit description

`x = y ∨ (x,y ∈ A) ∨ (x,y ∈ B)`,

where `A` is the preimage of the chart complement and `B = f⁻¹{p}`. Distinct
points mapping to a value in the chart must map to `p`, because all other
singular values were excluded. This proves the claimed fiber description.

`A` and `B` are compact, nonempty, disjoint, and do not cover the source. The
last claim uses a nonzero vector in `ℝ⁴` and surjectivity of `f`, so it is not an
unjustified generic zero-dimensional claim. The imported Brown two-fiber
recognition theorem therefore applies and yields cellularity of `B`. The
repository's definition of cellularity is a decreasing sequence of genuinely
embedded closed 4-cells with nested interiors and intersection equal to `B`.

## Quotient factor and removal of one singular value

The private factor lemma chooses a set-theoretic right inverse `r` of the
continuous surjection `q` and sets `g = f ∘ r`. Continuity of `r` is neither
claimed nor used. The exact-fiber property of `q` proves `g ∘ q = f`.
Since `q` is a continuous surjection from compact Hausdorff `X` to Hausdorff
`X`, it is a quotient map, so continuity of `f` implies continuity of `g`.

Surjectivity of `g` follows by lifting a preimage under `f` and then applying
`q`. If `a ≠ b` are in the same fiber of `g`, their chosen lifts `r a` and
`r b` are distinct because `q ∘ r = id`. They witness a singular value of `f`.
That value cannot equal `p`, since then the exact-fiber rule for `q` would give
`a = b`. Thus the residual set is contained in `SingularValues f \ {p}`.

## Finite induction and composition

The induction is over a finite *upper bound* `P` on the singular-value set.
The empty case proves injectivity; compactness, Hausdorffness, continuity, and
surjectivity then give a homeomorphism. In the insertion case the selected
fiber is cellular, a continuous sphere self-surjection collapses precisely
that fiber, and the factor has singular values contained in the smaller set.
The induction remains valid if the inserted point was not actually singular.

Uniform near-homeomorphisms compose using a homeomorphism approximating the
second map. Its uniform continuity on the compact intermediate space supplies
the required tolerance for the first approximation. This proof needs no
unproved continuity assumption on either approximated map and has the correct
composition order `g ∘ q = f`.

## Finding

No mathematical circularity, missing surjectivity assumption, or induction
gap was found in this source inspection. The finite hypothesis and the fact
that both spaces are already standard spheres are material scope limitations.
Successful Lean compilation and absence of `sorryAx` are separate required
verification steps.

The author subsequently completed the Lean 4.35.0-rc3 build. An independent
kernel import and axiom check was then run against the generated module:
`FiniteShrinkingIndependentKernel.lean` checks the fiber-cellularity theorem,
the finite shrinking theorem, and near-homeomorphism composition. All three
report exactly `[propext, Classical.choice, Quot.sound]`; the audit process
exited 0. See `finite-shrinking-independent-kernel.log` and its `.exit` file.
