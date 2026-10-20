# Actual regular embedded interval arcs in an open four-manifold region

Status: **AUTHOR_COMPILED_ALL54_STD3**. The complete requested producer is
proved and actually compiled. It does not require a given smooth/regular
curve, relative regular seed, embedding or point-correction operator.
Independent assembled semantic acceptance remains separate.

## Exact final theorem

`Poincare4D.ActualFourDimensionalEmbeddedArc.exists_regular_embedded_arc I4`
takes a genuine boundaryless smooth four-manifold, with
`I4 : ModelWithCorners ℝ (Fin 4 → ℝ) H`, `[IsManifold I4 ∞ M]`,
`[T2Space M]`, `[I4.Boundaryless]`, and only these geometric inputs:

```lean
{D : Set M} (hD : IsOpen D) {p q : M} (hpq : p ≠ q)
(hjoin : JoinedIn D p q)
```

It produces exactly

```lean
∃ γ : ℝ → M,
  ContMDiff 𝓘(ℝ, ℝ) I4 ∞ γ ∧ γ 0 = p ∧ γ 1 = q ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ D) ∧
  Set.InjOn γ (Set.Icc (0 : ℝ) 1) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1,
    mfderiv 𝓘(ℝ, ℝ) I4 γ t (1 : ℝ) ≠ 0
```

The final elaborated signature is printed in `build/Audit-001.log`.
Smoothness is on the whole real line, including at both endpoints. The
endpoint equalities are the original exact `p,q`, rather than nearby
points. The theorem concerns the boundaryless physical-end manifold; no
corresponding unsupported endpoint assertion is made for the capped
native manifold with boundary.

## Actual construction from the supplied continuous path

1. `exists_continuous_periodic_loop` takes the actual path supplied by
   `JoinedIn`. It composes that path with the continuous interval parameter
   `(1 - cos (2πt))/2`. This makes a continuous period-one forward/back loop
   whose value at `0` is exactly `p`, whose value at `1/2` is exactly `q`,
   and whose whole range lies in `D`. No differentiability of the supplied
   path is inferred.
2. The actual reference smooth-loop approximation proof is applied with
   empty fixed sets, producing a genuinely smooth periodic loop. A second
   application, now of the previously proved four-dimensional embedded
   periodic-loop supplier, produces nonzero velocity everywhere and
   injectivity modulo integer translations. It consumes the fixed prior
   `n=5` engine at commit `5ed432110ef05ee85102d3640d3be73f9f5476c3`.
   That engine is not recompiled or reproved in this task.
3. Both approximations preserve `D` and independently prescribed open
   neighborhoods of the samples at `0` and `1/2`. The proof uses actual
   open diagonal relations
   `(V × V) ∪ (Aᶜ × univ)`, for a closed set `A ⊆ V`. For the range
   constraint, `A` is the compact, hence closed, range of the current
   continuous periodic loop. For an endpoint constraint it is the relevant
   singleton. Intersecting three such relations preserves the open target
   and both endpoint neighborhoods at each step. No unjustified composition
   of two arbitrary approximation relations is used.
4. Since `p ≠ q`, Hausdorff separation gives disjoint open endpoint
   neighborhoods. Their intersections with `D` provide disjoint correction
   regions. In each region, `exists_local_supported_correction` constructs
   an actual diffeomorphism which sends every sufficiently nearby sampled
   point exactly to the desired original point. The two supports are
   compact and lie in those disjoint regions. The first correction fixes
   the other sampled endpoint; the second fixes the already-restored first
   endpoint. Both corrections preserve `D`, proved using their actual
   inverse and the identity outside their support.
5. Their composition restores the original endpoints exactly and preserves
   smoothness, immersion and modulo-ℤ injectivity. `halfArc c t = c(t/2)`
   extracts the first half-circle on `[0,1]`. Equality at two parameters
   gives `s/2 = t/2 + k`; the interval bounds force the integer `k` to be
   zero, proving actual `InjOn` on the closed interval. Nonzero velocity
   follows from the differential of the genuine real scaling
   diffeomorphism and one-dimensional linearity. Endpoint derivatives are
   nonzero; no constant-time collar or flattened endpoint was introduced.

## Point-correction proof and reference provenance

The local correction works for the actual general `I4,M`, without an
inner-product assumption on the sup-norm coordinate space `Fin 4 → ℝ`.
It composes the original extended chart with the actual continuous-linear
equivalence to `EuclideanSpace ℝ (Fin 4)`. A smooth compactly supported bump
displacement with uniform derivative norm at most `1/2` gives a genuine
Euclidean diffeomorphism by the existing small-displacement inverse-function
argument. The already-compiled partial-chart-supported-extension theorem
then gives the actual manifold diffeomorphism and its two-sided support
laws. This avoids introducing an unproved global flow supplier.

`LOCAL_CORRECTION_PROVENANCE.json` records source hashes and relevant lines
of the existing single-map Lipschitz-perturbation inverse argument and the
existing chart-supported point-motion argument. The latter is generalized
from its orientation-specific three-dimensional presentation by dropping
the orientation conclusion, using an actual Euclidean four-chart, and
using the small bump displacement. The new local proof is compiled and
audited; no desired correction diffeomorphism is a premise.

`ReferenceSmoothLoopApproximation.lean` extracts the exact reference
`exists_smooth_rel_euclid`, `exists_smooth_cell_step`, and
`exists_smooth_loop_approx` proofs from GeneralPosition.lean, including the
original `omit [T2Space M]` binders. Already-compiled cell-cover and periodic
neighborhood helpers are imported from the previous reference extraction.
`SMOOTHING_REFERENCE_EXTRACTION.json` records original paths, source hashes
and proof-segment line/hash bindings. The three reference mathematical
statements/proofs are unchanged; only imports and the surrounding section
context are supplied locally. The reference sources remain read-only.

Reference proofs retain their DG attribution. Codex's new contribution here
is the actual path-to-loop/open-target bridge, the supported four-dimensional
endpoint correction adaptation, and the complete exact-endpoint interval-arc
consumer. Compiler ownership counts below are coverage figures, not claims
that borrowed reference proofs were newly discovered by Codex.

## Actual compiler and all-owned audit evidence

Observed compiler: official Lean 4.35.0, arm64-apple-darwin24.6.0, commit
`eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Release.

| New mathematical module | Successful receipt | Owned declarations |
|---|---|---:|
| `ReferenceSmoothLoopApproximation` | `ReferenceSmoothLoopApproximation-002` | 19 |
| `ContinuousLoopToEmbeddedLoop` | `ContinuousLoopToEmbeddedLoop-004` | 8 |
| `LocalSupportedPointCorrection` | `LocalSupportedPointCorrection-004` | 10 |
| `RegularLoopHalfArc` | `RegularLoopHalfArc-002` | 15 |
| `ActualFourDimensionalEmbeddedArc` | `ActualFourDimensionalEmbeddedArc-001` | 2 |
| all-owned audit | `Audit-001` | **54 total** |

Every successful receipt has exit code `0` and stable source. The final
arc's first actual compilation has an empty log. The other mathematical
logs are empty except the half-arc module's truthful unused-section-variable
warning for the intentionally retained `I4` interface parameter in its
pure set-injectivity helper. This warning is not an error or a missing
proof, and the module is not advertised as having an empty log.

`Audit-001` traverses all module-owned declarations, including private and
generated/internal declarations and globally named proof helpers generated
in the caller module. All 54 pass transitive axiom checks permitting only
`propext`, `Classical.choice`, `Quot.sound`; owned axioms, unsafe/partial and
`implementedBy` declarations are rejected. Separate `#print axioms` for
the final theorem also reports only the standard three.

Final arc source SHA-256:
`ff715e332564c6ebf2d860366ec196833f27777d8b7fe5eb5f10d81b3b7f905d`.
`COMPILATION_BINDINGS.json` verifies final sources, environments, logs and
output objects against the actual successful receipts; it records direct
object resolution and matches the prior frozen engine sources/objects to
their already-successful receipts. No existing engine or library dependency
was rebuilt. Failed local drafts/receipts are preserved truthfully as
history. `READY_FOR_COMMIT.json` binds the final sources and deliverables.

## Actual consumer and remaining obligations

The root's `exists_original_controlled_open_end_paths R` supplies actual
paths in previous open physical-end regions, using a genuine intervening
compact buffer. This theorem's `open D` and `JoinedIn D p q` inputs thus
have an actual original-data consumer; the present task does not duplicate
or replace that layer. With distinct feet, its protected paths now yield
regular embedded boundary interval arcs with exact endpoints.

The interval-arc node is complete in the stated general boundaryless
four-dimensional scope. Neat level feet, prescribed endpoint tangent/normal
data, framed tubes, disjoint finite arc families and the relative handle
exchange remain later obligations. No same-stage π₀ injection, Whitney/DET,
cancellation, proper product or original Poincare completion is claimed.
Only the exclusive new task scope was written. No Git/index, Engine,
synced/reference source or other writer's source was changed.
