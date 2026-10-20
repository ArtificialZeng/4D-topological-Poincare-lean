# Independent bounded semantic review: controlled original closed-tail paths

Verdict: **PASS for the specified scope. No mathematical or receipt-binding
defect was found.** This is an independent source-level semantic review of
four modules, using their existing successful compiler and all-owned audit
receipts. The reviewer did not recompile sources or rebuild dependencies.

The reviewed source provenance is the parent-supplied root commit
`149b55cafac1d00c713d17c481731062cb804b28` for the two instant-push/path
modules, `f05fec679c182b0bad7c9620b3b82d37abcc032b` for the controlled closed
tails, and the frozen controlled-end-path source SHA-256
`8dbf787c5457d64768cfa2e8d1707c50f535846b73310fedd6e42d6ca7be7428`.
Only these sources, their pertinent already-proved interfaces, and bounded
existing receipt/object bindings were checked. No Git/index or Engine
operation was performed. The sole review output is this file.

The reviewer did not author the four reviewed modules. The review explicitly
does **not** inspect or accept the reviewer's own
`actual_retained_tail_finite_components` module / `301e32598`; its independent
review is assigned elsewhere.

## 1. Generic actual instant-push paths

Source: `../instant_push_path_components/source/InstantPushPathComponents.lean`.

The definitions and proofs at lines 12–54 construct real continuous paths,
without a local path connectedness premise on the closed space `A`:

- `pushPath H hzero x` has the exact target type `Path x (H (1,x))` in the
  subtype `A`, with the trajectory `t ↦ H(t,x)`, the actual `H(0,x)=x`
  source law, and its actual time-one endpoint. Thus the entire trajectory
  stays in `A` by the codomain of `H`.
- The time-one map `F : A → B` is produced from `hpositive`; its continuity
  is proved from the original `H`. It maps two points of one intrinsic
  `A`-component into one intrinsic `B`-component. The only local path
  connectedness assumption is `[LocallyPathConnectedSpace B]`. The theorem
  `pathComponent_eq_connectedComponent` is therefore applied in `B`.
- The resulting middle path is mapped through the continuous inclusion
  `B → A`, then concatenated with the original trajectory at the first
  endpoint and the reversed original trajectory at the second endpoint.
  The endpoint directions in this concatenation are correct.
- The stronger `isPathConnected_connectedComponent` conclusion is justified
  by a separate connected-image argument: every parameter lies in the
  connected component of `0` in the interval, and continuity of the actual
  path maps it into the connected component of its source. The path's
  **whole image**, rather than merely its endpoints, consequently stays in
  the original intrinsic `A`-component.

This is a genuine path producer, not a supplied `Joined`/path witness or an
inference that arbitrary closed subsets inherit local path connectedness.

## 2. Original retained components and both physical ends

Source: `../instant_push_path_components/source/ActualRetainedComponentPaths.lean`.

Lines 24–29 prove local path connectedness of the literal native
`CappedCylinder (U : Set P)` using charted `P`, the convex interval, and the
actual open capped-cylinder subset. Lines 37–46 form the actual strict open
tail `B = {z | R.inputs.level n < R.function z}` of the **same** original
`R`, establish its openness by the original function's continuity, and put
the inherited local path connectedness instance on this open `B` only.
There is no such instance or assumption on the closed weak tail `A` or on
the retained subset.

`original_regular_tail_push R n` supplies the real deformation, zero law
and positive-time range property. The proof uses the existing literal
`retained_component_eq R n x hx`, then
`connectedComponentIn_eq_image`, and maps the generic intrinsic component
path through `Subtype.val`. It therefore produces path connectedness of
the **actual same retained ambient component**, without changing `R`, its
function, its level or the component carrier.

The subsequent `JoinedIn` uses actual component membership of its endpoints.
`original_retained_both_end_path` consumes the existing actual both-end
intersection theorem and joins `bottom U p`, for `p : P`, to `top U q`,
for `q : U`, inside this same ambient retained component. The two physical
end types and maps are kept distinct and correct.

## 3. Controlled closed tails and all five variance clauses

Source: `../actual_controlled_closed_tail_exhaustion/ActualControlledClosedTailExhaustion.lean`.

The theorem calls `exists_original_controlled_filled_exhaustion R` once and
selects `j(n) = k(2*n)`, `F(n) = E'(2*n)`. Strict monotonicity, `j(0)=0`
and cofinality follow from the original `k`; compactness, interior nesting,
coverage and domination of the original exhaustion are proved for this
actual even subsequence. In particular, coverage uses `n ≤ 2*n`, so the
selection does not lose points or silently assume cofinality of arbitrary
subsequences.

Both exact identities are retained:

```lean
T n = retainedSet R (j n)
T n = (interior (F n))ᶜ
F n = filledHull (R.exhaustion (j n))
```

The selected levels use the original `R.function`, `R.inputs.level` and
`R.exhaustion`; no new Morse realization or replacement function is used.
Closedness, nonemptiness, compactness of the closure of the removed region,
the literal frontier identity, actual noncompact components and both-end
witnesses are consumed at the same selected stage `j n`.

The inspected `StepControl` definition has two **whole-time** trajectory
clauses and three loop-contraction clauses (ambient, bottom and top).
The inspected DS114 `stepControl_mono` proves each of these five clauses
with precisely the variance used here:

```text
old protected K1 = E'(2*n)
new protected K0 = interior E'(2*n)       K0 ⊆ K1
old excluded  L0 = E'(2*n+1)
new excluded  L1 = interior E'(2*n+2)    L0 ⊆ L1
```

Shrinking the protected set preserves avoidance; enlarging the excluded
set strengthens the allowed starting-point/loop condition. The second
inclusion is supplied by the genuine intervening compact-exhaustion layer,
not by reversing `interior_subset`. Every clause of the original
`StepControl` is preserved, with the same original bottom/top deformations.
Consequently these are genuine controls on the complements of the chosen
interiors, hence on the actual **closed** retained tails. This is not a
renaming of controls for open complements of compact sets.

## 4. Controlled paths in the previous physical-end stage

Source: `../actual_controlled_end_component_paths/ActualControlledEndComponentPaths.lean`.

The bottom intermediate theorem maps the genuine retained-component path
by the original continuous `R.bottom_retraction`. The identities
`R.bottom_retracts` compute both endpoints correctly. For every point in
the source component, `connectedComponentIn_subset` and `hnext` put it
outside `L`. The original bottom whole-time clause at time `1` gives
avoidance of `K`, and the actual equality

```lean
R.bottom_deformation (1,x) = bottom U (R.bottom_retraction x)
```

from `map_one_left` transfers this avoidance to the retracted path. Thus
the displayed `JoinedIn {z : P | bottom U z ∈ Kᶜ}` has its whole image in
the claimed set. The top proof repeats the argument using the **second**
trajectory clause, `R.top_retraction`, `R.top_retracts`, and the actual
top time-one law, with endpoint type `U`. The two end maps and clauses
are not interchanged.

The terminal theorem obtains `j,F,T` and their controls internally from
the closed-tail producer on the same `R`. Its next-stage assumptions are
about `retainedSet R (j (n+1))`; the retracted path is proved to lie in
the physical-end preimage of **the previous** `retainedSet R (j n)`.
The equalities `htail (n+1)` and `htail n` are used in the correct
directions. There is no claim that the original retraction preserves the
same retained stage.

The terminal elaborated signature requires the original ambient hypotheses
and `R : OriginalRealization U` only. It neither assumes a desired path nor
adds an external control, end-preservation or selected-exhaustion input.
The explicit controls in the two intermediate consumers are discharged
inside the terminal theorem.

## 5. Existing compiler, ownership and transitive-axiom evidence

The following final successful receipts bind the current mathematical source:

| Module | Successful mathematics receipt | Source SHA-256 |
|---|---|---|
| `InstantPushPathComponents` | `InstantPushPathComponents-002.json` | `f1b22e5f9ce5acab4c2b6f27fa2f84440b7d4b7580c6d66c0f5e7074e0e69eb8` |
| `ActualRetainedComponentPaths` | `ActualRetainedComponentPaths-003.json` | `8135f340fa0631116765592651a4e795cd8bace46aa61d10cd9815e278587af8` |
| `ActualControlledClosedTailExhaustion` | `ActualControlledClosedTailExhaustion-001.json` | `bd88a3640ef08085e36dc8bc99039e12346661339fd8a959df243c0267758af5` |
| `ActualControlledEndComponentPaths` | `ActualControlledEndComponentPaths-002.json` | `8dbf787c5457d64768cfa2e8d1707c50f535846b73310fedd6e42d6ca7be7428` |

All four record official Lean 4.35.0, exit `0`, source stability and empty
mathematical logs. The corresponding current source, environment, log and
object hashes match the successful receipts. In the controlled-end
environment, the first existing object for each of the four reviewed
modules is the exact object bound by these successful receipts. Thus the
last consumer uses the checked path and closed-tail candidates, rather
than a same-named older object.

The three packages' `Audit-001` successes cover these **18** module-owned
declarations:

| Owned module | All declarations | Internal/generated included |
|---|---:|---:|
| `InstantPushPathComponents` | 5 | 2 (`pushPath._proof_1`, `pushPath._proof_2`) |
| `ActualRetainedComponentPaths` | 4 | 0 |
| `ActualControlledClosedTailExhaustion` | 6 | 5 arithmetic proof constants |
| `ActualControlledEndComponentPaths` | 3 | 0 |

All audit sources traverse `env.constants.toList` and select by actual
module ownership, without excluding private or generated declarations.
They run `collectAxioms` on every such declaration, permit only
`propext`, `Classical.choice`, `Quot.sound`, reject owned axioms,
unsafe/partial and `implementedBy`, and require each owned module to have
nonzero coverage. All 18 declarations pass. The five generated closed-tail
proofs use only `propext` and `Quot.sound`; the other 13 use the standard
three. No private declarations were present.

The early generic `InstantPushPathComponents-001` receipt used a different
environment hash; the later `-002` receipt covers the same source and
object under the final environment. Earlier failed actual-path and
controlled-end attempts remain historical evidence and are not treated
as successful current-source checks.

The audit's safety checks cover **all owned** declarations, while its axiom
checks are transitive. This review does not expand that evidence into a
new safety-flag audit or hash lock of every imported library. No full-project
build or full-library hashing was performed.

## Accepted scope and residual obligations

The scoped chain supplies genuine path-connected original retained
components, both-end paths, a cofinal controlled closed-tail exhaustion
with all five original control clauses, and actual protected paths in each
previous original physical-end stage for endpoints in one next ambient
component. Source semantics and the existing successful proof/audit receipts
support **PASS** for this bounded chain.

It does not supply embedded/regular/neat arcs, disjoint path families,
normal tubes or framings, attaching-face identifications, relative handle
exchanges, same-stage end-component injection, Whitney/DET, cancellation,
a proper product, or the original topological Poincare theorem. Those
claims are neither accepted nor inferred here. Actual retained-tail finite
component counting is outside this review and remains assigned to its
separate independent reviewer.
