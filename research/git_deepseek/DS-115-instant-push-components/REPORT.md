# DS115 actual instant-push component closure

`InstantPushComponents.lean` proves the two requested generic topology
theorems, plus one genuine helper, with exactly the four official-4.35 imports
listed by the dispatch packet.  No desired component equality, finite cover,
collar, compactness certificate, pi0-injectivity, PC/SC, Morse input, or
geometric certificate is assumed.

## Statements

For a topological space `X`, subsets `A B : Set X` with `IsClosed A` and
`B ⊆ A`, a continuous `H : C(I × A, A)` with `H(0,z) = z` and with
`(H(s,z) : X) ∈ B` for every `z : A` and every strictly positive
`s : unitInterval`:

* `component_eq_closure_of_instant_push` proves, for every `x ∈ A`,
  `connectedComponentIn A x = closure (connectedComponentIn B (H(1,x) : X))`.
* `isCompact_component_iff_closure_component_of_instant_push` proves
  compactness of the actual `A`-component is equivalent to compactness of the
  actual closure of the `B`-component of the pushed endpoint.

The helper `positive_time_mem_B_component` proves the reusable actual
statement that every positive-time point of the trajectory of a point in the
intrinsic `A`-component of `x` lies in the ambient `B`-component of `H(1,x)`.
It is used for all positive times, not only a sequence or time one.

## Proof outline

* The time-one image of the intrinsic `A`-component of `x` is preconnected,
  lies in `B`, and contains the pushed endpoint, so it lies in the actual
  ambient `B`-component of that endpoint.
* For a positive time `s`, the trajectory restricted to the actual interval
  `Icc s 1` is preconnected, lies in `B`, and contains both `H(s,z)` and
  `H(1,z)`, so `H(s,z)` lies in the same `B`-component.
* Continuity at time zero and `0 ∈ closure (Ioi 0)` place every point of the
  intrinsic component in the ambient closure of the `B`-component.
* Conversely, the `B`-component is preconnected, lies in `A`, and contains the
  pushed endpoint, which lies in the `A`-component of `x` by the full
  time-zero-to-one trajectory.  Hence it lies in the `A`-component; that
  component is closed, so its closure does too.
* The compactness equivalence is obtained by rewriting the proved equality.

The closedness of the `A`-component is derived from `closure_subset_iff_isClosed`
and the supplied APIs.  `IsClosed.connectedComponentIn` is not used.

## Build and audit receipts

The primary mathematical receipt is
`build/InstantPushComponents-002.json`: official Lean 4.35, exit code 0,
empty log (`e3b0c442...`), source-stable SHA-256
`c71bc5cd63f499c861d4bc985ea889aebb3fc497b22e42afb9e35b5d9f7cbd3c`.
The earlier failed diagnostic receipt `build/InstantPushComponents-001.json`
is retained and recorded in `READY_FOR_COMMIT.json`; it contained only
elaboration/type errors on the first draft, not a mathematical gap.

The all-owned audit receipt is `build/Audit-001.json`: exit code 0, module
`InstantPushComponents`, 3 audited declarations, standard
`[propext, Classical.choice, Quot.sound]` dependencies, no owned axioms,
unsafe, partial, or `implementedBy` declarations.  The audit log is retained.

`environment.json` is the DS114 official-4.35 environment with only the DS115
`objects/` prefix prepended for the Lean path; no dependency, Mathlib, root
producer, or unchanged module was rebuilt.  The root
`actual_regular_tail_instant_push` producer was neither imported nor
duplicated.

## Scope

This is a pure generic topology consumer of an actual instant push.  It does
not assert a collar construction, closed-tail cleanup, physical-end pi0
injectivity, handle cancellation, DET assembly, full Poincare, or that the
root geometric producer satisfies the hypotheses.  Next consumer: apply the
generic component-closure/compactness result to the root's actual regular-tail
instant push in the closed original Morse-tail versus open-tail
correspondence.
