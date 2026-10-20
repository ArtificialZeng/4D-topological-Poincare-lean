# Actual original retained-tail finite components

Author-compiled candidate on the SAME `OriginalRealization R` and stage `n`.
The final source proves three public statements in
`Poincare4D.ActualRetainedTailFiniteComponents`:

```lean
original_retained_component_isClopen (R) (n) (x : retainedSet R n) :
  IsClopen (connectedComponent x)

original_retained_component_meets_frontier (R) (n)
  (hproper : retainedSet R n ≠ Set.univ) (x : retainedSet R n) :
  (connectedComponentIn (retainedSet R n) x.val ∩
    frontier (retainedSet R n)).Nonempty

original_retained_finite_components (R) (n) :
  Finite (ConnectedComponents (retainedSet R n))
```

Only the original ambient topological/manifold hypotheses and the original
`R,n` are final inputs to the finiteness theorem. There is no extra local
connectedness, finiteness, component-open, frontier, collar or desired
surjectivity certificate for the closed retained set.

## Proof and actual carriers

1. Produce the genuine original instant push of the closed tail
   `A = {z | R.inputs.level n ≤ R.function z}` into its open strict tail
   `B = {z | R.inputs.level n < R.function z}`. Only the ambient capped
   cylinder receives its already-proved local-connectedness instance.
2. DS116's `isClopen_component_of_instant_push` gives each intrinsic
   `A`-component clopen. The proved original
   `ActualClosedCompactComponentDeletion.retained_component_eq` identifies
   the retained-set ambient component with the SAME old `A`-component.
   The private helper `intrinsic_component_eq_preimage` derives intrinsic
   membership from `connectedComponentIn_eq_image` and injectivity of
   `Subtype.val`. Hence the intrinsic retained component is exactly the
   continuous inclusion preimage of the intrinsic `A`-component. Clopenness
   pulls back. No local connectedness of a closed subset is inferred.
3. With `S ≠ univ`, DS121's `closed_component_meets_frontier` consumes the
   actual closedness, original ambient connectedness, and the now-proved
   intrinsic component openness to meet the literal ambient `frontier S`.
4. In the proper case, DS120 gives finiteness of the connected components
   of that literal ambient frontier. DS122's
   `FiniteClosedComponents.finite_connectedComponents` applies to these
   exact carriers. Its quotient/surjection argument is reused unchanged.
5. The `S = univ` case is handled separately using
   `original_connectedSpace R` and connectedness of the whole-space subtype;
   its connected-component quotient is a subsingleton and therefore finite.

The existing actual both-end theorem is reused through the established
dependency, without adding a duplicate wrapper theorem. It remains available
as `ActualClosedCompactComponentDeletion.retained_component_meets_both_ends`.

## Actual compiler and audit evidence

- Official pinned Lean 4.35.0, the executable recorded in
  `environment/environment.json`. Only the new final source and its audit
  were compiled; no dependency/library rebuild was performed.
- First source receipt `build/ActualRetainedTailFiniteComponents-001.json`
  compiled the component-clopen and frontier-meeting producers successfully.
- Final primary receipt
  `build/ActualRetainedTailFiniteComponents-002.json`: exit `0`, source stable,
  empty log. Source SHA-256
  `6b7306d60dcb5e9be9c1629a8cf360be0662f7946cbb329cdbcebe10905b90ed`.
- `build/Audit-001.json`: exit `0`, source stable. ALL FOUR owned declarations
  (the three public targets and the private helper) have only the transitive
  axioms `propext`, `Classical.choice`, `Quot.sound`. The audit rejects owned
  axioms, unsafe/partial and `implementedBy` declarations, and prints the
  exact public signatures.
- `DEPENDENCY_BINDINGS.json` binds seven directly used producer source/object
  pairs to their already-successful source-stable compiler receipts, including
  DS116, DS120, DS121, DS122 and the original retained-component/instant-push
  producers. Current sources and objects match those receipts. Dependency
  source was neither copied nor modified.
- `READY_FOR_COMMIT.json` binds final sources, environment, receipts and
  output-object hashes. This task performs no Git/index or Engine operation.

## Attribution, status and next consumer

Codex authored this original-data consumer; DeepSeek authored the reused
DS116/DS120/DS121/DS122 mathematical producers. This is an author-compiled,
all-owned standard-three-axiom candidate, usable in development under the
existing milestone validation cadence. Independent assembled semantic
acceptance remains separate.

The next real consumer is finite selection of the SAME actual retained-tail
components for the bounded original 1-handle exchange. This result proves
their finite number and, in the proper case, supplies actual literal-frontier
witnesses. It does not prove end-component injection, a handle exchange,
Whitney/DET, cancellation, a proper product or the original Poincare theorem.

Only the exclusive new `actual_retained_tail_finite_components/` scope was
written. Synced sources, other writers' sources, Git/index, Engine/global
state and model/account settings were not changed.
