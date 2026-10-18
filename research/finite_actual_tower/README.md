# Actual finite linear plumbing towers on official Lean 4.35.0

Two independent research source files were checked directly from `stable435/formal` with the official Lean `4.35.0` toolchain. Neither edits nor adds to the frozen 133-module main source collection. The generic source is frozen first; the recursive consumer imports its separately compiled research object.

| Source | SHA-256 | Public axiom queries |
| --- | --- | --- |
| `FiniteActualTower.lean` | `95cba65393667968cae6211b64e224ad29562c77ba3f2e71eb8f66a9d8d189cd` | 15 |
| `LinearActualTower.lean` | `797ff47331fe4da98ff6ad701433faf9f3a93a36f82a06946a442d53e1e730be` | 30, including both named instances |

Both final complete-source checks exited 0 with empty diagnostic logs. All 45 public axiom queries use only `propext`, `Classical.choice`, and `Quot.sound`; there is no `sorryAx`. Before/after hashes are unchanged for each source and its selected frozen dependencies. Exact names, query files, logs, and machine-readable results are preserved alongside this README.

## Generic collared ordinary adjunction

Namespace `Poincare4D.FiniteActualTower.CollaredPushout` constructs a homotopy equivalence for the ordinary adjunction `AdjunctionSpace i e.toFun`, assuming:

* `A` is compact, `B` is Hausdorff, and `i : C(A,B)`;
* an actual continuous product collar `c : C(A×I,B)`, with an embedding proof, `c(a,0)=i(a)`, and open image of its half-open initial strip;
* an actual bundled homotopy equivalence `e : A ≃ₕ X` whose forward map is a closed embedding.

These are geometric collar and map hypotheses, not a supplied cofibration, homotopy-pushout theorem, or desired child-equivalence field. The proof calls the existing actual collar-absorption theorem, transports the exactly marked free end through the ordinary quotient, consumes the proved double-cylinder equivalence, cancels the collar-rescaling self-equivalence, and changes the homotopic forward map back to the exact child inclusion. `childEquiv_apply` is literally `adjunctionCell i e.toFun b`.

## Actual recursive spaces

Namespace `Poincare4D.FiniteActualTower.Linear` accepts any sign sequence `sign : ℕ → Bool`. Stage zero is the already constructed actual compact plumbing `Space (sign 0)`. At each successor, the new actual child `Space (sign (n+1))` is attached by its true outer marking to

```
lastInclusion sign n ∘ BoundaryTubeMarking.attachMap (sign n).
```

The recursion `presentation` stores **only** the resulting actual `TopCat` quotient and its actual last-child continuous inclusion. It has no compactness, separation, homotopy-equivalence, generator, nullity, or fundamental-group conclusion fields.

The following are derived from that actual recursion:

* every `Stage sign n` is compact and Hausdorff;
* `lastInclusion`, `attachingMap`, and the old-stage map `step` are closed embeddings;
* `lastEquiv` has forward map exactly `lastInclusion`, using the generic collared-adjunction theorem and the preceding derived equivalence;
* `coreCircleEquiv` generates the whole stage by the actual most recent child's periodic core circle;
* the next protected attaching image is disjoint from the entire preceding stage image, by actual mixed-quotient collision classification and the already proved protected-tube avoidance of the child's outer marking;
* `childCoreFilling` is the actual new child core disk followed by its actual quotient inclusion, with its full boundary exactly parameterized by the previous core circle;
* this disk gives `step_coreCircle_nullhomotopic`; the derived generator equivalence then proves `step_nullhomotopic` for the **whole preceding stage**, and `step_kills_fundamentalGroup` for every basepoint and element.

The child and previous-stage maps play different roles: the new child inclusion is an equivalence, whereas the previous-stage inclusion is nullhomotopic. The proof does not interchange those two maps.

This is a genuine **linear, one-child-per-stage** signed compact plumbing construction at the level of topological quotient spaces. It is not an arbitrary branching kinky-tower theorem. No stage manifold structure, induced boundary identification, zero framing, infinite direct-limit recognition, Euclidean Casson-handle interior, or Poincaré endpoint is claimed.

## Reproduction

From `stable435/formal`, put the official toolchain on `PATH`. The research files need their own package root when an object file is generated:

```sh
lake env lean --root=../../research/finite_actual_tower \
  ../../research/finite_actual_tower/FiniteActualTower.lean \
  -o ../../research/finite_actual_tower/FiniteActualTower.olean
```

Append `../../research/finite_actual_tower` to `LEAN_PATH` before the following checks, so the frozen research generic object can be imported:

```sh
lake env lean --root=../../research/finite_actual_tower \
  ../../research/finite_actual_tower/LinearActualTower.lean \
  -o ../../research/finite_actual_tower/LinearActualTower.olean
lake env lean --root=../../research/finite_actual_tower \
  ../../research/finite_actual_tower/GenericAxiomAudit.lean
lake env lean --root=../../research/finite_actual_tower \
  ../../research/finite_actual_tower/LinearAxiomAudit.lean
```

The generic theorem and recursive construction can be moved into the formal library later by changing the research import path. Such a promotion still needs a separate whole-project build and independent review; it is not implied by these isolated checks.
