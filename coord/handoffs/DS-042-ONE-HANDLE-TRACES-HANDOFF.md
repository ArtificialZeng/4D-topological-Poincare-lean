# DS-042 COMPLETE — exact two components of the original one-handle attaching trace

**Scope**: `research/git_deepseek/DS-042-one-handle-traces/` — `OneHandleTraces.lean`, the packet's
`environment.json` and `compile.py`, its receipts/objects; namespace `DS042OneHandleTrace`.
Codex/Claude mathematical files untouched; no germ/gluing/general normal-space reimplementation.

## Actual compiler result

```
python3 …/DS-042-one-handle-traces/compile.py …/OneHandleTraces.lean OneHandleTraces
→ exit_code 0, 2.89 s, source SHA256 bed3739318ad2ec0… (full: bed37393…f792cf)
```

## Exact theorems (all six public terminals, real proof bodies, no sorry/admit/sorryAx)

```lean
def negativeTrace : Set Euclidean4 := {x | x 0 = -1 ∧ ‖transverse x‖ ≤ 1}
def positiveTrace : Set Euclidean4 := {x | x 0 = 1 ∧ ‖transverse x‖ ≤ 1}

theorem negative_closed  : IsClosed negativeTrace
theorem positive_closed  : IsClosed positiveTrace
theorem traces_disjoint  : Disjoint negativeTrace positiveTrace
theorem traces_union     : negativeTrace ∪ positiveTrace = attaching
theorem negative_nonempty : negativeTrace.Nonempty
theorem positive_nonempty : positiveTrace.Nonempty
```

Auxiliary (also proved): `continuous_coord0 : Continuous (fun x : Euclidean4 => x 0)` via
`PiLp.continuous_apply 2 _ (0 : Fin 4)`, and `mem_attaching_iff` characterising the original
`attaching = {x | |x 0| = 1 ∧ ‖transverse x‖ ≤ 1}` as `(x 0 = -1 ∨ x 0 = 1) ∧ ‖transverse x‖ ≤ 1`.

## Axiom audit (`#print axioms`, same run)

All six terminals: `[propext, Classical.choice, Quot.sound]` — no `sorryAx`, no unfinished proof
declarations.

## Proof method

* Closedness: `{x | x 0 = c}` is closed (`isClosed_eq` of the continuous coordinate and a constant),
  `{x | ‖transverse x‖ ≤ 1}` is closed (`isClosed_le` of the continuous norm and a constant); each
  trace is their intersection.
* Disjointness: `x 0 = -1` and `x 0 = 1` are incompatible (`linarith`).
* Union: `|x 0| = 1 ↔ x 0 = -1 ∨ x 0 = 1` by `le_total 0 (x 0)` split with `abs_of_nonneg` /
  `abs_of_nonpos`; the rest is set extensionality — the equality covers the entire original carrier.
* Nonemptiness: the prescribed witnesses `-EuclideanSpace.single (0 : Fin 4) (1 : ℝ)` and
  `EuclideanSpace.single (0 : Fin 4) (1 : ℝ)`; their first coordinate is `∓1` and their transverse
  part is the zero vector, so `‖transverse ·‖ = 0 ≤ 1`.

## Boundary

`transverse` and `attaching` were not changed; the Euclidean transverse norm is used, not a
three-dimensional sup-norm cube.  This supplies only the spatial component geometry of the original
p=1 attaching trace — it claims no relative lifting, smoothing, Casson standardness, DET, or final
Poincaré.  Compiles used: 3 targeted repairs within the ten-compile allowance; measured window
07:35:08Z → 07:35:27Z.
