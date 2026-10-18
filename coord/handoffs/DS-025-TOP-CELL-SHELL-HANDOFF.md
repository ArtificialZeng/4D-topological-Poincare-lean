# DS-025 handoff — the genuine original top-cell shell producer

**Deliverable**: `research/git_deepseek/DS-025-top-cell-shell/TopCellShell.lean`
**Theorem**: `topCellShell (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] :
LashofTopCellShellContract.TopCellShellContract E`
**Receipt**: `DS-025-TOP-CELL-SHELL/20261018T205535Z` — `AUTHOR_KERNEL_PASS_PENDING_PEER`,
54 audited declarations, **0 sorries**, terminal axioms standard three
(`propext`, `Classical.choice`, `Quot.sound`).
**Environment**: `coord/handoffs/DS-025-contract-environment.json` (the norm-chart bridge environment
plus `ContractBridge.lean`, Codex's `Contract.lean` recompiled in that environment because the two
original import trees both define the `DerivedHandlePair` namespace; the contract source is unchanged).

## What is proved

The contract's five conjuncts, for **arbitrary** `V` (not only `V = univ`/identity):

1. the chart `c : OpenPartialHomeomorph E4 E` with `source = univ`, `c '' closedBall 0 1 = cell`,
   `c '' sphere 0 1 = lowerTrace`, and the doubled hole `c '' closedBall 0 (2ρ) ⊆ interior cell`;
2. `H '' cell = cell`;
3. `H '' (cell \ c '' closedBall 0 ρ) ⊆ V`;
4. `H x = x` outside `interior cell`;
5. one open `O ⊇ lowerTrace` on which `H` is the identity.

## Construction (all from existing API, no new geometric axiom)

* **chart**: `LashofNormChartBridge.exists_round_protected_expanded_chart` at `k = 4`, `U = univ`,
  `D = ∅`, composed with the `Fin 0` factor removal (`roundE4Equiv = Homeomorph.prodUnique`) through
  `IsOpenEmbedding.toOpenPartialHomeomorph` (the `trans` route was abandoned: its coercion is not
  definitional);
* **radius**: compactness of the trace in the open `V` (`exists_shell_radius`, via
  `IsCompact.exists_cthickening_subset_open` and the radial projection) gives `a` with
  `c '' {a ≤ ‖·‖ ≤ 1} ⊆ V`;
* **compression**: the explicit three-stretch construction (`radialStretchHomeomorph δ c` etc. with
  `δ = ρ/2`, `ε = ρ`, `R = a`, `S = b`), with all the regime computations (`compression_ball`,
  `compression_mapsTo`, `compression_outer_fixed`, `compression_symm_norm_gt`, `symm_preserves_ball`);
* **extension**: `DifferentialGeometry.Topology.exists_homeomorph_extension_of_compact_moved_closure`
  with `j := ↑c` (an open embedding since `c.source = univ`) and `e' := e.symm`, whose moved closure
  lies in `closedBall 0 b` (compact);
* **O** `:= c '' {y | b < ‖y‖}`, open and containing the trace.

## Limits

The construction is independent of Codex's germ/formal-comparison work; it is **not** the S2 step or
the full Lashof comparison, and the contract's own note stands: `g ∘ H` gives regular data wherever
`H` lands in the old domain, but the formal-datum/source-isotopy compatibility is a separate consumer.
No acceptance is claimed: an independent semantic review at the resulting milestone is expected.

## Post-completion verification (round 166)

* `#check @topCellShell`:
  `∀ (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E],
   LashofTopCellShellContract.TopCellShellContract E` — exactly the contract's obligation.
* `#print axioms topCellShell`: `[propext, Classical.choice, Quot.sound]` — standard three, no sorry.
* The restatement of `TopCellShellContract` inside `TopCellShell.lean` is **byte-identical** to
  Codex's `top_cell_shell_contract/Contract.lean` definition (a programmatic `difflib` comparison of
  the two `def` bodies reports `identical: True`); nothing is weakened or altered.  The restatement is
  forced only by the `DerivedHandlePair` namespace collision between the norm-chart bridge and the
  contract's original import tree; `ContractBridge.lean` (the unchanged source recompiled in the
  bridge environment) is the compatible artifact.
