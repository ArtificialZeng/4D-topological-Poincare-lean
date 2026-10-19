# DS-061 continuation — three actual single-step ledger lemmas proved; both checkpoints still open

## Committed and compiling

`research/git_deepseek/DS-061-finite-run-grouping/FiniteRunGrouping.lean`
(namespace `DS061FiniteRunGroupingContract`) contains the contract copied verbatim
(`stateClosed`, `stateDouble`, `BatchEntry` + `openHoles`/`closedHoles`/`doubledHoles`, `EntryAt` with
`atHead`/`inTail`, `earlierOpen`/`earlierClosed`/`earlierDouble`, `EnumerationCheckpoint`,
`PrefixPlacementCheckpoint`) and **three actual proved single-step lemmas**:

```lean
theorem result_holes  (b : BatchStep K n s p) :
    b.result.holes = s.holes ∪ (BatchEntry.mk s p b).openHoles
theorem result_closed (b : BatchStep K n s p) :
    stateClosed b.result = stateClosed s ∪ (BatchEntry.mk s p b).closedHoles
theorem result_double (b : BatchStep K n s p) :
    stateDouble b.result = stateDouble s ∪ (BatchEntry.mk s p b).doubledHoles
```

Compiler: `python3 compile.py …/FiniteRunGrouping.lean FiniteRunGrouping` → **exit 0**, source SHA256
`886349f80f49658c2580cf2db403f81b7aab77cc22c41532e5193779c4959e6d`; all three terminals on
`[propext, Classical.choice, Quot.sound]`, no sorry/admit/custom axiom.

Method: `BatchStep.result` was unfolded to expose the genuine `Sum` ledger
(`charts := extendedCharts s.charts b.g`, `radii := extendedRadii s.radii b.g`), the union was split by
`Sum.exists`, and the new summand was rewritten by the existing
`LashofOriginalBatchRecurrenceData.originalCharts_open_hole` / `_closed_hole` / `_doubled_hole`
(the doubled radius normalized by `2 * (1/4) = 1/2`).  In the reverse direction the disjunct had to be
committed with `refine Or.inr ⟨s', ?_⟩` before rewriting, because `rw` cannot rewrite under the
existential binder.

## Still missing (checkpoint 1 and checkpoint 2)

`EnumerationCheckpoint` and `PrefixPlacementCheckpoint` are **not** proved.  The attempted checkpoint-1
proof (kept at `/tmp/ck1-draft.lean`, not committed) reduces exactly to `Fin.cases` enumeration plus the
three lemmas above, but the following concrete Lean obstacles remain:

1. In the `FiniteRun.extendHistory` case the implicit constructor arguments (`s`, `t`, `p`, `ps`) are
   inaccessible: `| extendHistory b r ih =>` names only the explicit fields, so `p` in
   `Fin (p :: ps).length` and in `BatchEntry.mk s p b` is not in scope (`Unknown identifier p`).
   Fix: name them, e.g. `rename_i s0 t0 p0 ps0` after the pattern (order of the constructor's implicit
   arguments), or state the induction motive with explicit `case extendHistory s t p ps b r ih =>`.
2. The `Fin 0` union in the `emptyHistory` case did not close with `simp only [Set.iUnion_of_empty,
   Set.union_empty]` ("simp made no progress"); use a full `simp` or the specific
   `⋃ j : Fin 0, f j = ∅` lemma.
3. `Set.iUnion_fin_succ` does not exist under that name in this environment (`Unknown constant`); the
   union split `⋃ j : Fin (n+1), f j = f 0 ∪ ⋃ i : Fin n, f i.succ` must be proved locally (e.g. by
   `ext y; simp only [Set.mem_iUnion]; constructor <;> rintro ⟨j, hj⟩; …` with `Fin.eq_zero_or_eq_succ`
   / `Fin.cases`) or found under its actual name in the pinned Mathlib.

`FiniteRunGrouping.lean` was left in the compiling state (definitions + three lemmas) so the repository
module is never broken; the failing checkpoint-1 attempt is not committed.  No theorem is claimed beyond
the three lemmas above, no `sorry`/`admit`/custom axiom exists, and no producer was rebuilt.

## Update after integration `cf807c75` / `9e9bb58d` / `76112c9c` (Desktop queue)

The DS061 work was **coordinated-split** by root after the partial handoff, and the Desktop worker has
no remaining DS061 action:

* `enumeration_checkpoint` moved to the DeepSeek CLI in the independent worktree
  `deepseek-4/research/git_deepseek/DS-061-enumeration-completion/` (`CLI-ENUMERATION.md`), and
  `coord/STATUS.md` records `DS-061-ENUMERATION-CLI: AUTHOR_COMPILED_HOST_HANDOFF`.
* `PrefixPlacementCheckpoint` moved to Codex in `codex/research/git_codex/finite_run_prefix_completion/`
  (`NEXT.md`), recorded as `CX-FINITE-RUN-PREFIX: AUTHOR_COMPILED`.
* This Desktop session's contribution is frozen at `22b8b015` — the three single-step ledger lemmas
  `result_holes`, `result_closed`, `result_double`, which both downstream proofs import — and
  `coord/STATUS.md` records `DS-061-DESKTOP: PARTIAL_HANDOFF_DESKTOP_STOPPED`.

No further edit to this scope is made from the Desktop worker; the module is left in its compiling state
with no `sorry`, and the two checkpoint proofs are the CLI's and Codex's deliverables.
