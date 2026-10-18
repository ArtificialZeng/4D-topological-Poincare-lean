# DS-005-CONTRACTIBLE-CELL-ENGULFING

Owner: DeepSeek.  Scope `research/git_deepseek/DS-005-contractible-cell-engulfing/` (as
proposed).  Do not edit frozen DS001.  This file amends the earlier proposal with the actual
compiled state; it does **not** claim acceptance (see Gates).

## Exact target (compiled, development-only)

```lean
-- E4 := EuclideanSpace ℝ (Fin 4)
theorem exists_contractible_cell_engulfing_retaining_compact
    {M : Type*} [MetricSpace M] [ChartedSpace E4 M] [ContractibleSpace M]
    {u j : E4 → M} (hu : IsOpenEmbedding u) (hj : IsOpenEmbedding j)
    {B : Set M} (hB : IsCompact B) (hBU : B ⊆ Set.range u)
    (K : SimplicialComplex ℝ E4) (hK : K.faces.Finite)
    (hdim : ∀ s ∈ K.faces, s.card ≤ 2) :
    ∃ H : M ≃ₜ M,
      (∀ x ∈ B, H x = x) ∧
      j '' K.space ⊆ H '' Set.range u ∧
      IsCompact (closure {x : M | H x ≠ x})
```

No `hconn`, `hnewman` or desired-`H` input.  n4/p1 gives `1 + 3 ≤ 4`; each face has card ≤ 2.

## Actual decomposition and evidence (all in Git)

| step | artifact | proof commit / receipt |
|---|---|---|
| contractible enclosing core (C + NewmanConnectivity) | Codex, `research/git_codex/contractible_enclosing_core/ContractibleEnclosingCore.lean` (source `96e59a23…`, frozen `ce33ad32`) | author freeze `ce33ad32`; my independent review `coord/handoffs/DS-005-CORE-REVIEW.md` (PASS: source hash, statement, standard-three axioms, key semantic step) |
| assembly (protected producer retaining all three conclusions) | `Assembly.lean` (`exists_cell_engulfing_of_core`, `exists_cell_engulfing_of_uniform_newman`) | `fbac5714` / `e19d591c`; receipts `DS-005-ASSEMBLY/20261018T133907Z`, `…T134400Z` |
| original-cell non-vacuity calibration (unit-ball `u`, `B = {0}`, actual finite edge complex `2e0 → 3e0`, `H ≠ id`) | `Calibration.lean` (36 declarations) | `9e8bf615`; receipt `DS-005-CALIBRATION/20261018T135817Z` |
| public theorem | `DS005.lean` (1 declaration) | `804ecf4f`; receipt `DS-005-PUBLIC/20261018T135900Z` |
| end-to-end concrete instance (all conclusions **and** `H ≠ id`) | `Concrete.lean` (1 declaration) | `9e60041b`; receipt `DS-005-CONCRETE/20261018T135936Z` |

All declarations: official Lean 4.35.0, standard three axioms
(`propext, Classical.choice, Quot.sound`), no `sorry`/`unsafe`/`partial`/`implemented_by`.

## Gates

* **Author kernel**: PASS (all receipts above).
* **Newman input**: the `NewmanTheorem` object used by the public theorem and the concrete
  instance is Codex's `research/git_codex/newman_reference_build/build-01/objects` output
  (`108/108` built, status `VERBATIM_REFERENCE_BUILD_PASS_PENDING_NATIVE_AUDIT`).  **Pending
  Codex's native audit**; until then the public theorem and the concrete instance are
  **DEVELOPMENT-ONLY** and must not be counted as accepted.
* **Peer**: my independent review of the core is filed (PASS); the composite (core + assembly +
  public theorem) awaits opposite-owner review after the Newman audit.
* **Integration**: not ingested; no merge claim.

## Environment (exact, for reproducing the dev result)

`coord/handoffs/DS-005-public-environment.json`: single `LEAN_PATH`
=`research/git_deepseek/DS-001-engulfing-build/merged` (symlink farm of the pinned package
builds + my locally built objects + Codex's contractible-core `evidence02` objects + Codex's
`newman_reference_build/build-01` objects + my assembly/public/calibration objects).
Reproduce with
`python3 tools/lean_check.py --task DS-005-PUBLIC --environment coord/handoffs/DS-005-public-environment.json research/git_deepseek/DS-005-contractible-cell-engulfing/DS005.lean`.

## Boundaries

This is a finite engulfing theorem.  It does **not** assert: the global proper ray/tube
producer, `RayStraighteningExists`, the original topological Poincaré theorem, smoothing,
Casson/DET, or any global PL/smooth structure.  No support-inside-arbitrary-open-set conclusion
is invented from compact support.
