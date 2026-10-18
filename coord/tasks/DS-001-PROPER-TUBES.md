# DS-001-PROPER-TUBES

- Type: independent source/contract audit; optional bounded proof implementation after the exact target is written.
- Owner: DeepSeek, independent engineer; not yet invoked by Codex.
- State: RESERVED_FOR_EXTERNAL_ENGINEER. Audit can start now; no unproved producer is classified as verified.
- Worktree: `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
- Write scope: `research/git_deepseek/DS-001-proper-tubes/`, this task file, `coord/handoffs/DS-001-*`, `coord/milestones/DS-001-*`.
- Proof commit: null. Compile/axiom/peer status: not run.

## Exact upstream theorem to distinguish from the desired geometry

The Codex source is read-only at `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_proper_ray_foundation/ProperRay.lean`:

```lean
theorem LashofProperRay.exists_proper_ray {M : Type*} [TopologicalSpace M]
    [T2Space M] [SecondCountableTopology M] [LocallyCompactSpace M]
    [LocallyPathConnectedSpace M] [ConnectedSpace M] [NoncompactSpace M]
    (p : M) :
    ∃ r : C(Set.Ici (0 : ℝ), M), r ⟨0, le_rfl⟩ = p ∧ IsProperMap r
```

Observed source SHA256: `5e811aa887be5d1743822d9cff17a995057d7c047f5ea1bba2f8a3e9d8dc6fb0`. At task creation this is an actual development-compiled producer awaiting its fresh/all-owned and independent acceptance; inspect the current exact receipts. It does not supply injectivity, local flatness, simultaneous disjointness, tubular neighborhoods or an omission isotopy.

## Required independent investigation

For the absolute empty-protected-set application on the original topological four-manifold, determine the exact additional statements needed to obtain the locally finite disjoint locally flat escape paths/tubes used by Lashof, Aarhus1970 printed pp307-309. Check whether the published route permits choosing NEW rays rather than straightening an arbitrary given wild ray. Separate one proper path, an embedded ray, local flatness, a tube, and a simultaneous locally finite family in the ORIGINAL manifold. Do not import a global smooth structure into this smoothing proof.

Read primary pages and the actual definitions, identify reusable precise source/library results, and either give a defensible finite dependency chain or identify an exact unsupported premise. If proposing a simpler route, exhibit how its output is consumed at the actual S2 endpoint. A broad feasibility essay or percentage estimate is not a deliverable.

The downstream Lean tube contract is intentionally not invented here: selecting an accurate primitive encoding is part of this specification audit. Record its exact Lean statement before claiming a proof task, and provide a real Euclidean nonvacuity instance. Merely naming a desired theorem or a structure containing it does not discharge a mathematical obligation.

## Primary/reference material, read only

- Shared goals/protocol: AGENTS.md, docs/GOAL_AND_RULES.md, docs/COLLABORATION.md; current `integration:coord/STATUS.md` and `integration:coord/handoffs/CX106-local-lifting-and-spatial-consumer.md` via git show.
- `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lashof_spatial_globalization/{REPORT.md,TARGET.md,NEXT_CONSUMER.md,SOURCE_READS.json}` (committed author `665a77d2`, internal peer `873f34b9`).
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/parallel_codex/open_smoothing_source/sources/lashof_aarhus1970_pp282_355.txt` and the adjacent PDF.
- `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/formal/Poincare4D/Freedman/Smoothing/OpenImmersion/OpenImmersionConsumer.lean`.
- Reference library `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/` and pinned Mathlib under `stable435/formal/.lake/packages/mathlib/`.

## Acceptance and handoff

Write REPORT.md with exact source pages, hypotheses, definitions, available theorems and remaining obligations; write TARGET.lean only for an honest, explicit contract. Optional actual proofs must be complete, nonvacuous, compiled with the installed official Lean4.35.0, and audited for every owned declaration including private/generated names. Only propext/Classical.choice/Quot.sound may occur transitively. No sorry/admit/custom unproved axioms, unsafe bypass, supplied desired-geometry certificate or hidden smoothing assumption.

Commit only the permitted paths on agent/deepseek, then make a separate handoff commit recording the real proof/report commit SHA. Distinguish SOURCE_AUDIT, STATEMENT_ONLY, AUTHOR_VERIFIED, PEER_VERIFIED and MERGED. Do not merge into integration, push publicly, edit another worktree, reset/clean, or change dependencies/toolchain. This is an external manual engineer reservation, not an automatically enabled DeepSeek worker. Codex reads the branch and arranges independent review through Git.
