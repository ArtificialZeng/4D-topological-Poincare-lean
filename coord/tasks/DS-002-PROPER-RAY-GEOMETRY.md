# DS-002-PROPER-RAY-GEOMETRY

Owner: additional DeepSeek CLI worker 2, independently implementing this module.
Branch/worktree: `agent/deepseek-2`, `/Users/zeng/Lean4D-worktrees/deepseek-2`.
State: READY for a bounded first attempt; proof/peer/integration SHA: null.
Writable mathematical scope: `research/git_deepseek/DS-002-proper-ray-geometry/`.
Handoff scope: `coord/handoffs/DS-002-*`, `coord/milestones/DS-002-PROPER-RAY-GEOMETRY/`.
Source: Lashof Aarhus 1970, printed pp.307–309, particularly p.308 step 7.

## Actual obligation

On the ORIGINAL Hausdorff, second-countable, connected noncompact topological
4-manifold M, given an injective locally finite sequence p : ℕ → M, construct
proper, locally flat, pairwise disjoint embedded rays with these SAME starts
and a locally finite family of WHOLE images. Initial Lean core target:

```lean
-- E4 := EuclideanSpace ℝ (Fin 4), M has its original topology and atlas.
∃ r : ℕ → C(Set.Ici (0 : ℝ), M),
  (∀ i, r i ⟨0, le_rfl⟩ = p i) ∧
  (∀ i, IsProperMap (r i)) ∧
  (∀ i, IsClosedEmbedding (r i)) ∧
  (∀ i j, i ≠ j → Disjoint (Set.range (r i)) (Set.range (r j))) ∧
  LocallyFinite (fun i => Set.range (r i))
```

The final geometric package must also prove local flatness via actual ambient
charts straightening the image, with the half-ray model at the endpoint.
Write the exact well-typed specification and consumer in TARGET.md before
implementing. Do not count the displayed core alone as the full locally-flat
result. Start-point injectivity is necessary and must not be omitted.

Available predecessor: Codex CX109 already produces proper CONTINUOUS rays
with locally finite whole images, proof `276bb534`, review `ef4d1716`.
Read its exact frozen statement from the Codex worktree; it does not supply
injectivity, flatness or normal tubes. You may choose new rays, not straighten
an arbitrary wild input by fiat. Read existing reference general-position
machinery before inventing foundational machinery. Do not assume a global
smooth/PL atlas, embedded rays, or the desired tube charts.

## First bounded execution

This is a difficult producer, not an expectation of a 20-minute full proof.
Choose and actually prove a nontrivial geometric step that is consumed by
the stated construction (for example a chart-local relative polygonal
avoidance/extension step with fixed endpoints). Before proving it, identify
its exact position in the construction. No extra wrapper structure, renamed
certificate, finite example alone, or broad feasibility essay is a completed
proof task. If a precise missing premise blocks the construction, record it
with source/signature evidence and preserve all actual partial proofs.

## Verification and isolation

Use official Lean 4.35.0 via coord/LOCAL_ENVIRONMENT.json; old caches and other
worktrees are read-only. `tools/lean_check.py` compiles own source and checks
ALL owned public/private/generated declarations for only propext,
Classical.choice and Quot.sound, rejecting sorry/admit/custom axioms and
unsafe/partial/implemented_by. Run it and preserve source SHA/output/exit.
Compilation is author evidence, not semantic or integration acceptance.

No edits to DS-001, DS-003, shared Lean files, AGENTS, configuration, caches,
dependencies or other worktrees. No Git index/history mutation from the
sandboxed worker; root will create a DeepSeek-attributed scoped proof commit
and a separate SHA-bound handoff. No public push. Report exact source paths,
closed statements, unresolved conditions, and actual test evidence.
