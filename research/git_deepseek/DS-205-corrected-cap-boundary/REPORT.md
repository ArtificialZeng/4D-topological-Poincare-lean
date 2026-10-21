# DS205 recovery: corrected-cap boundary API adapter

The exact frozen raw target and expanded consumer compile on official Lean 4.35.0. Target001, Main001, Consumers001 and Audit001 all exit 0 with zero warnings. The executed module-provenance gate covers all owned logical declarations, including private/generated declarations if any, with only `propext`, `Classical.choice`, `Quot.sound`; it rejects owned axioms, unsafe/partial declarations and implemented-by overrides.

## Attribution and mathematical accounting

**Claude proved the underlying cap geometry. DeepSeek discovered/reused its API and compiled this adapter. Codex recovered the stopped handoff, compiled the existing audit and packaged receipts.** This is reuse, not a new proof of cap geometry. No cap-geometric completion increment should be credited twice.

The exact existing supplier is `Poincare4D.ActualBoundaryTrace.cap_mem_boundary_iff`, in `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_4d_boundary_trace/CapBoundaryTrace.lean`. It proves the whole corrected-cap boundary condition as membership in the range of `cofaceParam`. DeepSeek's adapter composes that theorem with `ActualMultiChildFramed.cofaceParam_normal` and `ActualBoundaryTrace.mem_range_cofaceParam_of_normal`, then unfolds the existing literal `boundarySet`. It covers all child points, including seam and normal rim; no target-boundary or interior premise is added. The original existing cap and compact handles remain unchanged.

## Exact exported theorem

`Poincare4D.CorrectedCapBoundary.cap_boundary`

```lean
∀ (n : Nat) (sign : Fin n → Bool) (k : Fin n) (q : Nat) (x : CompactHandle q),
  (‖((cap sign k q x).1 : Plane)‖ = FiniteKinkPorts.outerRadius n ∨
    ‖((cap sign k q x).2 : Plane)‖ = normalRadius) ↔
  ‖(x.2 : Plane)‖ = normalRadius
```

The original frozen target alias and separately expanded exact binders both have compiled consumers. The `n = 0` case is allowed and has no `k : Fin 0`. No extra assumption replaces the whole child compact handle by an unglued subset.

## Recovery and reproducibility

PIDs 9215/9213 were absent before recovery. All four existing mathematical Lean source files are byte-identical to the handoff. The stale copied DS204 `finalize.py` was identified before execution and preserved at `provenance/DeepSeek-finalize-original.py.txt`; only packaging code was corrected. The existing DeepSeek draft probes, build logs and source snapshots remain preserved. No supplier dependency was rebuilt or changed.

Each successful receipt records exact source snapshot/log/object hashes and the official compiler command. `finalize.py` checks current source/object/log/environment consistency and the reused Claude source/object hashes, then emits `FINAL_VERIFICATION.json` and `READY_FOR_COMMIT.json`.

## Remaining mathematics

The parent-block boundary theorem remains missing. This packet does not establish it, an infinite-design boundary theorem, Casson-handle standardness, DET or the original four-dimensional topological Poincaré theorem. No new independent peer/human semantic acceptance is asserted. Root should tell the parent-boundary worker to reuse the existing cap/NodeBoundaryTrace suppliers rather than reprove them.

No Git operation, public push, other-scope write or new model process was performed by the recovery author. Root owns the host commit and integration.
