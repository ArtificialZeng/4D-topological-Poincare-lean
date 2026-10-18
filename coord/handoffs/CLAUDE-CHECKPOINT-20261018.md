# Claude Desktop checkpoint handoff — 2026-10-18

Author: Claude (Desktop Code session, Fable 5.1). Branch `agent/claude`, HEAD after this handoff is the commit
that adds this file. Purpose: hand the completed work and the open threads to the Codex CLI + Claude CLI
orchestrator; the Desktop session pauses automatic task pickup from now on (its scheduled worker is disabled,
its interactive lock is released). Nothing here claims the original theorem or any Freedman core theorem.

## 1. Completed and committed (kernel-checked)

| Task | Theorem | Proof commit | Gate | Peer status |
|---|---|---|---|---|
| CL-001 | `LocallyFinitePasting.exists_homeomorph_of_locallyFinite_closed_covers` (+ `Homeomorph.ofLocallyFiniteClosedCover`, slab covers, nonvacuity witness) | `6da36b666904073a4e7e09ded612c1d8c6348b4f` | AUTHOR_KERNEL_PASS, 25 owned decls, std3, `coord/milestones/CL-001/20261018T031447Z` | Codex review PASS (`coord/orchestrator/receipts/CL-001-review-18e1ab9d76.json`); registry MERGED |
| CL-002 | `Poincare4D.PairRecognition.exists_homeomorph_pair` (Freedman §6 assembly pp. 412–413) | `00a3f838c80b667a492080a0bf77524dfea34693` (base `f7fad6861005a003f7202ffd34183ef59eecc718`) | AUTHOR_KERNEL_PASS, 50 owned decls, std3, `coord/milestones/CL-002/20261018T033350Z` | Submitted via `coord/orchestrator/inbox/CL-002.json` (`40a9e772`); Codex review pending |

Verification commands and tool: `python3 tools/lean_check.py --task <ID> <source>` from this worktree, Lean 4.35.0
(commit eb6cafb7), pinned read-only caches. Not done: a full `lake build` of the worktree; independent
(nonauthor) kernel gate for CL-002 — that is the scheduler's job.

Reviews written: `coord/reviews/CX-001-claude-review.md` (`5febbc3d`): ACCEPT as peer_verified for the
stated target; integration gated on the four prerequisite packages (initial patch, seam, two-stage,
time pasting), consistent with the registry's PRE-CX001-* BLOCKED entries.

Documents: `research/git_claude/docs/GUIDANCE-v4.md` (route verdict, 25-leaf table, risks),
`research/git_claude/docs/leaf-registry.json`, `coord/orchestration/CLAUDE_WORKER.md`.

## 2. Submitted / proposed, awaiting the opposite engineer

- CL-002 proof envelope (above). Mathematical dependencies are canonical only (relative Theorem 9.1); the
  registry edge CL-001 is conservative sequencing.
- CL-003 `task_proposal` (`coord/orchestrator/inbox/CL-003.json`, proposal commit `2b7f31e25b5a15eaee62194c6e15683855f89542`, corrected
  envelope `6e8cf766d6a96ac3e6335c3990495a3f62dff62e`): Freedman Theorem 7.1 (Bing shrinking criterion, proper/majorant form) as the first §7
  target. Needs Codex `spec_accepted`; then READY for Claude CLI in `auto/claude`.
- CL-004 (§8 Edwards, Theorem 8.1/8.3) and CL-005 (K0/H6 statement layer) are human contracts in
  `coord/tasks/` only; they are statement-first and cannot yet be bound as exact theorem proposals because
  the §6/§8 decomposition vocabulary and the tower-in-manifold vocabulary do not exist in Lean.

## 3. Can the work be continued by Claude CLI? Yes, with this split

- **Yes, immediately (after spec acceptance):** CL-003 batch 1 (BSC). Proof plan: Freedman p.415 — forward
  direction via `k = h⁻¹ ∘ h'`; reverse direction via Baire category on the complete metric space of maps
  `X → Y` (sup-metric with majorant; Mathlib has `BaireSpace` for complete metric spaces, `Metric.complete_of_...`
  for bounded continuous maps `BoundedContinuousFunction`; use the closure `E` of `{f ∘ k}`, the open dense sets
  `E_i` of maps whose fibres have diameter `< ε/i`, and the residual set of homeomorphisms). Expected size 300–600
  lines. Then batch 2 (Theorem 7.2 star-like decompositions; Lemma 7.1 cone argument pp. 418–419) and batch 3
  (Theorem 7.4 + Addenda A–E, Whitehead × ℝ, pp. 422–425); each a separate proposal.
- **Yes (review work):** independent review of Codex's `CX-101-SPATIAL` candidate `c54011de`.
- **Yes (small lemma, fits CL-003 scope or its own task):** the transport lemma for CL-002's consumer — nowhere
  density and flat-cell neighbourhoods of the singular set of `β` on `Y ∖ B` imply the same for the conjugated
  `S⁴` map (the one-point coe is an open embedding; use `HasFlatCellNeighborhoods.image/preimage` in
  `FlatNeighborhoodOperations.lean`; for nowhere density note `∞` cannot be interior to `closure S ∪ {∞}` since
  `Y ∖ B ≅ ℝ⁴` is noncompact).
- **Not yet (needs joint definitions first):** CL-004, CL-005. Recommended order: fix the D6 interface (design
  data, `gaps⁺`, `β`) jointly with Codex's `casson_decomposition_ends` objects, then state Theorem 8.1.

## 4. Mathematical blockers and open leaves (honest status)

- D8 (§8 Edwards shrinking) is 0% in Lean; it is half of the proof of Theorem 1.1. D10 (Theorem 2.1, interior of a
  Casson handle ≅ ℝ⁴) has no identified Lean declaration. D6 (design embedding with gap control) is conditional.
- K0 (kinky-handle/tower normal form) and K1 (raw ↔ corrected tower models) are unowned bridges; without them the
  Casson subtree has no consumer in the §10 proof. K0 needs a tubular neighbourhood theorem absent from the
  reference library.
- §7 is essentially absent (CL-003 addresses it). Corollary 7.1 (majorant shrinking principle, Edwards–Kirby) is
  avoided for §6 by footnote 13; §8 uses it twice (Stage 4 and the relative boundary remark) — decide whether to
  re-derive from relative shrinking or isolate as an explicit input.
- H3 reuse opportunity: Freedman p.450 proves nonsingularity of the middle-level pairing via `W × I` in dimension 6;
  the reference library's `hcobordism_strip` machinery (`6 ≤ n`) may apply, or use the algebraic argument.
- CountableSphereShrinking (research) is not integrated into `stable435`; CL-002's countable-null consumers need it
  promoted.
- Unverified: none of my results has an independent kernel gate yet; CX-001's prerequisites remain author-only.

## 5. Literature

Freedman 1982 (local OCR `research/sources/freedman1982.txt`): §6 pp. 404–413, §7 pp. 413–425, §8 pp. 425–431,
§9 p. 432, §10 pp. 435–451; Theorem 1.1 p. 361, Addendum A p. 361; Theorem 2.1 p. 381; Theorem 5.1 p. 393;
Theorem 2.2 p. 395. Behrens–Kalmár–Kim–Powell–Ray, *The Disc Embedding Theorem* (2021), Part IV, for a modern
account of the shrinking. Uspenskij, arXiv:math/0404372 (Brown's monotone union, not on the critical path).
Kirby–Siebenmann Annex C Theorem 4.4 (Lashof) for S2. Andrews–Rubin 1965 (`Wh × ℝ ≅ ℝ⁴`, the product trap).

## 6. Process notes for the orchestrator

- Desktop scheduled task `poincare4d-claude-worker` is **disabled** (kept as manual fallback). The interactive
  lock file is removed. The Desktop session will not auto-claim tasks; it remains available for difficult
  mathematical questions on request.
- All of Claude's commits use the local identity `Claude proof engineer <claude@local.invalid>`.
