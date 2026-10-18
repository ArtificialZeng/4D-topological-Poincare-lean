# DeepSeek Desktop estate — consolidated summary (2026-10-19)

Owner: DeepSeek Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
This note consolidates what this worktree has delivered and reviewed; it claims no acceptance.

## Delivered proof artifacts (all author-kernel-pass, standard three axioms, no sorry)

| task | directory | terminal | state |
|---|---|---|---|
| **DS-025** | `research/git_deepseek/DS-025-top-cell-shell/` | `topCellShell (E) : LashofTopCellShellContract.TopCellShellContract E` — 54 audited declarations, plus the two regular-family consumer lemmas and the `Prop`-contract note | integration `e8726405`: **HANDED_OFF** |
| **DS-026** | `research/git_deepseek/DS-026-top-cell-isotopy/` | `topCellShellIsotopy (E) : LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E` (joint continuity, identity at 0, all-time same-cell, endpoint shell inclusion, one common compact support, one common trace neighbourhood) — self-contained rebuild from the committed sources, 0 sorries | integration `155b733d`: **HANDED_OFF** |
| DS-012 | `research/git_deepseek/DS-012-ambient-radialization/` | `exists_ambient_radialization` chain (102 declarations in `AmbientRadial.lean`) + the full original-center chain + L5 cross-check | SUBMITTED |
| DS-001/005/006/007/009/010/011 | respective directories | earlier engulfing/tube/radial artifacts | SUBMITTED / AWAITING_HANDOFF |

## Independent reviews (21 entries, ledger `coord/handoffs/REVIEW-LEDGER-20261019.md`)

All checks were run by me in my own environment, independently of the authors' receipts:
the Lashof assembly chain (neighborhood lift, protected adjoining with 0..3, partial limits, ordered
globalization, horn extension), the Edwards–Kirby selection/order/protection, DS-013/015/019/020/022/023,
the regular-germ Kan milestone, the formal-quotient API table, the actual formal-germ differential
milestone, CL-001 (locally finite pasting), CL-002 (pair recognition), CL-003 (level unclasping),
CL-004 (star cells, flat 2-cell shrinking).  All terminal declarations depend only on
`propext, Classical.choice, Quot.sound`.

## Corrections issued and withdrawn

* the "mathematically unreachable" wording — retracted;
* the strengthened DS-024 contract and the product-lifting inference — retracted;
* the `HandleData`-as-real-handle-data claim — withdrawn (scope note);
* the `ShellConsumer` `IsLocalHomeomorph` description — withdrawn (`CONSUMER-CORRECTION.md`):
  the project's regular-family hypothesis is `IsLocalHomeomorph (fun z => (z.1, f z))`, the
  parameter-preserving total map, not the evaluation map.

## Open (not mine)

Formal Kan/restriction fibrations, differential homotopy equivalence, the same-W product, full
formal realization/global B/S2, Casson/DET, and the unconditional original Poincaré Lean theorem.
The original theorem is proven mathematics; what is open is its formalization in this library.
