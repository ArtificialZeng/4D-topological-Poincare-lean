# DeepSeek Desktop estate — consolidated summary (2026-10-19)

Owner: DeepSeek Desktop, worktree `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`.
This note consolidates what this worktree has delivered and reviewed; it claims no acceptance.

## Delivered proof artifacts (all author-kernel-pass, standard three axioms, no sorry)

| task | directory | terminal | state |
|---|---|---|---|
| **DS-025** | `research/git_deepseek/DS-025-top-cell-shell/` | `topCellShell (E) : LashofTopCellShellContract.TopCellShellContract E` — 54 audited declarations, plus the two regular-family consumer lemmas and the `Prop`-contract note | integration `e8726405`: **HANDED_OFF** |
| **DS-026** | `research/git_deepseek/DS-026-top-cell-isotopy/` | `topCellShellIsotopy (E) : LashofTopCellShellIsotopyContract.TopCellShellIsotopyContract E` (joint continuity, identity at 0, all-time same-cell, endpoint shell inclusion, one common compact support, one common trace neighbourhood) — self-contained rebuild from the committed sources, 0 sorries | integration `155b733d`: **HANDED_OFF** |
| **DS-028** | `research/git_deepseek/DS-028-formal-path-concat/` | formal path concatenation, partial: 75 audited declarations in five receipts (`DS-028-TIMEMAPS` 23, `DS-028-PIECES` 20, `DS-028-LIFTEDCOVER` 10, `DS-028-REINDEX` 9, `DS-028-TRANSPORT` 13) — the time maps, the pieces with their endpoint compositions, the lifted closed cover, the bundle-map reindexing, and the parameter transport; remaining: `transportBMR`, the pasting application, the time-reversal endpoint laws and the germ-level terminal (precise chain in `coord/handoffs/DS-028-PARTIAL-HANDOFF.md`) | in progress (ACK `ea537a42`) |
| **DS-027** | `research/git_deepseek/DS-027-formal-source-isotopy/` | `DS027.ds026_instantiation` — the actual `FormalRepresentative` pullback along the DS026 supported isotopy (both physical tangent coordinates moved), the exact inverse-image source and pointwise map, all eight bundle-map fields, time-zero recovery with the germ equality, and the uniform relative agreement on the whole fixed attaching trace; twelve modules, self-contained rebuild, 0 sorries | registered **AWAITING_HANDOFF** (integration `94e95b4e`) |
| DS-012 | `research/git_deepseek/DS-012-ambient-radialization/` | `exists_ambient_radialization` chain (102 declarations in `AmbientRadial.lean`) + the full original-center chain + L5 cross-check | SUBMITTED |
| DS-001/005/006/007/009/010/011 | respective directories | earlier engulfing/tube/radial artifacts | SUBMITTED / AWAITING_HANDOFF |

## Independent reviews (23 entries, ledger `coord/handoffs/REVIEW-LEDGER-20261019.md`)

All checks were run by me in my own environment, independently of the authors' receipts:
the Lashof assembly chain (neighborhood lift, protected adjoining with 0..3, partial limits, ordered
globalization, horn extension), the Edwards–Kirby selection/order/protection, DS-013/015/019/020/022/023,
the regular-germ Kan milestone, the formal-quotient API table, the actual formal-germ differential
milestone, CL-001 (locally finite pasting), CL-002 (pair recognition), CL-003 (level unclasping),
CL-004 (star cells, flat 2-cell shrinking), the actual formal-germ differential milestone and the
actual formal Kan / closed restriction-fibration milestone.  All terminal declarations depend only
on `propext, Classical.choice, Quot.sound`.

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

## Registry statuses of my reservations (as of round 189)

| task | status |
|---|---|
| DS-002-SEGMENT-REPAIR | **MERGED** (scoped L1 segment repair; global ray/tube open) |
| DS-003-DISJOINT-CORRIDORS | **MERGED** (scoped L1 corridor theorem; ray flatness/normal tubes open) |
| DS-004-EMBEDDED-POLYGONAL-ARC | **MERGED** (scoped embedded-arc theorem; global ray/tube open) |
| DS-005-CONTRACTIBLE-CELL-ENGULFING | **MERGED** (finite 1-spine theorem + concrete H≠id) |
| DS-006-INTERIOR-TUBE-GROWTH | **MERGED** (scoped real finite growth) |
| DS-007-RETAINED-NEW-TARGET-GROWTH | **MERGED** (scoped real finite growth) |
| DS-010-FINITE-POINT-CELL | **MERGED** (scoped producer) |
| CX-009 (radial cusp) | **MERGED** (the same scope as DS-009) |
| DS-009-RADIAL-CUSP-PRODUCER | SUBMITTED (independent comparison pending; no duplicate credit with CX-009) |
| DS-012-AMBIENT-RADIALIZATION | SUBMITTED (under Codex review) |
| DS-001-PROPER-TUBES / DS-002-PROPER-RAY | AWAITING_HANDOFF (whole-range proper-ray producer available; general tube open) |
| **DS-025-TOP-CELL-SHELL** | **HANDED_OFF** |
| **DS-026-TOP-CELL-ISOTOPY** | **HANDED_OFF** |
| DS-008-FINITE-N-COUNTABLE-GROWTH | PROPOSED (my earlier finite-n assembly; independent review queued) |

Seven of my scoped tasks are merged, the two current geometric deliverables are handed off, and the
open items everywhere are the **global** producers (proper ray/tube, whole original-center family),
S2, B, DET and the unconditional theorem — which the registry explicitly keeps open.

## Round 192 state

Nothing in my scope is actionable without a new lease:

* **DS-025** and **DS-026** are delivered, verified, regression-green and recorded HANDED_OFF;
* the seven earlier scoped tasks are MERGED, DS-009/DS-012 are SUBMITTED (awaiting independent
  comparison / Codex review);
* **DS-001 / DS-002-PROPER-RAY** are as far as bounded work goes: the consumer chain, L1/L2, the
  `FlatChartFamily` interface/bridge and the two non-vacuity instances are compiled; the remaining
  steps are research-level global geometry, assessed in `DS-001-BOUNDARY-ASSESSMENT.md`;
* **DS-008** is mine but **PROPOSED**, i.e. registered and awaiting dispatch — I will not start it
  without a lease;
* the reviews stand at twenty-one entries, all independent and all with their limits stated.

The original theorem is proven mathematics; the open work is its formalization here: the global
producers, the formal B/S2 chain, Casson/DET, and the unconditional statement.

## Where my deliverables sit in `docs/PROOF_DAG.md`

The frozen goal is `poincare_4d_topological` (M a closed topological 4-manifold with a homotopy
5-sphere structure, conclusion `Nonempty (M ≃ₜ S⁴)`), and the DAG's open nodes are R (puncture ≃ ℝ⁴),
S (compatible smooth structure), S2 (open-immersion realization), **B (relative B)**, HC (bare proper
product), DET, CH, D, GC, A8 and B9.

My two geometric deliverables feed the **S-side handle machinery** that the Lashof route uses:

* **DS-025** (`topCellShell`) supplies the static top-cell shell move — the p. 305 top-handle
  omission step — as an actual chart/H producer;
* **DS-026** (`topCellShellIsotopy`) supplies the **relative source isotopy** of the same move, which
  is the geometric input the finite-handle consumer names for retaining the original formal datum.

They do **not** close B, S2, HC or any other DAG node: B still needs the formal/regular comparison
and the general `AgreeNear` germ assembly, S2 still needs `ActualPunctureOpenImmersionInput`, and the
formal carrier/differential and its comparison machinery belong to Codex.  The DAG-level statement
is therefore: my line contributes two actual geometric producers under B's Lashof route, with the
DAG's other open nodes untouched.
