# CL-ACTUAL-TYPE-II-SECOND-PORT-COMPONENTS: author report

Claude proof engineer (LEAD-011), branch `agent/claude`, exclusive scope
`research/git_claude/actual_type_ii_second_port_components/`.

| step | commit |
|---|---|
| Dispatch | `integration 4aeec1ab9` |
| ACK, freeze | `179b6be2d` |
| Review request | `bb69687a5` |
| Root raw approval, Core authorized | `integration b59b9254e` |

As the TASK required, no Core was compiled before that approval. Probes 001–003 compiled only the two targets and
their two `Iff.rfl` checks. Everything else was compiled only after it (probes 004 onwards).

## Result

Both frozen entries and both full literals are proved with official Lean 4.35. The axioms are only `propext`,
`Classical.choice` and `Quot.sound`.

| frozen target | proof |
|---|---|
| `originalSecondPortComponentsBudgetTarget` (Entry A, explicit margin) | `secondPortBudget_holds` |
| `originalSecondPortComponentsTarget` (Entry B, original numeric cases) | `secondPort_holds` |
| `originalSecondPortComponentsBudgetFullLiteralTarget` | `secondPortBudgetFullLiteral_holds` |
| `originalSecondPortComponentsFullLiteralTarget` | `secondPortFullLiteral_holds` |

**The situation.** The first port is unary and `u` is routed through it. The first tag `b` is fixed, and
`K = descPiece T D w L 1 (h, u) ∩ range G_b` is the old refined piece. On it, both entries give the following.

0. **The first port.**
   - `θ₀ ≡ −σ_b`;
   - `(P b ξ).1 = θ₀` and `(P b ξ).2 = N_b ξ` on the whole first ball, with the accepted first read;
   - `J_b` is an isometry, preserves the norm, and is a two-sided inverse of `N_b` on all of `ℂ`.
1. **The second parameter.**
   - `P₂ c η = (−σ₂, c₂)`;
   - for `ξ = J_b (Z₂ c η) ∈ B₂`, `G₂ c η = G_b ξ` and `stdPattern sign′ k′ (P₂ c η) = P b ξ`, uniquely in
     `Parameters`;
   - `sourceRead (G₂ c η) = toPair (stdPath T (D + 1 + (1 + 1)) u.val (P₂ c η))`.
2. **The whole piece.**
   - `K = range G₂ false ∪ range G₂ true`;
   - both ranges are nonempty, compact and connected, and they are disjoint;
   - both maps are closed embeddings;
   - each range is the connected component in `K` of each of its points.
3. **Nesting.** Both ranges lie in `interior (range G_b)` and in `interior (descPiece T D w L 0 (h, v₀))`.
4. **Quantitative source contraction.**
   - `dist (z₂ c η) (z₂ c η′) = ρ₁ ρ₂ · dist η η′`;
   - `dist (G₂ c η) (G₂ c η′) ≤ 4 wtr · ρ₁ ρ₂ · dist η η′`;
   - `ρ₁ = 7/8192` and `0 < ρ₂ ≤ 7/8192`.

So every unary–unary original path gives two new source tags, and so does the first `b = false` disk of a ramified
second port with `phaseBudget k′ < 1` or `n′ ≤ 9`. Since `dist η η′ ≤ 4`, each new complex source disk `z₂ c B₂` has
diameter at most `4 ρ₁ ρ₂ ≤ 4 · (7/8192)²`. Its planar image `G₂ c B₂` has diameter at most `16 wtr · ρ₁ ρ₂`.

## Proof

1. **`TypeIISecondPortFirst`.**
   - **Unary phase.** On a unary port, `phaseLift` and `phaseBudget` vanish: the literal sum runs over a subsingleton
     `Fin 1`, so the sign is never erased.
   - **The angle identities.** `angle_eq_iff_two_pi_dvd_sub` with integer witnesses `1, 2, 1, 1`.
   - **`N`/`J`.** `frameMap_frameInv`, `frameInv_frameMap`, `conjIf_conjIf` and `Circle.coe_mul`.
   - **Distances.** `conjIf`, `diskUinv` and `frameMap` preserve distances, and `compW` scales by `wtr`.
   - **`hatchMap`** is `4 wtr`-Lipschitz in the max metric, because `wtε = 1/32 ≤ 4`.
2. **`TypeIISecondPortSlice`: the whole second slice.**
   - `guard_angle_real` generalizes `guard_angle'` to a real incoming angle.
   - **Hooks are excluded first**, as root required. In `second_forward`, a guard point gives
     `‖C_{m′} v‖ ≤ 17/64` by the actual `norm_tubeChart_le_seventeen_sixtyfourths`. Only then do `phaseLift_le` and
     the margin put `θ₀ − φ v` in `slice_generic`'s range.
   - `slice_generic` and `arc_at` then leave only arcs I and III. So `Z = A′ + c′ • C_{m′} (compW c η)` with
     `‖η‖ ≤ 2`.
   - **Converse** (`second_point`): every `η` reconstructs the guard as `tubeChart (σ₂, ζ₂)`.
   - No smaller imaginary bound is assumed anywhere.
3. **`TypeIISecondPortMetric`.** `second_components_generic` is `components_generic` lifted to an abstract classified
   first map and its inverse. Its `connectedComponentIn` proof uses the two disjoint closed ranges, with no local
   connectivity. `compW_inj` separates the disks `±lq + wtr B₂`.
4. **`TypeIISecondPortCore`.**
   - **Entry A.**
     - ONE `componentDescendant_holds` call, eligible by `n = 1 ≤ 9`.
     - Its depth-one guard, with `guard_iff`, gives the classification of `K`.
     - Its inverse at `x′ = tubeChart.symm (tubeChart (σ₂, ζ₂)) = (σ₂, ζ₂)` gives the unique `P₂`.
     - `stdPath_liftVertex` and `stdPath_succ` along the routing give the read.
     - Its strict nesting at `j = 0` gives the nesting, with `par u = v₀` and the depth-zero coverage
       `descPiece 0 ∩ range G_b = range G_b` (`relStd 0 = id`).
     - The distance chain gives `ρ₁ ρ₂`. Continuity comes from the Lipschitz bound, and injectivity from the distance
       identity.
   - **Entry B.** `margin_of_cases` with `pi_gt_three''`, `budget_small` and `phaseBudget_unary`, then ONE Entry A.

## Receipts

All receipts come from official `environment/build.py`, with exit 0 on the first attempt, under environment sha256
`dc7ff03a…`. This scope's Mathlib overlay has certificate `1a17cfdf…` and is not committed. Every log is empty, except
the audit's, which contains only gate and `#print axioms` output.

| module | receipt | source sha256 | peak RSS | time |
|---|---|---|---|---|
| TypeIISecondPortTarget (frozen) | `-001` | `a2521a0b…` | 3.83 GB | 7 s |
| TypeIISecondPortFullLiteralTarget (frozen) | `-001` | `65348939…` | 3.82 GB | 8 s |
| TypeIISecondPortFirst | `-001` | `56098f80…` | 3.84 GB | 10 s |
| TypeIISecondPortSlice | `-001` | `02a0d12f…` | 3.80 GB | 6 s |
| TypeIISecondPortMetric | `-001` | `a761f199…` | 3.83 GB | 6 s |
| TypeIISecondPortCore | `-001` | `1ca95a35…` | 3.88 GB | 7 s |
| TypeIISecondPortLiteral | `-001` | `ae0a7def…` | 3.82 GB | 11 s |
| AuditTypeIISecondPort | `-001` | `c0797f82…` | 4.59 GB | 20 s |

**Source binding.** In every receipt, `source_sha256` before and after compilation are equal. The target hashes equal
`TARGET_FREEZE.sha256` and root's `b59b9254e` record. Every official proof source is byte-identical to its last probe.
MANIFEST lists every committed file.

**Development probe.** All 13 probe runs are archived, including the failure and the kill. They are not evidence.

| run | outcome |
|---|---|
| 005 | **The one ordinary failure.** A redundant `rfl` after a closing `rw`; removed in 006. |
| 008 | Compiled, but with an unused-tactic linter warning (`try rfl`); removed in 009 for a zero-warning Core. |
| 011 | Only printed the origin module of each consumed name, so the audit's origin table is exact. |
| 012 | **Watchdog kill** (`TIME`, 240 s). The first audit scanned the whole 585-path environment three times. |
| 013 | The audit, changed: owned declarations are enumerated from the seven owned modules' own constant tables. Passed in 23 s with the same 63 declarations. |

The killed audit was not rerun unchanged. Its first draft is preserved in run 012.

## Audit (`AuditTypeIISecondPort-001`)

- **Origin of names.** 65 declarations are pinned to their true modules:
  - the four frozen targets and `secondInputAngle`;
  - the parent `componentDescendant_holds`, its target, `liftVertex`, `compW` and `stdPath_liftVertex`;
  - the ramified phase and components: `phaseLift`, `phaseBudget`, `hatchAlpha`, `sigmaOf`, `arc_at`, `norm_W`,
    `norm_source`, `pi_gt_three''`, `phaseLift_le`, `angleH_phaseLift`, `budget_small`;
  - the meridian maps and lemmas, including `guard_iff`;
  - `slice_generic` and `stageT`, `norm_tubeChart_le_seventeen_sixtyfourths`, the `TubeCharts` frames, and the tube
    constants;
  - `stdPath_succ`, `relStd`, `ancestor`, `Desc`, `par`, `descPiece`, the open-chart names and `sourceRead`.
- **std3 and safety.** All 63 owned declarations, private and generated ones included, pass std3 with no
  unsafe/partial/implementedBy.
- **Exact types.** All four proofs have exactly the frozen types.
- **Direct consumption.** 39 pairs are checked, following auxiliary proofs. Among them:
  - Entry A consumes the parent and `guard_iff`, `phaseLift_le`, `angleH_phaseLift`, `norm_source`,
    `stdPath_liftVertex`, `stdPath_succ`, `hatchMap_injective`, `mem_tubeChart_source`, and every owned lemma;
  - `second_forward` consumes `norm_tubeChart_le_seventeen_sixtyfourths`, `slice_generic` and `arc_at`;
  - Entry B consumes Entry A and `margin_of_cases`, which consumes `budget_small`;
  - the literals consume their entries.
- **Root's gate items, checked in Lean.**
  - **One actual parent use per entry.** `componentDescendant_holds` occurs exactly ONCE in Entry A and its auxiliary
    proofs, and in no other owned declaration. Entry B uses Entry A exactly ONCE and the parent never directly.
  - **Raw ↔ full literal** holds by `Iff.rfl` for both entries, in the official audit.
- **Owned supplier frontier.** 24 modules. None is a shrinking, reembedding, nullity or standardness module.
- **Full transitive closure.** It has 87580 names and 1019 project modules. It reports the same three inherited
  internal closure modules as the accepted predecessors' audits: `BoxShrink`, `CellularShrinking` and
  `ActualOuterShrink`. No owned declaration consumes them directly.

## Commits

| commit | content |
|---|---|
| `179b6be2d` / `bb69687a5` | ACK, environment, frozen raws and literals (`-001`), and the review request |
| (this commit) | The five proof modules, the audit, their receipts, REPORT, MANIFEST and the probe archive |

This is an author compile. Root's `b59b9254e` is an independent source review of the raw targets, with no independent
rebuild. Source integration and an independent Core compile are root's.

## Not claimed; next

This task does not claim any of the following:
- that the accepted `Θinf` separates the new tags (the second tag is geometric and independent of the old labels);
- non-unary first ports, which need a nonconstant normal chart;
- `b = true` ramified second ports beyond Entry A's margin, or hook/connector geometry;
- any all-valence or all-depth statement;
- physical solid-torus diameter decay, survival, singletons, shrinking, Casson standardness, DET or Poincaré.

**Immediate consumer, per the TASK.** At stage `0` of the fixed-first `RefinedAt`, routed through a unary first port
under the second budget, the old piece admits exactly these two source pieces. At later stages they would be pulled
back through `relStd` / `sourceRead`, as the descendant theorem did for the first tag.

The original 4D topological Poincaré theorem remains INCOMPLETE.
