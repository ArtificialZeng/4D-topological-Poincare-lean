# CL-RESUME-CHILD-COMPACT-PIECE-COVER: report

## Header

- Contract: integration `7b7414152`. ACK `16fa75532`. Freeze `c05631f29`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Owner: Claude-Q, same session and model. No additional model, no other author's source edited, no push.

## Result

`Poincare4D.ActualChildCompactPieceCover.childPieceCoverTarget_holds : childPieceCoverTarget` is PROVED. The frozen raw consumer gives `childPieceCover_exact`. Both sub-targets also have named producers with their exact frozen types:
- `childLocalPieceTarget_holds : childLocalPieceTarget`;
- `childCompactPieceCoverTarget_holds : childCompactPieceCoverTarget`, which is the contract's form.

### 1. The actual local piece (`local_piece`)

For every `T`, `hT : NoTerminalVertices T`, `w`, with the native `lChartedSpace`/`lIsManifold` on `ieSet T (parent w)`, and EVERY `x` with `‖x‖ < outerRadius (kinkCount 2 w)`, the following hold. Kink double points and port transition circles are included.
- There is `δ > 0` with `closedBall x δ ⊆ ball 0 (outerRadius …)`.
- There are a child block chart `i` and a GLOBALLY `ContMDiff IPlane JFour ∞` map `e : ℂ → ieSet`.
- **Actual chart.** For every `y ∈ closedBall x δ`, `(y, 0) ∈ blockSrc i` and `e y = lChartDiffeo … (childChartIndex T w i) (y, 0)`.
- **Literal core.** For every `y ∈ closedBall x δ` and every `hy`, `e y = truncC3Map T w (Sum.inl ⟨y, hy⟩)`.

**Construction.**
- My `exists_blockSrc` gives `i`. The preimage `{y | (y, 0) ∈ blockSrc i}` is open, because the chart source is open; take `ε` with `ball x ε` inside it and `δ = ε/3`.
- A plane `ContDiffBump` `ψ` at `x` with radii `δ < 2δ` gives the clamp `λ y = x + ψ(y) • (y - x)`. It is `C^∞`, it is the identity on `closedBall x δ`, and its range lies in `ball x (2δ)`, inside the open source.
- `e = φ ∘ (λ, 0)` with the actual `φ = lChartDiffeo … (childChartIndex T w i)`. φ's smoothness is used ONLY at points of its open source (`contMDiffOn_toFun`), and every value of `(λ, 0)` lies there.
- The literal equality is `childChart_val`, then `truncC3Map_inl`, then `core_blockChart`. The ball lies in the open disk by `norm_lt_of_blockSrc`.

### 2. The finite cover (`compact_cover`; the contract's form)

For EVERY compact `K ⊆ ball 0 (outerRadius …)`, with no hardcoded radius and `K = ∅` allowed: `∃ n (e : Fin n → ℂ → ieSet) (L : Fin n → Set ℂ)` such that
- each `e i` is `ContMDiff IPlane JFour ∞` and each `L i` is compact;
- every `x ∈ K` (any `hx`) satisfies `e i z = truncC3Map T w (Sum.inl ⟨x, hx⟩)` for some `i` and `z ∈ L i`. In fact `z = x`.

**Construction.**
- It CONSUMES `local_piece` at the points of `K`; the gate checks that the transitive closure of `compact_cover` contains `local_piece`. The choice is non-dependent: off the disk it falls back to the piece at `0`.
- `IsCompact.elim_nhds_subcover` gives a finite `t ⊆ K` whose balls `ball x δ_x` cover `K`. The pieces are enumerated by `Fintype.equivFin t`, with `L i = closedBall x_i δ_{x_i}`.

### Consumer fit

Codex-3's `collaredFiniteHitsTarget` (`286ffc35e`) takes a `Fintype` family `e : κ → ℂ → X` of `ContMDiff IPlane JFour ∞` maps, compact `K i`, and `range F ⊆ ⋃ i, e i '' K i`.
- With `κ = Fin n`, `childCompactPieceCoverTarget_holds` supplies exactly the child-core part: every original core value over `K` lies in `⋃ i, e i '' L i`.
- Assembling it with the other parts of `range F` (seam and cylinder pieces) is root's job.

## Receipts

All receipts: Lean 4.35, environment `c2bc43879545…`, zero warnings, watchdog clear.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| ChildPieceCoverTarget-001 (frozen) | 0 | 0889744ef0a8 | e75aa0716a78 | 4.06 GB |
| ChildPieceCover-001 (superseded) | 0 | 2613a3389516 | da695fac4cb0 | 4.08 GB |
| ChildPieceCover-002 | 0 | 2e07d591051e | a7d637a00d93 | 4.08 GB |
| AuditChildPieceCover-001 | 0 | c7b4695b31c6 | bc5edda3928c | 4.80 GB |

- The committed oleans equal the receipts `ChildPieceCoverTarget-001`, `ChildPieceCover-002` and `AuditChildPieceCover-001`.
- **Gate.**
  - ALL14 (6 + 7 + 1; 3 of them generated, 0 private), std3, owned and transitive safety, closure 85884.
  - SUPPLIED ×4 with exact frozen types: the full target by its producer and by its exact consumer, plus both sub-targets.
  - CONSUMES: `compact_cover` → `local_piece`.
- **USES (14 direct suppliers, all in the producer closure).**
  - Mine: `exists_blockSrc`, `core_blockChart`, `norm_lt_of_blockSrc`, `childChartIndex`, `childChart_val`, `truncC3Map`, `truncC3Map_inl`.
  - Atlas: `lChartDiffeo`, `lChartDiffeo_source`.
  - Mathlib: `PartialDiffeomorph.contMDiffOn_toFun`, `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `IsCompact.elim_nhds_subcover`, `Fintype.equivFin`.
- **Environment.**
  - My objects directory, then the committed `actual_child_core_native_germs` LEAN_PATH verbatim (845 entries).
  - Object/import path for consumers: prepend `research/git_claude/actual_child_compact_piece_cover/objects`, then `import ChildPieceCover`, namespace `Poincare4D.ActualChildCompactPieceCover`.
  - No library was rebuilt, and no supplier hash census was repeated.
- **Probes.** See `PROBE_PROVENANCE.md`: 7 runs, none failed; two warnings were fixed before the official builds.

## Remaining gap (NOT claimed)

- The cover is for compact sets in the OPEN child disk. The child BOUNDARY circle and the time-zero seam are not covered here, and neither are the attachment cylinder's angular patches. These stay root obligations: e.g. my `actual_c3_outside_time_zero` and `actual_c3_negative_piece_cover` give pieces of those, but no full assembly is claimed.
- Not claimed: a full C3 cover, global C3 smoothness, Whitney/DET, completion of the original theorem. The original theorem remains OPEN.
- Sources: Freedman 1982, pp. 385 and 388 (the C3 child cores of Lemma 4.2). The finite smooth image cover is a formalization input to the already proved finite-sheet Sard preparation, not a new Freedman theorem.
