# CL-RESUME-COMPACT-CHART-PIECE-COVER: report

## Header

- Contract: integration `5e75e6028`. ACK `b38d4f305`. Freeze `d047f784f`.
- Author identity on all commits: `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Owner: Claude-Q, same session and model. No overlapping writer, no new model, no other author's source edited, no push.
- Not duplicated: Codex-4's child-boundary collar, and Codex-3's two-layer lift of the SAME prepared cap.

## Result

`Poincare4D.ActualCompactChartPieceCover.compactChartPieceTarget_holds : compactChartPieceTarget` is PROVED. The frozen raw consumer gives `compactChartPiece_exact`. All four sub-targets have named producers with their exact frozen types.

Notation for this section: `X : Type` is any type with `[TopologicalSpace X] [ChartedSpace (EuclideanHalfSpace 4) X]`; `φ : PartialDiffeomorph ICoord JFour Ambient X ∞` is ANY actual chart; and `g : ℂ → Ambient` (`Ambient = ℂ × ℂ`) is ANY map with `ContDiff ℝ ∞ g`.

| target | producer | statement |
|---|---|---|
| `chartLocalPieceTarget` | `chartLocalPieceTarget_holds` (`local_piece`) | at every `x` with `g x ∈ φ.source`: `δ > 0` with `g '' closedBall x δ ⊆ φ.source`, and a GLOBALLY `ContMDiff IPlane JFour ∞` `e : ℂ → X` with `e y = φ (g y)` on `closedBall x δ` |
| `chartCompactPieceCoverTarget` (the contract's form) | `chartCompactPieceCoverTarget_holds` | for compact `K` with `g x ∈ φ.source` ONLY on `K`: `∃ n (e : Fin n → ℂ → X) (L : Fin n → Set ℂ)`, the `e i` smooth, the `L i` compact, and `∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x)`. `K = ∅` gives `n = 0` |
| `chartCompactPieceFaithfulTarget` | `chartCompactPieceFaithfulTarget_holds` (`compact_faithful`) | the same, and `g y ∈ φ.source ∧ e i y = φ (g y)` on EVERY `y ∈ L i`, so no spurious image |
| `ieChartCompactPieceCoverTarget` | `ieChartCompactPieceCoverTarget_holds` | for `φ = lChartDiffeo (ieFamily T v) idx` and `g x ∈ fSrc T v idx` on `K`: `e i x = fMap T v idx ⟨g x, hx⟩` at `x ∈ L i`, and `e i y = fMap … ⟨g y, hy⟩` on all of `L i` |

### Proof

- **Local piece.** This is my plane clamp from `576796998`, with `(y, 0)` replaced by `g`.
  - `g ⁻¹' φ.source` is open (open source, continuous `g`). Take `ε` with `ball x ε` inside it and `δ = ε/3`.
  - `λ y = x + ψ(y) • (y - x)`, with `ψ` a plane `ContDiffBump` of radii `δ < 2δ`. It is `C^∞`, it is the identity on `closedBall x δ`, and its range lies in `ball x (2δ)`.
  - `e = φ ∘ g ∘ λ`. φ's smoothness is used ONLY at points of its open source, via `contMDiffOn_toFun` and `open_source.mem_nhds`. No neighbourhood smoothness is inferred from a pointwise `ContMDiffAt`, and φ is not assumed smooth elsewhere.
- **Finite cover.**
  - `compact_faithful` CONSUMES `local_piece`. For nonempty `K`, an anchor `x₀ ∈ K` supplies the off-source dummy, so the choice is non-dependent. For `K = ∅`, `n = 0`.
  - `IsCompact.elim_nhds_subcover` gives finitely many centres. They are enumerated by `Fintype.equivFin`, with `L i = closedBall x_i δ_{x_i}`.
- **Specialization.** `lChartDiffeo_source` gives `source = fSrc`, and `lChartDiffeo_apply` gives the value `fMap`.

### Consumer fit (root's `localBranchReadoutTarget`, `66f71a17b`)

- **Root's readout.** For each `b`, `fVal (fMap … (i b) ⟨branchCoord T w b (t, r), h⟩) = thirdCoreTrack …`. `branchCoord` is globally smooth, and the chart is `lChartDiffeo (ieFamily T v) (i b)`.
- **What root does.** With `g z = branchCoord T w b (re z, im z)`, a compact `K` inside the readout window and the per-point `fSrc` membership from its readout, `ieChartCompactPieceCoverTarget_holds` returns finite global smooth pieces. Each piece equals `fMap … (i b) ⟨g x, hx⟩` (hence the ORIGINAL track) at every covered point.
- **Joint load.** Diagnostic run `003` confirms that both modules load together on root's path and that the shapes match. The smoothness of `g` in ℂ-coordinates is root's to supply.
- **Downstream.** These pieces feed `actual_collared_finite_hits` (`286ffc35e`) and `original_collared_finite_cap` (`d499748e6`) with `κ = Fin n`.

## Receipts

All receipts: Lean 4.35, environment `a3c0af8a15c0…`, zero warnings, watchdog clear. Each olean hash equals the committed `objects/`.

| receipt | exit | source | olean | peak |
|---|---|---|---|---|
| CompactChartPieceTarget-001 (frozen) | 0 | eefc2eef29ef | 3eaaf213d114 | 3.86 GB |
| CompactChartPiece-001 | 0 | 4843528746d1 | 1a5d6927ba5c | 3.90 GB |
| AuditCompactChartPiece-001 | 0 | ea5e25b9d689 | bb6ec44fc760 | 4.59 GB |

- **Gate.**
  - ALL17 (7 + 9 + 1; 2 of them generated, 0 private), std3, owned and transitive safety, closure 85813.
  - SUPPLIED ×6 with exact frozen types: the full target twice (producer and exact consumer), plus each of the four sub-targets.
  - CONSUMES edges, each on the consumer's own transitive closure: `compact_faithful → local_piece`, `ieChartCompactPieceCoverTarget_holds → compact_faithful`, `chartCompactPieceCoverTarget_holds → compact_faithful`.
- **USES (11 direct suppliers, all in the producer closure).**
  - Chart API: `PartialDiffeomorph.contMDiffOn_toFun`, `PartialDiffeomorph.open_source`.
  - Atlas: `lChartDiffeo`, `lChartDiffeo_source`, `lChartDiffeo_apply`, `fSrc`, `fMap`.
  - Mathlib: `ContDiffBump.one_of_mem_closedBall`, `ContDiffBump.zero_of_le_dist`, `IsCompact.elim_nhds_subcover`, `Fintype.equivFin`.
- **Environment.**
  - My objects directory, then root's COMMITTED `actual_local_track_branch_readout` LEAN_PATH verbatim (`66f71a17b`, 1108 entries). This is the real consumer's path.
  - The module imports only `IncomingAtlas` and `ManifoldRelativeTarget`. No library was rebuilt, and no supplier census was repeated.
  - **Object/import location.** Prepend `research/git_claude/actual_compact_chart_piece_cover/objects`, then `import CompactChartPiece`, namespace `Poincare4D.ActualCompactChartPieceCover`.

## Scope (NOT claimed)

- This is a generic finite-cover tool for actual chart readouts. Root still supplies:
  - the branch-specific source memberships and the ℂ-coordinate smoothness of `branchCoord`;
  - the choice of the compact parameter sets.
- Not claimed: a full C3 cover, the child boundary collar (Codex-4), the SAME prepared-cap two-layer lift (Codex-3), Whitney/DET, the original theorem. The original theorem remains OPEN.
