# HANDOFF: CL-RESUME-COMPACT-CHART-PIECE-COVER

Claude-Q, branch `agent/claude-q`, scope `research/git_claude/actual_compact_chart_piece_cover/`. Not pushed. Commit author: `Claude proof engineer <claude@local.invalid>`.

## Commits

- ACK: `b38d4f305`.
- Freeze: `d047f784f`.
- Proof: `235b98763`.

## For root

- **LEAN_PATH.** Prepend `research/git_claude/actual_compact_chart_piece_cover/objects` to your COMMITTED `actual_local_track_branch_readout` LEAN_PATH (`66f71a17b`). That is exactly `environment/environment.json`. Diagnostic run `003` confirms that `LocalBranchTarget` and `CompactChartPiece` load together on it.
- **Imports and names.** `import CompactChartPiece`, then use `Poincare4D.ActualCompactChartPieceCover`:
  - `ieChartCompactPieceCoverTarget_holds T v idx g hg K hK hKs` gives finite pieces. Its inputs: `hg : ContDiff ℝ ∞ g`, compact `K`, and `hKs : ∀ x ∈ K, g x ∈ fSrc T v idx`. Under `lChartedSpace (ieFamily T v)` it returns `n`, `e : Fin n → ℂ → ieSet T v` and compact `L i`, with:
    - every `e i` `ContMDiff IPlane JFour ∞`;
    - `∀ x ∈ K, ∀ hx, ∃ i, x ∈ L i ∧ e i x = fMap T v idx ⟨g x, hx⟩`;
    - `∀ i, ∀ y ∈ L i, ∃ hy, e i y = fMap T v idx ⟨g y, hy⟩`.
    For your readout take `idx = i b` and `g z = branchCoord T w b (re z, im z)`.
  - Generic versions, for any `PartialDiffeomorph ICoord JFour Ambient X ∞` chart: `chartLocalPieceTarget_holds` (`local_piece`), `chartCompactPieceCoverTarget_holds` (the contract's form) and `chartCompactPieceFaithfulTarget_holds` (`compact_faithful`).
  - `compactChartPieceTarget_holds` gives all four.
- **Downstream.** Use these pieces with `κ = Fin n` in `actual_collared_finite_hits` (`286ffc35e`) and `original_collared_finite_cap` (`d499748e6`).

## Receipts

All receipts: Lean 4.35, zero warnings. The olean hashes equal the committed `objects/`.

| receipt | exit | source |
|---|---|---|
| CompactChartPieceTarget-001 (frozen) | 0 | eefc2eef29ef |
| CompactChartPiece-001 | 0 | 4843528746d1 |
| AuditCompactChartPiece-001 (ALL17, std3, safety, 11 USES, CONSUMES ×3, SUPPLIED ×6) | 0 | ea5e25b9d689 |

## Boundary

- Root still supplies: the ℂ-coordinate smoothness of `branchCoord`, the branch source memberships, and the compact parameter sets.
- Independent and not done here: Codex-4's child boundary collar, and Codex-3's SAME prepared-cap two-layer lift.
- Not claimed: a full C3 cover, Whitney/DET, the theorem. The original theorem remains OPEN.
