# ACK: CL-RESUME-CHILD-COMPACT-PIECE-COVER

- Contract: integration `7b7414152`, `coord/lead/tasks/CL-RESUME-CHILD-COMPACT-PIECE-COVER/TASK.md`.
- Owner: Claude-Q, same session and model. Exclusive NEW scope `research/git_claude/actual_child_compact_piece_cover/`. The previous negative-window task (`de694c27b`/`4b5a85157`) is complete and is not overwritten.
- No new model, no other author's source edited, no push. Commits use the contract's author `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Consumer: Codex-3's `collaredFiniteHitsTarget_holds` (`286ffc35e`). It needs `range F ⊆ ⋃ i, e i '' K i`, with a `Fintype` family of `ContMDiff IPlane JFour ∞` maps `e i` and compact `K i`. This task supplies the ORIGINAL child-core part of that cover. Global source smoothing is NOT re-proved.
- Plan: freeze the exact raw target first, then prove.
  1. **Local, actual.** For every `T`, `hT : NoTerminalVertices T`, `w`, with the native `lChartedSpace`/`lIsManifold` on `ieSet T (parent w)`, and every `x` with `‖x‖ < outerRadius (kinkCount 2 w)`:
     - there is `δ > 0` with `closedBall x δ ⊆ ball 0 (outerRadius …)`;
     - there is a GLOBALLY `ContMDiff IPlane JFour ∞` map `e : ℂ → ieSet`;
     - `e y = truncC3Map T w (Sum.inl ⟨y, hy⟩)` for EVERY `y ∈ closedBall x δ` and every `hy`;
     - the chart is exposed: there is a child block chart `i` with `(y, 0) ∈ blockSrc i` and `e y = lChartDiffeo … (childChartIndex T w i) (y, 0)` on that ball.
  2. **Finite (the contract's form).** For EVERY compact `K ⊆ ball 0 (outerRadius …)`: `∃ n e L`, with each `e i` `ContMDiff IPlane JFour ∞`, each `L i` compact, and every `x ∈ K` (any `hx`) hit as `e i z = truncC3Map T w (Sum.inl ⟨x, hx⟩)` for some `i` and some `z ∈ L i`. Empty `K` is allowed.
- **Route.**
  - At `x`, my `exists_blockSrc` picks `i` with `(x, 0) ∈ blockSrc i`; kink double points and port circles are included.
  - The preimage `{y | (y, 0) ∈ blockSrc i}` is open, so take `ε` with `ball x ε` inside it and `δ = ε/3`.
  - A plane `ContDiffBump` `ψ` at `x` (radii `δ < 2δ`) gives `λ y = x + ψ(y) • (y - x)`. It is the identity on `closedBall x δ`, and its range lies in `ball x (2δ)`.
  - Set `e y = φ (λ y, 0)` with the actual `φ = lChartDiffeo … (childChartIndex T w i)`. It is globally smooth because φ is smooth on its open source, which contains every value. φ is NOT assumed smooth elsewhere.
  - The pointwise equality comes from the literal `childChart_val` and `core_blockChart`; the ball lies in the open disk by `norm_lt_of_blockSrc`.
  - The finite step: `IsCompact.elim_nhds_subcover` with the open balls `ball x δ_x`, enumerated by `Finset.equivFin`, and `L i` the closed balls. It CONSUMES the local producer.
- Not claimed: the child boundary or time-zero seam, the cylinder angular patches (root), the full C3 cover, Whitney/DET, the theorem.
