# ACK: CL-RESUME-JUNCTION-OUTSIDE-COVER

- Contract: integration `005961bda`, `coord/lead/tasks/CL-RESUME-JUNCTION-OUTSIDE-COVER/TASK.md`.
- Owner: Claude-Q, same session and model, branch `agent/claude-q`. It follows my full local arc (`9ca5a5378`/`128da03a8`). Exclusive NEW scope `research/git_claude/actual_junction_outside_cover/`.
- No new model, no other author's scope, no push. Commits use `Claude proof engineer <claude@local.invalid>`.
- Not duplicated:
  - Codex-2's LOCAL half-neighbourhood parameter IFT and its endpoint-only theorem (`actual_junction_track_piece_cover`). That scope is uncommitted in Codex-2's worktree apart from its target freeze, so I depend only on the COMMITTED atlas lemmas underneath it.
  - Root's negative-corner blow-up.
  - Codex-4's negative local arc cover.
  - Codex-3's positive-time whole cylinder.
- Plan: freeze the target first, then prove. For every original `T`, `hT`, `w` and junction `j : Bool` (both signs, via the parent sign), under the native `lChartedSpace (ieFamily T (parent w))`:
  - there is `δ > 0`, `δ < t₁`, `δ < 1/8`;
  - there are finitely many GLOBAL `ContMDiff IPlane JFour ∞` maps `e i : ℂ → ieSet` with compact `K i`, covering EVERY literal `truncC3Map (Sum.inr ⟨(t, (circleCoordinate m).symm τ), ht⟩)` with `t ≤ δ` (`t = 0` included), `|τ - jTau j| ≤ δ` and `jSide j * (τ - jTau j) ≤ 0` (the OUTSIDE half; endpoint equality included);
  - no readout, cover or equality premise.
- Strong intermediate (frozen too): `Q (t, τ) = ((τ : ℂ) - I t/8, 0)` lies in the actual junction `fSrc`, and `fMap ⟨Q, _⟩` is that literal `truncC3Map` value.
  - Route: the junction chart's outside branch (`jWC_out`, weight 1 including equality), `jDisk_jOut`, `jChart_parent`, `cdisk_out`, then `outsideArcFormula_holds` on the CLOSED `[1/2, 1]`, then `homotopyFun_outside` for the reduced normal radius.
  - At the LEFT junction (`τ ≤ 0`) the actual circle point is reached through `τ + 1 ∈ [1/2, 1]`, with a proved `loopCircle` equality; there is no pretence that `τ ≥ 0`.
  - The cover then comes from my `ieChartCompactPieceCoverTarget_holds` (`235b98763`) with `g z = (z, 0)` on the compact rectangle image.
- If an atlas supplier turns out to be missing, I will report the precise missing supplier instead of adding a successful input.
- Not claimed: the LOCAL half (Codex-2), a full C3 cover, Whitney/DET, the theorem.
