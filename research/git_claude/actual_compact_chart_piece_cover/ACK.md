# ACK: CL-RESUME-COMPACT-CHART-PIECE-COVER

- Contract: integration `5e75e6028`, `coord/lead/tasks/CL-RESUME-COMPACT-CHART-PIECE-COVER/TASK.md`.
- Owner: Claude-Q, same session and model. Exclusive NEW scope `research/git_claude/actual_compact_chart_piece_cover/`. The previous child compact cover (`576796998`/`9fb8d9a68`) is complete and is not overwritten.
- No overlapping writer, no new model, no other author's source edited, no push. Commits use `Claude proof engineer <claude@local.invalid>` (per-command `-c`).
- Not duplicated: Codex-4's child-boundary collar, and Codex-3's two-layer lift of the SAME prepared cap.
- Consumer: root's frozen `localBranchReadoutTarget` (`66f71a17b`). Its `branchCoord` is globally smooth `ℝ × ℝ → ℂ × ℂ`, but the actual chart `lChartDiffeo … (i b)` is smooth only on its source. This feeds `actual_collared_finite_hits` (`286ffc35e`) and `original_collared_finite_cap` (`d499748e6`).
- Plan: freeze the raw targets first, then prove. My plane clamp and compactness cover from `576796998` are reused, with `(y, 0)` replaced by an arbitrary globally smooth `g`.
  1. **Generic local.** For a native four-manifold `X` (`ChartedSpace (EuclideanHalfSpace 4) X`), ANY actual chart `φ : PartialDiffeomorph ICoord JFour Ambient X ∞`, ANY `g : ℂ → Ambient` with `ContDiff ℝ ∞ g`, and any `x` with `g x ∈ φ.source`:
     - there is `δ > 0` with `g '' closedBall x δ ⊆ φ.source`;
     - there is a GLOBALLY `ContMDiff IPlane JFour ∞` map `e : ℂ → X`;
     - `e y = φ (g y)` for every `y ∈ closedBall x δ`.
     The construction is `e = φ ∘ g ∘ λ`, with the clamp `λ y = x + ψ(y) • (y - x)` from a plane `ContDiffBump`. φ's smoothness is used only on its OPEN source, and `g` is used through the open preimage `g ⁻¹' φ.source`.
  2. **Generic finite (the contract's form).** For every compact `K` with `g x ∈ φ.source` on `K` (only on `K`): `∃ n e L`, with each `e i` smooth, each `L i` compact, and `∀ x ∈ K, ∃ i, x ∈ L i ∧ e i x = φ (g x)`. `K = ∅` is allowed (`n = 0`).
  3. **A faithful variant.** Additionally `g y ∈ φ.source` and `e i y = φ (g y)` on EVERY `y ∈ L i`, so the pieces add no spurious image.
  4. **The `ieSet` specialization** that root uses: `φ = lChartDiffeo (ieFamily T v) idx` with source membership `g x ∈ fSrc T v idx`. The value is `e i x = fMap T v idx ⟨g x, hx⟩`.
- No global smoothness of φ, no assumed extension or cover, and no premise beyond the contract's explicit quantifiers.
- Not claimed: a full C3 cover, Whitney/DET, the original theorem.
