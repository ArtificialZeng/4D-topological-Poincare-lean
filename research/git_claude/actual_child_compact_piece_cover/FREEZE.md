# Freeze: CL-RESUME-CHILD-COMPACT-PIECE-COVER

- **Build.** `source/ChildPieceCoverTarget.lean` is built as `build/ChildPieceCoverTarget-001.json`:
  - exit 0, zero warnings, std3, peak 4.06 GB;
  - source `0889744ef0a8…`, olean `e75aa0716a78…`, environment `c2bc43879545…`;
  - byte-identical to probe run `002`. Probe run `001` is kept: it passed, but with an unused-binder warning on `∃ hy : (y, 0) ∈ blockSrc i`, which became a conjunction.
- It is committed BEFORE any proof.
- **Environment.** My objects directory, then the committed `actual_child_core_native_germs` LEAN_PATH verbatim (845 entries). The new module names `ChildPieceCover*` were checked unused on the path.
- **`childLocalPieceTarget`.** For all `T`, `hT : NoTerminalVertices T`, `w`, with the native `lChartedSpace`/`lIsManifold`, and every `x` with `‖x‖ < outerRadius (kinkCount 2 w)`: there are `δ > 0`, a chart `i` and `e : ℂ → ieSet T (parent w)` with
  - `closedBall x δ ⊆ ball 0 (outerRadius …)`;
  - `ContMDiff IPlane JFour ∞ e` (global);
  - `∀ y ∈ closedBall x δ, (y, 0) ∈ blockSrc i ∧ e y = lChartDiffeo … (childChartIndex T w i) (y, 0)`;
  - `∀ y ∈ closedBall x δ, ∀ hy, e y = truncC3Map T w (Sum.inl ⟨y, hy⟩)`.
- **`childCompactPieceCoverTarget`** (the contract's form). For every compact `K ⊆ ball 0 (outerRadius …)`: `∃ n (e : Fin n → ℂ → ieSet) (L : Fin n → Set ℂ)`, with every `e i` `ContMDiff IPlane JFour ∞`, every `L i` compact, and `∀ x ∈ K, ∀ hx, ∃ i, ∃ z ∈ L i, e i z = truncC3Map T w (Sum.inl ⟨x, hx⟩)`.
- **`childPieceCoverTarget`** is the conjunction. `childPieceCoverExactRaw` is the literal raw consumer.
- The finite form is exactly the contract's. The local form adds the explicit chart clause the contract asks to expose. Nothing is weakened, and there are no premises beyond the contract's.
