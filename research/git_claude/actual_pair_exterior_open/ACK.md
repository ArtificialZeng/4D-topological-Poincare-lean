# ACK — CL-ACTUAL-PAIR-EXTERIOR-OPEN

- Contract: `/Users/zeng/Lean4D-worktrees/integration/coord/lead/tasks/CL-ACTUAL-PAIR-EXTERIOR-OPEN/TASK.md`, integration
  `d8a65048c`, as relayed by the user on 2026-10-23.
- Owner: Claude-Q. Worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_pair_exterior_open/`. I make no writes to root's
  `actual_box_cp3_transfer` and do not touch root's X2 replacement lemma; its objects are only imported.
- Inputs:
  - root `59e40b830` / handoff `ff4207a78` (frozen `originalBoxCP3Target`, generic `exists_placedCP3`);
  - my BOX-CHART `c6e27d7c6` and LB-2 `a7f85f435`.
  Nothing is replayed.
- The assessment timestamp erratum is appended to `checkpoint_cp3_exterior_assessment/ASSESSMENT.md` in this commit.

Scope:
- A successor of root's frozen `originalBoxCP3Target`, with all premises and conclusions retained and the SAME `Φψ`,
  `G`, `ΨZ`, `J`, `Ψlow`, `Zlow`.
- For the SAME produced lower block, it RETAINS LB-2's compactness, physical-end avoidance, level law and frontier
  witness `O`. These are projected from my box-chart call (the sibling LB-2 conjunct), not re-produced.
- Inside the given-`Ψ` branch, ONE explicitly named new original-data input `hsingle3 : ∀ i : Index F c₃,
  i = Sum.inl p₃` (normalization; unproved; NOT added to the old cp3 theorem). `hsingle2` and the lower gap stay.
- Conclusion **X1**: `Zo = {z ∈ Z | −1 < t(ΨZ z), ‖a‖ < 2, ‖c‖ < 2}` is OPEN in the SAME
  `X = SublevelSpace g (c₃ + C₃.scales.b/4)`.
  - Proof route: the adjunction quotient criterion twice, and the original fibres of ALL lower points.
  - Also exported: the SAME `jlower`, `range jlower ∩ Z = range jlow`, and the cover `X ⊆ Z ∪ range jlower`.
- No global compactness of `X` is assumed.

Not claimed: X2 (root), X3 identification, X4 ends/deep laws (the `collarDrop` law is still to be inspected),
cancellation, Whitney/DET, the product. No push, no new agents or models.
