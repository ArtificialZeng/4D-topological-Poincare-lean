# ACK — CL-ACTUAL-C3-LOCAL-SOURCE-CHART (integration `7f4e72887`)

- Owner: Claude-Q (`agent/claude-q`, same session). Exclusive scope: `research/git_claude/actual_c3_local_source_chart/`.
- Task: for every `T`, `NoTerminalVertices T` and `w : Vertex T 2`, a genuine `OpenPartialHomeomorph`
  `(ℝ × ℝ) → TruncatedC3Source T w (1/4)` around `(1/8, 7/36)`.
  - Its forward map is the ORIGINAL `(t, r) ↦ Sum.inr (t, radialSource … r)`.
  - It hits the exact original point `Sum.inr (1/8, crossingSource …)`.
  - The domain bounds are `0 < t < 1/4` and `1/8 < r < 1/4`.
  - Consumer: `fVal (truncC3Map (χ x)) = thirdCoreTrack T w t (radialSource … r)`.
- The exact target is frozen and compiled BEFORE the proof.
- Consumed, not changed: my `truncC3Map` (`5f3988c1a`), and root's `radialSource` and `radialSource_at_crossing`
  (`2d055245d`).
- Not duplicated: root's native derivative and transversality (`0c00acd6e`).
- No new models, no broad rescan, no push. Original theorem OPEN.
