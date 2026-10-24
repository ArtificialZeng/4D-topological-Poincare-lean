# ACK — CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT

- Contract: integration `fe8322bde`, `coord/lead/tasks/CL-ACTUAL-FINITE-SMOOTH-IMAGE-TRANSPORT/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_finite_smooth_image_transport/`.
- Predecessor handed off: `e95956e5f` / `fe55f5cd4`.

## Target, frozen before the proof

**Inputs:**
- original `n`, `sign`; a generic normed `E`; a finite `ι`;
- charts `c j`;
- compact `D j` and C∞ `f j`, with `f j '' D j ⊆ sourceSet (c j)`;
- `A := ⋃ j, chartMap (c j) '' (val⁻¹' (f j '' D j))`, taken literally.

**Outputs:**
1. `IsCompact A`, with no ambient compactness premise.
2. For any actual `H : ℝ → X ≃ₜ X` WITH root's `SmoothChartTransport sign H` (`06e3707c9`, an explicit local producer
   output), ONE common family indexed by `ι × Bool` (`c'`, `D'`, `g`) such that:
   - `D' (j,b)` is compact and `⊆ D j`, and `⋃ b, D' (j,b) = D j` EXACTLY;
   - `g` is jointly C∞;
   - for EVERY `t` and original `x ∈ D' (j,b)`: `g (j,b) (t,x) ∈ sourceSet (c' (j,b))`, and
     `chartMap (c' (j,b)) ⟨g (t,x),_⟩ = H t (chartMap (c j) ⟨f j x,_⟩)`;
   - for EVERY `t`, the union of these chart images is EXACTLY `H t '' A`;
   - every slice is C∞ on a compact domain, and `H t '' A` is compact.

There is no reparametrization and no image or compactness assumption. I do NOT claim that the at-most-two-piece class
is closed under arbitrary composition; the output is the one-step `ι × Bool` reindexing only.

## Route

1. Apply `SmoothChartTransport` to each piece.
2. Choose the data with `Classical.choose`.
3. Prove the exact union with `image_iUnion`, using the pointwise marks.
4. Compactness: compact subtype images and finite `isCompact_iUnion`.

## Efficiency

- Environment: root `06e3707c9`'s `actual_finite_chart_relative_avoidance` LEAN_PATH VERBATIM, with own objects
  prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct only.

Root owns target-core clearing, the protection relations and finite composition. No new model or agent, no push. The
original theorem is OPEN.
