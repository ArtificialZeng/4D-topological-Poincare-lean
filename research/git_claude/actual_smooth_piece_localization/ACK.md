# ACK — CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

- Contract: integration `c5f25f7f4`, `coord/lead/tasks/CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION/TASK.md`.
- Owner: Claude-Q, existing session, branch `agent/claude-q`.
- NEW exclusive scope: `research/git_claude/actual_smooth_piece_localization/`.
- Predecessor handed off: `06f377a51` / `b3f9f9257`.

## Correction accepted (support-cover handoff `b3f9f9257`)

`06f377a51` proves that the UNION of the inner chart balls covers the whole intersection `A ∩ range nativeBand`. It
does NOT put the whole intersection in EACH ball.

The handoff sentence "the localization of the old intersections into `ball c ρ₁` is supplied for the WHOLE
`A ∩ range nativeBand` by (3)" must therefore NOT be used to discharge a per-chart intersection premise. That
per-chart premise (target core, incoming-arc region, displacement margin, finite induction) is root's. The proved
support-cover statement itself is unchanged.

## Target, frozen before the proof

Inputs ONLY:
- a generic normed `E`, a finite `ι`, and original `n`, `sign`;
- charts `c : ι → ChartIndex n`;
- compact `D j` and globally C∞ `f j : E → Ambient` with `f j '' D j ⊆ sourceSet (c j)`;
- a chosen `i`, and a compact `K ⊆ sourceSet i`.

Outputs: `D' j` and `b j` with:
1. `D' j` compact and `⊆ D j`;
2. `b j = transition sign (c j) i ∘ f j`, which is C∞;
3. `b j '' D' j ⊆ K`;
4. for ORIGINAL `x ∈ D j`: `x ∈ D' j ↔ chartMap (c j) ⟨f j x,_⟩ ∈ chartMap i '' (val⁻¹' K)`;
5. the pointwise mark `chartMap i ⟨b j x,_⟩ = chartMap (c j) ⟨f j x,_⟩` on `D' j`, with no reparametrization;
6. the EXACT physical union equality.

## Route

This generalizes the `cf1c23d39` same-point restriction:
1. The compact chart image is closed (T2 quotient; `isCompact_chartImage`).
2. `D'` is the original-point preimage, through the continuous map on the `D j` subtype.
3. `b` is built with canonical `transition`/`chartMap_overlap_transition` and `transition_contDiff`.

## Efficiency

- Environment: my `cf1c23d39` environment VERBATIM, with only new objects prepended.
- Gate: owned Kernel/std3/safety plus direct USES.
- Pins: direct suppliers only.

Root owns target-core clearing and finite composition; I do not duplicate them. No new model or agent, no push. The
original theorem is OPEN.
