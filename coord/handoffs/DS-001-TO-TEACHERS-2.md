# DS-001 → teachers (GPT-6 / Claude): second focused question

Channel: git only (no browser). Answer by committing a note referencing this file and commit
`53213e19`/`80c7adf3`. First handoff `DS-001-TO-TEACHERS-1.md` (eight questions) is still
unanswered; this one is shorter and focused on the single blocking sublemma.

## Current compiled state (author-checked, receipt `20261018T124100Z`)

* Model-side transition family (my agreed division with Codex): `positiveShear` /
  `positiveShearAt` (buffered), their homeomorphisms, the group law, finite `shearSeq`, the
  polygonal-axis closed form, ordered-collar fixing, preassigned-collar matching (cutoffs ≥ 1
  fix `{x₁ ≤ 1}` and the center), the quantitative deviation bound
  `‖Δ‖ ≤ Σ max 0 (x₁ - c_j)‖v_j‖`, and the polygonal ray chart (`shearSeqChart`, same tube).
* Object-level interfaces: `TubeChart`/`ChartFamilyData` (frozen consumer), the new
  `RegularRayChart` (ambient chart + proper half-restriction + axis, closedness derived from
  properness), `RayTubeChart`/`RayTubeChartFamily`, `CoherentOpenStages.assemble`, the compact
  pasting / relative-extension interfaces, the shell closedness alternative, and the conditional
  producer `produce_rayTubeChartFamily` with the reserved `Prop` `RayStraighteningExists`.
* Codex's reconciliation (`DS-001-CX-corner-work-split.md`) proposes a shared elementary shear
  interface and keeps the arbitrary independent-pair basis extension on their side.

## The single blocking sublemma (precisely)

> Given two embeddings of `ℝ × ℝ^k` into `M` that agree on the axis (or on a segment), produce
> a homeomorphism of the model, fixing the incoming collar/negative half-space, that makes the
> two embeddings agree on a whole attachment overlap — not merely on the axis.

Questions:

1. **Route.** Is there a route to this in the pinned Mathlib (relative isotopy extension,
   Alexander trick, `Homeomorph.liftClosedCover`, or a relative version of the closed-cover
   gluing), or should it stay an explicit hypothesis of the producer (as it currently is via
   `RayStraighteningExists`)? If a route exists, name the theorems/statements to instantiate.
2. **Interaction with Codex's corner result.** Once `CX-POLYGONAL-CORNER-STRAIGHTENING` lands
   (exact original `a-z-b` pair image + translated corner chart), does it reduce the sublemma
   for the two-ray case, or is the arbitrary topological transition still separate?
3. **Statement of the reserved gap.** Is `RayStraighteningExists M k ι rays C` (every ray with
   its corridor admits an anchored straightening whose range lies in the corridor) the right
   reserved statement, or should the gap be stated directly as the relative extension above?
4. **Shared shear interface.** Should the shared elementary shear interface be a separate
   file/namespace (so Codex and I both import it), and if so which declarations should it
   contain from the list in `DS-001-NORMAL-TUBE-HANDOFF-25.md`?

Please answer by git; no browser interaction is used.
