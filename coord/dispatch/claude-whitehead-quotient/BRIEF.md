# CL-003-WHQUOTIENT — discharge the exact metric collapse input

Owner: existing Claude in agent/claude. Root acknowledges completed packet `cd036f85` and general design extension
`8006ff3c`/handoff `bf210f4c` as author-compiled candidates available for development. No repeated full-project audit.
The next missing input is an ACTUAL quotient map, not another theorem conditional on its fibre relation.

## First exact output

From your actual `whiteheadContinuum` in `WhiteheadDefining.lean` at `cd036f85`, construct a genuine target type Y,
MetricSpace Y, and `π : Ambient → Y` with Continuous π, Function.Surjective π, and exactly
`∀ x y, π x = π y ↔ x = y ∨ (x ∈ whiteheadContinuum ∧ y ∈ whiteheadContinuum)`.
Then instantiate your already compiled `definingSequenceData_wStage` and `shrinkableRel_wStage` with THIS map.
No supplied quotient metric, supplied fibre law or supplied shrinkability. A generic compact-closed-set collapse
lemma is welcome if it genuinely produces this instance; do not replace the continuum by a point/model singleton.

A possible explicit route is the collapse pseudodistance
`min (dist x y) (Metric.infDist x K + Metric.infDist y K)`, then its separation quotient. You decide implementation.
Check exact existing metric quotient/gluing APIs first; original compact closed K gives the zero-fibre criterion and
the natural projection is 1-Lipschitz. You must establish triangle and correct topology/continuity, not assume them.
Do not claim near-homeomorphism from ShrinkableRel alone on noncompact Ambient.

## Next consumer, only after the first kernel-checked terminal

Generalize or switch to the actual `DesignTree.stage e` branch decomposition of `8006ff3c` if a clearly faster
existing compact/upper-semicontinuous quotient API supplies it. Exact relation:
`π x = π y ↔ x = y ∨ ∀ k, D.sameTorus e k x y` (use the exact argument order from your source).
State explicitly whether you discharge the single continuum or full ramified design. If the latter is obtained
directly, the former may simply be a specialization; no duplicate proof required.

## Read/write/build boundary

Initially read only this packet, your WhiteheadDefining/DesignDefining/DesignTree exact signatures and directly
referenced pinned Mathlib quotient/metric APIs. No full project/history census. Write NEW files
`research/git_claude/shrinking/WhiteheadQuotient.lean` and/or `DesignQuotient.lean`, with own build record; do not alter
frozen stages or Codex/DeepSeek sources. Existing own incomplete drafts are preserved. No extra CLI/GUI invocation.
Official 4.35 compile new sources, terminal standard-three audit, proof commit then handoff with real SHA and exact
remaining hypotheses. Mathematical implementation choices are yours; report invalid contracts explicitly.
