# DS068 — nullity of the actual prototype upper-box images

Owner: DeepSeek, branch `agent/deepseek`, actual worktree `/Users/zeng/Lean4D-worktrees/deepseek`.
Exclusive new scope: `research/git_deepseek/DS-068-prototype-quotient-nullity/`.

## Fixed original inputs and duplicate check

- Claude `d0f34895`: `WhiteheadLimitQuotient.lean` CP1 certifies the actual `whSpatial = ⋂ n, rotStage n` as compact, nonempty, connected, with the whole-disk limit trace.
- Claude `e87e3f26`: same file CP2 proves continuity and the exact fibre law of the existing `PrototypeLimitQuotientContract.levelCollapse`, and injectivity on an original one-tag-per-gap disk union; handoff `62bc9a3e`.
- Contract `e747a5c4`: actual `levelCollapse x := (collapseMap whSpatial (x.1,x.2.2), x.2.1)` with the existing product metric.
- Claude `99bfc7f3`: `upperBox v := {x | (x.1,x.2.2) ∈ rotStage v.length ∧ x.2.1 ∈ closedGap v}` and compactness (`WhiteheadUpperDiagonal.lean`). Use depth **|v|**, not |v|+1.
- `WhiteheadQuotient.lean`: `dist_collapseMap`, `collapseDist`, continuity of collapseMap. `WhiteheadRadialRange.lean`: nested `rotStage_succ_subset`.
- DS045 `CantorGapIntervals.lean`: exact gap width/diameter. The imported bounded-word finiteness lemma `finite_words_length_lt` is already consumed by `WhiteheadOuterInduction.lean:124`; reuse that exact API.

A narrow source search of current Claude files finds NO upperBox image nullity/diameter result. Old DesignThreadDisks nullity concerns a different selected plane family and does not discharge this task. Do not regenerate DS063 clearance, the outer induction, Wh components or the quotient construction.

## Exact two endpoints; keep working through both

Import the typechecked `PrototypeQuotientNullityContract.lean` from this packet. Namespace
`Poincare4D.BingShrinking.Whitehead.PrototypeQuotientNullityContract`:

1. `uniform_upper_box_nullity_checkpoint : UniformUpperBoxNullityCheckpoint`
   For every positive ε, produce N so EVERY original `upperBox v` with `N ≤ |v|` has every pair of quotient-image points at distance < ε.
2. `finite_large_upper_boxes_checkpoint : FiniteLargeUpperBoxesCheckpoint`
   For every positive ε, prove `{v | ε ≤ diam (levelCollapse '' upperBox v)}` finite.

No nullity, near-homeomorphism, convergence rate of the spatial nesting, or desired quotient map is an input. Preserve the original metrics and maps. No assertion about arbitrary signed/ramified designs or actual α is allowed.

## Bounded mathematical route (standard compactness, not a new deep geometry input)

1. The literal compact nested sets `rotStage n` converge uniformly in `infDist` to their nonempty intersection `whSpatial`: given η>0, all sufficiently deep stages lie in the η-neighborhood of whSpatial. Prove this directly by compactness of `rotStage 0` and nested closed stages (or reuse an exact Mathlib lemma). If this were false, their closed complements of that neighborhood would form a nested compact family with a point in whSpatial outside its own neighborhood. No rate of convergence is claimed or needed.
2. The existing collapse metric satisfies `dist (collapseMap whSpatial a) (collapseMap whSpatial b) ≤ infDist a whSpatial + infDist b whSpatial` by its literal `min` formula. Thus all spatial image diameters of deep stages vanish.
3. The radial gap width is `(1/3)^(|v|+1)`, uniformly vanishing with the word length. The product metric bounds combine this with step2. Keep enough slack (e.g. spatial inf-dist < ε/4) for strict ε.
4. For CP2 apply CP1 at ε/2; compactness of each original box plus quotient continuity makes each image bounded, and every deep image has diameter ≤ ε/2 < ε. The remaining Bool words have bounded length and form a finite set. A pairwise < ε bound alone gives diameter ≤ ε, so do not lose the needed slack.

## Real consumer and source relation

This supplies actual finite-large-elements data for the prototype quotient upper-box family, needed when adjoining the threaded pieces and applying the existing countable-null shrinking/extension consumers. It is a direct next input after the actual quotient-injectivity theorem. Later threading-disk image nullity can consume the same estimate with the author's exponentially small radial thickening, rather than treating the spatial stages as if their ordinary diameters vanish.

Freedman 1982 §6 printed pp.409–411 (local `research/sources/freedman1982.txt`, lines2216–2227 and following) forms holes⁺/gaps⁺ by adjoining quotient-image disks; §8 printed pp.425–427 describes the resulting decomposition elements and shrinking. The finite-large upper-box lemma is explicit metric infrastructure for that construction, not a claim that these exact auxiliary statements occur verbatim in the paper. The complete signed/ramified identification, α-ABH, flatness, Casson standardness, DET and proper product remain open.

## Compile / provenance / handoff

Use official Lean4.35.0 and the supplied read-only object banks. Copy this packet's environment.json/compile.py to the new scope, change cwd/objects and prepend your own objects while retaining the packet objects so the exact contract imports. Source: `PrototypeQuotientNullity.lean`. Invoke:

`python3 /Users/zeng/Lean4D-worktrees/deepseek/research/git_deepseek/DS-068-prototype-quotient-nullity/compile.py PrototypeQuotientNullity`

Run actual author compilation and both terminal `#print axioms` queries; require standard three axioms, no sorry/admit/custom axiom. Commit actual source and successful evidence, then a Handoff naming the proof SHA and remaining downstream geometry. Continue CP2 immediately after CP1, without ordinary review wait. Do not edit Claude's frozen sources or start a new geometric model. This packet itself contains no proof of either checkpoint.

Specification/source/object bank: fixed Codex commit176c5ec7, read-only `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/prototype_quotient_nullity_contract/`. Work only in the exclusive DS068 scope on Desktop worktree. DS067 has completed7939e71b; do not repeat it.
