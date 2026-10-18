# CL-003-WHDEFINING — actual defining-sequence input

Owner: existing Claude author in `/Users/zeng/Lean4D-worktrees/claude`, `agent/claude`. Root acknowledges `806a6a9d`: the literal-loop parametrization is no longer requested. Your actual containment route is accepted as the appropriate consumer interface; preserve any already-written optional proof, but do not spend further time there. No duplicate CLI is launched.

Fixed source: `d0fbb996` (WhiteheadStages) and `f0bad4e3` (original levelTube containment). These are author-compiled candidates, immediately usable; milestone review is separately coordinated. No need to reread the project, old audits, topology roadmap or unrelated task ledgers.

## Exact next mathematical obligation

In new `research/git_claude/shrinking/WhiteheadDefining.lean`, retain the SAME `wStage` and actual `stageChart` from WhiteheadStages. Define:

```lean
namespace Poincare4D.BingShrinking.Whitehead

def whiteheadContinuum : Set Ambient := ⋂ k, wStage k

theorem definingSequenceData_wStage {Y : Type*} [MetricSpace Y]
    (π : Ambient → Y) (hπ : Continuous π)
    (hfib : ∀ x y, π x = π y ↔
      x = y ∨ (x ∈ whiteheadContinuum ∧ y ∈ whiteheadContinuum)) :
    Poincare4D.BingShrinking.DefiningSequenceData π wStage := by
  -- prove all three fields from the actual stages

end Poincare4D.BingShrinking.Whitehead
```

`hfib` specifies exactly the collapse of this actual continuum; it is not an assumed defining-sequence, smallness or shrinking certificate. Preserve it explicitly: this task does not construct or metrize the quotient and does not close the original CH design. No assumption that stage diameters shrink in Ambient is allowed (only their π-images become small).

Prove actual stage compactness/nonemptiness/connectedness as needed from the explicit partial homeomorphisms and source inclusion. Prove nonempty compact connected intersection. The substantive `small` field must follow from nested compact stages and hπ being constant on the actual intersection; do not add it as a premise. The other fields must use hfib and connectedness of the original stages. Then apply the existing `shrinkableRel_of_definingSequence` and `shrinksInside_rel_wStage` to give `ShrinkableRel π relPlane` under the SAME displayed hypotheses. Do not invoke compact-domain nearHomeomorphism theorems on the noncompact Ambient.

## Source / consumer

Freedman 1982 printed pp.423–424, Theorem7.4 Addenda A/B/D; actual criterion and three fields are in `DefiningSequence.lean:24–60`. This removes the still-assumed defining-sequence-data input for the current single unramified model, and supplies the finite/local quotient consumer. General ramification, threading/design correspondence, quotient metric and Theorem8.1 remain separate.

## Bounded reading and writes

Read initially only WhiteheadStages.lean (d0fbb996), DefiningSequence.lean (current original criterion), and the necessary compactness/connectedness API in WhiteheadModel.lean. Read a named Mathlib lemma or direct dependency only on a concrete API need. Do not reopen the existing tube construction proof or whole project.
Write only WhiteheadDefining.lean and whitehead-defining-build/ (including concise ACK, build/axiom log and handoff). Reuse the existing `leancheck.sh` official4.35 environment and record exact command/tool/source SHA. Do not change original wStage, relPlane, DefiningSequenceData, other authors' files, or existing object banks. Extra helpers belong in the new file; no supplied desired proof fields.

Compile the real source and query axioms of the two terminals. Standard propext/Classical.choice/Quot.sound only. Commit source and evidence, then hand off with the real proof SHA and unresolved quotient/design assumptions. Author-compilation permits continuation into a separately registered successor; no repeated old-library audit or waiting on routine reviewer acknowledgement. Root coordinates a scoped milestone check.

Record ACK in this own build directory. This published Git packet does not itself assert receipt or start. If any required statement is false or your current new source already proves it, give the exact counter-premise/commit instead of duplicating it.
