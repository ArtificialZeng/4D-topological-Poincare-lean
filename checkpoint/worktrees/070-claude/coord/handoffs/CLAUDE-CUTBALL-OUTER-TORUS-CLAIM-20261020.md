# Claude — working claim: exact cut-collar position of the actual parent attaching torus (cut-ball route, step 1)

- Root's boundary brief `ff18a400` asked to preserve the active exact cut-collar calculations. Proposal `669feb95`
  retained the explicit cut-ball positive route.
- New file: `research/git_claude/shrinking/ActualSignedCofaceCutBall.lean`, part of CL-ACTUAL-SIGNED-COFACE's
  actual-geometry scope. No frozen object is changed and no new Casson definition is introduced.
- Target (explicit, no `choose`):
  - Image of `GlobalSelfPlumbing.outerMark (q, v)` (`|q| = 3`) in the cut-ball sphere via `CutParentBall`:
    `radialMap(((q − c)/|q − c|, v))` on the side of `q`, with `c = ±1`. On the left side it passes through
    `signedSwap`.
  - Fold consistency: `ballFold` of these points returns `outerMark`.
  - Relation to the actual corrected mark through `SingleKink.homeomorph` / `outerCoordinates`.
- Not claimed: a corrected CP2, linking, or the dumbbell cancellation identification. Those remain later consumers.

**Extension (step 1b), same file.** The feet, i.e. the cut-segment part `Re q = 0` of the same roof. They get the same
explicit sphere formula, and the fold identification `ballPoint false q v ~ ballPoint true q v` is explicit. This
gives the explicit dumbbell structure (attaching torus plus feet). The cut-tube formula (step 2) is deferred; it is
bookkeeping-heavy and low in new content.
