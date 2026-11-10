# Independent pre-proof review of the slice-unclasp targets — 2026-11-10

Process: disposition 8 of `ideal_disk_heights/REVIEW-P5-20261110.md` (a target fixing a new interface for later leaves
is reviewed by a fresh independent agent before its proof is officially compiled). The reviewer was a fresh agent with
no access to the author's draft proof; it was given the frozen file at commit `d6811b421` and the question "is each
statement true, and does it fit the consumer (Lemma 8.1)?". Its report is reproduced verbatim in Part 1; the lead's
dispositions are Part 2. The reviewer's scratch proofs are NOT project evidence (no receipts, no gates).

## Part 1 — the reviewer's report (verbatim)

# Review of `sliceMoveTarget` and `sliceStagesTarget` (commit `d6811b421`)

Reviewed file: `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/slice_unclasp/source/SliceUnclaspTarget.lean`, sha256 `6092cded…`, identical to the blob at `d6811b421`. Nothing was written to the repository.

## Verdicts

- **`sliceMoveTarget`: PASS.** True. I proved it independently in scratch (Lean 4.35.0, the scope's `LEAN_PATH`, exit 0, axioms `propext`, `Classical.choice`, `Quot.sound`).
- **`sliceStagesTarget`: PASS_WITH_SCOPE.** True and it follows from `sliceMoveTarget` (also scratch-compiled). Scope: it serves the consumer only after every chart is shifted in the angle, and it asks for small slices on every chart, including disk-free ones. Both are satisfiable.

No BLOCKER and no MAJOR finding.

## A. Truth of `sliceMoveTarget`

The scratch proof uses only October library homeomorphisms: `g = localLift ≫ thetaContraction ≫ thetaContractionIter`.

- **Twist.** `thetaContraction` (`shrinking/ThetaContraction.lean:230`) towards the angle `-5/8` on the arc of radius `13/8`, with factor `1 - (3/4)·clamp01(32 y₁)·taper y₁·taper ‖w‖`.
- **Contraction.** `thetaContractionIter` (`:287`) towards `locθ₀` with radius `locR₁` and factor `1 - (1/2)·taper ‖y‖`.

Your three checks:

- **(i) Nothing forces slice points to move.**
  - `localLift` is the identity where `βLoc = 0`, which holds for `|θ| ≥ 1/2` (`LocalLevelUnclasp.lean:161`).
  - The twist arc does not reach the slice: `‖locθ₀ - (-5/8)‖ = π - 3/8 ≥ 13/8`, using only `2 ≤ π`.
  - The contraction fixes its centre angle at every level and fibre point.
  - The October `localTwist` (`LocalLevelUnclasp.lean:208,215`) does move slice points at levels `> 0`, so it had to be replaced, but no new homeomorphism is needed.
  - Topologically: the loop meets the slice at `w = ±1/4`, and each of the two arcs it is cut into leaves and returns on the same side.
- **(ii) The child does not wrap.** After lift and twist every point of `localTube` has angle in `[-π, -23/64] ∪ [-9/64, π]`, the same dichotomy as `localAngle_mem` (`:274`).
  - Lifted hook (`u ≤ 9/64`, factor exactly `1/4`): the angle becomes at most `-111/256`.
  - Transition points `-1/2 < u < -3/8`: they only move left.
  - Levels `≤ 0`: unmoved.
  - So `‖θ - locθ₀‖ ≤ π - 7/64`, normalised distance `≤ 125/128 < 1`, and the iterates converge.
- **(iii) Support.** `g` is the identity off `solidTorus (7/8)` and preserves the fibre norm bound `1`.

A separate numeric simulation (288k tube samples) agrees.

## B. `sliceStagesTarget`

- **Derivation.** The proof of `shrinksInside_rel_of_localLevelStages` (`LocalLevelRelUnclasp.lean:725–806`) adapts line by line, with `exists_transport'` (`StandardStages.lean:48`) applied to `K = solidTorus 1`.
- **Fixed set.** `∀ z ∈ solidTorus 1, φ z ∈ A → z ∈ slice` is enough. It is equivalent to the image form `A ∩ φ '' solidTorus 1 ⊆ φ '' (slice ∩ solidTorus 1)` (scratch-checked).
- **Smallness.** It is enough: `g z` lies within angle `s` of the slice point with the same fibre, and `s` is chosen after the stage by uniform continuity.
- **Nestedness.** Used only for `T k ⊆ T i` (support and components), correctly.
- **`n k = 0`.** This forces `T (k+1) = ∅`; harmless.
- **Missing or unsatisfiable hypotheses.** None.

## C. Fit for Lemma 8.1

- **The claim about the October criterion is correct for level-preserving charts.** `hA` (`LocalLevelRelUnclasp.lean:731`) puts the fixed set in one charted horizontal plane whose boundary lies on the side wall. A graph that leaves the window through its top or bottom has points on those faces of the closed charted torus, which cannot lie in that plane. The disk is also not horizontal near limit points, and the October child needs the second strand lifted by a fixed `1/16`. It is not an absolute impossibility; a non-fibred straightening chart is not excluded.
- **Fixing the whole slice is the right repair and fits Freedman** (OCR 2954–2955, 2962–2963). The unclasping is away from `d`; the isotopy is the identity on `d`, not near it, which is all `ShrinksInside` and `PieceQuotientTarget.lean:76–78` need.
- **The mechanism differs from Freedman's.** The child is flattened onto the slice, not shrunk towards `z`. The two strand cross-sections in the slice are pinned (`LocalLevelRelUnclasp.lean:98`), so the smallness hypothesis is necessary in substance, not an artefact.
- **No obstruction to the consumer obligations.** A disk-free chart's slice can be made small: shift it to any `β ∈ anglesFrom |p| α₀`. Then `IdealPathTraceTarget.lean:72–77` gives a similarity of scale `pathScale p ≤ (7/8192)^|p|`, so the diameter is at most `max(2·childC·pathScale p, window)`. For disk-meeting charts, use hatch disks of radius `2·pathScale r` (`IdealHatchPiecesTarget.lean:71–73`) and uniform continuity of the fixed `pathMap p₀`.

## Findings

1. **MINOR (consumer), `SliceUnclaspTarget.lean:40,55`: the slice angle is hard-coded.**
   - In `chartOf` (`ideal_step_one/source/IdealStageShrink.lean:403–410`, with `outer`, `IdealPlacementTarget.lean:45–47`) trace disks sit at model angles `β ∈ [π/8, 15π/8]`. These are rational multiples of π, so never `π - 1/4`.
   - So no existing chart satisfies the fixed-set hypothesis. Each needs an angular reparametrisation that keeps `localTube`, possible exactly when `‖β‖ > 25/64`. The worst case is the low hatch `15π/8`, with margin about `0.0021`.
   - You froze `angleShiftTarget` (`cd422901a`) for this after the reviewed commit. I only read it: it is the right bridge and reads true. Its clause `25/8 < π` cannot use `Mathlib.Analysis.Real.Pi.Bounds` (no olean in this environment). It is provable in about 12 lines from `Real.sin_lt` and `Real.sin_pi_div_thirty_two` after `import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds` (scratch-compiled).
   - Fix in the reviewed file: none.

2. **MINOR (consumer), `:57–58`: smallness is required of all charts.**
   - Unshifted, a `chartOf` slice sits at tube parameter `π - 1/4`, inside the hook arc `(19π/32, 37π/32)` (the complement of the branch images, `IdealCleanTraceTarget.lean:87,96`). No formula exists there.
   - So shift every chart, disk-free ones too.
   - Fix: none required.

3. **NOTE (consumer): at most one trace disk per chart is necessary.** Two fixed slices pin strand arcs that traverse the whole torus. The separation exists in the engine (`digit_piece_heights/source/DigitPieceMarginTarget.lean:60,63`: within `2ε_j`, apart `4ε_j`). Your `d15eb64fd` claims the export; I did not review it.

4. **NOTE, `:45`: the third clause of `sliceMoveTarget` is redundant.** It follows from the second and injectivity (scratch-checked). Harmless.

5. **NOTE (author): the model proof needs no new homeomorphism.** `thetaContraction` on the lifted levels does the job of the twist; the route is in the scratch file below.

6. **NOTE (hygiene).**
   - `:50` uses `Type`, where the October criteria use `Type*`. Harmless for `X = Ambient`.
   - The docstring at `:21–24` omits the nestedness hypothesis.
   - `:11` says "Freedman's design" for facts about the ideal path design.
   - `:7` cites p. 427, but Diagram 8.2 is on p. 428.
   - `slice` contains points outside `solidTorus 1`. Harmless; `slice ∩ solidTorus 1` is the intended set in the smallness hypothesis.
   - Quantifier order is right: `K` depends on `ε` only and is uniform in `m`; `g` depends on `s`.

## Checked and not checked

**Checked:**
- Both statements against the library definitions and the elaborated terms.
- Scratch proofs of both targets and of the small facts above.
- The numeric simulation.
- The chart formulas, clean trace and hatch targets, and `IsDiskHeight`.
- Freedman's text.
- Row I6a of the lead plan.

**Not checked:**
- The author's draft.
- The proofs of the consumer leaves.
- `angleShiftTarget` and `idealDiskSep` beyond a reading.
- The adapted piece system (not yet stated).
- Whether unshifted slices are small.
- Steps 2–3.

The scratch proofs are not project evidence: they have no receipts or gates.

Files are in `/private/tmp/claude-502/review-slice/`:
- `a/ReviewSliceAll.lean` (both targets, sha256 `a9d381ca…`)
- `b/ReviewSliceB.lean`
- `b/Redundant.lean`
- `c/PiBound3.lean`
- `num/sim.py`

## Part 2 — dispositions of the lead (author), 2026-11-10

Verdicts recorded: `sliceMoveTarget` PASS, `sliceStagesTarget` PASS_WITH_SCOPE, no BLOCKER, no MAJOR.

1. Finding 1 (slice angle hard-coded): accepted as a consumer obligation, answered by `angleShiftTarget`
   (frozen `cd422901a`, proof in this scope). Every chart of the consumer is shifted.
2. Finding 2 (smallness for all charts): accepted. The consumer (`ideal_lemma81`, module `DiskShrink`) shifts every
   chart: a chart meeting the disk to the angle of its trace disk, every other chart to a hereditarily good angle
   (`π/2`, a fixed point of `branch false`), where the trace formula gives a round disc of radius `2·pathScale p`.
3. Finding 3 (one trace disk per chart is necessary): this is what `IsDiskSep` (`ideal_disk_sep`, `d15eb64fd`)
   exports; the consumer uses cells deeper than tubes (`mixedStagesTarget`, `41d55583a`/`909b7fe7f`) so that the
   level window of a chart is shorter than the separation constant.
4. Finding 4 (third clause of `sliceMoveTarget` redundant): kept (harmless, convenient for the transport lemma);
   now said in the comment.
5. Finding 5 (the model proof needs no new homeomorphism): noted. The author's proof (compiled in a probe before this
   review arrived) uses `localLift`, a twist localized away from the slice (`sliceTwist`, a ramp on the angle) and the
   October `circleContraction` on the hyperplane `y₁ = 0`; it is kept, since it is already complete. The reviewer's
   route through `thetaContraction` is an independent confirmation of the statement, not project evidence.
6. Finding 6 (hygiene): the comment of `SliceUnclaspTarget.lean` was corrected (Diagram 8.2 is on p. 428; "the ideal
   path design" instead of "Freedman's design"; nestedness mentioned; `slice ∩ solidTorus 1`). This is **revision 2**
   of the frozen file: the declarations are byte-identical to revision 1 (checked mechanically against the blob of
   `d6811b421`), only the header comment changed. Revision 1 hash is kept in `TARGET_FREEZE.rev1.sha256`; both
   targets were officially recompiled (`SliceUnclaspTarget-002`, `AngleShiftTarget-002`, exit 0). `Type` (not
   `Type*`) is kept: the consumer is `X = Ambient`, and changing it would change the statement after the review.

Not reviewed by anyone but the author at the time of writing: the proof modules `SliceUnclasp.lean` and
`AngleShift.lean` (they are checked by the kernel and by the audit gates only), and `angleShiftTarget` beyond the
reviewer's reading ("the right bridge and reads true").
