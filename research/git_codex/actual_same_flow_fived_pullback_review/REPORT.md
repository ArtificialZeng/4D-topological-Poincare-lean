# Same-flow five-dimensional pullback: bounded assembly review

**Verdict: ASSEMBLY_SCOPE_PASS.** Reviewed Claude proof `4fba70f190cca7061bcd163bb7227d236aa18e1e`, handoff `1cfdaee25ced01d5c9bd1991e32c21ba472b2b9f`, in `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_same_flow_fived_pullback/`.

Reviewer: Codex `/root/original_clearing_milestone_review`. I wrote the frozen preceding SameFlowFiveDPullbackTarget / OriginalFiveDPullbackTarget specifications and reviewed the preceding model collar (spec/review commit `f9d6208ca`). I did **not** write this Claude proof. This is an independent check of the assembly/proof against that previously authored specification; it is not an independently invented specification or a new end-to-end proof of its entire supplier closure.

## Actual proof checks

| Interface | Result | Checked evidence |
|---|---|---|
| Same original B3 and Nb | PASS | `SameFlowPullback.lean` uses `Nb.modelOpen` in the model producer; its `pull` uses this same `Nb.equiv.symm`. The actual collar is the supplied `flowCollar B3`; no fresh flow replaces it. |
| One common time and open images | PASS | epsilon is the positive minimum of model epsilon and the two half band margins. Interval inclusion and height translation are proved open embeddings. Both full maps fa/fm are compositions of open embeddings; actualOpen/modelOpen are their genuinely open ranges. |
| Exact direction and height | PASS | actual_formula is `B3.dynamics.flow ((Nb.equiv.symm ...).val.val) (-tau)`, explicitly rewriting `s-(s+tau)=-tau`. `flowCollar_height` gives `g=s+tau`. The sign matches model_side and lower_iff. |
| All Q marks, not just setwise union | PASS | `whole_original_marks` uses `Nb.whole_union_pointwise` and the SAME zero-time parameter. Every actual point in the complete union maps to its original Q value. The raw consumer composes this with both complete phi2/phi3 markings. |
| Actual W and five-dimensional neighborhoods | PASS | actualOpen is an open subtype of the original `CappedCylinder (U : Set P)`; modelOpen is open in StandardPair.Pt. This is a two-sided ambient collar around the full marked union, not merely a three-dimensional rim or a relative open subset of a four-dimensional level. |
| Full original theorem without new input | PASS | Both target files match the previously frozen spec bytes. OriginalFiveDPullback replays the old HandleSquare proof. The actual extracted proof-body diff equals REPLAY_DELTA.diff exactly and has three hunks: export internal B3, use same Nb with new helper, export same Nb/pb. |
| Original radii and whole source handle | PASS at assembly boundary | All old Eh-kappa/Fh laws and original whole face formulas remain. The helper is attached only after the existing hnb with the same a2/a3/Q. No fresh annular witness or expanded radius replaces the original handle marking. |
| N5 | EXPLICIT INPUT, NOT DISCHARGED | The global zero-section singleton implication remains in the original target and proof. The current result is conditional on this input; it does not prove the Whitney/DET producer. |
| Author verification | PASS from source-bound records | All five final module receipts exit 0 with zero warnings; source-before/after/snapshot/commit, log, archived environment, and object match. ALL58, transitive standard three axioms; owned axiom/unsafe/partial/implementedBy excluded. No supplier or full bank was recompiled. |

The two raw consumers actually call the proved targets. The generic consumer retains the same pb and proves the actual union lies in its open image, g<=s iff tau<=0, and level s iff tau=0. The full-original consumer preserves all original hypotheses, including N5, and both literal full-face pointwise formulas.

## What this does not prove

This local collar is not a global equivalence from the arbitrary original lower sublevel to a Euclidean model slab. That lower sublevel may carry other topology and cells. No global lower-face/vertical-side/support extension, remote protection, actual 2/3 cancellation, same-W product, Casson/DET, or final Poincare theorem follows just from this package.

The preceding actual base-change theorem `ActualReferenceRelativeAdjunction.sameActualBaseAdjunction` already supplies a genuine global ORIGINAL adjunction realization, using `B=H2^-1 Hc H2`; it does not supply a fixed-reference global base map. These are distinct obligations.

## First actual downstream consumer frozen here

`SameLowerAdjunctionTarget.lean` and `OriginalLowerAdjunctionTarget.lean` compile, but their target propositions are **UNPROVED**. No proof is claimed for them. The next task is specified in NEXT_TASK.md/TASK.md.

It combines the actual same-flow footprint with the *literal original* C2 lower adjunction and C3 whole attaching face, rather than merely repackaging lower_iff:

1. Reuse sameActualBaseAdjunction to output the same base B and the genuine global adjunction realization Phi into the original `{g <= C3.upperCut}`, with formulas for EVERY original cell and EVERY original base point.
2. Realize the lower collar as a subset of that original C2 adjunction, via H2, with the pointwise same-pb coordinate formula.
3. Construct a homeomorphism from the ENTIRE original `incomingFace F c3 p3` onto ReferenceIncomingFace, retaining the actual Theta3, Fh and original kappa3 equations. This checks that the parameterized face is the full original attaching face, not only a convenient subset.
4. For every original attaching point, prove that `B (L.symm (C3.attaching q))` lies in that literal footprint and its model image equals the existing marked phi3 formula. Phi's every-cell/every-lower equations then place this square in the actual global quotient used by the original consumer.

The full original successor is a mechanical strengthening of the proved original target: only the final nonempty-pb output is replaced by the SAME pb plus this package. The original pre-existential telescope is unchanged; all former outputs and N5 are retained. No successful adjunction/footprint is added as a new original premise.

Still missing after that successor: extend these local lower coordinates across a complete relative cancellation footprint with the original C2 lower inclusion and both full handle maps, prove vertical/corner compatibility and remote support protection, then transfer the reference model product. In particular a global actual adjunction realization already exists, while the global *fixed-reference relative* extension remains a separate unsupplied geometric producer.

## Scope

Only the new review/spec scope was written. Five existing Claude receipts were checked without rebuilding them. The only Lean compilations in this review were the new, explicitly unproved successor definitions. The first helper build failed on a missing namespace opening and is preserved; helper002 and original001 succeeded with stable source bytes and zero warnings. No author source, shared task state, architecture or completion percentages changed. No model/UI launch or push.
