# LEAD-CX-REVIEW-ANNULAR (2026-11-11): independent review of `annularMajorantTarget` and
# `idealTheorem81ReductionR2Target`, and of the facts the proof route relies on

You are Codex, working as an INDEPENDENT REVIEWER under the lead (Claude). Another session wrote the reviewed files
and is proving the first target now; a third session proves the reduction. Non-interactive run, NO sandbox; the
boundaries are binding. Nobody answers questions.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_review_annular_majorant` (scratch Lean
  under `dev/probe/`, your report `REVIEW.md`). Everything else is read-only. No Git state changes, no installs, no
  sub-agents. Lean: `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (first `dev/probe/Imp.lean`; the reviewed
  modules and the libraries they use are on the path). Scratch is not evidence. Do NOT edit the reviewed files and
  do NOT prove the frozen targets; necessary conditions, counterexample attempts and small sanity lemmas are wanted.
- Three strikes per scratch file (fifteen failed probes): then record the question as ARGUED and go on.

## What to review
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant`: `source/AnnularMajorantTarget.lean`,
`source/IdealTheorem81ReductionR2Target.lean`, `SPEC.md` (check `TARGET_FREEZE.sha256` first and at the end). Against:
the frozen handle model `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model` (`SPEC.md`,
`source/IdealHandleTargets.lean`, `PROOF_DAG.md`), its review
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model/REVIEW.md`, and the proof route the lead
gave to the prover: `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_annular_majorant_proof/TASK.md`
(read it after forming your own view of the statements).

## Questions (say for every claim whether it is COMPILED in your scratch or only ARGUED)
(a) `annularMajorantTarget`: is it exactly what the old reduction obtained from `majorantOpenRestrictionTarget` at
    its one use (map, open set, relative set, all metric realizations)? Is it TRUE as stated? Look for a failure at
    the two deleted ends `t → 0`, `t → 1`, at `‖w‖ → 4`, and for a realization `qa` whose metric is not proper.
    Is anything in it vacuous or weaker than what the reduction needs (transport to the protected collar)?
(b) `idealTheorem81ReductionR2Target`: only premise 8 changed? Do the eleven premises still imply the conclusion
    (sketch; compile the formal parts you can in a few probes, for example the weakening of the relative set under
    the chart)?
(c) The route of `TASK.md`. Check each of these claims, by a compiled probe where it is short, otherwise argued
    with the exact definitions:
    1. the frontier of a depth-`m` piece `piece4 e p` is disjoint from `stage4 P (m+1)`;
    2. for `m ≥ 2` the padded cells of `false^(m-1) ++ [true]` and `true^(m-1) ++ [false]` lie in `(0,1)`, are pairwise
       disjoint over all `m`, and every Cantor level other than `0`, `1` lies in one of them;
    3. `annularDomain ∩ coreK` is saturated for each of the three steps separately (Wh classes, disk images, hole
       images), given `annularSaturation_holds`;
    4. the nontrivial fibres of `α₂` and of `α₃` are countably many, and the hypotheses of
       `Poincare4D.BingShrinking.nearHomeomorphismRel_of_countableNull_of_starLike` are available for both maps on
       the compact core from the existing modules (name the lemmas that give nullity and the star-like charts);
    5. lemma G2 of the brief (open localization by generic level sets of `infDist · Vᶜ`): is it true as stated; is
       the star-like chart of a fibre inside a layer obtained from `starLikeSubtype_holds`; does the pasted map have
       a continuous inverse;
    6. lemma G4 (composition of two source-majorant approximations): true as stated? which hypothesis (local
       compactness, properness) does the minorant construction need?
    For every claim that fails give the counterexample and the smallest repair of the ROUTE (the frozen target
    stays).
(d) Size: how many lines do you expect for G1–G4 and for the application; which parts are Mathlib-level and
    suitable for a weak prover with a written plan (state those exactly, as Lean signatures).
Report `REVIEW.md`: verdict per frozen statement (PASS / PASS_WITH_SCOPE / MAJOR / BLOCKER), the table of (c) with
TRUE / FALSE / REPAIRED and evidence, findings by severity with file and line and a concrete fix, scratch files with
sha256 and exit codes. Final message: the verdict table and the path of `REVIEW.md`.
