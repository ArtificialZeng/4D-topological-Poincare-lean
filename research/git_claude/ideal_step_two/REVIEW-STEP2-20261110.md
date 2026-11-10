# Independent pre-proof review of the Step 2 targets — 2026-11-10

Process: disposition 8 of `ideal_disk_heights/REVIEW-P5-20261110.md`. The reviewer was a fresh agent without access
to the author's draft proofs; it was given the frozen files of this scope at commit `eb3ca7f97`. Its report is
reproduced verbatim in Part 1; the lead's dispositions are Part 2. The reviewer's scratch proofs are NOT project
evidence (no receipts, no gates).

## Part 1 — the reviewer's report (verbatim)

# Independent review: `ideal_step_two` frozen targets (commit `eb3ca7f97`)

Reviewer scratch only; no repository edits, no state-changing git commands. I did not open any draft proof: neither `dev/probe-runs/*` nor the later-added `source/IdealDiskNull.lean`.

**State change during the review.** The worktree advanced from `eb3ca7f97` to `aabf5679e` through three commits:
- `2ce498708`: revision 2 of `DiskShrinkTarget` and `IdealLemma81Target`.
- `64b4d34eb`: `diskShrink_holds` and `idealLemma81_holds` proved.
- `aabf5679e`: `idealDiskNull_holds` proved.

The four reviewed files are byte-identical to the `eb3ca7f97` blobs and to `TARGET_FREEZE.sha256` (re-checked at the end). The code part of `IdealLemma81Target.lean` is unchanged by revision 2; only its comment and imports changed.

## Verdicts

| Target | Verdict |
|---|---|
| `idealDiskNullTarget` | **PASS**. True; scratch-proved from already-proved statements only. |
| `idealStepTwoTarget` | **PASS_WITH_SCOPE**. Scratch-derived from `idealLemma81Target`, part 2 only; closes unconditionally with the lemma81 scope's compiled `idealLemma81_holds`, which I did not review. Three MINOR findings. |
| `compactQuotientTarget` | **PASS**. True, and exactly what B.3 needs. |
| `starLikeSubtypeTarget` | **PASS** for Step 2. One direction that Step 3 will need is absent (NOTE 3). |

No BLOCKER, no MAJOR.

## Findings

**MINOR 1 — stale official object and unnecessary import.**
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/ideal_step_two/source/IdealStepTwoTarget.lean:1` imports `IdealLemma81Target`, but the statement uses nothing from that scope (`IsDiskSep` comes from `IdealDiskSepTarget`).
- The coupling has already bitten: receipt `IdealStepTwoTarget-001` finished 11:24:20Z, and `IdealLemma81Target-002` (revision 2) finished 11:34:52Z. The official `IdealStepTwoTarget.olean` was therefore compiled against an import object that no longer exists.
- There is no semantic drift, since every referenced constant is unchanged, but the receipt no longer describes the environment.
- Fix: replace line 1 by `import IdealDiskSepTarget`, `import IdealStepOneTarget`, `import IdealDiskDisjointTarget` and keep `import Localization`. This is a revision 2 with unchanged declaration text and a new freeze hash and target receipt. Scratch `RvSTTargetMinImports.lean` shows the frozen text compiles this way (exit 0).
- Minimum alternative: recompile the target as `-002` before the proof's official compile.

**MINOR 2 — the facts about the core are only in a docstring.**
`IdealStepTwoTarget.lean:12–14` asserts that stages, disks and holes lie in `coreU`; nothing exports it. Every consumer needs these facts:
- `coreK` compact, `coreU` open, `coreU ⊆ coreK`;
- stage, disk and hole containments in `coreU`;
- `coreU` saturated and `π '' coreU` open;
- `frontier coreK ⊆ coreK \ coreU`.

Step 3 needs them for closedness of the collar image and disjointness of the hole images from it; the assembly needs them for `SupportedIn`. Fix: a small proved leaf, or audit-pinned public lemmas in the proof module. Compiled scratch statements are in `RvSTCore.lean` and `RvSTStepTwo.lean` (`coreU_saturated`, `isOpen_image_coreU`).

**MINOR 3 — the relative set is hard-wired to the collar; decide before the official compile.**
`IdealStepTwoTarget.lean:63,66`. The same proof gives two stronger forms, both compiled in scratch:
- `stepTwo_general`: clauses 1 and 3 relative to `{x | x ∉ U}` for every open `U ⊇ stage4 P 0 ∪ ⋃_{p ∈ P []} placedDisk p (θ [] p)`.
- `stepTwo_rel_closed`: Step 2 relative to any closed `A ⊆ ↥(π '' coreK)` missing all disk images.

The frozen form is the case `U = coreU`. It is sufficient for `nearHomeomorphismRel_comp₃` and `Localization`. It also matches Freedman's "adding the collar of the attaching region" (p. 426), provided the adapter puts the attaching region outside `coreU`. Agreement with `π` inside `coreU` — for example on the frame boundary `‖z‖ = 2`, which no tube of a nonempty path reaches — is not exported and cannot be recovered downstream. If the adapter is to use the frame `stageT` as the handle's slice, add the `∀ U` form now.

**NOTE 1 — record at `eb3ca7f97`.** `REPORT.md` there had no entry for `idealStepTwoTarget` and said the null proof waits for `DiskShrink`. Both are corrected at `aabf5679e`. The null target needs nothing from scope `ideal_lemma81`: my scratch proof imports none of its proof modules.

**NOTE 2 — wording.**
- `IdealStepTwoTarget.lean:13–14`: the disk containment needs the disk-family and tolerance hypotheses, not just "a path design".
- `CompactQuotientTarget.lean:6–7`: "`Y/Wh`, … quotients of a compact metric space" holds only on the core; `Y/Wh` itself comes from `pieceQuotient_holds`.
- `IdealDiskNullTarget.lean:10–11`: "disks are NOT small in the model" is an unproved remark. It is plausible (the capsule runs once around the parent tube), but not checked.
- No docstring overclaims the mathematics.

**NOTE 3 — `StarLikeSubtypeTarget.lean:30`.**
- `T.Nonempty` is superfluous (reasoning, not compiled): a chart of `∅` forces `Z = ∅`, hence `Cone Z = ∅` and `X = ∅`. It is harmless.
- Missing for Step 3: transfer of a star-like chart from an open subspace `↥R` to the ambient space, or along an open embedding. Clauses 1–2 do not imply it.

**NOTE 4 — `CompactQuotientTarget.lean:42`.** `CompactSpace Y` is redundant. `Type`-only universes fit every use here.

## Answers

**A. `idealDiskNullTarget` — true.** `diskNull_scratch : idealDiskNullTarget` compiles on the three standard axioms.
- **Clause 1** is the fibre law of `IsStepOneMap` plus `idealWhDisks_holds` clause 4 (`one_disk_point`). Yes, injectivity follows directly.
- **Clause 2** is clause 1 plus `idealDiskDisjoint_holds.2`.
- **Clause 3**:
  - `DefiningSequenceData.small` (from `idealStepOne_holds`) gives a depth `i`.
  - A disk over `e ++ [d]` lies in `piece4 e q` by `idealDiskHoles_holds.2.2`. The arithmetic: within one gap width of the closed gap of `w` means strictly inside the cell of `w`, because `wordMap w 0 = 2L − R` and `wordMap w 1 = 2R − L`.
  - Pieces are connected and stages decrease, so both points lie in one component of stage `i`.
  - The indices with `|e| ≤ i` are finite (`idealStages_holds` clause 8).
- **Right formulation?** Yes. `LargeFiberValues α₂ δ ⊆ ⋃_{i ∈ S_δ} α₂ '' (val ⁻¹' π '' disk i)`, and each member is a subsingleton (compiled inside `stepTwo_scratch`). Nullity in the model is not available, so `largeFiberValues_finite_of_nullFamily` could not be used; the image form is the one needed.
- **Not finite for a trivial reason.** Every disk image has two distinct points (`disk_image_nontrivial`), and `uniformDesign 1 false 1` has a tube over every word (`hypotheses_satisfiable`). So `⋃_δ S_δ` is infinite and each `S_δ` being finite is a real constraint.

**B.1 — all true** (compiled, `RvSTCore.lean`).
- `coreK = univ ×ˢ (Icc (-1) 2 ×ˢ closedBall 0 3)` is compact because `Real.Angle` is compact; `coreU` is the open analogue; `coreU ⊆ coreK`.
- Norms:
  - Every tube satisfies `pathMap p '' stageT ⊆ stageT`, so `‖z‖ ≤ 2 < 3` for pieces and holes.
  - For disks: the capsule lies over `closedBall 0 (1/4)`; `outer st` maps `closedBall 0 (17/64)` into `subTorus st ⊆ ball 0 2`; `pathMap q` preserves `ball 0 2`. Hence `‖z‖ < 2`, also for `p ∈ P []`.
- Heights:
  - Pieces: `cellN e ⊆ [−1/10, 11/10]`.
  - Holes: `closedGap e ⊂ (0,1)`.
  - Disks: within `ε e + κ e ≤ ρ e < (1/3)^(|e|+1) ≤ 1/3` of `closedGap e`, hence in `(−1/3, 4/3)` (in fact in `(0,1)`).
- The stage and hole containments need no hypothesis on `P`. No counterexample exists.

**B.2 — yes** (`stepOne_on_core`, compiled from `idealStepOne_holds` with `m = 0`).
- `h '' K = π '' K` for every `K ⊇ stage4 P 0`. This uses only that `h` is bijective, `h = π` off stage 0, `π` is surjective, and stage 0 is saturated.
- The restricted homeomorphism is `(h.image coreK).trans (Homeomorph.setCongr _)`.
- It agrees with `π` on the collar because `stage4 P 0 ⊆ coreU`.
- It needs only `IsPathDesign P` and `IsStepOneMap P π`.

**B.3 — yes** (compiled, existence part of `stepTwo_scratch`).
- With `ι = {i // i.2 ∈ P i.1}` and `C i = val ⁻¹' (π '' disk i)`: the sets are closed (a flat 2-cell is compact), pairwise disjoint (null clause 2) and null (null clause 3). So `FamilyRel C` is a closed equivalence relation, and clause 1 gives `(Y, q)`.
- Transitivity of the relation in `IsDiskQuotient` rests exactly on null clause 2.
- It is the right `α₂`: `D(α₂) = {α₁(dᵢ)}`. A hair meeting `dᵢ` is already the point `π(d ∩ hair)`. Hairs never meet holes (`no_disk_at_gap`), and `π(dᵢ) ∩ π(hole_j) = ∅` for `i ≠ j` (compiled: `disk_image_disjoint_hole_image`).

**B.4 — all hypotheses hold; nothing is missing.**
- Compactness: `↥(π '' coreK)` is the image of a compact set; `X₂` is compact by `Function.Surjective.compactSpace`.
- `LargeFiberValues`: as in A.
- Star-like chart in the subspace: `U = π '' coreU` is open, because `coreU` is saturated and `π` is closed, and `π '' disk ⊆ U ⊆ π '' coreK`. Then `starLikeSubtype_holds.1` applies to `IsFlatTwoCell.nonempty_starLikeChart`.
- The collar image is closed, as the compact image of a closed subset of `↥coreK`.
- Disjointness follows from saturation of `coreU`.
- The only use of the lemma81 scope is part 2 of `idealLemma81Target` (flatness), under the `IsDiskSep` hypothesis that the target carries.

**B.5 — adequate for both named uses.**
- `assembly_shape` typechecks `nearHomeomorphismRel_comp₃` with clauses 1 and 3.
- `frontier coreK ⊆ coreK \ coreU` (compiled), so the frontier is inside the collar.
- `supportedIn_coreK` plus clause 1 give back `NearHomeomorphism π` through `nearHomeomorphism_of_nearHomeomorphismRel_subtype`.
- For a global second quotient: `frontier (π '' coreK) ⊆ π '' (coreK \ coreU)` (compiled).
- The limit is MINOR 3.

**B.6 — degenerate inputs.**
- `P ≡ ∅` is a path design. Then `π` is a homeomorphism and all three clauses hold trivially but not vacuously.
- `P [] = ∅` forces `P ≡ ∅` by `ext`. Finite-depth designs are fine.
- `Q` is never one point: two points off stage 0 have different images (`two_points`).
- The hypotheses are jointly satisfiable with a tube over every word (`hypotheses_satisfiable`).
- Nothing makes a clause vacuous or false.

**C.** Both statements are true as stated.
- `compactQuotientTarget`: clause 2 holds in any metric space, since transitivity needs only disjointness. Clauses 1–2 are what B.3 uses. Clause 3 is for the later identification of quotients.
- `starLikeSubtypeTarget`: clause 1 is what B.4 uses. Clause 2 is for Step 3 Stage 4.
- See NOTES 3 and 4 for what could be stated differently.

**D.** The targets fit Freedman's Steps 1–2 on the core; `IsStepOneMap` divides out all of Wh. Still needed, list only:
1. A hole quotient `α₃`: the definition, plus existence through disjointness and nullity of `α₂(π(hole))`. Nullity in `Q` is within reach (`hole_images_null` compiled).
2. A star-like chart of each `Qᵢ` in `X₂` (Stages 1–4): the cone structure, Addenda C and E, and control of the flat structure near `∂d`. Revision 2 of `idealLemma81Target` explicitly does not claim agreement near `∂d`.
3. The quotient by one disk, `α_{4/3}`.
4. Theorem 7.2 for `α_{5/3}` on that quotient, relative to the image of the hole. The frozen clause 3 covers neither.
5. The open-subspace star-like transfer of NOTE 3.
6. `NearHomeomorphismRel α₃ (α₂ '' (α₁ '' collar))`.
7. Identification of the composite with the quotient by `D(α⁻)`.
8. A global quotient on the non-compact model, if wanted; `compactQuotientTarget` covers compact spaces only.
9. The type III element, the adapter, and the relative attaching-boundary clause.

## Dependence on the lemma81 scope

Only clause 3 of `idealStepTwoTarget` (B.4) depends on it, through part 2 of `idealLemma81Target`. Nothing depends on `diskShrinkTarget` directly. A, B.1, B.2, B.3, B.5, B.6 and C are independent of both.

## Checked / not checked

**Checked**
- Freeze hashes against disk and against commit blobs, at the start and at the end.
- Frozen targets unchanged since their freeze commits.
- Receipts of the eight official runs: source, snapshot, olean and environment hashes.
- All the statements above marked compiled: Lean 4.35.0, the scope's `LEAN_PATH`, no `sorry`, axioms `propext`, `Classical.choice`, `Quot.sound`. The whole chain was recompiled in sequence at `aabf5679e`.
- Freedman §8, pp. 425–431.

**Not checked**
- The proofs of `idealLemma81_holds` and `diskShrink_holds`, and the lemma81 review.
- The author's draft or official proofs in this scope.
- Line-by-line proofs of `CompactQuotient.lean` and `StarLikeSubtype.lean`; I read the statements and the audit logs only.
- Integrity of upstream oleans against their sources.
- The "disks not small" remark.
- Which set the adapter will use as attaching region.
- Feasibility of Step 3.

## Scratch files

All in `/private/tmp/claude-502/review-steptwo/`; runs are archived in `runs/`, scratch oleans in `objects/`. One run failed (`RvSTNull-001`, a term-mode slip, fixed in `-002`); no watchdog kills.

| File | sha256 |
|---|---|
| `run.py` | `b7746f81941d6cbe2c4fe33a5c808860159b9148451456a4c7511f8581c56df0` |
| `Check1.lean` | `aaafa5eb499631fee6772da3a712eb2c1bfb5d7cc42ad8d02269cc0e4688a46f` |
| `RvSTCore.lean` | `70bbd1145498280d3b534c660789b39dce10e26c4add65140d2cdc8241856f33` |
| `RvSTClause1.lean` | `02c9c0d58ba060775d03900df550c248f943c5b0c04cd0a1dec1f8977906f0e8` |
| `RvSTNull.lean` | `467918d09709c75f5205c1593ff2b882cc06b8301886e9dbcd32091d35c47fcb` |
| `RvSTStepTwo.lean` | `eab9a5ab91dc4e9bac8c6c66f59c2955eb537ca50fca65e3787f4ee0b8120ac7` |
| `RvSTGeneral.lean` | `702a1491ead9b1abf722313f0ea896be58caa1eb1c42a429e9e11cf3d226a598` |
| `RvSTExtras.lean` | `9a174f9f2e0b9ed15a95590d08be58d68fbb8a31b8d5e7d139d4ed4504878e9d` |
| `RvSTClosed.lean` | `be524fd2596c6a158a083dadaaa447c508f435cddfd4656c23d0a38577a4cf11` |
| `RvSTTargetMinImports.lean` | `3fc45056c2fcba6e2c886f8ae498ce86a54803a1faaf4830dabc2ef3c2fcfe9b` |

## Part 2 — dispositions of the lead (author), 2026-11-10

Verdicts recorded: `idealDiskNullTarget` PASS; `idealStepTwoTarget` PASS_WITH_SCOPE; `compactQuotientTarget` PASS;
`starLikeSubtypeTarget` PASS; no BLOCKER, no MAJOR.

1. MINOR 1 (unnecessary import, stale target object): accepted. Revision 2 of `IdealStepTwoTarget.lean` imports
   `IdealDiskSepTarget`, `IdealDiskDisjointTarget`, `IdealStepOneTarget` and `Localization`; recompiled as `-002`.
2. MINOR 2 (the facts about the core were only in a comment): accepted. Revision 2 adds the frozen statement
   `idealCoreTarget` (compactness and openness of the core sets, the frontier, containment of the stages, the holes
   and the disks, saturation of `coreU`, openness of its image); it is proved in the same proof module.
3. MINOR 3 (the relative set was hard-wired to the collar): accepted in the stronger form. Revision 2 of
   `idealStepTwoTarget` states Step 1 on the core relative to the complement of ANY stage, and Step 2 relative to
   ANY closed set which misses the images of the disks; `idealCoreTarget` exports that the image of the collar is
   such a set. The exact text of revision 2 was not re-reviewed; its clauses are the reviewer's `stepTwo_general` /
   `stepTwo_rel_closed` forms (clause 1 is stated with the stages `stage4 P m` in place of an open set `U`).
4. NOTE 1: the record was corrected in `aabf5679e`. The proof of `idealDiskNull_holds` does import `DiskShrink`
   (for `disk_height_mem_cellN`); this is a convenience, not a mathematical dependence.
5. NOTE 2 (wording): the comment of revision 2 states the hypotheses of the disk containment. The remark "the disks
   are not small in the model" in `IdealDiskNullTarget.lean` is a remark, not a claim; the file is not re-frozen for
   it. `CompactQuotientTarget.lean` is not re-frozen for the wording `Y/Wh` either (proved leaf; the statement is
   exact).
6. NOTE 3: `T.Nonempty` stays (harmless). The transfer of a star-like chart from an open subspace to the ambient
   space is listed as a Step 3 leaf (`ideal_step_three/SPEC.md`, H9).
7. NOTE 4: `CompactSpace Y` stays (convenient for consumers).
8. D (what Step 3 and the assembly still need): recorded in `ideal_step_three/SPEC.md` (`c18d1ae03`). Items 3–4 of
   the reviewer's list (Freedman's factorization `α₂ = α_{5/3} ∘ α_{4/3}` and Theorem 7.2 relative to the image of
   a hole) are replaced in that specification by the comparison with a model decomposition; this route is not
   reviewed.

Revision 1 hashes are kept in `TARGET_FREEZE.rev1.sha256`.
