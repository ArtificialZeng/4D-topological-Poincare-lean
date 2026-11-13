| Question | Verdict | Evidence and scope |
|---|---|---|
| 1. Collar non-vacuity / unary outside arc | PASS_WITH_SCOPE | **COMPILED**: `RevCollarOutside-001`, actual Stage-valued outside-arc open embedding, exact seam trace and literal parent/child maps. **ARGUED**: this is the requested preliminary geometric test, not an inhabitant of all `SeamCollar` fields. |
| 2. Meaning of the reduction | PASS_WITH_SCOPE | **COMPILED**: `RevReductionCheck-001`, the exact conjunction implies the unchanged revision-3 `smoothStageTarget`. **ARGUED**: supplies the smooth-stage input to rows 3–8, not all of `GeometricTower` or `SBDefiningData`. |
| 3. Satisfiability / corner obstruction | PASS_WITH_SCOPE | **COMPILED**: every literal block-chart image avoids physical boundary and seams (`RevReductionCheck-001`). **ARGUED**: the specific triad obstruction does not apply; existence of a smooth Stage is still unproved. |
| 4. S1/S2/S6 readiness and proposed parent extension | MAJOR | **ARGUED**: the leaves need precise statements and domains before weak-prover allocation. **COMPILED**: core preservation for `D̃`, the zero-depth junction-weight behavior, and failure of a unit bound for the scalar `smoothWeight` (`RevParentRegularization-001`). |

**ARGUED — Overall: MAJOR for plan readiness, with the conditional reduction accepted within its stated scope.** No frozen-field contradiction was found. This review does not revoke the compiled reduction or establish full collar/smooth-stage existence. Required changes concern the proposed follow-on plan; no reviewed file was repaired.

**ARGUED — Provenance.** Reviewed commit `49a7998c434547831a82343929194c22e687df19`. `REVIEW_INPUTS.json` records eight read inputs and confirms byte equality with that commit. The frozen target SHA-256 is `0abd07d29f710607942ea9018d942d5cb54c93ef1f4ce5121ae3815a6da2bacd`. Source hashes for the author's target, reduction, sanity, interior and audit files match their official receipts. Claude retains leadership and all route/allocation decisions.

## 1. What the outside-arc check establishes

**COMPILED —** [RevCollarOutside.lean:54](source/RevCollarOutside.lean) constructs an existential map into `PlacementContractR3.Stage unaryTree 2`, for the seam at depth `1 → 2`. This is the same positive-kink unary tree as the frozen sanity module; the deeper seam allows direct use of the existing three-stage supplier. Its domain is

`1/2 < Re x < 1`, `|Im x| < ε`, `‖ζ‖ < δ`, with `0 < ε < δ`.

The map is an open embedding. At negative depth it is the literal original parent outside chart at `parentCoord`. At positive depth it is exactly `stageBlockMap … none` at the frozen `childCoord`, with an actual proof of membership in `blockSrc none`. At zero depth it satisfies the circle-coordinate, scaled-normal and corrected-child-mark equalities of frozen `SeamCollar.seam`. The domain is nonempty (`outside_arc_domain_nonempty`, source line 124); the two definitions of `childCoord` agree exactly (line 132). Receipt: [RevCollarOutside-001.json](build/RevCollarOutside-001.json), exit 0, no warnings, standard axioms only.

**ARGUED — Scope against frozen fields.** This tests the restrictions of `emb`, `seam`, `child_interior` and the negative-depth part of `parent` at [SmoothStageTargets.lean:167](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageTargets.lean:167). It transports the supplier's map through the actual infinite corrected homeomorphism and then into the actual finite Stage; it does not substitute a model carrier. The strict normal disk excludes the rim, and the open phase interval excludes both phase junctions. It does not construct the total periodic `Γ`, the `boundary`/`off_seams`/`off_others` fields, or the piece charts and their compatibility with a base. It therefore leaves full `SeamCollar B s` non-vacuity open. No `StageBase`, `RoundedSeam` or `SmoothStage` inhabitant is claimed.

## 2. Reduction semantics and consumer scope

**COMPILED —** [RevReductionCheck.lean:9](source/RevReductionCheck.lean) has exactly

`stageBaseTarget ∧ singleSeamRoundingTarget → smoothStageTarget`.

It uses the author's [SmoothStageReduction.lean:139](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageReduction.lean:139), whose output is the original [PlacementGeometryR3.lean:38](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:38) structure. Thus the boundary set and the literal `PartialDiffeomorph` block-map/source requirements have not been weakened. Receipt: [RevReductionCheck-001.json](build/RevReductionCheck-001.json), exit 0, no warnings, standard axioms only.

**ARGUED —** The locality arguments at [SmoothStageReduction.lean:61](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageReduction.lean:61) and line 70 correctly use base charts on seam/canonical overlaps and on overlaps of distinct rounded seams. In the latter case `off_others` forces an overlap point off all seams. No extra compatibility between independently chosen seam collars is silently assumed.

**ARGUED —** [StageBase](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageTargets.lean:99) assumes substantial smooth geometry away from the seams; [RoundedSeam](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/SmoothStageTargets.lean:112) assumes the desired local conclusion at each entire closed seam, including its rim. These are explicitly exposed subproblems, not proofs of that geometry. Neither contains an entire `SmoothStage` field, and the assembly does real locality and canonical-chart work. There is no field here that I can refute at a rim or phase junction. Conversely, no equivalence or converse construction has been proved: the collar-adapted base could be stronger than mere existence of a smooth Stage.

**ARGUED —** [GeometricTower](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:48) also needs nonterminal vertices, calibration and spines. [SBDefiningData](/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract_r3/source/PlacementGeometryR3.lean:54) additionally needs coherent finite models, regions and smooth comparison maps. The reduction supplies exactly their smooth-stage input; it does not discharge those other fields or all rows 3–8.

## 3. Satisfiability and the triad comparison

**COMPILED —** [RevReductionCheck.lean:13](source/RevReductionCheck.lean) and line 19 prove that every literal `stageBlockMap` point is outside `physicalBoundary` and outside `seamLocus`, for every tree, stage, block and chart label. These use the actual global quotient results, not just strict inequalities in a coordinate formula. The author's underlying statements are [StageInterior.lean:168](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/StageInterior.lean:168) and [StageInterior.lean:200](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/source/StageInterior.lean:200).

**ARGUED —** The obstruction in `lead_triad_one_pair/REPORT.md:10` requires smooth, full-rank characteristic maps at an actual boundary corner. Here the prescribed smooth maps never reach physical boundary or seams. Boundary/rim charts may be homeomorphisms with nonsmooth behavior relative to the old coordinates at the corner itself; only their interior overlaps with canonical charts are constrained. Consequently that particular triad obstruction is absent. This is a necessary consistency check, not a construction of the missing atlas. The author's satisfiability claim in [PLAN.md:19](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PLAN.md:19) must remain ARGUED.

## 4. Parent regularization: what the probe does and does not show

**COMPILED —** [RevParentRegularization.lean:11](source/RevParentRegularization.lean) proves `sqrt(D² + 0²) = D` for `D ≥ 0`; line 14 consequently preserves both `smoothWeight` and `smoothGraph` on the core. Line 20 proves positivity when the added scalar is positive. Thus the proposed substitution has the necessary core-preservation property. Receipt: [RevParentRegularization-001.json](build/RevParentRegularization-001.json), exit 0, no warnings, standard axioms only.

**COMPILED —** The same module, line 27, proves `jWeight j q = 1` whenever `Im x = 0`: division by zero is totalized. This applies to the old expression where `λ = 0`. It is not the local-side value `0` of a limiting cone formula away from the junction slice.

**ARGUED —** A literal use of `jParent` at depth zero therefore needs a separate trace branch or an explicit extension theorem. The existing supplier uses this formula at strictly negative depth. This is an implementation obligation for [PLAN.md:98](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PLAN.md:98), not a contradiction in frozen `SeamCollar`, whose fields do not prescribe `jParent`.

**COMPILED —** At the actual `gap = 1/8`, the scalar smoothing ingredient violates a unit Lipschitz bound in its depth parameter:

`|smoothWeight (3/32) (1/16) − smoothWeight 0 (1/16)| > |3/32 − 0|`.

This is [RevParentRegularization.lean:33](source/RevParentRegularization.lean:33); the two sides evaluate to `1/4` and `3/32`.

**ARGUED —** Hence [PLAN.md:123](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PLAN.md:123)'s statement that each regularized map has parameter derivative bounded by `1` cannot be used literally for `smoothWeight`. If it means a full scaled coordinate map, that map and its bound must be stated separately: the normal-coordinate factors may change the estimate. This counterexample does not refute the full proposed collar. Core preservation and positivity alone do not establish injectivity, an open image, smooth inverse, the boundary equivalence, or `parentChart_base`/`childChart_base`. The proposal has not yet been checked against all frozen fields at the rim and junctions.

## 5. Missing statements before weaker-prover allocation

**ARGUED — S1, [PROOF_DAG.md:32](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PROOF_DAG.md:32).** Freeze the principal-power definitions with explicit scalar types, the sector and half-plane subtypes, both inverse identities including zero, continuity at zero, the exact zero-real-part/boundary-ray equivalence, and smoothness domains excluding zero/branch cut. The proposed homeomorphism is mathematically plausible; this review does not prove it. The boundary-ray equivalence is separately needed for `reads`.

**ARGUED — S2, [PROOF_DAG.md:33](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PROOF_DAG.md:33).** The stated source `{‖ζ‖ < δ} ∩ phaseWindow τ₀` lacks `|Im x| < ε`. `C.emb` gives no control at arbitrary depths. Freeze the actual ambient open source

`{q | |q.1.im| < C.ε ∧ ‖q.2‖ < s.delta} ∩ phaseWindow τ₀`,

its inclusion in `seamModel`, nonemptiness, restricted embedding and `AmbientPatch`. State the integer-translation overlap lemma with its actual domains and locally constant integer; `C.inj` only supplies an integer pointwise. Also state how the smooth affine transition feeds `AmbientPatch.half_compat` in each direction.

**ARGUED — S6, [PROOF_DAG.md:37](/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/lead_smooth_stage/PROOF_DAG.md:37).** Supply a named chart family/index and exact source/evaluation lemmas from S2–S5. Add: (i) reverse core coverage `closedSeam s ⊆ Γ '' seamModelCore δ`—`C.seam` is only the forward trace, so one must choose a real phase lift and rescale the normal disk; (ii) crossing/rim coverage of every core point, including angular windows and the rim; (iii) off-core classification into `parentPiece`, an angular `childPiece`, or the positive-depth axis `ζ = 0`; (iv) an axis local smooth inverse for `childCoord` and its canonical-chart transition; (v) the boundary readout identities; and (vi) the exact S5 compatibility lemmas used by locality through `B`. Then `off_others` follows from source-image containment and `C.off_others`, and the remaining assembly is appropriately small.

**ARGUED — Required changes.** Correct/qualify the unit estimate and give the full modified local/junction formula, including its zero-depth branch. Keep A2/A3 explicitly design-open until the necessary inverse, boundary and compatibility estimates are supplied. Freeze the missing S1/S2/S6 statements above before designating those leaves ready for a weaker prover. Preserve the current target definitions and reduction unless a later concrete obstruction requires revision; this review provides no such obstruction.

## Verification record

**COMPILED —** The three `Rev*-001.json` receipts are successful official Lean 4.35.0 builds. All reported mathematical checks list only `propext`, `Classical.choice`, `Quot.sound`. Final source modules contain no placeholders or new axioms.

**ARGUED —** Archived review probes: 004 lookup failed on two names; 005 reduction passed; 006/008/009/011 outside-arc development failed; 007/010 regularization passed; 012 outside arc passed. Thus there were four failed outside-arc probes, one failed lookup, and zero failed probes in the other two topics; no topic reached fifteen. All writes, archives and official outputs are within this review directory. No package repair, Git state change, install, network access, environment edit or sub-agent was used.
