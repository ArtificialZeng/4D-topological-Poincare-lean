# HANDOFF — LEAD-R18-F: Independent Attack of Row 10 Frame R4.5 (`Poincare4D.R10X`)

- **Scope**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row10_attack_c`
- **Attack Summary**: `ATTACK DONE — FALSE: 4, EMPTY/TRIVIAL: 0, SURVIVES: 6, NOT ATTACKED: 0` (open leaves: `9 -> 9`).
- **Full Verdict Table & Consumer Analysis**: `ATTACK_R45.md` in this scope.
- **Axiom & Safety Audit Probe**: `dev/probe/AuditR10X.lean` (`dev/probe/runs/021-AuditR10X`), verifying Lean `4.35.0`, all 6 owned `R10X*` modules and full transitive constant closure use only `{propext, Classical.choice, Quot.sound}`, with zero `sorryAx`, `isUnsafe`, `isPartial`, `_unsafe_rec`, or `implemented_by`, plus `#print axioms` on all 28 exported findings and repair theorems.

---

## 1. GATE ROOTS (Officially Built `PROVED` Theorems in `source/`)

1. **Module `R10XRefuteCF`** (`source/R10XRefuteCF.lean`, receipt `build/R10XRefuteCF-001.json`):
   - `Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty`
   - `Poincare4D.R10X.pinchedRepairedFramedTower_row10Target_false`
   - `Poincare4D.R10X.unary_pinched_closedFrame_empty`
   - `Poincare4D.R10X.unaryPos_pinched_closedFrame_empty`
   - `Poincare4D.R10X.binaryMixed_pinched_closedFrame_empty`
2. **Module `R10XRefuteJ`** (`source/R10XRefuteJ.lean`, receipt `build/R10XRefuteJ-001.json`):
   - `Poincare4D.R10X.canonical_closedFrame_extra_boundary_point`
   - `Poincare4D.R10X.canonical_repairedBallIteration_empty`
   - `Poincare4D.R10X.canonical_row10Target_false`
   - `Poincare4D.R10X.unary_canonical_repairedBallIteration_empty`
   - `Poincare4D.R10X.unaryPos_canonical_repairedBallIteration_empty`
   - `Poincare4D.R10X.binaryMixed_canonical_repairedBallIteration_empty`
3. **Module `R10XRefuteBind`** (`source/R10XRefuteBind.lean`, receipt `build/R10XRefuteBind-001.json`):
   - `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty`
   - `Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty`
4. **Module `R10XSurvivingProbes`** (`source/R10XSurvivingProbes.lean`, receipt `build/R10XSurvivingProbes-001.json`):
   - `Poincare4D.R10X.truncatedAfter5_not_nonterminal`
   - `Poincare4D.R10X.truncatedAfter5_pin`
   - `Poincare4D.R10X.placement_and_upper_survive_on_truncatedAfter5`
   - `Poincare4D.R10X.switchedSignUnary_nonterminal`
   - `Poincare4D.R10X.sphereSource_interior_indep`
   - `Poincare4D.R10X.singularValues_betaSphereMap_indep`
   - `Poincare4D.R10X.sphereResidualOn_iff_of_other_chart`
   - `Poincare4D.R10X.row10Target_of_corrected_row10Target`
5. **Module `R10XTaperedFrameR2`** (`source/R10XTaperedFrameR2.lean`, receipt `build/R10XTaperedFrameR2-001.json`):
   - `Poincare4D.R10X.taperedAnnulus_boundary_contact`
   - `Poincare4D.R10X.unary_collaredFramedTowerR2_nonvacuous`
   - `Poincare4D.R10X.unaryPos_collaredFramedTowerR2_nonvacuous`
   - `Poincare4D.R10X.binaryMixed_collaredFramedTowerR2_nonvacuous`
6. **Module `R10XRepairsR2`** (`source/R10XRepairsR2.lean`, receipt `build/R10XRepairsR2-001.json`):
   - `Poincare4D.R10X.smooth_regular_of_smooth_iteration_R2`
   - `Poincare4D.R10X.smooth_retained_of_smooth_iteration_R2`
   - `Poincare4D.R10X.row10Target_of_named_leaves_R2`
   - `Poincare4D.R10X.joint_chain_R2`
   - `Poincare4D.R10X.canonical_joint_chain_R2`
   - `Poincare4D.R10X.unaryPos_joint_chain_R2`
   - `Poincare4D.R10X.binaryMixed_joint_chain_R2`

---

## 2. Non-Vacuity Labels & Producers

- **Unconditional / Concrete-Instance Non-Vacuous (`PROVED` on inhabited actual objects)**:
  - `pinchedRepairedFramedTower_closedFrame_empty`, `unary_pinched_closedFrame_empty`, `unaryPos_pinched_closedFrame_empty`, `binaryMixed_pinched_closedFrame_empty`, `pinchedRepairedFramedTower_row10Target_false`: tower input inhabited by `Poincare4D.R10X.pinchedRepairedFramedTower Q` on `JointAssociation.unary` (`R4NonVacuity.unary_nonterminal`), `R45.unaryPos` (`R45.unaryPos_nonterminal`), and `R45.binaryMixed` (`R45.binaryMixed_nonterminal`).
  - `canonical_closedFrame_extra_boundary_point`, `canonical_row10Target_false`: inhabited on `R44.canonicalRepairedFramedTower Q` and `R10F.Corrected.Model.closedFrameOnCorrectedStage Q (R/2) ...` across `unary`, `unaryPos`, and `binaryMixed`.
  - `truncatedAfter5_not_nonterminal`, `truncatedAfter5_pin`, `switchedPackageOrdered`: unconditional concrete witnesses (`truncatedAfter5`, `truncatedAfter5Tower`, `switchedSignUnary`).
  - `unary_collaredFramedTowerR2_nonvacuous`, `unaryPos_collaredFramedTowerR2_nonvacuous`, `binaryMixed_collaredFramedTowerR2_nonvacuous`, `canonical_joint_chain_R2`, `unaryPos_joint_chain_R2`, `binaryMixed_joint_chain_R2`: unconditional prefix inhabited by `taperedCollaredFramedTowerR2` and `taperedAdmissibleClosedFrameR2` on all three test trees.
- **Conditional on Open Upstream Leaves (`CONDITIONAL` — open hypotheses explicitly named)**:
  - `canonical_repairedBallIteration_empty` (and its 3-tree specializations): refutes `RepairedBallIterationLeafR45` for every `(CF, P, U)` on `R44.canonicalRepairedFramedTower Q`; `CF` is inhabited by `closedFrameOnCorrectedStage`, while `P : R41.PlacementFamilyLeaf` (Row 8) and `U : R43.ProtectedUpperChartLeaf P` (Row 10) are open leaves. Note that `canonical_row10Target_false` refutes the conclusion unconditionally without `P` or `U`!
  - `exists_narrowed_meeting_fullCollarBinding_empty` & `exists_narrowed_meeting_on_repairedPlacement_empty`: conditional on open `MeetingChoice O D` (and `P, U, CF, J, O` for the telescope specialization): proves that whenever `MeetingChoice O D` is inhabited alongside a placement `p` covering `negativeFace`, there exists a valid `M' : MeetingChoice O D` making `FullCollarBinding M'.meeting p` empty.
  - `sphereResidualOn_iff_of_other_chart`: universal equivalence for any `B : BetaPresentationR4 D` (inhabited on actual `definingData T hT` by `R10F.actualRetainedSeed`), `s₁, s₂ : OnePoint B.Interior ≃ₜ DiagramSphere` (open Freedman 2.1 leaf), and `t : B.SphereQuotient ≃ₜ DiagramSphere`.

---

## 3. REDUCED Results (Conditional Theorems & Remaining Open Hypotheses)

- `Poincare4D.R10X.row10Target_of_named_leaves_R2` (`R10XRepairsR2`, `build/R10XRepairsR2-001.json`): reduces `R41.row10Target F.base hQ` (for `F : CollaredFramedTowerR2 N Q`) to the 9 open hypotheses:
  1. `CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower` (open in general, though `F.closed_extensible` guarantees `Nonempty`!)
  2. `P : R41.PlacementFamilyLeaf` (open external Row 8 leaf)
  3. `U : R43.ProtectedUpperChartLeaf P` (open Row 10 leaf)
  4. `J : RepairedBallIterationLeafR2 P (R45.protectedEngulfingR45 U) F hQ CF` (open Row 10 leaf)
  5. `O : JointAssociation.OrderedAssociation S₅₁.source.tree` (open Row 10 leaf)
  6. `M : CollarAlignedMeetingChoiceR2 O S₅₁.source.defining p` (open Row 10 leaf)
  7. `Bind : R41.FullCollarBinding M.meeting p` (open Row 10 leaf)
  8. `SphereSource : R42.SphereSourceLeaf M.meeting.B S₅₁.defining_actual` (open Row 10 leaf)
  9. `_B8 : R42.SphereResidualOn M.meeting.B SphereSource.chart (...)` (open Row 10 leaf).

---

## 4. REFUTED Statements

1. **Leaf 1 — `Poincare4D.R10F.R45.ClosedFrameLeafR45`** (`R10FStatementsR45.lean:145`):
   Refuted by `Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty` (`R10XRefuteCF`) on the named valid `RepairedFramedTower` instance `Poincare4D.R10X.pinchedRepairedFramedTower Q` (`unary`, `unaryPos`, `binaryMixed`), where `R41.row10Target` is also refuted (`pinchedRepairedFramedTower_row10Target_false`).
2. **Leaf 4 — `Poincare4D.R10F.R45.RepairedBallIterationLeafR45`** (`R10FStatementsR45.lean:182`):
   Refuted by `Poincare4D.R10X.canonical_repairedBallIteration_empty` (`R10XRefuteJ`) on R4.5's own named canonical tower `R44.canonicalRepairedFramedTower Q` for **every** `CF : ClosedFrameLeafR45 (canonicalRepairedFramedTower Q)` (including `closedFrameOnCorrectedStage`, on `unary`, `unaryPos`, `binaryMixed`), because `CF` omits `AdmissibleCollar.boundary_contact` and hits `physicalBoundary Q 5 \ range (rootMark Q 5)` (`canonical_closedFrame_extra_boundary_point`). Also `canonical_row10Target_false` refutes `R41.row10Target (canonicalRepairedFramedTower Q).base hQ`.
3. **Leaf 7 — `Poincare4D.R10F.R41.FullCollarBinding` as quantified after `M : MeetingChoice` in `row10Target_of_named_leaves_R45`** (`R10FFrameR45.lean:80`):
   Refuted by `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty` and `Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty` (`R10XRefuteBind`): any valid `M : MeetingChoice O D` can have its β collar cut narrowed to `c' ∈ (M.meeting.B.cut, R_T)` (`narrowMeetingChoice`), producing a valid `M' : MeetingChoice O D` with `IsEmpty (R41.FullCollarBinding M'.meeting p)`.
4. **Item 10 — The R4.5 Joint Chain (`Poincare4D.R10F.R45.joint_chain_R45` / `JointChainPropR45` below `P`)** (`R10FJointR45.lean:51,96`):
   Refuted as non-vacuous joint inhabitance by `canonical_repairedBallIteration_empty` and `canonical_row10Target_false` (`R10XRefuteJ`): the `(F, CF)` chosen before `P` in `joint_chain_R45` makes `J` empty for all `(P, U)` and falsifies `R41.row10Target F.base hQ`, and below `O` `exists_narrowed_meeting_on_repairedPlacement_empty` breaks `M -> Bind`.

---

## 5. NOT BUILT Material

- **Port-rim calculus refutation of `SmoothIterationDataR45.finite_smooth`**: In `ATTACK_R45.md` §2 (Leaf 4), we documented why `SmoothIterationDataR45.finite_smooth` (demanding `SmoothEmbedding4 (base.finite n)` on **all** of `Stage base.tree (chunkDepth n)` rather than `offStageDomain`) conflicts with `SSRimCharts.rimChart` (`pow32` corner rounding) at depth-`chunkDepth n` port rims under `base.coherent n (n+1)`. We built the repaired `SmoothIterationDataR2` (restricted to `offStageDomain`) and re-proved `smooth_regular_of_smooth_iteration_R2` and `smooth_retained_of_smooth_iteration_R2` in `source/R10XRepairsR2.lean`, but did **not** build a separate standalone `IsEmpty (SmoothIterationDataR45 ...)` theorem since Leaf `J` is already officially refuted on R4.5's named canonical instance in `source/R10XRefuteJ.lean`.
- **Scratch / Intermediate Probe Files in `dev/probe/`**: `P01_CF_and_J_Boundary.lean`, `P02_Bind_and_Surviving.lean`, `P02_BatchAll.lean`, `P_R10XRefuteCF.lean`, `P_R10XRefuteJ.lean`, `P_R10XRefuteBind.lean` (superseded by the clean probed copies `dev/probe/R10X*.lean` and `dev/probe/AuditR10X.lean`; `source/` contains only the 6 clean official modules).

---

## 6. Next Steps & Lead Decisions Required

1. **Adopt `CollaredFramedTowerR2` + `AdmissibleClosedFrameLeafR2` (or extract `CF` directly from `F.closed_extensible`)**:
   `R44.RepairedFramedTower` and `R45.ClosedFrameLeafR45` must be replaced so `F` guarantees closed-collar extensibility and `CF` enforces `AdmissibleCollar.boundary_contact`, replacing `R44.canonicalRepairedFramedTower` (on which `row10Target` is false!) with `taperedCollaredFramedTowerR2` / `taperedAdmissibleClosedFrameR2` in non-vacuity and joint-chain checks. Note that once `F : CollaredFramedTowerR2 N Q` carries `closed_extensible`, `CF` can even be projected from `F` (eliminating `CF` as an independent open leaf if the H1/H4 caller supplies `CollaredFramedTowerR2`!).
2. **Adopt `SmoothIterationDataR2` + `RepairedBallIterationLeafR2`**:
   Restrict `finite_smooth` in `SmoothIterationData` from `Stage base.tree (chunkDepth n)` to `ActualOffLimitStage.offStageDomain base.infinite (chunkDepth n) (chunkDepth n)`, where `stageMap` is chart-preserving (`ActualOffLimitStageCharts.matchedCharts_cover`) and which suffices for `smooth_regular_of_smooth_iteration_R2` and `smooth_retained_of_smooth_iteration_R2`.
3. **Adopt `CollarAlignedMeetingChoiceR2` (or bundle `(M, Bind)` jointly)**:
   Pass the placement `p` into `MeetingChoice` (`CollarAlignedMeetingChoiceR2 O D p` carrying `range p.collar ⊆ range meeting.B.collar`), or combine `(M, Bind)` into a single bound-meeting leaf so `M` cannot choose a narrower β collar cut than `p.collar`.
4. **Resolve the Master Frame R4 Consumer Gap (`H345PlacementR2` / `H345MasterR4`)**:
   Decide between:
   - **(Option A — Recommended, aligns with R4.1 3-spine design)**: Migrate `H345PlacementR2` (`H4Read` / `CorrectedReturnRead` / `CorrectedRequestRead`) from `R10F.Corrected.ReturnedRequest` (4 spines) + open-collar `ActualFrame` to `R41.ReturnedRequest` (`R10FReturnR41`, 3 spines, adding an explicit implication from `R41.row10Target` to `Nonempty (R41.Threaded ρ)`) and strengthen `ActualFrame.frame_source` to a closed admissible collar supplying `CollaredFramedTowerR2`.
   - **(Option B)**: Restore 4th-spine agreement in Row 10's conclusion (`R10F.Corrected.row10Target`), which would require re-introducing the 4th-spine leaf dropped in R4.1/R4.2.
