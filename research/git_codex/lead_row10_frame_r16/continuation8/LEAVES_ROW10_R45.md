# Row 10 Frame Revision R4.5 — Leaf Ledger, Non-Vacuity & Verdicts (`LEAVES_ROW10_R45.md`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8`
Statements module: `source/R10FStatementsR45.lean` (`Poincare4D.R10F.R45`)
Gate root (T2): `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` (`source/R10FFrameR45.lean`)
Non-vacuity module (T1): `source/R10FNonVacuityR45.lean`
Joint-inhabitance module (T3): `source/R10FJointR45.lean`

All frozen upstream definitions (`R41.row10Target`, `MeetingR4`, `R10F.DefinesActual`, `R41.PlacementFamilyLeaf`, and every accepted R4.1–R4.4 module) are untouched.

---

## 1. Honest Leaf Count (R4.4 → R4.5)

| Category | Count | Exact binders / explanation |
|---|---:|---|
| Own open leaves under R4.4 (`R44.row10Target_of_protected_engulfing_leaves_R44`) | **13** | `U, J, Charts, L, O, S, B, Fork, M, _Frontier, Bind, SphereSource, B8` (+ 1 external Row 8 leaf `P`) |
| Dead binders removed (`k`) | **4** | `S, B, Fork, _Frontier` (never referenced in R4.2–R4.4 proof terms; `Fork` provably empty on repeated unary; mathematically internal to the joint producer of `(O, M)` — **NOT** counted as closed leaves) |
| Statements repaired | **2** | (1) `J` (`RepairedBallIterationLeafR45` adopting `R44.RepairedBallControl`, smooth finite stages, and collar covering); (2) `L`/`F` (`R44.RepairedFramedTower` + order fix `CF : ClosedFrameLeafR45 F` chosen BEFORE `J`, replacing post-hoc `L : MarkedLiftLeaf F S₅₁` via `liftConditions_of_closed_range_R45`) |
| Smoothness leaf relocated into `J` | **1** | `Charts : RegularReadLeaf J.selected` eliminated as a separate leaf by placing `finite_smooth : ∀ n, SmoothEmbedding4 (base.finite n)` inside `SmoothIterationDataR45` (carried by `J`), replacing opaque `IterationData.geometry` with transparent `explicitRetainedGeometryR4`, and proving `smooth_regular_of_smooth_iteration` / `smooth_retained_of_smooth_iteration` (**NOT** counted as a closed leaf) |
| Own open leaves closed by this revision (`m`) | **0** | Revision repairs and cleans the frame; no genuine topological/geometric open leaf was unconditionally closed |
| **Own open leaves under R4.5** (`R45.row10Target_of_named_leaves_R45`) | **8** | **`CF, U, J, O, M, Bind, SphereSource, B8`** (+ 1 external Row 8 leaf `P`) |

Exact terminal telescope of `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` (default binders):
`[F, CF, P, U, J, O, M, Bind, SphereSource, B8]`
with frozen conclusion `R41.row10Target F.base hQ` (consuming `R44.proper_of_meeting` / `R44.bareGapCompact_of_meeting`, `R42.sep_of_meeting`, `R42.sphereControl_of_residue`, and `R42.relativeStandard_of_sphere`).

---

## 2. Compiled Input Non-Vacuity Witnesses (T1 & T3)

Every standalone R4.5 leaf input type is proved inhabited simultaneously on three concrete trees carrying `DefinesActual` (`R10FNonVacuityR45.lean`, official build `R10FNonVacuityR45-001.json`, exit 0):
- **Canonical unary (`sign = false`, width `1`)**: `Poincare4D.R10F.R45.unary_r45_inputs_nonvacuous` (`JointAssociation.unary`, `unaryOrdered`).
- **Opposite kink sign unary (`sign = true`, width `1`)**: `Poincare4D.R10F.R45.unaryPos_r45_inputs_nonvacuous` (`unaryPos`, `unaryPosOrdered`, with `unaryPos_sign_true : unaryPos.sign 0 0 0 = true` vs `unary_sign_false : unary.sign 0 0 0 = false`).
- **Branching mixed-sign binary tree (`width d = 2^d`, both signs `false` and `true` at every vertex of every depth)**: `Poincare4D.R10F.R45.binaryMixed_r45_inputs_nonvacuous` (`binaryMixed`, `binaryMixedOrdered`, with `binaryMixed_branches_and_both_signs`).

Joint inhabitance in exact frame binder order (`R10FJointR45.lean`, official build `R10FJointR45-001.json`, exit 0):
- `Poincare4D.R10F.R45.canonical_joint_chain_R45` (unary), `unaryPos_joint_chain_R45` (opposite sign), `binaryMixed_joint_chain_R45` (branching + both signs).
- **Exact stopping point of accepted producers**: the unconditional chain builds `F : RepairedFramedTower (Stage Q 5) Q`, `CF : ClosedFrameLeafR45 F`, `G = sourceHost Q hQ`, `pin = sourceHostPin Q hQ`, and `DefinesActual` together, and **stops strictly at `P : R41.PlacementFamilyLeaf`** (Row 8 has no accepted producer yet). Below `P`, the theorem continues strictly in binder order through `U, J, O, M, Bind, SphereSource, B8` to `R41.row10Target F.base hQ`.

---

## 3. Exact R4.5 Leaves: Types, Non-Vacuity, and Attack Verdicts

### Frame input (parameter, not an open leaf)
- **`F : R44.RepairedFramedTower N Q`**
  - Exact type: `{ base : R10F.Corrected.FramedTower N Q // range base.frame ⊆ range base.intoLevel }` (`R10FRepairsR44.RepairedFramedTower N Q`).
  - Non-vacuity: `canonicalRepairedFramedTower Q` on `unary`, `unaryPos`, and `binaryMixed` (`R10FNonVacuityR45`, `R10FJointR45`).
  - Repair status: Adopts continuation-7 compiled repair (`R44.RepairedFramedTower`), ruling out the off-tower counter-instance `R44.offTower_framedTower_no_markedLift`.

---

### Leaf 1 (Own Open Leaf) — `CF` (Rank 2 repair, order fixed before `J`)
- **Exact type**: `Poincare4D.R10F.R45.ClosedFrameLeafR45 F` (abbrev for `R10F.Corrected.ClosedFrame F.base`, where `F : R44.RepairedFramedTower N Q`).
- **Input types & compiled non-vacuity**:
  - Inputs: `N, Q, F : R44.RepairedFramedTower N Q`.
  - Inhabited on canonical `unary` (`unary_r45_inputs_nonvacuous`, `canonical_joint_chain_R45`), opposite kink sign `unaryPos` (`unaryPos_r45_inputs_nonvacuous`, `unaryPos_joint_chain_R45`), and branching mixed-sign `binaryMixed` (`binaryMixed_r45_inputs_nonvacuous`, `binaryMixed_joint_chain_R45`) via `R10F.Corrected.Model.closedFrameOnCorrectedStage`.
- **Attack verdict**: **SURVIVES on actual H3 frames (with explicit wild-input caveat recorded)**.
  - What was tried: `RepairedFramedTower` rules out `offTower_framedTower_no_markedLift` (off-tower `F`), and `CF` is explicitly inhabited on `canonicalRepairedFramedTower` for all nonterminal trees `Q` (both signs and branching). Placing `CF` BEFORE `J` fixes the Rank 2 order-of-choice bug (`S₅₁` is now chosen with `covers_collar` relative to `CF`, and `liftConditions_of_closed_range_R45` proves `R41.LiftConditions CF S₅₁.source` outright).
  - Honest caveat: an abstract continuous `RepairedFramedTower` whose `frame` oscillates wildly as `‖z.1‖ → F.base.cut⁺` still has no `ClosedFrame`; this is inherent in the frozen target `R41.row10Target F.base hQ` itself (which yields `ClosedFrame F.base` via `R41.closedFrameOfMarked`). On H3 actual frames, `ActualFrame.frameExtension` supplies `CF` (see `FOR_MASTER.md`).

### External Row 8 Leaf (not counted among Row 10 own leaves) — `P`
- **Exact type**: `Poincare4D.R10F.R41.PlacementFamilyLeaf` (frozen).
- **Input types & compiled non-vacuity**: Quantifies over `(Q : LevelTree) (G : GeometricTower Q 5) (pin : Thm51Rows34.R2.BlockPin G)`. Inhabited on `unary`, `unaryPos`, and `binaryMixed` via `sourceHost Q hQ` and `sourceHostPin Q hQ` (`R10FNonVacuityR45`, `R10FJointR45`).
- **Attack verdict**: **SURVIVES (external Row 8 contract; unchanged from R4.4)**.

### Leaf 2 (Own Open Leaf) — `U` (Rank 6, kept verbatim)
- **Exact type**: `Poincare4D.R10F.R43.ProtectedUpperChartLeaf P`
  (`∀ Q G pin, Nonempty (ProtectedUpperCharts (placed P G pin))`).
- **Input types & compiled non-vacuity**: Inputs `Q, G, pin, placed P G pin`. Unconditionally inhabited through `(Q, G = sourceHost Q hQ, pin = sourceHostPin Q hQ)` on `unary`, `unaryPos`, and `binaryMixed`; stops at external `P`, and given `P`, `R10FJointR45` produces `placed P G pin` plus disjoint protected `π₁`-nullity smooth covers via `R44.finite_protected_nullity_smooth_cover`.
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Checked against 1-component `unary`, opposite sign `unaryPos`, and branching `binaryMixed`. In R4.5, `protectedEngulfingR45 U` exposes `EngulfingBallsInInterior`, `EngulfingBallsProtectedR45`, and `StrictUpperInterior` simultaneously without colliding with `J` (since `J` now uses `RepairedBallControl`). T4 further advances the smooth engulfing engine (`R10FSmoothPushR45`, `R10FSpineEngulfingR45`, `R10FArcPushR45`, `R10FArcEngulfingR45`, `R10FArcStageR45`, `R10FTreeStageR45`).

### Leaf 3 (Own Open Leaf) — `J` (Rank 1 + Rank 2 order fix + Rank 5 smoothness repair)
- **Exact type**: `Poincare4D.R10F.R45.RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF`
  Carries:
  - `selected : SmoothIterationDataR45 P (protectedEngulfingR45 U) Q hQ` (`base : IterationData` + `finite_smooth : ∀ n, SmoothEmbedding4 (base.finite n)`)
  - `control : R44.RepairedBallControl selected.base` (one-sided `cell_in_ball` + asymptotic `ball_separates`, replacing contradictory `FiniteBallControl.contact`)
  - `align : CollarAlignmentR45 Q hQ` (smooth diffeomorphism of `Stage Q 5` fixing `physicalBoundary Q 5` pointwise and preserving `lowerSpine 0..2` setwise; canonically inhabited by `CollarAlignmentR45.id`)
  - `covers_collar : range CF.map ⊆ range (align.move ∘ (selected.base.reads control.toIterationControl).read)`.
- **Input types & compiled non-vacuity**: Inputs `P, E := protectedEngulfingR45 U, F, hQ, CF`. Inhabited on `unary`, `unaryPos`, and `binaryMixed` through `(F, CF, hQ, CollarAlignmentR45.id)` unconditionally (`R10FNonVacuityR45`, `R10FJointR45`), and conditioned on `(P, U)` via `protectedEngulfingR45_interior / _protected / _strict`.
- **Attack verdict**: **SURVIVES (all three R4.4 failure modes repaired)**.
  - What was tried:
    1. Tested against `StrictUpperInterior (protectedEngulfingR45 U)` (the exact Rank 1 refutation `finiteBallIteration_empty_of_strictUpperInterior`): `RepairedBallControl.cell_in_ball` is strictly one-sided (`x ∈ cell → finite n x ∈ ballImage`), so attaching-frontier spillover into `interior ballImage` no longer contradicts `cell_in_ball`, while `ball_separates` + `toIterationControl` still derives `IterationControl` and `FrontierControlLeaf` (`frontierControl_of_repaired_iteration_R45`).
    2. Tested against wild continuous iterations (Rank 5): `SmoothIterationDataR45.finite_smooth` rules out non-smooth `finite n`, and `explicitRetainedGeometryR4` eliminates the opaque `Nonempty.some` bug in `R41.IterationData.geometry`, enabling the compiled proofs `smooth_regular_of_smooth_iteration` and `smooth_retained_of_smooth_iteration`.
    3. Tested against wide/perturbed collars `CF` (Rank 2 order fix): `CF` is fixed before `J`, `CollarAlignmentR45` permits collar alignment without altering `SourcePlacement` invariants (`transportSourcePlacement`), and `liftConditions_of_closed_range_R45` proves full `R41.LiftConditions CF S₅₁.source` from `covers_collar`.

### Leaf 4 (Own Open Leaf) — `O` (Rank 7, kept verbatim)
- **Exact type**: `JointAssociation.OrderedAssociation S₅₁.source.tree`
  (where `S₅₁ := sourceOfRepairedIterationR45 U J`).
- **Input types & compiled non-vacuity**: Input is nonterminal `S₅₁.source.tree` (`NoTerminalVertices` proved in `R10FJointR45`). Explicitly inhabited on `unary` (`unaryOrdered`), `unaryPos` (`unaryPosOrdered`), and branching mixed-sign `binaryMixed` (`binaryMixedOrdered`) in `R10FNonVacuityR45`.
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Note: removing the dead binder `S : MarkedSiblingFamily O` also eliminates the over-constraint of fixing `O` before `S` in the top-level frame; inside the downstream producer of `(O, M)`, `O` and the sibling design must still be constructed jointly.

### Leaf 5 (Own Open Leaf) — `M` (Rank 8, kept verbatim)
- **Exact type**: `Poincare4D.R10F.MeetingChoice O S₅₁.source.defining`.
- **Input types & compiled non-vacuity**: Inputs `O : OrderedAssociation T`, `D = definingData T hT` (`DefinesActual D`), with `BetaPresentationR4 D` inhabited on `unary`, `unaryPos`, and `binaryMixed` (`R10FNonVacuityR45`), and threaded in order from `(U, J, O)` in `R10FJointR45`.
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Recall `no_meeting_with_explicit_beta` refutes only the standalone non-meeting witness `actualBetaPresentationR4`, not `MeetingChoice` itself; `R44.proper_of_meeting` and `R42.sep_of_meeting` consume `M` directly.

### Leaf 6 (Own Open Leaf) — `Bind` (Rank 9, kept verbatim)
- **Exact type**: `letI := M.metric; Poincare4D.R10F.R41.FullCollarBinding M.meeting (placementOfRepairedIterationR45 U CF J)`.
- **Input types & compiled non-vacuity**: Inputs `M.meeting`, `placementOfRepairedIterationR45 U CF J`, `OpenCollar Q F.base.cut` (inhabited on `unary`, `unaryPos`, and `binaryMixed` in `R10FNonVacuityR45`, and threaded in exact binder order in `R10FJointR45`).
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Radial stretching on `nu` avoids the older linear-cut trap (`nu` is pinned only on `nu_root` and `nu_normal`).

### Leaf 7 (Own Open Leaf) — `SphereSource` (Rank 10, kept verbatim)
- **Exact type**: `letI := M.metric; Poincare4D.R10F.R42.SphereSourceLeaf M.meeting.B S₅₁.defining_actual`.
- **Input types & compiled non-vacuity**: Inputs `M.meeting.B` and `S₅₁.defining_actual : DefinesActual S₅₁.source.defining` (`DefinesActual` + `BetaPresentationR4` inhabited on `unary`, `unaryPos`, and `binaryMixed` in `R10FNonVacuityR45`, and threaded from `(U, J, O, M)` in `R10FJointR45`).
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Genuine open topological leaf (Freedman Theorem 2.1: `int(CH) ≃ₜ ℝ⁴`, `OnePoint B.Interior ≃ₜ S⁴`).

### Leaf 8 (Own Open Leaf) — `B8` (Rank 11, kept verbatim)
- **Exact type**: `letI := M.metric; Poincare4D.R10F.R42.SphereResidualOn M.meeting.B SphereSource.chart (targetOnRepairedPlacementR45 U CF J M Bind)`.
- **Input types & compiled non-vacuity**: Inputs `M.meeting.B`, `SphereSource.chart`, and `targetOnRepairedPlacementR45 U CF J M Bind : M.meeting.B.SphereQuotient ≃ₜ DiagramSphere` (threaded in exact binder order from `(U, J, O, M, Bind, SphereSource)` in `R10FJointR45`).
- **Attack verdict**: **SURVIVES (continuation 7 verdict retained, not upgraded)**. Genuine open leaf (Freedman §6 / Theorem 9.1: countable-nullity of `LargeFiberValues` and nowhere-density of `SingularValues`).

---

## 4. Disposition of Removed Dead Binders (`k = 4`) and Relocated Smoothness (`Charts`)

1. **`S : R41.MarkedSiblingFamily O`**, **`B : R41.BranchChartFamily O S₅₁.source.defining`**, **`Fork : R41.ForkExtensionFamily S B`**, **`_Frontier : R41.BranchBinding (geometry_of_siblings_and_forks Fork) M.meeting`** — **REMOVED as dead binders (`k = 4`, NOT counted as closed leaves)**:
   - **Proof that the reduction does not need them**: `R42.row10Target_of_named_leaves`, `R43.row10Target_of_protected_engulfing_leaves`, and `R44.row10Target_of_protected_engulfing_leaves_R44` never reference `S`, `B`, `Fork`, or `_Frontier` anywhere in their proof terms; `R45.row10Target_of_named_leaves_R45` builds to the exact same frozen conclusion `R41.row10Target F.base hQ` without them.
   - **Why keeping them was harmful**: `R10FNonVacuity4.repeated_unary_first_fork_empty` proves `Fork` is **EMPTY** on the repeated unary chart family, and quantifying `O` before `S` over-constrains sibling trees. Keeping a binder that is false on an actual instance makes the top-level reduction unusable on that instance.
   - **Where Freedman §§4–5 mathematically consumes them**: sibling towers, branch charts, fork extensions, and frontier bindings are internal construction data used by the **producer of `(O, M)`** (Freedman's simultaneous design construction building the ordered association `O` together with the meeting `M : MeetingChoice O D`). Once `M` is produced, the downstream quotient / sphere-shrinking reduction consumes only `M` (plus `Bind, SphereSource, B8`).

2. **`Charts : R42.RegularReadLeaf J.selected`** — **SMOOTHNESS RELOCATED INTO `J` (NOT counted as a closed leaf)**:
   - Under R4.4, `IterationData` only required continuous embeddings `finite n`, so `RegularReadLeaf J.selected` was **FALSE** on wild continuous iterations. In addition, `R41.IterationData.geometry := (retainedGeometryR4_explicit I.infinite).some` hid `offLimitCharts` behind opaque `Nonempty.some` (Rule 3.4 violation), making regular-chart smoothness at normal-rim points unprovable even for smooth iterations.
   - In R4.5, `SmoothIterationDataR45` carries `finite_smooth : ∀ n, SmoothEmbedding4 (base.finite n)`, and `explicitRetainedGeometryR4` exposes `offLimitCharts` transparently. `R10FSmoothSourceR45.smooth_regular_of_smooth_iteration` and `smooth_retained_of_smooth_iteration` then prove `SmoothEmbedding4` on `offLimit` and `Retained` outright from `J.selected`.
