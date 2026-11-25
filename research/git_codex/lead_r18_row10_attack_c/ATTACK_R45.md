# ATTACK_R45 — Independent Attack of Row 10 Frame R4.5 (`LEAD-R18-F`)

- **Attack Scope**: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_r18_row10_attack_c` (`Poincare4D.R10X`)
- **Target Scope**: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8` (`Poincare4D.R10F.R45`)
- **Target Reduction**: `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` (`source/R10FFrameR45.lean`), binder telescope `[F, CF, P, U, J, O, M, Bind, SphereSource, B8]`, conclusion `R41.row10Target F.base hQ`.
- **Headline Count**: **FALSE: 4, EMPTY/TRIVIAL: 0, SURVIVES: 6, NOT ATTACKED: 0** (`4 + 0 + 6 + 0 = 10`: nine leaves and the chain; Row 10 open leaves: `9 -> 9`).

---

## 1. Summary Table of Verdicts & Evidence

| # | Item | Exact R4.5 Type in Telescope | Verdict | Official Evidence (`source/` + `build/`) / Compiled Probes (`dev/probe/runs/`) | Proposed Repair (`PROPOSED` / `READY FOR ADOPTION`) |
|---|---|---|---|---|---|
| 1 | `CF` | `R45.ClosedFrameLeafR45 F` (`R10F.Corrected.ClosedFrame F.base` on `F : R44.RepairedFramedTower N Q`) | **FALSE** | `Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty` (`R10XRefuteCF`, `build/R10XRefuteCF-001.json`) on `pinchedRepairedFramedTower Q` (`unary`, `unaryPos`, `binaryMixed`); also `pinchedRepairedFramedTower_row10Target_false` | `CollaredFramedTowerR2` + `AdmissibleClosedFrameLeafR2` (`R10XTaperedFrameR2`, `build/R10XTaperedFrameR2-001.json`), inhabited on `unary`, `unaryPos`, `binaryMixed` |
| 2 | `P` | `R41.PlacementFamilyLeaf` (external Row 8 leaf) | **SURVIVES** | Official `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`: `truncatedAfter5_not_nonterminal`, `placement_and_upper_survive_on_truncatedAfter5`); probes `010`, `016`, `018`, `019`, `020-R10XSurvivingProbes` | — |
| 3 | `U` | `R43.ProtectedUpperChartLeaf P` | **SURVIVES** | Official `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`: `placement_and_upper_survive_on_truncatedAfter5`); probes `016`, `018`, `019`, `020-R10XSurvivingProbes` | — |
| 4 | `J` | `R45.RepairedBallIterationLeafR45 P (R45.protectedEngulfingR45 U) F hQ CF` | **FALSE** | `Poincare4D.R10X.canonical_repairedBallIteration_empty` (`R10XRefuteJ`, `build/R10XRefuteJ-001.json`) on R4.5's own `R44.canonicalRepairedFramedTower Q` for **every** `CF` (including `closedFrameOnCorrectedStage`, on `unary`, `unaryPos`, `binaryMixed`); also `canonical_row10Target_false` | `SmoothIterationDataR2` + `RepairedBallIterationLeafR2` (`R10XRepairsR2`, `build/R10XRepairsR2-001.json`), consumers re-proved, prefix inhabited on `unary`, `unaryPos`, `binaryMixed` |
| 5 | `O` | `JointAssociation.OrderedAssociation S₅₁.source.tree` | **SURVIVES** | Official `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`: `switchedPackageOrdered`); probes `016`, `018`, `019`, `020-R10XSurvivingProbes` | — |
| 6 | `M` | `R10F.MeetingChoice O S₅₁.source.defining` | **SURVIVES** | Official `R10XRefuteBind` (`build/R10XRefuteBind-001.json`: `narrowMeetingChoice` invariance of `design`/`disk`/`Space`/`q`); probes `009`, `013`, `014-R10XRefuteBind` | *(Coupled to `p` in `CollarAlignedMeetingChoiceR2` to repair `Bind`)* |
| 7 | `Bind` | `letI := M.metric; R41.FullCollarBinding M.meeting p` | **FALSE** | `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty` & `exists_narrowed_meeting_on_repairedPlacement_empty` (`R10XRefuteBind`, `build/R10XRefuteBind-001.json`) | `CollarAlignedMeetingChoiceR2` (`R10XRepairsR2`, `build/R10XRepairsR2-001.json`) |
| 8 | `SphereSource` | `letI := M.metric; R42.SphereSourceLeaf M.meeting.B S₅₁.defining_actual` | **SURVIVES** | Official `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`: `sphereSource_interior_indep`); probes `016`, `018`, `019`, `020-R10XSurvivingProbes` | — |
| 9 | `B8` | `letI := M.metric; R42.SphereResidualOn M.meeting.B SphereSource.chart (targetOnRepairedPlacementR45 U CF J M Bind)` | **SURVIVES** | Official `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`: `singularValues_betaSphereMap_indep`, `sphereResidualOn_iff_of_other_chart`); probes `016`, `018`, `019`, `020-R10XSurvivingProbes` | — |
| 10 | **Chain** | `row10Target_of_named_leaves_R45` / `JointChainPropR45` below `P` | **FALSE** | `Poincare4D.R10X.canonical_repairedBallIteration_empty`, `canonical_row10Target_false` (`R10XRefuteJ`, `build/R10XRefuteJ-001.json`), & `exists_narrowed_meeting_on_repairedPlacement_empty` (`R10XRefuteBind`, `build/R10XRefuteBind-001.json`) | `row10Target_of_named_leaves_R2` + `joint_chain_R2` (`R10XRepairsR2`, `build/R10XRepairsR2-001.json`), inhabited on `unary`, `unaryPos`, `binaryMixed` |

---

## 2. Detailed Item-by-Item Findings

### Leaf 1 — `CF : R45.ClosedFrameLeafR45 F` → **FALSE**
- **Exact Type**: `R10F.Corrected.ClosedFrame F.base` where `F : R44.RepairedFramedTower N Q`.
- **Failure 1 (Open-collar normal pinch on valid `RepairedFramedTower`)**:
  `R44.RepairedFramedTower N Q` adds `frame_in_tower : range base.frame ⊆ range base.intoLevel` on `OpenCollar Q base.cut` (`base.cut < ‖z₁‖ ≤ R`, `‖z₂‖ < normalRadius`), but imposes **no closed-collar extensibility** across the cut `‖z₁‖ = base.cut`.
  In `R10XRefuteCF`, we construct `pinchedRepairedFramedTower (Q : LevelTree) : R44.RepairedFramedTower (Stage Q 5) Q` with `intoLevel = id` and `cut = R / 2`, composing `(canonicalRepairedFramedTower Q).base.frame` with the topological self-embedding `pinchOpenCollar Q` that scales `z₂` by `(‖z₁‖ - R/2) / (R/2) ∈ (0, 1]`. It fixes the root `‖z₁‖ = R` pointwise and lies inside `Stage Q 5`, yet along `r_n = R/2 + R/(4(n+1)) → (R/2)⁺` any `CF : ClosedFrameLeafR45 (pinchedRepairedFramedTower Q)` must collapse the entire normal disk `{R/2} × ball 0 normalRadius` to a single point, contradicting `CF.embedding.injective`:
  - `Poincare4D.R10X.pinchedRepairedFramedTower_closedFrame_empty (Q : LevelTree) : IsEmpty (ClosedFrameLeafR45 (pinchedRepairedFramedTower Q))`
  - Instantiated on named trees: `unary_pinched_closedFrame_empty`, `unaryPos_pinched_closedFrame_empty`, `binaryMixed_pinched_closedFrame_empty`
  - Falsifies the frozen conclusion on that tower: `pinchedRepairedFramedTower_row10Target_false : ¬ R41.row10Target (pinchedRepairedFramedTower Q).base hQ`.
- **Failure 2 (Missing `AdmissibleCollar.boundary_contact`)**:
  `ClosedFrameLeafR45 F` (`R10F.Corrected.ClosedFrame F.base`) omits `AdmissibleCollar.boundary_contact` (`∀ z, map z ∈ physicalBoundary Q 5 → map z ∈ range (rootMark Q 5)`). As proved in `R10XRefuteJ.canonical_closedFrame_extra_boundary_point`, R4.5's own canonical closed frame `closedFrameOnCorrectedStage` maps the lateral rim `‖z₁‖ = 3R/4`, `‖z₂‖ = normalRadius` into `physicalBoundary Q 5 \ range (rootMark Q 5)`, making Leaf `J` empty!

### Leaf 2 — `P : R41.PlacementFamilyLeaf` (External Row 8) → **SURVIVES**
- **Exact Type**: `∀ (Q : LevelTree) (G : GeometricTower Q 5), Thm51Rows34.R2.BlockPin G → Nonempty (R41.PlacementThirteen G)`.
- **Compiled Probes**: `dev/probe/runs/010-R10XSurvivingProbes`, `016-R10XSurvivingProbes`, `018-R10XSurvivingProbes`, `019-R10XSurvivingProbes`, `020-R10XSurvivingProbes`, and official module `R10XSurvivingProbes` (`build/R10XSurvivingProbes-001.json`).
- **What Was Tested**:
  1. Degenerate finite host tree `truncatedAfter5` terminating at depth 6 (`truncatedAfter5_not_nonterminal : ¬ NoTerminalVertices truncatedAfter5`) that nevertheless admits `truncatedAfter5Tower : GeometricTower truncatedAfter5 5` and `truncatedAfter5_pin : BlockPin truncatedAfter5Tower`; verified that `placed P truncatedAfter5Tower truncatedAfter5_pin` produces a 13-stage tower nonterminal through depth 12 (`placement_and_upper_survive_on_truncatedAfter5`).
  2. Both kink signs (`unary`, `unaryPos`) and branching mixed-sign (`binaryMixed`).
  3. Structural note: `PlacementThirteen` does not pin `tower.smoothStage` to `ActualExplicitSeam.smoothStage tree 12`, carrying its own `GeometricTower tree 12`.

### Leaf 3 — `U : R43.ProtectedUpperChartLeaf P` → **SURVIVES**
- **Exact Type**: `∀ (Q : LevelTree) (G : GeometricTower Q 5) (pin : BlockPin G), Nonempty (R42.ProtectedUpperCharts (R41.placed P G pin))`.
- **Compiled Probes**: `dev/probe/runs/016-R10XSurvivingProbes`, `018-R10XSurvivingProbes`, `019-R10XSurvivingProbes`, `020-R10XSurvivingProbes`, and official module `R10XSurvivingProbes` (`placement_and_upper_survive_on_truncatedAfter5`).
- **What Was Tested**:
  1. Checked for opaque-choice hazards in `R45.protectedEngulfingR45 U`: `engulfed_protected_strict_R45 (U Q G pin).some hε` packages the `Engulfed` witness together with both protection (`EngulfingBallsProtectedR45`) and strict ball interiority (`StrictUpperInterior`) inside a single existential before `.choose`, so `protectedEngulfingR45_protected`, `protectedEngulfingR45_interior`, and `protectedEngulfingR45_strict` all project properties of the **exact same** `.choose` witness.
  2. Verified compatibility with `R44.finite_protected_nullity_smooth_cover` and `R10FThreeSpineNullity.upperInProtectedThree_killsPi1` across `unary`, `unaryPos`, `binaryMixed`, and `truncatedAfter5`.

### Leaf 4 — `J : R45.RepairedBallIterationLeafR45 P (R45.protectedEngulfingR45 U) F hQ CF` → **FALSE**
- **Exact Type**: Structure bundling `selected : SmoothIterationDataR45 P E Q hQ`, `control : RepairedBallControl selected.base`, `align : CollarAlignmentR45 Q hQ`, and `covers_collar : range CF.map ⊆ range (align.move ∘ (selected.base.reads control.toIterationControl).read)`.
- **Compiled Refutation on R4.5's Named Canonical Instance (`R10XRefuteJ`, `build/R10XRefuteJ-001.json`)**:
  On `F = R44.canonicalRepairedFramedTower Q` — the **exact** tower used in `R10FNonVacuityR45` and `R10FJointR45.joint_chain_R45` — for **every** `CF : R45.ClosedFrameLeafR45 F` (including R4.5's `closedFrameOnCorrectedStage Q (R/2) ...`), continuity from `OpenCollar Q (R/2)` forces `CF.map z_CF = CF₀.map z₀` at `z₁ = 3R/4`, `z₂ = normalRadius`. Because `FiniteChildOuterCollar.collar` keeps normal norm `normalRadius` along `0 < t = 1/4 < 1` while staying in `outerOpen` (`bandRadius < ‖q_out.1‖ = R - 1/4`) disjoint from all generator tubes (`actualMap_ne_outerOpenMap`) and positive-depth regions (`root_outerOpenMap_not_mem_region_succ`), `CF.map z_CF ∈ physicalBoundary Q 5 \ range (rootMark Q 5)` (`canonical_closedFrame_extra_boundary_point`).
  Any `J` produces `S₅₁ := sourceOfRepairedIterationR45 U J` satisfying `range CF.map ⊆ range S₅₁.source.intoTower` (`J.covers_collar`) and `range S₅₁.source.intoTower ∩ physicalBoundary Q 5 = range (rootMark Q 5)` (`S₅₁.source.boundary_meet`), forcing `CF.map z_CF ∈ range (rootMark Q 5)` — contradiction!
  - `Poincare4D.R10X.canonical_repairedBallIteration_empty` (instantiated on `unary`, `unaryPos`, `binaryMixed` as `unary_canonical_repairedBallIteration_empty`, `unaryPos_canonical_repairedBallIteration_empty`, `binaryMixed_canonical_repairedBallIteration_empty`).
  - `Poincare4D.R10X.canonical_row10Target_false : ¬ R41.row10Target (R44.canonicalRepairedFramedTower Q).base hQ`.
- **Second Defect Found During Inspection (`SmoothIterationDataR45.finite_smooth` domain)**:
  `SmoothIterationDataR45.finite_smooth` demands `SmoothEmbedding4 (base.finite n)` on **all** of `Stage base.tree (chunkDepth n)`, including the unrounded depth-`chunkDepth n` attaching port rims; yet at stage `chunkDepth (n + 1)` those depth-`chunkDepth n` seams are rounded by `SSRimCharts.rimChart` (`pow32` corner smoothing), while `base.coherent n (n + 1)` requires `base.finite (n + 1) ∘ stageMap = base.finite n` on all of `Stage base.tree (chunkDepth n)`. Downstream, `R45.smooth_regular_of_smooth_iteration` only evaluates `base.finite n` at `χ x = k.val ∈ ActualOffLimitStage.offStageDomain base.infinite (chunkDepth n) (chunkDepth n)` (away from depth-`chunkDepth n` ports, where `ActualOffLimitStageCharts.matchedCharts_cover` proves `stageMap` ischart-identical!). Our repair `SmoothIterationDataR2` restricts `finite_smooth` to `offStageDomain base.infinite (chunkDepth n) (chunkDepth n)` and re-proves both `smooth_regular_of_smooth_iteration_R2` and `smooth_retained_of_smooth_iteration_R2`.

### Leaf 5 — `O : JointAssociation.OrderedAssociation S₅₁.source.tree` → **SURVIVES**
- **Exact Type**: Cantor-word combinatorial association on the nonterminal tree `S₅₁.source.tree`.
- **Compiled Probes**: `dev/probe/runs/016-R10XSurvivingProbes`, `018-R10XSurvivingProbes`, `019-R10XSurvivingProbes`, `020-R10XSurvivingProbes`, and official module `R10XSurvivingProbes` (`switchedPackageOrdered`).
- **What Was Tested**:
  1. Inhabitance on `unary` (`unaryOrdered`), `unaryPos` (`unaryPosOrdered`), and branching mixed-sign `binaryMixed` (`binaryMixedOrdered`).
  2. Non-self-similar probe `switchedPackageOrdered : OrderedAssociation unary` with `packageTree _ _ := switchedSignUnary` (sign `false` at depths `0..5`, switching to `true` for depths `≥ 6`), confirming `local_paths` constrains `packageTree` only up to depth `6` and introduces no hidden contradiction.

### Leaf 6 — `M : R10F.MeetingChoice O S₅₁.source.defining` → **SURVIVES**
- **Exact Type**: Bundles `(space : Type)`, `(metric : MetricSpace space)`, and `meeting : MeetingR4 O S₅₁.source.defining space`.
- **Compiled Probes**: `dev/probe/runs/009-R10XRefuteBind`, `013-R10XRefuteBind`, `014-R10XRefuteBind`, and official module `R10XRefuteBind` (`narrowBetaPresentation`, `narrowMeetingChoice`).
- **What Was Tested**:
  1. Compatibility of `MeetingR4` fields with `R44.proper_of_meeting`, `R44.bareGapCompact_of_meeting`, `R42.sep_of_meeting`, and `R42.b8_protected_of_meeting`.
  2. Cut-narrowing invariance (`narrowMeetingChoice`): `design`, `disk`, `Unexplored`, `bareGap`, `support`, `Space`, and `q` are definitionally invariant under restricting `B.cut` to `c' ∈ (B.cut, R)`. While `M` itself is consistent and non-contradictory, its independence from `p` causes Leaf 7 (`Bind`) below to fail!

### Leaf 7 — `Bind : R41.FullCollarBinding M.meeting p` → **FALSE**
- **Exact Type**: `letI := M.metric; R41.FullCollarBinding M.meeting (R45.placementOfRepairedIterationR45 U CF J)`.
- **Compiled Quantifier-Order Refutation (`R10XRefuteBind`, `build/R10XRefuteBind-001.json`)**:
  In `row10Target_of_named_leaves_R45`, `p := placementOfRepairedIterationR45 U CF J` is defined **before** `M : MeetingChoice O S₅₁.source.defining`, yet `M`'s type does **not** mention `p`!
  At the interior collar point `u₀ : OpenCollar Q F.cut` (`‖u₀.1‖ = (F.cut + R_Q)/2 < R_Q`, `u₀.2 = 0`), `p.collar u₀ ∉ range p.attaching = M.meeting.B.negativeFace`. Either `p.collar u₀ ∉ range M.meeting.B.collar` (so `FullCollarBinding M.meeting p` is already empty), or `p.collar u₀ = M.meeting.B.collar v₀` with `M.meeting.B.cut < ‖v₀.1‖ < R_T`. Setting `c' := (‖v₀.1‖ + R_T)/2 ∈ (M.meeting.B.cut, R_T)`, `M' := narrowMeetingChoice M c' ...` is a completely valid `MeetingChoice O D` (preserving `design`, `disk`, `Space`, `q`, `IsProperMap`, and `betaCollarSeparationTargetR4` identically) for which `IsEmpty (R41.FullCollarBinding M'.meeting p)` (`b.collar_model u₀` forces `‖(b.delta u₀).1‖ = ‖v₀.1‖ < c'`, contradicting `(b.delta u₀).property`):
  - `Poincare4D.R10X.exists_narrowed_meeting_fullCollarBinding_empty`
  - `Poincare4D.R10X.exists_narrowed_meeting_on_repairedPlacement_empty` (specialized directly to `placementOfRepairedIterationR45 U CF J`).

### Leaf 8 — `SphereSource : R42.SphereSourceLeaf M.meeting.B S₅₁.defining_actual` → **SURVIVES**
- **Exact Type**: Wrapper carrying `chart : OnePoint M.meeting.B.Interior ≃ₜ DiagramSphere` (Freedman Theorem 2.1: `int(CH) ≃ₜ ℝ⁴`, hence `OnePoint (int(CH)) ≃ₜ S⁴`).
- **Compiled Probes**: `dev/probe/runs/016-R10XSurvivingProbes`, `018-R10XSurvivingProbes`, `019-R10XSurvivingProbes`, `020-R10XSurvivingProbes`, and official module `R10XSurvivingProbes` (`sphereSource_interior_indep`).
- **What Was Tested**:
  1. Verified `B₁.Interior = B₂.Interior` (`rfl` in `sphereSource_interior_indep`): `B.Interior = {x : D.Retained | x.val ∉ range D.openAttaching}` depends **only** on `D = ActualStableStage.definingData T hT`, never on the choice of `B` or `M`.
  2. Verified `CompactSpace (OnePoint B.Interior)` and topological compatibility with `DiagramSphere` (`S⁴`).

### Leaf 9 — `B8 : R42.SphereResidualOn M.meeting.B SphereSource.chart (targetOnRepairedPlacementR45 ...)` → **SURVIVES**
- **Exact Type**: `(∀ δ > 0, (LargeFiberValues (betaSphereMapR4 B s t) δ).Finite) ∧ IsNowhereDense (SingularValues (betaSphereMapR4 B s t))`.
- **Compiled Probes**: `dev/probe/runs/016-R10XSurvivingProbes`, `018-R10XSurvivingProbes`, `019-R10XSurvivingProbes`, `020-R10XSurvivingProbes`, and official module `R10XSurvivingProbes` (`singularValues_betaSphereMap_indep`, `sphereResidualOn_iff_of_other_chart`).
- **What Was Tested**:
  1. Tested for an opaque-choice / quantifier-order trap between `SphereSource` and `B8` (could an exotic homeomorphism `SphereSource.chart : OnePoint B.Interior ≃ₜ DiagramSphere` break `B8`?): **NO!** We proved `Poincare4D.R10X.sphereResidualOn_iff_of_other_chart`: by compactness of `DiagramSphere`, any two homeomorphisms `s₁, s₂ : OnePoint B.Interior ≃ₜ DiagramSphere` differ by the uniformly continuous homeomorphism `s₁.symm.trans s₂ : DiagramSphere ≃ₜ DiagramSphere`, preserving **both** `SingularValues` identically (`singularValues_betaSphereMap_indep`) and finiteness of `LargeFiberValues` for all `δ > 0`!
  2. Verified compatibility with `R42.beta_sphere_singular_countable` and `R42.sphereControl_of_residue`.

### Item 10 — The Chain (`row10Target_of_named_leaves_R45` / `JointChainPropR45` below `P`) → **FALSE**
- **Why the Chain Breaks Below `P`**:
  1. `R10FJointR45.joint_chain_R45` (`canonical_joint_chain_R45`, `unaryPos_joint_chain_R45`, `binaryMixed_joint_chain_R45`) fixes `F := canonicalRepairedFramedTower Q` and `CF := closedFrameOnCorrectedStage Q (R/2) ...` **before** `P`. By `Poincare4D.R10X.canonical_repairedBallIteration_empty`, for **every** `(P, U)` the leaf type `RepairedBallIterationLeafR45 P (protectedEngulfingR45 U) F hQ CF` is **`IsEmpty`**, and by `Poincare4D.R10X.canonical_row10Target_false`, the terminal conclusion `R41.row10Target F.base hQ` is **FALSE**! Thus the entire universal tail `∀ J O M Bind SphereSource B8, ...` in `JointChainPropR45` holds **vacuously** over an empty `J`!
  2. Even after repairing `(F, CF, J)` so `S₅₁` and `p` exist, `M` is chosen without `p`, so `exists_narrowed_meeting_on_repairedPlacement_empty` produces a valid `M'` for which `Bind` is **`IsEmpty`**.

---

## 3. Conclusion & Consumer Analysis (`R41.row10Target F.base hQ`)

1. **Inside `lead_row10_frame_r16`**:
   - **Zero theorems consume `Poincare4D.R10F.R41.row10Target`** (defined in `continuation4/source/R10FFrameR41.lean`).
   - Even within `continuation4`, `Poincare4D.R10F.R41.threading_of_leaves` (`R10FThreadingR41.lean`) consumes `R41.Leaves`, and `Poincare4D.R10F.R41.returnedRequest_of` (`R10FReturnR41.lean`) consumes `Nonempty (R41.Threaded ρ)` directly — and nothing in the master frame imports `R10FFrameR41`, `R10FThreadingR41`, or `R10FReturnR41`.
2. **Actual Consumer in Master Frame R4 (`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h7_first_seam_r16/r4/source/H345MasterR4.lean`)**:
   - Terminal consumer: `Poincare4D.H345.poincare_of_all_named_leaves_R4` (`H345MasterR4`), via field `h4` of `Poincare4D.H345.R4.H345CertificateR4` (`H345LeavesR4.lean`), which has type `Poincare4D.H345.R2.H4Read` (`source/H345PlacementR2.lean`, helper `Poincare4D.H345.R2.correctedReturn_of_leaves`).
   - `H4Read` / `CorrectedReturnRead` requires `Poincare4D.R10F.Corrected.ReturnedRequest request.corrected Z` (`continuation3/source/R10FCorrectedReturn.lean`), built by `Poincare4D.R10F.Corrected.returnedRequest_of`.
3. **Is `R41.row10Target F.base hQ` what that consumer needs? NO — two formal mismatches**:
   - **Output mismatch (3 spines vs 4 spines)**: `R10F.Corrected.ReturnedRequest` requires `R10F.Corrected.Threaded` (corresponding to `Poincare4D.R10F.Corrected.row10Target` in `R10FCorrectedFrame.lean`), whose `source : R10F.SourceChoice Q hQ` carries `PlacementContractR4.SourcePlacementR4` (**4-spine agreement** `four_spines : ∀ j : Fin 4, ...`). In contrast, `R41.row10Target` only supplies `R41.SourceChoice Q hQ` carrying `R41.SourcePlacement` (**3-spine agreement** `three_spines : ∀ j : Fin 3, ...`). As proved in `Poincare4D.R10X.row10Target_of_corrected_row10Target` (`R10XSurvivingProbes`), `Corrected.row10Target` forgets down to `R41.row10Target`, not conversely. Master Frame R4 was never migrated from `R10F.Corrected.ReturnedRequest` to `R41.ReturnedRequest`.
   - **Input mismatch (open collar vs closed admissible collar)**: `H345PlacementR2.CorrectedRequestRead.corrected.sourceFrame : R10F.Corrected.ActualFrame` (`R10FCorrectedRequest.lean`) supplies only an un-repaired `FramedTower` whose `frameExtension.source` is only required to contain `OpenCollar Q framed.cut` (`cut < ‖z₁‖`, `‖z₂‖ < normalRadius`). By our `pinchOpenCollar` construction, an open-collar frame does not guarantee a `ClosedFrame` (let alone `AdmissibleClosedFrameLeafR2`).

---

## 4. Proposed Smallest Repairs (`*R2`, Built & Audited in `source/`)

1. **`CollaredFramedTowerR2` & `AdmissibleClosedFrameLeafR2`** (`source/R10XTaperedFrameR2.lean`, `build/R10XTaperedFrameR2-001.json`) — **READY FOR ADOPTION**:
   - Adds `boundary_contact : ∀ z, map z ∈ physicalBoundary Q 5 → map z ∈ range (rootMark Q 5)` to `ClosedFrame` (`AdmissibleClosedFrameLeafR2`) and requires `Nonempty (AdmissibleClosedFrameLeafR2 toRepairedFramedTower)` on the tower (`CollaredFramedTowerR2`).
   - Explicitly inhabited for every `Q : LevelTree` via radial normal tapering `(1 + ‖z₁‖ / R) / 2` (`taperedCollaredFramedTowerR2 Q`, `taperedAdmissibleClosedFrameR2 Q`), with compiled 3-tree witnesses `unary_collaredFramedTowerR2_nonvacuous`, `unaryPos_collaredFramedTowerR2_nonvacuous`, `binaryMixed_collaredFramedTowerR2_nonvacuous`.
2. **`SmoothIterationDataR2` & `RepairedBallIterationLeafR2`** (`source/R10XRepairsR2.lean`, `build/R10XRepairsR2-001.json`) — **READY FOR ADOPTION**:
   - Restricts `finite_smooth` to `y ∈ ActualOffLimitStage.offStageDomain base.infinite (chunkDepth n) (chunkDepth n)` and takes `(F : CollaredFramedTowerR2 N Q)` and `(CF : AdmissibleClosedFrameLeafR2 F.toRepairedFramedTower)`.
   - Re-proves `smooth_regular_of_smooth_iteration_R2`, `smooth_retained_of_smooth_iteration_R2`, `sourceOfRepairedIterationR2`, `markedLift_of_repaired_iteration_R2`, and `placementOfRepairedIterationR2`.
3. **`CollarAlignedMeetingChoiceR2`** (`source/R10XRepairsR2.lean`, `build/R10XRepairsR2-001.json`) — **PROPOSED**:
   - Extends `MeetingChoice O D` with `covers_placement_collar : range p.collar ⊆ range meeting.B.collar`, eliminating the `narrowMeetingChoice` quantifier-order refutation of `Bind`.
4. **Repaired Reduction & Joint Chain (`row10Target_of_named_leaves_R2`, `joint_chain_R2`)** (`source/R10XRepairsR2.lean`, `build/R10XRepairsR2-001.json`) — **READY FOR ADOPTION**:
   - Re-proves `R41.row10Target F.base hQ` from the repaired telescope `[F, CF, P, U, J, O, M, Bind, SphereSource, B8]` and proves `canonical_joint_chain_R2` (`unary`), `unaryPos_joint_chain_R2` (`unaryPos`), and `binaryMixed_joint_chain_R2` (`binaryMixed`) with genuine `boundary_contact` on the unconditional `(F, CF)` prefix.
