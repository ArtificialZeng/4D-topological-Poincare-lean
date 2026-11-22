# Cross-Frame Consequences of Row 10 Frame Revision R4.5 (`FOR_MASTER.md`)

Scope: `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/continuation8`
Gate root: `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` (`source/R10FFrameR45.lean`).

## 1. Does `H4WhitneyFramingCert` change under `RepairedFramedTower`?

**No — `H4WhitneyFramingCert` does NOT change at all under `RepairedFramedTower`.**

Verified directly from `continuation7/source/R10FFramingCertR44.lean`, `continuation7/source/R10FFramingReturnR44.lean`, and `source/R10FH4Port.lean`:
- `H4WhitneyFramingCert Pk Ho M` is indexed by `Pk : PackageR4 B Q`, `Ho : R10F.H4R4.H4Output Pk.toR3`, and fixed boundary phase reads `M : H4BoundaryPhaseReads Pk Ho gB gX`.
- `H4Output Pk.toR3` consumes `ThreadingRequestR3 R S₀ S₁ Q` (whose frames have type `ThreadingContract.ActualFramedTower R S₀ Q`), `ReturnedChartR3 ρ`, and `TowerTube ρ` — it never references `R10F.Corrected.FramedTower` or `R44.RepairedFramedTower`.
- Both `same_track_preserves_defect` and `h4WhitneyFramingCert_of_source_towers` remain completely valid and unchanged; no Row 11 belt or H3/H4 framing read requires any modification.

## 2. Frozen Row 10 Conclusion Unchanged

- `Poincare4D.R10F.R45.row10Target_of_named_leaves_R45` takes `F : R44.RepairedFramedTower N Q` (`base : R10F.Corrected.FramedTower N Q` together with `frame_in_tower : range base.frame ⊆ range base.intoLevel`) and produces the **exact same frozen conclusion** `R41.row10Target F.base hQ`.
- Every frozen upstream definition (`R41.row10Target`, `MeetingR4`, `DefinesActual`, `PlacementFamilyLeaf`, and all R4.1–R4.4 modules) is untouched.

## 3. Master-Frame Adapter Needed When Calling R4.5 From H3/H4

When the master frame / H4 threads a `R10F.Corrected.Request` (whose source frame is `ρ.sourceFrame.framed : R10F.Corrected.FramedTower S₀ Q`) through `row10Target_of_named_leaves_R45`, it must supply two frame-level properties of the H3 source tower:
1. **`frame_in_tower : range ρ.sourceFrame.framed.frame ⊆ range ρ.sourceFrame.framed.intoLevel`**:
   - Proved necessary for ANY `ClosedFrame` (and hence for `R41.row10Target`) by `R44.frame_in_tower_of_closedFrame`, and also implied by any `ChosenHandle` (`ChosenHandle.in_tower` + `ChosenHandle.exact_frame`).
   - H3 constructs `framed.frame` as the attaching collar of `framed.intoLevel`, so this containment is an already-available invariant of the H3 tower construction.
2. **`CF : ClosedFrameLeafR45 F` (`R10F.Corrected.ClosedFrame ρ.sourceFrame.framed`)**:
   - Required by `R41.row10Target` itself (since any `MarkedStageChoice F` yields `ClosedFrame F` via `R41.closedFrameOfMarked`).
   - On an `ActualFrame`, this is supplied by restricting `ActualFrame.frameExtension` to a slightly smaller `closedCut < framed.cut` inside `range framed.intoLevel` (not available on an arbitrary abstract continuous `RepairedFramedTower` without `frameExtension`).
   - Note for the master frame: `R10F.Corrected.FramedTower` (and `RepairedFramedTower`) does not enforce collar extendability at `r = cut`; H3's `ActualFrame.frameExtension` is the actual source of `ClosedFrameLeafR45`.

## 4. Row 8 Coupling (`PlacementFamilyLeaf`)

- The R4.5 joint-inhabitance check (`R10FJointR45.canonical_joint_chain_R45`) shows the unconditional chain runs through `F` (`RepairedFramedTower`) and `CF` (`ClosedFrameLeafR45 F`) and stops **strictly at `P : R41.PlacementFamilyLeaf`** (Row 8).
- Notice that `SmoothIterationDataR45` requires `SmoothEmbedding4 (base.finite n)`; since `base.finite 0` is built from `H.move ∘ J.into.into ∘ stageMap ∘ firstChart`, Row 8's `PlacementThirteen.smooth` (`into.IsSmooth G.smoothStage tower.smoothStage`) already provides the smooth embedding needed at step 0 (provided `tower.smoothStage` matches `ActualExplicitSeam.smoothStage`, which is the canonical smooth structure on `Stage T 12`).
