# CL-ACTUAL-CHILD-CORE-NATIVE-GERMS

Owner: Claude-Q, existing session/worktree `/Users/zeng/Lean4D-worktrees/claude-q`, branch agent/claude-q.
Exclusive NEW scope: research/git_claude/actual_child_core_native_germs/.
Status: READY_AFTER_FULL_TRACK_HANDOFF. Full-track proof342c0b82e/handoffb80324f47 is already author compiled and usable; no daily rebuild/review prerequisite.

## Real consumer and exact obligation

Freedman1982 printed pp385,388: C3 consists of the original child cores and their original mapping cylinders; Lemma4.2 requires an immersed surface. Current `truncC3Map` is a continuous map on a doubled Sum, not a global smooth immersion. Root now owns the disk-cylinder SOURCE quotient and literal same-map descent (freeze6f7be4356 in codex-desk actual_original_c3_transverse_assembly). Do NOT redo that source gluing. Your independent producer certifies actual native smooth immersed germs of the CHILD CORE INTERIOR, including original double-point branches/port boundaries.

Elaborate and freeze the following exact raw target before proof (notation adjustments only; log any substantive defect):

```lean
∀ (T : LevelTree) (hT : CoreCassonTarget.NoTerminalVertices T) (w : Vertex T 2),
  letI := ThreeStageSmoothAtlas.lChartedSpace (ieFamily T (T.children 1 w).1)
  letI := ThreeStageSmoothAtlas.lIsManifold (ieFamily T (T.children 1 w).1)
  ∀ (x : ℂ), ‖x‖ < FiniteKinkPorts.outerRadius (T.kinkCount 2 w) →
    ∃ g : ℂ → ieSet T (T.children 1 w).1,
      ContMDiffAt IPlane JFour ∞ g x ∧
      Function.Injective (mfderiv IPlane JFour g x) ∧
      ∀ᶠ y in 𝓝 x, ∃ hy : ‖y‖ ≤ FiniteKinkPorts.outerRadius (T.kinkCount 2 w),
        g y = ActualTruncatedThirdCoreIncidence.truncC3Map T w
          (Sum.inl ⟨y, Metric.mem_closedBall_zero_iff.mpr hy⟩)
```

This must hold at EVERY original interior source point. No assumption that the original core is already smooth/immersed, no successful chart/germ/rank premise, no replacement disk. A local total representative g is allowed; it agrees on an actual open germ with the literal original core. Do not silently exclude the original kink double points or port transition circles. Boundary seam and cylinder regularity are separate, not claimed here.

## Narrow reuse-first read set

1. Your completed `actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean`: actual core/footprint, continuous map, `core_mem_saSet`.
2. `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/OutsideSeamAtlas.lean`: actual child CP3 block charts/labels/transports.
3. Same scope `SeamAtlas.lean` and incoming ieFamily embedding, only necessary transport APIs.
4. Original `FiniteKinkCore.coreDisk`, original block local/outside coordinate formulas, CP3 smooth charts. Locate only their actual source references; do not re-read the whole project.
5. Existing proof environment from full-track/paired-cap tasks; reuse objects. No full library rebuild.

Native child charts should read the original core locally as an affine plane (signed swap on the other local branch); their genuine PartialDiffeomorph transports give rank and smoothness. Verify this in source before relying on it. If some exact seam transition is missing, prove that bounded supplier; do not assume it.

## Delivery

Freeze Target (actual435 compile/commit), implement Core/Main and exact raw consumer, all-owned incl private/generated std3 and transitive safety, successful source-bound receipts, REPORT and Git handoff. No sorry/admit/sorryAx/custom axioms/unsafe. Author candidates immediately usable; independent semantic review at milestone. No push, account/model/permission changes or overlapping worker. Preserve all WIP. If specification fails, give precise mathematical counterexample or exact unprovided producer, not a generic OPEN statement.
