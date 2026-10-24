# Existing supplier: the entire actual native ieSet is interior

Contract `eb019424a`, bounded supplier diagnosis completed. Root's subsequent instruction explicitly stopped new specialization wrappers: root will consume the existing theorem directly in the actual foldback consumer. This scope contains evidence only, no new mathematics, Lean source, compiled target or new audit claim.

The required interior result already follows from the stronger existing producer:

```lean
Poincare4D.ThreeStageSmoothAtlas.lIsInteriorPoint
  (Poincare4D.ThreeStageSmoothAtlas.Incoming.ieFamily T v) x
```

Here `x : ThreeStageSmoothAtlas.Incoming.ieSet T v`, and the charted-space instance is exactly `ThreeStageSmoothAtlas.lChartedSpace (ThreeStageSmoothAtlas.Incoming.ieFamily T v)`. The theorem does not need `NoTerminalVertices T`; it applies to every point of this actual native footprint. With the usual original consumer instances, the direct call is:

```lean
letI := ThreeStageSmoothAtlas.lChartedSpace
  (ThreeStageSmoothAtlas.Incoming.ieFamily T (T.children 1 w).1)
letI := ThreeStageSmoothAtlas.lIsManifold
  (ThreeStageSmoothAtlas.Incoming.ieFamily T (T.children 1 w).1)
-- At the existing consumer's goal JFour.IsInteriorPoint x:
exact ThreeStageSmoothAtlas.lIsInteriorPoint
  (ThreeStageSmoothAtlas.Incoming.ieFamily T (T.children 1 w).1) x
```

This is a suggested direct use of an existing compiled theorem, not a newly compiled module in this scope. Root owns its actual consumer compilation.

## Exact existing evidence

- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_three_stage_smooth_atlas/source/LocalAtlas.lean:172–184`: `ThreeStageSmoothAtlas.lIsInteriorPoint` has the exact conclusion `@ModelWithCorners.IsInteriorPoint ... (𝓡∂ 4) ... (lChartedSpace h) x`. It proves strict positivity of the actual chart's first coordinate via `InteriorHalfSpace.convertChart_normal_pos`, and then membership in the interior of the half-space model range. No desired interior hypothesis is used. The positive chart coordinate is a proved property of the native atlas.
- `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/actual_explicit_incoming_seam_atlas/source/IncomingAtlas.lean:585`: `ThreeStageSmoothAtlas.Incoming.ieFamily` is the actual local chart family. At lines 754–756, `ActualSameSeamMeridianNextSpec.explicitIncomingAtlas_holds` already uses `lIsInteriorPoint (ieFamily T v)` for every point of this same `ieSet`, with the same `lChartedSpace` and `lIsManifold`.
- `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_truncated_third_core_incidence/source/TruncatedC3Incidence.lean:135–148`: the literal `truncC3Map T w` has codomain `ieSet T (T.children 1 w).1`; its child branch is the actual `blockIn T 2 w (FiniteKinkCore.coreDisk ...)`, and its track branch is the actual `ActualThirdCoreTrack.thirdCoreTrack`. `truncC3Map_inl` and `truncC3Map_inr` record those pointwise formulas. The input includes the entire child closed disk and the entire original cylinder with `0 ≤ t ≤ t₁ = 1/4`. No sign restriction occurs. Its actual membership proofs already cover the child boundary and the time-zero seam. Thus direct specialization covers both signs, all child points and all closed-cylinder endpoints, with no plane-image replacement or image-cover inference.
- `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_c3_transverse_assembly/source/OriginalDiskSourceMain.lean:15–32`: `ActualOriginalC3TransverseAssembly.originalDiskSourceTarget_holds` produces `f : OriginalExpandedDisk T w → ieSet T (T.children 1 w).1`, with continuity, exact pointwise `f (originalDiskGluing T w y) = truncC3Map T w y`, and `range f = range (truncC3Map T w)`, together with the original quotient/fiber data. After obtaining this same witness, apply `lIsInteriorPoint (ieFamily ...) (f x)` directly. No change to f, gluing, range, incidence or a retained germ is necessary.

There is no native ambient-boundary obstruction here: the stronger existing theorem rules it out throughout the actual target footprint. This says nothing new about smoothness or immersion of the original C3 map. Root's foldback may keep exact range and take the interior proof directly at its output value.

## Bounded provenance check

Only the four source files above were checked against their last source-changing commit. Each working file equals the committed bytes. No library compilation or full-library census/hash was performed.

| Source | Last source-changing commit | SHA-256 |
|---|---|---|
| LocalAtlas.lean | `f5b2c1cb2bf505e74cbdc6a37f8e05fefff5227b` | `2423abbba899cd16194a9f9e8354a8904d56d6410e7a6c328d98ef22daad18df` |
| IncomingAtlas.lean | `9aefa02ef9cb4a3878b9bba74be6125f9ce3b9ad` | `b26722f2b51155acfd5cb206d03b1ee4ecfb890eb9cb27fd5929efc56e260124` |
| TruncatedC3Incidence.lean | `5f3988c1a3d505b08cb5d6fc71b1b85aafbce458` | `3016d152418dcc41f8704679df46661e81535f5cbcf819d4d38cfca72d1ddbdd` |
| OriginalDiskSourceMain.lean | `388a16cf36bf2d5f59923f12bdae547b8a964e21` | `99bcfd3cd6e7ce5c30e5b5f9ce432b1e3b4ee654f66ca23958f5cf518d0eeccb` |

No new formal proof, std3 gate, independent semantic review or human acceptance is claimed by this evidence note.
