# CL-ACTUAL-PARAMETRIC-PORT-SEAM

Owner Claude-Q, isolated NEW scope `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_parametric_port_seam/`. Root continues global finite Stage ray assembly in codex-desk/actual_finite_stage_mapping_cylinder; do not edit it or other author scopes. Existing source, objects and history preserved. Your 356d37626/e09df33ed cover is received; no repeat of it.

## Exact consumer

The all-height `Poincare4D.ActualFiniteStageMappingCylinder.finiteStageMappingCylinderTarget` (root freeze1f97ff261) needs pointwise compatibility of the actual parent and child rays on each whole attaching RIM. Setwise negative-image equality does not supply this. Prove the original radial formulas below, with every angular parameter and time preserved. Root will use `complete_corrected_seam` to turn these formulas into Stage equality. Do NOT construct Stage global pasting; root owns it.

## Exact mathematical target to freeze in Lean Target/Raw

Keep original `Block`, `Cut`, `blockRay`, `globalRay`, `explicitAttachMap`, `correctedMark`, and `FiniteCorrectedOuterMark.torusBoundary` unchanged. Define only:

```lean
radialMark (t : unitInterval) (a : FiniteKinkPorts.OuterTorus c) :=
  (a.1, GlobalPlumbingRetraction.normalContraction (unitInterval.symm t) a.2)
```

This scales the ORIGINAL normal vector by t. For every parent sign `sign : Fin n → Bool`, every original `count : Fin n → ℕ`, each `k : Fin n`, all admissible `W R : Fin n → ℝ` with exactly root's hscope/hr/hRW, and every `a : OuterTorus (count k)` satisfying `a ∈ torusBoundary (count k)`, prove:

```lean
∃ b : Poincare4D.ActualGlobalPortRay.Cut sign,
  b.val.val = CoreFramedTubeBridge.explicitAttachMap sign count k a ∧
  ∀ t : unitInterval,
    Poincare4D.ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
      CoreFramedTubeBridge.explicitAttachMap sign count k (radialMark t a)
```

For every child `sign : Fin c → Bool`, every `a : OuterTorus c` on its entire torusBoundary, prove BOTH:

```lean
∃ b : ActualReembeddingContract.PositiveBoundary sign,
  b.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
  ∀ t, ActualKinkyBlockMappingCylinder.blockRay sign (b,t) =
    FiniteCorrectedOuterMark.correctedMark sign (radialMark t a)
```

and, for every admissible child W/R/hscope/hr/hRW,

```lean
∃ b : ActualGlobalPortRay.Cut sign,
  b.val.val = FiniteCorrectedOuterMark.correctedMark sign a ∧
  ∀ t, ActualGlobalPortRay.globalRay sign W R hscope hr hRW (b,t) =
    FiniteCorrectedOuterMark.correctedMark sign (radialMark t a)
```

Freeze the full quantified conjunction, with no seam-compatibility/marking equality/MC/embedding success input. Include n=0 and all signs. Subtype membership must be PRODUCED, not assumed as a geometric result. If exact namespaces differ resolve them against supplied definitions. If a formula is mathematically false, record the exact offending point/type before proposing a change; do not silently weaken it.

## Minimal sources / existing suppliers

- Root `fa183027d`/handoff`eb6e6bf0f`, actual_finite_stage_mapping_cylinder environment and GlobalPortRayGlue.globalRay_param, OriginalPortRayBoundary.portRay_inner/seamNormal, GlobalPortRelative. Sources sealed.
- Your annulusHomeomorph (f8e988d4f), exterior/negative (260f2fa89/cd6042b6a), and explicitAttachMap/torusCoordinates formulas used in356d37626.
- Root `50123c16d`: actual_kinky_block_fibered_collapse/source/FiberedCollapseMark.lean has markingTwist_contraction and collapse_correctedMark, all parameters; FiberedCollapseCore has collapse_ray. Reuse if appropriate; no need to reprove whole collapse.
- Original KinkyBlockCylinderNegative and blockRay definitions for correctedMark rim formula. Read only direct references needed by compiler.

Build from pinned official435 with owned isolated objects FIRST, followed by root's committed environment atfa183027d and needed sealed suppliers. Do not include another task's mutable draft. No broad repository census or full-library recompilation. Use existing safe build/receipt conventions, no new agents, no push/account/payment/security changes.

## Deliver

Git ACK; compile/freeze Target+Raw; actual proof; ALL-owned transitive std3/safety gate and frozen exact raw consumer; clear proof commit then handoff commit. Report full exact outputs and remaining all-height assembly. Author candidates immediately usable. Original theorem, full finite Stage MC, infiniteCasson and DET are NOT proved by this bounded packet.
