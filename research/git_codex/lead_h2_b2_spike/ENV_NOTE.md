# B2S item 0 — dangling dependency traced (no repair)

Only one of the ten audited inventory theorems reaches the missing constant:
`Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`.
Probe 007-B2STrace used breadth-first constant traversal (types, opaque values,
constructors, recursor rules), giving this shortest chain, eight edges:

1. `Poincare4D.ActualRelativeCancellationAssemblyProof.relativeCancellationAssemblyTarget_holds`
2. `Poincare4D.ActualPairReplacementRelativeProof.pairRelativeTarget_holds`
3. `Poincare4D.ActualPairExteriorReplacementProof.pairReplacementTarget_holds`
4. `Poincare4D.ActualPairExteriorOpenProof.pairExteriorOpenTarget_holds`
5. `Poincare4D.ActualPairBoxChartProof.pairBoxChartTarget_holds`
6. `Poincare4D.ActualPairLowerBlockProof.pairLowerBlockTarget_holds`
7. `Poincare4D.ActualPairLowerBlockReplay.whole3RetainedTarget_holds`
8. `Poincare4D.ActualTopologicalPairRebaseProof.moved_kappa_package`
9. `Poincare4D.ActualMarkedTubeRadiusTransport.radialTransportLaws`

The other nine inventory roots do not reach that name (their complete traversal
counts are in probe 007's log). This is a finding about this missing name only,
not a new all-axiom/safety audit of those roots.

On the frozen LEAN_PATH, `union_r2/RebasePackage.olean` resolves to
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_topological_pair_rebase/objects/RebasePackage.olean`;
`strings` finds `radialTransportLaws` there. `union_r2/Radius.olean` likewise
mentions it and resolves to the marked-tube-radius-transport scope's object.
Exact output: B2S-dangling-object-strings.txt.

A defining module EXISTS:
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_marked_tube_radius_transport/source/RadiusTarget.lean:63`
defines it; its `objects/RadiusTarget.olean` also exists. Searches of the requested
two roots are recorded in B2S-dangling-source-search.txt; a targeted `grep -rl`
confirmed the defining source. No installation or rebuild is needed to locate it.

The collision is observable without repair: the frozen path resolves
`RadiusTarget.olean` instead to
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/actual_c3_corner_radius_homeomorph/objects/RadiusTarget.olean`.
`strings` of that object does NOT contain `radialTransportLaws`. The marked-tube
`Radius.lean` starts with `import RadiusTarget`. This identifies a module-name
collision consistent with the missing environment constant; the lead owns repair.

No new B2S theorem will use the affected cancellation-assembly declaration or
its downstream consumers. New statement/proof imports will omit that module.
No environment, dependency source or object was changed. Item 0 is complete.

## Continuation-2 GP import availability

Probe 047-B2SGPAvailability exits 1 at `import GPLRegular`: the module is absent
from the frozen LEAN_PATH. The same path inventory has no GPLSupported object.
Their author scope is `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_row4_general_position/`.
No path was appended and no object was copied or dependency rebuilt. This prevents
direct reuse of the requested chart-level GP modules in this packet until the
lead changes the environment. It is separate from the RadiusTarget collision.
Even after availability is repaired, B2S5Disk's relative generic immersion,
avoidance and unequal-radius-double-point construction still need proofs.
