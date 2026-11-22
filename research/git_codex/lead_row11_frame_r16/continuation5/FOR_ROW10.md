# Field to carry through the canonical H4 return

Fix the actual `Pk : PackageR4 B Q`, the returned data `Ho : R10F.H4R4.H4Output Pk.toR3`, and the measured boundary comparison `M : H4BoundaryPhaseReads Pk Ho` on the prescribed two-sheet Whitney rays. Keep `M` fixed when supplying the field.

```lean
whitneyFraming : H4WhitneyFramingLeaf Pk Ho M
```

The body of this field is

```lean
(∀ i j, (M.b i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0) ∧
(∀ i j, (M.x i j).defect (FiniteKinkPorts.outerRadius_pos _) = 0)
```

At each B-minus or X return, the defect is `gaugeWinding hr K.outerGauge - gaugeWinding hr K.seamGauge`. The outer angle uses `2*z` when the returned seam uses `z`. The seam sample is the positive normal sample of the actual native target frame, as proved by `returned_seam_probe_native`. The two measurements use the same annular normal chart. The measured boundary comparison `M` is still an input. It must come from the fixed pair and its shadow before proving the field.

The accepted `R10FH4Port` includes return data, production, tower-source coverage, and coverage of the additional collars and X shadows. `TowerTube.frame_eq` preserves the attaching normal frame, and `ReturnedHandle.exact_return_frame` preserves it on the compact returned handle. The definition of `SheetAttachment` specifies a normal-zero root, the two outer arcs, and the center of the shadow. Its docstring explicitly records the missing Whitney-framing comparison. Row 10 continuation 5 builds the R4.2 placement and meeting reductions. These fields do not supply a comparison with the normal frame dictated by the two sheets at the outer boundary. [Canonical H4 fields](/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_row10_frame_r16/source/R10FH4Port.lean:101) · [Attachment fields](/Users/zeng/Lean4D-worktrees/integration/research/git_claude/lead_h3_design/source/H3Target.lean:93)

Carry the field from the selected Whitney tower's attaching-framing construction, through the literal same-track return. At the first interface this means comparing the specified two-sheet normal section to the retained tower section on the glued annulus. Row 11 can consume the certificate as a separate record indexed by the existing H4 output. Putting the field directly into the earlier H4 record requires moving the sheet-frame comparison types to a shared predecessor to avoid an import cycle.

Freedman §10, p. 437 specifies the two-sheet boundary normal section and requires it to extend without zeros, lines 3325–3334. The integer obstruction is set to zero at Diagram 10.1, lines 3351–3354. On p. 438, lines 3357–3363 replace the smooth disk by a flat core with its normal extension. The tower-definition framing condition explicitly compares a prescribed parallel of the attaching circle, using the core together with the shadow and requiring linking number zero, lines 3372–3379. The later threading and sliding on pp. 450–451 use this earlier framing, lines 3875–3886. [Boundary section](/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt:3325) · [Integer obstruction](/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt:3351) · [Tower attaching comparison](/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt:3372) · [Same-track return](/Users/zeng/Lean4D-worktrees/integration/research/sources/freedman1982.txt:3875)
