# H1 I2 finalization, 2026-11-18

Author base `a23875da214d70e37d8f19504d0d8628b859851e`. The frozen
`DisjointPaths U` declaration in `source/H1I2R3DisjointPaths.lean` is
discharged by the exact source from probe 124. The full Freedman theorem
remains incomplete.

All names below are in `Poincare4D.H1.Handle.H1I2`, with the same implicit
`P`, topology, Hausdorff, charted and smooth manifold instances, and open
`U` as the source.

```lean
disjointSmoothSideReplacement_holds : DisjointSmoothSideReplacement U
disjointPaths_holds : DisjointPaths U
netInjectiveRouting_holds (R : OriginalRealization U) : NetInjectiveRouting R
i2GeometryW_of_arc (R : OriginalRealization U) : ArcSiteLeaf U → i2GeometryW R
```

The original consumer in `source/H1I2R3Routing.lean:68` has type

```lean
i2GeometryW_of_arc_disjointPaths (R : OriginalRealization U) :
  ArcSiteLeaf U → DisjointPaths U → i2GeometryW R
```

The final proof term is `i2GeometryW_of_arc_disjointPaths R hArc disjointPaths_holds`.
The network consumer `networkLeaf_holds' R disjointPaths_holds` supplies
`NetworkLeaf R`. The routing theorem uses `netInjectiveRouting_of_disjointPaths`.
The I2 result retains the separately owned `ArcSiteLeaf U` premise.

The finite cut uses the actual compact hit set and locally constant classes
of old-side connections via `neat_hasLocalRetraction_strata`. It retains
at most one actual gap per ordered pair of local classes and discards gaps
whose endpoint images are equal. `finite_side_path_cuts` preserves the given
endpoint connection inside the prescribed `B` and physical side for each
original path, even with infinitely many crossings. The proof then uses
`hcCompactLevelCollarsTarget_holds` for strict interior feet,
`exists_finite_disjoint_regular_arcs` for smooth replacements on each side,
`ha_levelFieldTarget_holds` and `ha_flowRegularityTarget_holds` for the
native flow, and scalar Sard via `exists_close_scalar_regular_value` for
transversality. `disjoint_cuts_of_transverse_curves` excludes shared gap
endpoints via the derivative test at a local maximum. This closes the
closed-image disjointness clause as well as the finite cut.

## Official evidence

- `build/H1I2Nov18Main-001.json` and `build/H1I2Nov18Main-001.log` record exit 0.
  The complete main source and archived probe 124 and official snapshot
  share SHA-256 `36a1b236860abcf44ce5f6533a38728b571aa9cdde7e2bcdcd693ccceb590b20`.
  The output object SHA-256 is
  `ea4cc8a6942cdad8d1163ca40ab732ac28a385b35afb96cfda7353462d9cd587`.
  The sole warning recommends `let` in place of `letI` at line 21.
- The sandbox blocks `ps`, so the wrapper receipt's RSS field is zero.
  The independent native child RSS guard recorded 4,413,161,472 bytes across
  71 samples in `build/H1I2Nov18FinalizeMain.console.log`. The configured
  240 s wrapper watchdog, 8M heartbeats, and 8 GiB external RSS guard stayed
  within bounds.
- Identical-source probe 125 passed before official `build/H1I2Nov18FinalizeAudit-001.json`
  recorded exit 0 (136.0 s). The audit's source SHA-256 is
  `71584956817134716906187975b49c133c45e3ec6f6a3a99468a7810203effaa` and its object SHA-256 is
  `d779eb753942ba969415b55c3a51c9d698a5ecd16e605b07fbb439a532b9178a`. The native RSS guard recorded 5,037,211,648 bytes in
  1,337 samples. Neither new build had a guard hit or a compiler error.
- `build/H1I2Nov18FinalizeAudit-001.log` records checks of all four exact theorem
  types, the original consumer's exact type and its appearance with
  `disjointPaths_holds` in the final I2 proof body. The audit inspected 50
  owned declarations across 13 proof modules and 61,915 constants in their
  transitive closure. Ownership and closure checks passed. The complete axiom
  set was `propext`, `Classical.choice` and `Quot.sound`, also printed for
  each of the four main theorems. The audit excluded both prior audit drafts
  and the three historical failed modules from the import graph.
- All 15 official November 18 receipt chains matched the source snapshots,
  compiler logs, environment and objects. Both new official attempts are
  `-001` and followed successful probes of identical bytes. The four frozen
  source digests match `STATEMENT_FREEZE.sha256`.

All 13 preexisting official attempt records and both older audit drafts
were preserved. No prior proof or frozen statement was edited.
