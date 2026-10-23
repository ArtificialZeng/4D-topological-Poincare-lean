# REPORT — CL-FINITE-STAGE-MC-ASSEMBLY-REVIEW

**Verdict: PASS_WITH_SCOPE.** No concrete defect was found in root's assembly of the full original finite Stage
relative topological MC:
- proof `a46667d9a`, handoff `4634b3ec0`;
- frozen target `finiteStageMappingCylinderTarget`, freeze `1f97ff261`.

Contract: integration `1f4454a6c`. Reviewer: Claude-Q. ACK `439d89183`. Root's scope was read only; no Lean was rebuilt
and no probe was needed.

**Disclosure.** I am an UPSTREAM SUPPLIER of this chain:
- positive injection `6898962dc`, seam reconstruction `71a2a46e9` and parametric seam `29618909f`;
- the positive block cover `356d37626`, finite atlas/off-seam `4f238add9` and corner `1c05fca8c`;
- the successor boundary `277c1cada`;
- the annular, exterior, retiming and negative port suppliers.

This is a cross-review of ROOT's assembly modules: Target, Raw, Rays, Main, `StageSpineSeam`, `StageRayAway`, and the
negative and cover modules. It is NOT an independent acceptance of the supplier chain, nor an L3 or full-theorem
certificate.

## Evidence reused (source-bound, re-hashed now)

- `StageMappingCylinderTarget.lean` sha `c26c15d4` and `StageMappingCylinderRaw.lean` sha `e1042a61` equal
  `FREEZE.json` at `1f97ff261`. The Target's last change is the freeze `81ac6b6de`.
- `StageMappingCylinderMain-001` and `AuditFiniteStageFull-001`: exit 0, env `80d1e066`. The current source and olean
  still match the receipts.
- The six reviewed sources are committed and unchanged in the worktree.
- The audit log shows 15 modules, `ALL 226`, `PRIVATE 0`, `GENERATED 49`, `UNION_CLOSURE 83029` and std3 axioms. It
  throws on owned axiom, unsafe, partial or implementedBy declarations, and on unsafe or nonstandard transitive
  dependencies.
- The environment path contains my `actual_stage_positive_injection/objects` (olean `a5c19144` = my receipt).

## Obligations

1. **Target scope. PASS.** `finiteStageMappingCylinderTarget := ∀ T N, Nonempty (StageMappingCylinderPresentation T N)`
   (Target:58), so every `LevelTree` and every `N`, `0` included.
   - `Stage` is the original `Quotient (prefixSetoid T n)` over `PrefixBlocks`.
   - `Spine` is the literal `connectingSpine`: all block cores ∪ all `stageConnector` ranges.
   - `positiveBoundary` is `closure (retainedStageBoundary \ negativeFace)` (Target:23).
   - `negativeFace` is `range stageRootMark`, the WHOLE corrected root solid torus (Target:20).
2. **No hidden premise. PASS.**
   - `finiteStageMappingCylinderTarget_holds` (Main:31) takes no hypotheses. It builds `actualStageRayData` (Main:18),
     whose 10 fields are:
     - `actualProjection`, `actualRay`, `actualRay_zero` and `actualRay_one`;
     - `stagePositiveInjectionTarget_holds` (mine), `actualRay_away` and `actualRay_cover`;
     - `ActualStageNegativeCornerProof.corner_eq` (mine), `actualProjection_edge` and `actualRay_negative_range`.
   - The conditional `finiteStageMappingCylinder_of_rays` is not used.
   - Main also consumes the frozen `exactRaw`.
   - Lean forbids import cycles, and the union closure is std3 without `sorryAx`.
3. **Homeomorphism and identities. PASS.**
   - `injective_realization` (Rays:47):
     - both times positive: `positive_injective`;
     - both times zero: the cylinder seam, then `zero`;
     - a product point against the spine: `time_zero_of_core` from `positive_away`.
   - `surjective_realization` (Rays:86): spine points are hit by originals; the rest by `positive_cover` at `t ≠ 0`.
   - `homeomorph` (Rays:97): continuous, closed (compact cylinder, Rays:93) and bijective.
   - Core identity `on_core` is `rfl`; the free-boundary identity is `one`.
   - Avoidance is genuine. `stageBlock_mem_spine_iff` (Away:60) transports block-local spine membership through ACTUAL
     quotient equality:
     - `localSpine_transport` (SpineSeam:139) with same, adjacent and far levels;
     - at a seam, `localSpine_seam` via `attach_mem_expanded_iff` and `corrected_mem_expanded_iff`, both proved from
       the original tubes, core and `negativeFace`.
   - Then `localRay_away` uses `globalRay_away` or `positiveRay_away`.
4. **Relative negative and corner clauses. PASS.**
   - `relative_negative_face`: `realization '' (product '' (edge × I) ∪ original '' coreEdge) = negativeFace`, where:
     - `edge` is the positive-boundary points in the WHOLE `negativeFace`, the rim by `corner_eq`;
     - `coreEdge` is `stageRootMark (z,0)`.
   - `actualRay_negative_range` (Negative:98) transports the original block's `blockRealization_negative_surjective`,
     `blockRay_edge` and `blockProjection_edge` through the root block. On edges the global ray equals the block ray
     (`globalRay_negative`); `edge_lift` comes from my corner and forward seam.
   - `negativeFace`, `edge` and `coreBoundary` are fixed independently in the frozen Target, so the clause is not
     tautological.
   - `corner_eq` is the frozen literal rim equality.
5. **Independence.** As disclosed above.
6. **Paper scope (p.379 / p.389, text lines 1335–1395).**
   - SUPPLIED: the p.379 topological mapping-cylinder structure of the finite original Stage onto its spine (cores and
     connecting cylinders, "C₁₋₄"), RELATIVE to the whole root attaching solid torus. This is the "mapping cylinder
     structure on T₄° which gives a collapse of T₄° to its spine" of p.389, in the TOPOLOGICAL category.
   - The level sets `ray(PositiveBoundary × {s})` for `s > 0` are therefore available as topological copies of the
     positive boundary. No reviewed module states them as a lemma.
   - STILL OPEN for 4.3 (p.389):
     - the w+1 intermediate boundary levels (∂T₄°)ₖ as used, and the embedded annular shadow Aⁱ of each attaching
       circle ∂⁺aⁱ. This needs the specific fifth-layer attaching circles in the same object and an embedded shadow,
       including its spine end, which positive-time injectivity does not give;
     - same-object piecewise smoothness and a physical smooth boundary, for the general position of arcs and annuli and
       the Addendum to Lemma 3.1;
     - the specified Kirby zero framing;
     - general position, Lemma 4.2/3.1 duals and Casson moves.
   - Root's `actual_reembedding_44_spec/REPORT.md` (`f3e47bd27`) agrees. Its additional point is that a whole-Stage SDR
     is not an input of 4.4 itself.
   - NOT claimed: 4.3, 4.4, 5.1, CH, DET/product, the original theorem.
