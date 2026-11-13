# LEAD-CX-SMOOTH-RIM handoff

Lead: Claude. Scope: lead_smooth_stage_rim. Original `poincare_4d_topological` INCOMPLETE.

## Item 1 — S3 COMPLETE (author build, not independent acceptance)

`source/SSRimCharts.lean` defines `Poincare4D.SSRimCharts.rimChart C τ θ`
as an actual `OpenPartialHomeomorph (Stage T m) H4`.
Exact contracts: `rimChart_source`, `rimChart_target`, `rimChart_apply_val`,
`rimChart_symm_apply`, `rimChart_inverse_continuous`.
Source, open target, inverse formula and continuity at the sector vertex are proved.
`rimSrc_covers_rim` selects phase `q.1.re` and angle `q.2.arg` for every model point
with normal radius delta. The depth bound and angular slit are included in the source.
The proof uses the accepted S1 sector homeomorphism identities and `C.emb`.
`sector_iff` and `rotateNormal_sector` prove the Cartesian sector correspondence.

Official command: `python3 environment/build.py SSRimCharts`.
Receipt: `build/SSRimCharts-001.json`, exit 0, 240 s / 8 GiB watchdog respected.
Probe accounting for S3: 8 failed probes (including the API probe),
4 successful development probes; no failed official builds.

## Item 2 — S4 COMPLETE (author build)

`source/SSRimCompat.lean`: `rim_compat C τ θ υ φ` proves rim–rim compatibility
for arbitrary phase and angular windows, including sector-vertex points.
`crossing_rim_compat C τ υ θ` proves crossing–rim compatibility.
`crossing_rim_branches` certifies that the overlap avoids both power singularities;
normal and polar derivative lemmas are proved explicitly.
Official final command: `python3 environment/build.py SSRimCompat`.
Receipt `build/SSRimCompat-002.json`, exit 0 (001 also exit 0, earlier rim–rim-only version).
Six failed S4 probes, four successful S4 probes; no failed official builds.

## Item 3 — S5 COMPLETE (author build)

`source/SSRimBase.lean` proves crossing/rim compatibility with every parent and
child piece chart (`crossing_parent_compat`, `crossing_child_compat`,
`rim_parent_compat`, `rim_child_compat`). `rim_base` proves compatibility of each rim
chart with B; `rim_canon_compat` proves compatibility with every canonical chart.
`crossing_canon_compat` proves the last child-canonical comparison, axis included.
`child_radius_bound` and `crossing_phase_bound` discharge the exact hypotheses of
`ThreeStageSmoothAtlas.childInvJ_childCoord` and `childCoord_mem_domJ`.
`crossing_canon_coord` derives the coordinate identity from `C.child_interior`;
nonpositive depth is excluded by the block-interior separation theorem.
Official final command: `python3 environment/build.py SSRimBase`.
Receipt `build/SSRimBase-002.json`, exit 0 (001 also exit 0, earlier partial version).
Five failed S5 probes, three successful S5 probes; no failed official builds.

## Item 4 — M COMPLETE (author build)

`source/SSRimRounding.lean` proves the literal frozen type:
`Poincare4D.SSRimRounding.singleSeamRoundingTarget_holds :
 Poincare4D.SmoothStageLead.singleSeamRoundingTarget`.
`roundedSeam C` has no additional hypothesis beyond the frozen `SeamCollar B s`.
`rim_height` proves the two boundary-ray/zero-height equivalence, including the vertex;
`rim_reads` gives the physical-boundary readout through `C.boundary`.
Every input of `SSLeafFields.roundedSeam_of_charts` is discharged.
Official: `python3 environment/build.py SSRimRounding`, `build/SSRimRounding-001.json`, exit 0.
One failed and one successful rounding probe; no failed official builds.

## Item 5 — Throwing audit COMPLETE

Official `python3 environment/build.py SSRimAudit`:
`build/SSRimAudit-002.json`, exit 0 (001 also exit 0, before the direct stored-type check).
Log markers: `FROZEN_TARGET_EXACT_TYPE_PASS`, `CLOSURE_PASS constants=81910`,
`EXACT_TYPES_SAFE_STD3_PASS Lean 4.35.0`.
Owned counts: Charts 81, Compat 41, Base 75, Rounding 21, audit contracts 9.
The full closure is safe/nonpartial and uses only `propext`, `Classical.choice`, `Quot.sound`.
Unknown constants and any other axiom throw; the bounded walk must finish.
No failed audit probes or official builds. Final source/snapshot/log/object hashes
match all five final receipts. All eight official attempts exited 0.

## Final disposition

S3, S4, S5, and the literal frozen M target are PROVED in the delivered source and
pass the author verification gate. No chart hypothesis remains for M.
See `REPORT.md` for the proof boundaries and receipt table. No independent acceptance
or integration action was taken; those remain with Claude.

Original `poincare_4d_topological` remains INCOMPLETE. The broader stage-base/collar
existence and global project targets are not proved by this scope.
No frozen file, environment file, Git state, network or other scope was modified.
