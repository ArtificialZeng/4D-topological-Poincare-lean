# LEAD-CX-ROW3-R2 report

Claude leads this exact scope under the leadership record dated 2026-11-10. All new source and evidence are in this scope. The original `poincare_4d_topological` theorem remains incomplete.

## Item 1 completed

`R3v2Transfer` proves these exact frozen revision-2 types in `Poincare4D.Thm51Rows34.R2`.

- `r2_secondMeridianNullTarget_holds : secondMeridianNullTarget`
- `r2_lowSpinePi1Target_holds : lowSpinePi1Target`
- `r2_torusOffTarget_holds : torusOffTarget`
- `r2_row3OutputTarget_holds : row3OutputTarget`

`r2_spines_eq T m` proves the entire spine-record equality by `rfl`. The first, third and fourth transfers rewrite this equality. The fundamental-group transfer elaborates directly by definitional equality, preserving its dependent base-point and inclusion-map types. Its only tree premise is the frozen `LowNonterminal T 2` premise. The avoidance target retains its original unrestricted tree quantifier.

## Item 2 blocked with compiled partial results

`PLAN.md` was written before geometry construction and records the candidate disk-plus-cylinder parametrization and the A5 crossing route.

`R3v2GeometryTopology` supplies the exact complement-valued prescribed torus, proves that any `Row3Geometry.torus` equals this map, proves compactness of the undeleted third-core-plus-cylinder support, and proves that `extendedCoreSet T a` is closed as a subset of `Complement T`.

`R3v2GeometryCharts` constructs oriented root-handle product charts. Their regular locus is exactly the strict product interior of the two closed complex disks. The transition functions are locally the identity and have positive determinant.

`r2_torusTransverseOnceTarget_holds` remains unproved. The first missing data are `Row3Geometry.core`, `core_image` and `core_proper`. A compatible full-regular immersion of those actual surfaces into the supplied ambient atlas remains required. The actual cap/block maps use `ArbitraryFinite.finitePair`, which supplies a topological marked homeomorphism. Its derivative behavior in the product root coordinates has not been established. No proof currently establishes `core_immersion`, `core_regular`, `core_based`, `torus_immersion`, `torus_regular`, `single` or `other_core`.

The located `ThreeStageMeridian.coreCircle_face` gives the torus angles forced by generator incidence. The required uniqueness of both surface parameters and nonzero four-dimensional determinant remain open. No frozen field was proved inconsistent. There is consequently no compiled geometric obstruction theorem. Closedness of the exact core carrier supplies one necessary topological property for properness. Construction of the proper plane parametrization remains open.

## Item 3 completed for supplied modules

`R3v2Audit` checks the four frozen types explicitly. It inventories all declarations in the three supplied proof modules, including generated declarations, and checks the current audit environment for newly introduced declarations. That current count is zero.

All 35 owned constants pass the safety gate. The explicit constant-closure walk visits 83,286 constants. Unknown constants, unsafe/partial constants and nonstandard axioms cause an exception. The exact axiom set is `propext`, `Classical.choice`, `Quot.sound`. Owned declarations are also checked for compiler replacement annotations.

| Target root | Closure constants |
| --- | --- |
| `r2_secondMeridianNullTarget_holds` | 82,356 |
| `r2_lowSpinePi1Target_holds` | 83,119 |
| `r2_torusOffTarget_holds` | 81,526 |
| `r2_row3OutputTarget_holds` | 82,452 |

## Official evidence

All four official first builds exited 0 with no watchdog kill. Each receipt binds the current source, its archived source snapshot, compiler command, environment and produced object by SHA-256. The prepared supplier objects were reused. Dependency libraries were not rebuilt during this run. Evidence is author verification and awaits independent review.

| Receipt | Exit | Peak RSS in KiB | Source SHA-256 |
| --- | --- | --- | --- |
| `R3v2Transfer-001` | 0 | 3933584 | `5849bff3ce2a0f4ed1ce96e5081342962da86267a35cf16328e198d70528ea89` |
| `R3v2GeometryTopology-001` | 0 | 4093856 | `922762a744fbef7d0c04c1c228912c48a50a0cd0c472c9265bd093c561a32ba8` |
| `R3v2GeometryCharts-001` | 0 | 4087376 | `485335248d1b7f2b1f7043906ac807d1830acc6a475f91537697c035c2894a76` |
| `R3v2Audit-001` | 0 | 4812896 | `685ea12b3ce9c3d91a755d37bdd336d0bfce6048773bab13626bee1ea92b3b95` |

Official commands were `python3 environment/build.py R3v2Transfer`, `python3 environment/build.py R3v2GeometryTopology`, `python3 environment/build.py R3v2GeometryCharts` and `python3 environment/build.py R3v2Audit`. The prepared compiler is Lean 4.35.0 with the original 240-second, 8-GiB and 8,000,000-heartbeat bounds.

## Preserved probe history and operational deviation

Probe 002 failed on dependent rewriting and 003 passed the transfer. Probe 004 was a failed API inspection. Probe 005 failed on overextended subtype equality and a redundant proof tactic, and 006 passed topology. Probe 007 failed on the eventual-equality derivative API, and 008 passed charts. Probe 009's experimental closure-wide compiler-replacement check rejected the imported core constructor `Lean.Name.num`. The final gate applies the replacement-annotation prohibition to every owned declaration and checks closure safety and the standard-three axiom set. Probes 010 and 011 passed, with 011 additionally checking the audit's current declarations. No module reached either strike threshold.

Early batched read-only inspections exceeded the 8-KB aggregate tool-output cap. Later reads and compiler outputs were bounded. All writes remained inside the assigned scope. No network, sub-agent, state-changing Git, installation or environment/configuration edit was performed.

The geometric target is handed back at the constructive boundary above. The original topological Poincare theorem remains incomplete.
