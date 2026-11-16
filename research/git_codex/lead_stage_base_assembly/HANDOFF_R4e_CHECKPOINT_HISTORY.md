**Continuation 7 handoff.** All three frozen common-chart case Props remain unproved. No counterexample has been established. This turn proves the localisation bridge, indexed-atlas common-chart construction, literal normal-pair compatibility, outside endpoint reduction and phase-chart compatibility. The final theorem remains conditional on certified A2 and the same three case Props.

The route check found two details required by the frozen types. `HasCommonBoundaryChart` uses block charts, so the relevant indexed atlas is `CertifiedRawAtlas.raw`. Its `compat` field applies to two selected indices. The case input `e` has `A1Shape`, which supplies its literal formula and GoodChart data without a selected index. An application of raw.compat therefore needs an explicit index identification or a proved comparison with that arbitrary literal chart. PLAN.md records this check. No frozen statement was edited, and no false-case conclusion follows from the route check.

The proved locality entry points in `SBA5R4CommonLocality` are

- `compat_restr_right`, `compat_restr_left` and `compat_trans_of_source_subset`
- `compat_iff_neighborhood_restriction`, the iff for global compatibility versus compatible restrictions near all overlap points
- `common_boundary_iff_neighborhood`, the iff for the frozen common-chart condition versus one compatible parent restriction near the point

`SBA5R4CertifiedCommon` gives `selected_chart_compat`, `selected_common_chart`, and `selected_common_chart_of_eq`. These require the actual selected indices and the restricted parent compatibility proof. `literal_normal_pair_compat` handles arbitrary literal normal charts directly.

`SBA5R4CommonLocal`, `SBA5R4CommonOutside`, and `SBA5R4CommonCone` prove the exact restriction-localisation iff for each frozen case. Their case inhabitants remain open. `common_from_outside_coordinates` and `common_from_port_coordinates` construct witnesses once the indicated coordinate records are supplied. Constructing the parent records and the comparison to each A1 shape remains the mathematical work.

`boundaryOutsideCaseTargetR4_of_interior_and_cone` reduces the outside case to its strict interior plus the frozen cone case. Phase `1/2` is the right cone endpoint. Phase `1` normalizes periodically to phase zero in the left cone. This endpoint reduction is compiled.

`SBA5R4PhaseChartCompat.rawParentChart_phase_compat` proves compatibility of any two parent phase charts. The source overlap has a unique integer lift difference, and the transitions are smooth affine shifts. `common_boundary_change_phase` and `common_boundary_from_centered_phase` allow the remaining construction to be centered at the model point. They handle the phase-window change using a restricted common chart.

The remaining local construction must identify the pinned plumbing model and inverse with the relevant block boundary chart coordinates. The outside construction must build the restricted parent OutsideCoordinates, with exact inverse/forward identities and smoothness, then compare to arbitrary literal shapes. The cone construction must build the corresponding FullPortCoordinates on a restricted parent source and compare it to the literal shapes. The accepted neighbourhood inverse results supply analytic ingredients. Endpoint agreements still need to be carried through these actual chart identities.

The requested constants `boundaryLocalCaseTargetR4_holds`, `boundaryOutsideCaseTargetR4_holds`, `boundaryConeCaseTargetR4_holds`, and `smoothStage_of_A2certified` remain absent from the compiled environment. The exact new conditional theorem is `Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_common_cases : smoothStageTarget`, with hypotheses

1. `Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2`
2. `Poincare4D.SBA5.R4.BoundaryLocalCaseTargetR4`
3. `Poincare4D.SBA5.R4.BoundaryOutsideCaseTargetR4`
4. `Poincare4D.SBA5.R4.BoundaryConeCaseTargetR4`

`SBA5R4Final` invokes the accepted conditional terminal. It supplies no extra case proof.

| New module | Official receipt | Exit code |
|---|---|---|
| `SBA5R4CommonLocality` | `build/SBA5R4CommonLocality-001.json` | 0 |
| `SBA5R4CertifiedCommon` | `build/SBA5R4CertifiedCommon-001.json` | 0 |
| `SBA5R4CommonLocal` | `build/SBA5R4CommonLocal-001.json` | 0 |
| `SBA5R4CommonOutside` | `build/SBA5R4CommonOutside-001.json` | 0 |
| `SBA5R4CommonCone` | `build/SBA5R4CommonCone-001.json` | 0 |
| `SBA5R4PhaseChartCompat` | `build/SBA5R4PhaseChartCompat-001.json` | 0 |
| `SBA5R4Final` | `build/SBA5R4Final-001.json` | 0 |
| `SBA5AuditR4c` | `build/SBA5AuditR4c-001.json` | 0 |

All eight official builds followed byte-identical passing probes and exited 0. Zero new official strikes occurred. Every module has at most 136 lines. The cumulative audit checks 489 owned constants and 350 theorems, with full closure 83,652 and new-root closure 83,035. Both closures use exactly the allowed three axioms. Unknown constants throw. The exact-type and excluded-module checks pass.

Seventeen freeze manifests verify. `BOUNDARY_CASE_FREEZE_R4b.sha256` and earlier frozen bytes are preserved. The excluded ParentCompat source and three historical failed receipts are preserved, and its object remains absent. `SOURCE_R4c_FREEZE.sha256`, `INPUTS_R4c.json`, `INPUTS_R4c_FREEZE.sha256` and `VERIFICATION_R4c.json` contain the new source, supplier and build evidence. `HANDOFF_R4c_CHECKPOINT_HISTORY.md` preserves this turn's per-module updates. `REPORT.md` records the complete proof scope and limitations.

The original Poincare theorem remains incomplete.

Continuation 8 checkpoint. ShapeWindows probe 138 exits 0. It proves uniqueness of outside/local representatives and compatibility/source inclusion for nested literal Formula windows. Probe 137 exposed the orientation of the accepted inverse-extension lemma, then 138 passed. ShapeNormal and ShapePlumbing construct concrete standard chart windows at a literal chart boundary point.

ShapeWindows-001 official exit 0. ShapeNormal probe 140 exits 0 after adding explicit n parameters to normalDomain. It constructs a compatible concrete standard normal chart containing any boundary point of a literal normal chart. Plumbing follows. PortRep work identifies arbitrary literal PortRep inverses with the canonical closed-port map, to support the port shape comparison.

ShapeNormal-001 official exit 0. ShapePlumbing, ShapePortRep probes 144 and ShapeOuter probe 143 exit 0. Plumbing constructs a standard compatible window at every boundary point; Outer identifies a compatible standard chart globally. PortRep proves physical representative uniqueness and the generic full-port inverse formula. Their official builds follow passing probes.

ShapePlumbing-001, ShapeOuter-001, ShapePortRep-001 officially exit 0. ShapePortCoordinates probe 146 exits 0 and constructs FullPortCoordinates for every literal port Formula chart, without requiring its center to lie on the port circle. This is an actual arbitrary-shape comparison ingredient. PortGeometry and the symmetric rim-face extension are next.

Continuation 9 checkpoint. PLAN9 records agreement with dropping index identification and the precise concrete-versus-Formula parameter distinction in the listed lemmas. CompatModel probe 149 and PortGeometry probe 151 exit 0. CompatModel handles model charts versus generic plumbing and outer Formula charts by boundary windows and canonical interior comparisons. PortGeometry provides the radial-projection standard port window. CompatPort next supplies the generic port comparisons needed by all five-case dispatches.

CompatModel-001 and ShapePortGeometry-001 official exit 0. CompatPort probe 154 and CompatRim probe 155 exit 0. Generic port Formula charts now compare with chosen port charts and chosen plumbing charts. The port/rim comparison is disjoint, and the chosen normal/rim comparison uses the accepted generic rim-face extension for eta < normalRadius. CompatShapes assembles all fifteen branches.

CompatPort-001 and CompatRim-001 official exit 0. CompatShapes probe 156 exits 0. All fifteen requested model-to-arbitrary-A1Shape branches are now proved for the concrete port, normal-outside and plumbing model charts, without index identification and with the full frozen eta bounds. Official CompatShapes build follows the passing probe. The three parent-coordinate record constructions remain the next step.

CompatShapes-001 official exit 0, all fifteen branches complete. LiteralOutside probe 158 exits 0. It extends the outside comparison to any OutsideCoordinates chart whose outside source has base norm below the outer radius, using a generic outer Formula record and a generic plumbing/outside disjointness proof. ParentOutsideFace derives the needed base bound from P.off_outer. One local reference inspection used 62 lines instead of the inherited 60-line limit; displayed output remained below 8 KB. Subsequent inspections are bounded to 60 lines.

ParentOutsideFace probe 159 and ModelNeighborhood probe 160 exit 0. The first derives the outer-face bound directly from P.off_outer; the second handles restriction and phase transfer with the source-inclusion needed for groupoid composition. Official builds follow their successful probes.

ParentOutsideFace-001 and ModelNeighborhood-001 officially exit 0. CaseOutside probe 161 exits 0: the generic OutsideCoordinates producer now correctly asks only for strict outside phases, with the accepted cone endpoint reduction. Its producer hypothesis is not discharged yet.

CaseOutside-001 official exit 0. OutsideDecode probe 162 exits 0: physical outside encoding is the parentCoord formula; the angle-window decoder recovers outsideModel and is smooth at every admitted point. The actual strict-outside coordinate record is being constructed from these identities.

OutsideRecord probe 167 exits 0. It constructs an actual OutsideCoordinates record on a restricted parent source from the local smooth outside inverse data, phase interval and angle window. All record fields are proved, including physical representative injectivity and both smoothness directions. OutsideDecode-001 official exit 0.

OutsideRecord-001 official exit 0. OutsideStrict probe 169 exits 0 and discharges the strict-phase record producer entirely, using the proved pcollA3OutsideTarget_holds. Thus boundaryOutsideCaseTargetR4_of_cone needs only the cone case; no outside coordinate hypothesis remains. The two endpoints use the accepted cone reduction.

OutsideStrict-001 official exit 0. ConePinning probe 171 exits 0: the parent cone physical formula extends to a FullPortRep on a whole ambient neighbourhood, including phase zero, by the pinned outside formula and periodicity. This fixes the strict-phase limitation of the accepted cone-neighbourhood lemma. The remaining cone issue is constructing the smooth FullPortCoordinates inverse record.

ConePinning-001 official exit 0. PortModelPoint probe 174 exits 0. A FullPortCoordinates record at a boundary point of cReg now supplies a common chart for every A1Shape: choose a port chart inside the port radius, and a normal chart outside it. Both memberships and all global compatibility restrictions are proved.

PortModelPoint-001 official exit 0. CaseCone probe 175 exits 0: the frozen cone case follows from a restricted centered FullPortCoordinates record alone. The proof derives the normal boundary radius from P.boundary and cdisk_interior_iff, then uses the new model-to-shape results. It does not prove existence of that smooth record.

CaseCone-001 official exit 0. CaseLocal probe 179 exits 0: localParentCoordinates are smooth; their inverse data are supplied by the proved corner target; their literal plumbing formula and chart value are exact whenever the displayed model point belongs to the plumbingDomain. The neighbourhood/domain and phase-endpoint assembly remain open, so boundaryLocalCaseTargetR4_holds is not claimed.

CaseLocal-001 official exit 0. Close probe 180 exits 0. The terminal smoothStage_of_A2certified_of_local_and_cone has exactly three hypotheses: certified A2, the frozen local case, and the frozen cone case. The full outside case is derived from the cone case. The requested single-input theorem is not proved.

Close-001 official exit 0. AuditR4e probe 182 exits 0: 572 owned declarations, 428 theorems, 83,756 constants in the cumulative closure; only propext, Quot.sound, Classical.choice. The new-root walk also rejects old weak-base/residual dependencies and the excluded ParentCompat module. All 19 freeze manifests pass. The official audit follows the identical successful probe.

AuditR4e-001 officially exits 0. SBA5VerifyR4e.py passes all 24 receipt, object, log, source and preceding-probe checks; 19 freeze manifests have no mismatches. Cumulative audit: 572 owned declarations, 428 theorems, 83,756 constants; std3 only.
