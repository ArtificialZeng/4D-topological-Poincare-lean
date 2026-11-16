**Continuation 7 is a partial delivery.** All three common-chart case inhabitants remain open. The completed work proves localisation, the indexed certified-atlas construction, arbitrary literal normal-pair compatibility, outside endpoint reduction, and compatibility between parent phase charts. The final module retains the same four explicit hypotheses as the accepted conditional terminal. The requested single-input theorem remains pending.

The lead's route was checked against the frozen definitions before coding and recorded in PLAN.md. `HasCommonBoundaryChart` quantifies block charts `SBase.Chart sign`. The block atlas to use is `CertifiedRawAtlas.raw`. `baseOfA1Certified` consists of transported Stage charts. The field `CertifiedRawAtlas.raw.compat i j` proves compatibility for two indexed charts in that raw atlas. Its `literal` field classifies selected charts. The frozen case input `e` is quantified by `A1Shape`, without a selected-atlas index. Applying `raw.compat` to that input therefore needs an index identification or a proved literal-chart comparison. These are application requirements of that field. This finding establishes neither a false case nor a logical insufficiency theorem.

`Compat` is a condition on the full source overlap. `SBA5R4CommonLocality.compat_iff_neighborhood_restriction` proves that it holds exactly when, near every actual overlap point, a source restriction of the first chart is compatible with the second. The proof uses closure of the smooth groupoid under restrictions and its locality. Both left and right restriction lemmas are proved. Composition through a common chart is used with an explicit source-containment condition.

`common_boundary_iff_neighborhood` identifies the frozen `HasCommonBoundaryChart P τ e x`, assuming `x` is in the parent chart source, with an open neighbourhood `U` of `x` such that `Compat ((rawParentChart P τ).restr U) e`. A witness in one direction is the restricted parent chart. The reverse direction restricts the parent chart to the supplied common chart's source. Thus the global nature of `Compat` has a proved localisation bridge.

`SBA5R4CertifiedCommon` formalizes the proposed atlas step with explicit indices. `selected_chart_compat` uses `A.raw.compat i j`. `selected_common_chart` uses a restricted selected chart through `x`, a supplied parent compatibility proof for that restriction, and raw atlas compatibility to its second selected chart. `selected_common_chart_of_eq` accepts an explicit equality identifying `e` with that second index. `literal_normal_pair_compat` proves compatibility between arbitrary literal normal charts using `normalOutsideCoordinates`, without a selected-index premise.

The requested case modules have the following disposition.

| Module | Proved result | Pending result |
|---|---|---|
| `SBA5R4CommonLocal` | Exact iff between the frozen local case and compatible parent restrictions near its points | Construction of those restriction transitions from the local plumbing model |
| `SBA5R4CommonOutside` | Exact localisation iff, outside-coordinate sufficient criterion, and endpoint reduction to the cone case | Construction of the restricted parent OutsideCoordinates and the required comparisons for arbitrary A1 shapes |
| `SBA5R4CommonCone` | Exact localisation iff and full-port-coordinate sufficient criterion | Construction of the restricted parent FullPortCoordinates and comparison with arbitrary A1 shapes |

`common_from_outside_coordinates` and `common_from_port_coordinates` take their coordinate records as hypotheses. Their parent coordinate records have yet to be constructed from the pinned formulas and inverse models. The existing local/outside/cone neighbourhood inverse theorems remain analytic inputs for this step. This turn supplies the groupoid localisation and parameter-window control needed to apply them.

`boundaryOutsideCaseTargetR4_of_interior_and_cone` proves the full frozen outside case from the strict outside common-chart case and the frozen cone case. At phase `1/2`, the point belongs to the right cone with zero signed phase. At phase `1`, floor normalization and periodicity identify its image with phase zero in the left cone. This removes the two outside endpoints from the strict-interior construction, conditional on the cone case.

`SBA5R4PhaseChartCompat` proves `rawParentChart_phase_compat` for every pair of parent phase windows. On a nonempty overlap, `P.inj` identifies an integer phase difference. The two windows have width `1/2`, which makes that integer unique across the overlap. Both coordinate transitions are explicit smooth affine integer translations. `common_boundary_change_phase` restricts a common chart to its original parent chart source and transfers it to the requested phase window. `common_boundary_from_centered_phase` therefore permits the analytic construction to use the chart centered at the model point, even when the original frozen case asks about another window.

The case constants `boundaryLocalCaseTargetR4_holds`, `boundaryOutsideCaseTargetR4_holds`, and `boundaryConeCaseTargetR4_holds` remain absent from the compiled environment. No counterexample has been established. The outstanding work is the actual restricted coordinate-record construction and its A1-shape diagram identities, including the local/cone endpoint agreements. The source membership and locality findings guide that construction and do not replace it.

`SBA5R4Final` compiles the explicitly conditional theorem `Poincare4D.SBA5.R4.smoothStage_of_A2certified_of_common_cases`, concluding `smoothStageTarget`. It invokes the accepted conditional terminal and retains exactly

1. `Poincare4D.ParentCollarLead.pcollA2CertifiedTargetR2`
2. `Poincare4D.SBA5.R4.BoundaryLocalCaseTargetR4`
3. `Poincare4D.SBA5.R4.BoundaryOutsideCaseTargetR4`
4. `Poincare4D.SBA5.R4.BoundaryConeCaseTargetR4`

This final module supplies no additional case discharge. The requested `smoothStage_of_A2certified : pcollA2CertifiedTargetR2 → smoothStageTarget` remains pending.

All new official receipts are listed below.

| Module | Receipt | Exit code |
|---|---|---|
| `SBA5R4CommonLocality` | `build/SBA5R4CommonLocality-001.json` | 0 |
| `SBA5R4CertifiedCommon` | `build/SBA5R4CertifiedCommon-001.json` | 0 |
| `SBA5R4CommonLocal` | `build/SBA5R4CommonLocal-001.json` | 0 |
| `SBA5R4CommonOutside` | `build/SBA5R4CommonOutside-001.json` | 0 |
| `SBA5R4CommonCone` | `build/SBA5R4CommonCone-001.json` | 0 |
| `SBA5R4PhaseChartCompat` | `build/SBA5R4PhaseChartCompat-001.json` | 0 |
| `SBA5R4Final` | `build/SBA5R4Final-001.json` | 0 |
| `SBA5AuditR4c` | `build/SBA5AuditR4c-001.json` | 0 |

Each official build followed a byte-identical successful probe. There were zero new official failures. `VERIFICATION_R4c.json` checks that the successful probe log was completed before the official build started. The maximum source length is 136 lines. Maximum official elapsed time was 19.459 seconds and maximum sampled official RSS was 4,819,264 KiB.

`SBA5AuditR4c` cumulatively checks 489 owned constants, including 350 theorem declarations. The full closure contains 83,652 constants and the new-root closure contains 83,035. Both use exactly `propext`, `Quot.sound`, `Classical.choice`. Unknown constants throw. The walk follows types, opaque bodies, inductive constructors and recursor right-hand sides. Disallowed owned declarations, unsafe/partial closure declarations and nonstandard axioms cause errors. Exact-type checks verify the localisation iff, phase compatibility, explicit selected-index compatibility and the four-hypothesis final theorem. The excluded module import guard passes, and the audit rejects unexpected inhabitants of the three case Props or requested unconditional theorem declarations.

Seventeen freeze manifests verify, including `BOUNDARY_CASE_FREEZE_R4b.sha256` and all earlier manifests. The excluded `SBA5R4ParentCompat` source and its three failed historical receipts are preserved. Its object remains absent. `SOURCE_R4c_FREEZE.sha256` freezes the eight new proof sources. `INPUTS_R4c.json` and its freeze record fourteen supplier source/object pairs. `VERIFICATION_R4c.json` records the receipt, source, snapshot, object, log and probe evidence. `REPORT_R4b_ACCEPTED_20261114.md` and `HANDOFF_R4c_CHECKPOINT_HISTORY.md` preserve the accepted report and per-module checkpoints.

All writes stayed within the allocated scope, and Lean ran through the prepared 4.35.0 probe and official wrappers. The original `poincare_4d_topological` remains incomplete.

Continuation 9 work in progress: CompatShapes-001 officially passes all fifteen model/shape comparisons. LiteralOutside-001, ParentOutsideFace-001, ModelNeighborhood-001, CaseOutside-001 and OutsideDecode-001 all officially exit 0 after successful probes. CaseOutside is currently a conditional strict-record producer plus cone endpoint reduction. No boundary case target or single-input terminal has yet been claimed. Actual outside record construction is in probe.

OutsideRecord probe 167 exits 0. It constructs an actual OutsideCoordinates record on a restricted parent source from the local smooth outside inverse data, phase interval and angle window. All record fields are proved, including physical representative injectivity and both smoothness directions. OutsideDecode-001 official exit 0.

OutsideRecord-001 official exit 0. OutsideStrict probe 169 exits 0 and discharges the strict-phase record producer entirely, using the proved pcollA3OutsideTarget_holds. Thus boundaryOutsideCaseTargetR4_of_cone needs only the cone case; no outside coordinate hypothesis remains. The two endpoints use the accepted cone reduction.

OutsideStrict-001 official exit 0. ConePinning probe 171 exits 0: the parent cone physical formula extends to a FullPortRep on a whole ambient neighbourhood, including phase zero, by the pinned outside formula and periodicity. This fixes the strict-phase limitation of the accepted cone-neighbourhood lemma. The remaining cone issue is constructing the smooth FullPortCoordinates inverse record.

ConePinning-001 official exit 0. PortModelPoint probe 174 exits 0. A FullPortCoordinates record at a boundary point of cReg now supplies a common chart for every A1Shape: choose a port chart inside the port radius, and a normal chart outside it. Both memberships and all global compatibility restrictions are proved.

PortModelPoint-001 official exit 0. CaseCone probe 175 exits 0: the frozen cone case follows from a restricted centered FullPortCoordinates record alone. The proof derives the normal boundary radius from P.boundary and cdisk_interior_iff, then uses the new model-to-shape results. It does not prove existence of that smooth record.

CaseCone-001 official exit 0. CaseLocal probe 179 exits 0: localParentCoordinates are smooth; their inverse data are supplied by the proved corner target; their literal plumbing formula and chart value are exact whenever the displayed model point belongs to the plumbingDomain. The neighbourhood/domain and phase-endpoint assembly remain open, so boundaryLocalCaseTargetR4_holds is not claimed.

CaseLocal-001 official exit 0. Close probe 180 exits 0. The terminal smoothStage_of_A2certified_of_local_and_cone has exactly three hypotheses: certified A2, the frozen local case, and the frozen cone case. The full outside case is derived from the cone case. The requested single-input theorem is not proved.

Close-001 official exit 0. AuditR4e probe 182 exits 0: 572 owned declarations, 428 theorems, 83,756 constants in the cumulative closure; only propext, Quot.sound, Classical.choice. The new-root walk also rejects old weak-base/residual dependencies and the excluded ParentCompat module. All 19 freeze manifests pass. The official audit follows the identical successful probe.

AuditR4e-001 officially exits 0. SBA5VerifyR4e.py passes all 24 receipt, object, log, source and preceding-probe checks; 19 freeze manifests have no mismatches. Cumulative audit: 572 owned declarations, 428 theorems, 83,756 constants; std3 only.
