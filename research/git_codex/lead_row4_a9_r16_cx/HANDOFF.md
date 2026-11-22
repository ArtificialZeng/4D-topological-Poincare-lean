# LEAD-R16-CX-A9 handoff

See [continuation 4](cont4/HANDOFF.md) for the R3.2 record and both pinned cases.

---

# LEAD-R16-CX-A9 continuation 3 handoff

Started 22:29:41 UTC. The environment under `cont3/` starts from the accepted R3 environment and adds its object directory and the earlier A9 objects. The prior handoffs follow. The binding target files and every upstream worktree were left untouched.

## Frozen R3 disposition

| Target | Disposition | Evidence and precise residue |
|---|---|---|
| T1 actual positive pinned `Row3Geometry` | REDUCED | `pinnedGeometry_from_coreWindow` fills the record from `C`, `PinnedTorusChartAgreement C`, the actual-core immersion family `I`, full regularity `hI`, and `hMeet : TransverseSingle (pinnedTorusImmersionOfAgreement C hC unaryPort) (I unaryPort)`. A common atlas and full core immersion, plus parameter-level uniqueness and its transfer to that atlas, remain open. |
| T2 `CapInteriorSmoothingTarget` | PARTIAL | `unfoldedCollarPush` and `unfoldedCollarPush_native_regular` give full native rank through the radius-7/8 cutoff and at the radius-3/4 join. `unfoldedCircleCollarPush` descends the actual track to the compact circle times the meridional interval. Gluing that track to the cap on `ρ < 3/4` and obtaining a full-regular sphere in a given `E.charts` remain open. |
| T3 `CompatibleInwardGeometryTarget` | FALSE, NON-VACUOUS | `A9X.not_compatibleInwardGeometryTarget` in `A9XNegativeA93`, official exit 0. Its counterexample is the pinned negative unary tower at its literal depth-one port. |
| T4 `ParallelCapWhitneyPairingTarget` | REDUCED | `parallelCapWhitneyPairing_iff_coefficients` gives exact equivalence with `inwardFamilyCoefficientTarget`. `inwardFamilyCompactWindows` and `inwardFamilyCommonMove` supply the finite windows and one move against the whole sigma family once the ambient `Geometry`, prepared `Problem`, and positive tolerance are provided. Preparation in the actual carrier and the group-ring coefficients of the common terminal spheres remain open. |
| Frozen R3 `a9Target` | FALSE, NON-VACUOUS | `A9X.not_r3_a9Target` in `A9XNegativeA93`, official exit 0. Any A9 output would supply the refuted compatible geometry. The accepted `a9Target_of_parts` is a vacuous implication after this refutation of its first premise. |

### T1 actual positive inputs and scope

The control tower is `SmoothStageLead.unaryTree`, with one positive kink at each level, and `Row34R3.pinnedTower_nonempty` produces its pinned input. `actualExtendedCore` pastes the exact depth-two immersed disk to the exact depth-one connecting cylinder. The cylinder coordinate tends to zero as the plane parameter escapes. Its limit lies on the deleted lower spine, giving `actualExtendedCore_proper` without changing the carrier. The full image equality is `actualExtendedCore_image`. `unaryCoreBased` gives a whisker on the actual port. `actualInwardTorusImmersion` and `actualInwardTorus_regular` verify the literal inward torus in the shared native port atlas. `pinnedCoreTorusWitness` verifies these inputs together on the positive pin.

`pinnedInwardTorus_incidence` finds an actual meeting at torus radius 3/4, cylinder time 3/4 and generator longitudinal coordinate 3/40. `positiveCoreModel_literal`, `pinnedTorusModel_literal` and `pinnedLocalJets_transverse` verify the complementary local tangent planes in native coordinates. These are NON-VACUOUS. `pinnedGeometry_from_coreWindow` is a conditional constructor. Its atlas and incidence hypotheses are open. The empty R2 geometry result has no implication for the unrestricted R3 input, and the negative refutation below concerns compatible atlases.

### T2 actual join and unrestricted cap

At `s = 1/3`, i.e. `ρ = 3/4`, `unfoldedInnerJoin_read` identifies both joins with the original boundary meridian at the actual compression phase. `unfoldedInnerJoin_has_no_open_chart` exhibits a join point with no open Euclidean chart in the containing handle. `unfoldedInnerJoin_no_relative_smoothing` therefore rules out fixing either join circle pointwise. The actual `Row3Output` on the positive pinned port is supplied by `r2_row3OutputTarget_holds`, checked in the audit. These are NON-VACUOUS. The pushed collar starts at the exact unfolded map on the whole compact meridional collar, and its terminal map lies in the strict native chart. The frozen T2 leaf uses unrestricted `Homotopic`. It permits the inward motion, so the exact-relative obstruction does not refute it. Inhabitance of its full R3 `E` input remains uncertified.

### T3 offending clauses and proposed minimal repair

At the negative longitudinal bend `ℓ = π/2` and cylinder time `t = 1/2`, the extended core lies in a strict right-port block chart of the actual stage. For `ℓ ≤ π/2`, the raw radii are `tN + (2-t)(π/2-ℓ)` and `tN`, both at angle `π/2`. For `ℓ ≥ π/2` near the bend, both radii equal `tN` and both angles equal `ℓ`. Here `N = normalRadius`. `extendedCore_window` uses compactness and the uniqueness of the cylinder parameter to rule out additional local image branches. The two real parts attain local maxima and the first imaginary part minus the second attains a local minimum. Their three independent differentials vanish on any differentiable sheet through the corner. The allowed tangent image has dimension at most one.

`normalize_to_compatible_rank` transfers differentiability and rank from the compatibility clause into these precise stage coordinates. Thus the conjunction of `core_image`, `core_immersion`, `core_regular` and `RootChartsCompatible` is impossible at this port. Removing the normal-crossings condition alone leaves the contradiction.

Keep the stage compatibility, properness, full regularity, crossing and torus-incidence clauses. Replace only `core_image` by a proper track from the checked literal parametrization to the smoothed parametrization, with the following proposed field. This asks for a new geometric producer and is not a proved repair.

```lean
core_track : ∀ a, ∃ H : C(unitInterval × Plane, Complement Q),
  IsProperMap H ∧
  (∀ z, H (0, z) = A9X.actualExtendedCore Q a z) ∧
  (∀ z, H (1, z) = core a z)
```

A compact support requirement in the plane should be justified before adding it. The bend follows the cylinder toward the deleted spine. Once the proper rounding is supplied, recheck incidence and the downstream homotopy and pairing dependencies.

### T4 and closure

The R3 family theorems are conditional on a genuine `E` and prepared data. The R2 `familyPreparationTarget` binds the earlier geometry and supplies no R3 preparation witness. No inhabitance or emptiness of unrestricted R3 `E` is claimed. The common-move conclusion uses one map homotopic to the initial sphere and restricts its incidence enumeration to each untouched core parameter space. The Whitney conversion preserves the basing and the chosen enumeration.

`cont3/build/A9XAudit3-003.json` exited 0. The throwing audit checked 306 owned declarations, 91,533 closure constants and 85,745 constants in the refutation closure. It checks concrete pinned inputs, exact types and origin modules, and rejects the old R2 emptiness and the two-sided tube as dependencies of the new refutation. The closure axioms are exactly `propext`, `Classical.choice` and `Quot.sound`. All 27 official receipts and 23 current source/object pairs passed digest verification.

---

# LEAD-R16-CX-A9 continuation 2 handoff

Started 21:19:45 UTC. The new official sources and receipts are in `cont2/source/` and `cont2/build/`. The accepted run-1 files and their environment are preserved. `NONVACUITY.md` records the frozen binders, the actual pinned producer, and the exact replacement compression contract.

## T1 — non-vacuity and disposition

- `A9X.linearPinnedTower` constructs the actual linear pinned tower using `linearTree_lowNonterminal`, the corrected calibration, the canonical spines and the accepted November 18 smooth-stage producer. `linearPinnedTower_pin` and `frozen_compression_inputs_nonempty` verify the pin, actual Row 3 output and nonempty depth-one ports. `A9XObstruction-001.json` exited 0.
- `A9X.not_a9Target`, `not_torusTransverseOnceTarget`, `not_nativeCoreTorusTarget` and `not_compatibleNativeCoreTorusTarget` are unconditional refutations in the same module. Frozen A9 is false because it asks for the empty E as an output from a concrete pinned input. B4 and B5 consumers bind E as an input and are vacuous on that slice.
- `A9X.frozen_bridge_no_ports` in `A9XRootRim-001.json` proves that any frozen bridge witness R and E already forces an empty port set, with no low-nonterminal assumption. The frozen rounded atlas, compression bridge and family-preparation/coefficient instances are vacuous for the pinned case. There is no geometric gain from proving them on that empty slice.
- `A9X.markedSphere_no_fullRegular` rules out every hypothetical full-regular Euclidean immersion into the original containing handle of a sphere homotopic relative to the full literal side. Merely dropping the frozen torus-immersion field cannot rescue the old sphere atlas.

## T2 — repaired marked compression, unconditional

`A9X.pinnedOneSidedCompressionTarget_holds` in `A9XRepair-001.json` produces the exact `MarkedOneSidedCompression` contract for the pinned case without new hypotheses. The map is literally `foldRepaired R a : C(CylinderSphere, Complement Q)` at each actual port. It retains the relative homotopy from the original sphere fixing the torus side, and the relative homotopy from the base rounding fixing the fold exterior and the old cutoff circle. `A9X.linear_markedOneSided_nonempty` in `A9XNonvacuous-001.json` instantiates the target on the same concrete pinned linear tower at a nonempty actual port, with official exit 0.

- `foldRepaired_wider_rim_read` in `A9XRimWindow` proves the literal normalized strip read for both rims on `|s| < 1/15`, crossing the former interfaces at `±1/16`. `inwardRoundingRead_rank` in `A9XRimRank` proves full normalized rank at every angular and signed depth parameter.
- `foldStageCollar_regular` in `A9XStageCollar` proves intrinsic smooth rank two in the prescribed `SmoothStage Q 2` throughout the cap collar `3/4 < ρ < 16/17`. The proof uses its actual right-port block chart.
- `rimSourceHomeomorph` and `angularRimChart` identify genuine open source coordinates for the literal meridians. `markedCompression_rim_openChart` gives the literal relative-strip read and rank in those coordinates.
- `stripBoundaryHomeomorph` identifies nonnegative inward depth in the actual strip. `residentDepthChart` gives its relative chart on the resident part of the complement. `markedCompression_resident_rim` applies this chart at an actual original marked image of the repaired sphere, with radial depth zero.
- `markedCompression_side_read` preserves the whole side in its original coordinates, and `sideModel_regular` gives the normalized rank-two read. `markedCompression_coverage` exhausts the original parameters with radius greater than 3/4 by the side, collar and rim reads.

The repaired theorem supplies the compression component. A full replacement for A9 remains open. It needs a boundary-compatible ambient or enlarged smooth ambient, compatibility at the fixed rims, the cap–interior join and regularity of the entire inner cap, actual extended-core geometry, prepared joint general position and the geometric group-ring coefficients. The accepted algebraic-to-Whitney conversion is reusable once those coefficients exist in the revised setting. The lead must choose a boundary-compatible Row 4 geometry and update the B4/B5 consumer types. No frozen file was changed.

## T3 — throwing audit and reproduction

`cont2/build/A9XAudit2-002.json` exited 0. It audits 163 owned declarations, 87,156 closure constants and 86,838 constants in the repaired producer and non-vacuity witness closure. The only axioms are `propext`, `Classical.choice` and `Quot.sound`. All 14 continuation source, environment, object and log receipt hashes match.

The continuation environment was created by the lead's tool under `cont2` with the accepted run-1 environment first. It adds the read-only B4 and November 18 supplier object paths. The throwing audit checks exact types and ownership, recursively verifies closure axioms, and rejects dependence of the repaired producer and its concrete witness on the empty Row 3 geometry, frozen A9, and the two-sided tube.

---

The run-1 handoff follows for provenance. Its statement-interface assessment was provisional. The containing-handle obstruction and concrete pin above supersede it.

# LEAD-R16-CX-A9 handoff

Started 20:13:12 UTC. Work is under `research/git_codex/lead_row4_a9_r16_cx`. No frozen file was changed. The two-sided tube remains refuted in the literal complement. The A9 statement asks for a homotopy of the original sphere and uses the containing handle, so D6 requires no change to its clauses.

## T1 — done

`LANE_STATUS.md` traces the frozen interfaces and gives the precise unresolved supplier signatures. In particular, the universal compression bridge quantifies over every existing `R,E`. The pinned A9 only needs a compatible choice of `E` for the consumer. Extending an argument for selected compatible geometry to the universal frozen bridge is a separate obligation.

## T2 — done

- `A9X.foldNativeRead_regular` and `foldWindow_native_eval`, `A9XFoldWindow-001.json`, official exit 0. The original model cap on each side of the cylinder has a rank-two literal read for `27/32 < ‖z‖ < 29/32` in a strict inward chart of the actual `Handle Q`. The two coordinates give independent angular and radial derivatives. The chart is open by invariance of domain for the literal strip embedding into the original product-of-disks handle.
- `A9X.collarWindow_native_regular` in `A9XAnnulusWindow-001.json`, official exit 0, extends the verified native rank to `3/4 < ‖z‖ < 16/17` on both caps. This includes the full closed repair support and both interpolation interfaces. The radial derivative remains nonzero off the plateau, and the phase derivative is nonzero on the plateau.
- `A9X.foldStageRead_regular` and `foldRootRead_regular`, `A9XStageWindow-001.json`, official exit 0. The normalized chart agrees with the prescribed right-port block chart up to the explicit invertible affine coordinate change. The root-chart result uses the frozen `RootChartsCompatible` premise and membership in the chart system's regular locus.
- `A9X.foldFromOriginal`, `A9XFoldHomotopy-002.json`, and `foldTrack_fixedCutoff`, `A9XFoldMarks-001.json`, official exit 0. The patch is supported in `13/16 ≤ ‖z‖ ≤ 15/16` and the additional homotopy fixes the exterior, the original cutoff circle and the entire original torus side. The composition with `row3InwardRoundedFromOriginal` fixes the original torus side, including both rims. The repair uses `δ = 1/16` for the preceding inward rim rounding.

## T3 — reduced

- `torusTransverseOnceTarget_of_native` reduces the frozen geometry target to `nativeCoreTorusTarget`. The open construction includes proper literal extended cores, their full-regular reads and basings, and full-regular torus reads with one diagonal transverse hit and off-diagonal avoidance. For A9 the corresponding premise is `compatibleNativeCoreTorusTarget`, including the consumer smooth-stage compatibility and old-core normal crossings.
- `immersionOfFiniteReads` assembles one full immersion from finitely many reads of the same terminal map. `torusCompressionBridgeTarget_of_rounding` reduces the frozen bridge to `roundedAtlasTarget` and `commonPairedPositionTarget`. The open rounded-atlas supplier still needs the rim windows and their join to the proved collar at radius 16/17, the join at radius 3/4 and the rest of the original cap, and actual full-regular atlas coverage.
- `foldFamilyCorePosition` produces one moved sphere with finite intersections against every old core from `NativeFamilyProblem`. `familyProblem_of_preparation` supplies the compact windows. The open joint support and preparation data are `familyPreparationTarget`. The remaining geometric coefficient and common basing calculation is `nativeFamilyCoefficientTarget`, which can choose the atlas orientations used for the move.
- `whitneyDualOfOutput` proves algebraic-to-Whitney conversion on exactly the original intersection records. `a9Target_of_compressionBridge` reduces A9 to the pinned compatible geometry and the frozen compression bridge. `A9X.a9Target_of_nativeFamily` combines the reductions at the exact frozen A9 type. The universal Row 3 targets and `a9Target_holds` remain open.

## Throwing audit

`A9XAudit-002.json` exited 0 at 21:16:12 UTC. It checked exact theorem types and source-module ownership, 474 owned declarations and 89,090 constants in the closure. The axiom set is exactly `propext`, `Classical.choice`, and `Quot.sound`. The audit rejects the old two-sided rounding dependencies. All 25 final source modules have matching official exit-0 receipts, including their source, environment, object and log hashes.

## Reproduction

Use the official receipts in `build/`. Shared import contention caused three initial official watchdog exits. The final environment was regenerated with the lead's `mkscope_from.py`, prepending a local index of the original first-owner object paths. The original order and fallback paths remain in place. `environment/index_search_path.py` and its bindings manifest reproduce the index without modifying an upstream object. Final receipts bind the indexed environment, local sources and compiled local objects. The bindings manifest records the original path of each indexed object root.

The lead can retain the frozen A9 statement and choose whether to prioritize proving the universal bridge or proving the compression geometry on the compatible A9 consumer alone.
