# Actual radial agreement on a genuine exterior open collar

Author-compiled checkpoint: three new mathematical modules, with twenty all-owned declarations (including a generated proof) audited. All use only `propext`, `Classical.choice`, `Quot.sound`; the audit rejects owned axioms, unsafe/partial declarations and implementedBy. The final mathematical compiler logs are empty. This is build and provenance evidence, not independent semantic acceptance.

The actual collar is

```text
outerMatchingCollar Dq ρ = Dq.χ '' {y | barrierRadius Dq ρ < morseNorm 5 y ∧
                                         morseNorm 5 y < outerShellRadius Dq ρ}.
```

`OuterCollarGeometry.lean` proves that this ambient set is genuinely `IsOpen`: its model domain is open and is contained in the SAME chart source, using outerShellRadius < Dq.R. `incomingOuterCollar` and `outgoingOuterCollar` are literal subtype-value preimages on `AttachingLevel Dq` and `BeltLevel Dq`, and both are relatively open. Exact original inverse-chart norm bounds are proved for every ambient collar point.

Nonvacuity is constructed from actual coordinates, rather than inferred from openness. The existing original attaching tube is evaluated at positive split norm `s = sqrt(5ρ²/8)` and a fixed unit negative direction. Its total model norm squared is `2h + 5ρ²/4`, strictly between rb²=`2h+ρ²` and outer²=`2h+3ρ²/2`. This gives an incoming collar point, hence an ambient collar point. The preexisting local complement map's exact norm-squared preservation gives an outgoing collar point as well.

For every incoming collar point, the true original normal form forces positive split norm squared `(r²-2h)/2 > ρ²/2 > (ρ/2)²`, and outer < chartComplementRadius gives the true local region's upper bound. Thus `outerCollarIncoming_mem_complement` places it in the SAME `incomingActualRegion Dq (ρ/2)`. The cutoff is ρ/2; no change in Dq, g, selected height or barrier scale is made.

`OuterCollarTrackAgreement.lean` first proves the explicit physical split/chart track preserves the original coordinate norm. For an arbitrary `x : incomingActualRegion Dq η` with rb <= its initial radius <= outer, `physicalChartTrack_mem_matching_safe` proves that the ENTIRE explicit track for `t ∈ [0,3h/2]` belongs to `matchingAnnulus Dq ρ ∩ safeSlab Dq ρ`. The safe-slab proof excludes the ORIGINAL OPEN rb ball using chart injectivity; equality at rb is allowed. The matching annulus uses inner <= rb <= r <= outer and the true literal critical height slab. From this proved geometric membership, `actualField_radial_on_physicalChartTrack_outer` invokes only the existing `F.radial` matching law. The true native derivative of the explicit track then gives the ODE for F.V. `native_Icc_eqOn_left_of_contMDiff` proves the actual complete flow equals this explicit track on the whole closed time interval. No desired trajectory agreement or field equality on a new neighborhood is an input.

`OriginalOuterCollarConsumer.lean` supplies the real original-J consumer. With `Dq := indexTwoChart (J.interior.D q) hq`, `joint_flow_eq_local_track_on_outer_collar` discharges the native-interior hypothesis using `joint_actualShell_native_interior J q hq`. `joint_endpoint_eq_local_complement_on_outer_collar` proves for EVERY incoming collar point x:

```text
Φ.flow x ((g q+h/2)-(g q-h)) =
  (actualMorseComplementHomeomorph Dq (ρ/2) ⟨x, proved-local-membership⟩).val.val.
```

The duration is proved equal to exactly 3h/2, and the endpoint is the original asymmetric energy c+h/2=c+handleRadius²/2. `localComplement_mem_outerMatchingCollar` shows this local endpoint remains in the same outgoing open collar by the preexisting same-chart norm law.

All matching claims about F are restricted to the track inside the actual A∩K. The ambient open annulus itself may contain points outside the critical height window, and no global radial equality on all such points is claimed. Nothing is asserted below rb or on a two-sided radial neighborhood. The generic uniqueness theorem retains a genuine native-interior hypothesis; the original-J consumer discharges it. F and Φ are the existing actual radial/exterior field/complete flow with their fixed constructed A and K. The existing selected original-realization producer supplies such objects; this scope does not duplicate that producer or the canonical smooth-complement producer.

The immediate downstream use is actual attachment pasting: the existing canonical endpoint diffeomorphism's ambient evaluation can be combined with this original-J seam equality on an open incoming collar. A full glued attachment map, its inverse/smoothness across all faces, corner rounding, cancellation, Whitney/Casson/DET and final Poincare conclusions are not supplied here.

Existing read-only dependencies were reused, not rebuilt: boundary-track scope root-recorded f7dbd268; safe-slab source and original same-chart local complement source 90dd70f66a796989c05ac6e8ce291b9befe79d04. The optional canonical connection to eef31876/e2225da7 is not a separate proved theorem in this scope.

Final compilation used this scope's `environment.json`, `compile.py` and official Lean 4.35.0 (eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release):

```text
python3 compile.py OuterCollarGeometry
python3 compile.py OuterCollarTrackAgreement OriginalOuterCollarConsumer Audit
```

Only the final receipts support this checkpoint: Geometry-003, TrackAgreement-003, OriginalConsumer-002 and Audit-001 under their complete module names in build/. Earlier failed/compiler-lint attempts are retained. Audit reports 11+5+4=20 declarations, including generated details. READY_FOR_COMMIT.json binds every final source, environment, command, output and receipt. The geometry module was implemented with a disjoint Codex subagent. No Git/index, old source/library/architecture, external worker or UI mutation was performed.
