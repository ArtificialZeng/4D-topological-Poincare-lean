# Original same-witness adapted stationary chart and full-fiber cleaning

Task: CX-ACTUAL-ORIGINAL-ADAPTED-STATIONARY-ASSEMBLY.
Owner: Codex / `relative_three_stage_next`; this packet does not infer a model version.

## Proved result

`Poincare4D.ActualOriginalAdaptedStationaryAssembly.originalAdaptedStationaryAssemblyTarget_holds`
proves the frozen full-original target. The literal expanded raw theorem is
`actual_original_adapted_stationary_assembly`.

Starting with precisely the original input telescope of the d205 original half-disk
package, this result chooses the disk replacement Bnew, round parametrization alpha,
cleared sphere, whole-boundary ambient chart Phi, and stationary source chart c ONCE.
It retains every earlier boundary, full-fiber, source-germ, relative homotopy, regular
step, normal-data, lens/half-disk avoidance, and source-chart conclusion.

For those same witnesses it constructs a genuine four-dimensional native partial
diffeomorphism D0 into the original X. Its full underlying map is the literal
`Phi composed stationaryBoundaryMap (Phi.symm composed delta)
(Phi.symm composed cleared composed c.symm)`, where delta is the actual Bnew global
half-disk representative. On the ACTUAL source it agrees with the original radial
disk at zero normal parameter and the original cleared sheet at imaginary normal
parameter. A single positive width works along the entire closed real axis segment,
including both endpoints.

A further source restriction D has the SAME underlying map as D0, retains the zero
formula and a closed-axis uniform width, and satisfies the full original-image test:

    D p belongs to range cleared iff
      Complex.normSq (UpperArc.radial p.1) = 1 and p.2.re = 0.

Here `range cleared` is the original entire compact-source image; no chart-local
source restriction replaces it. Closedness is established for this original map,
not incorrectly for a globally extended inverse-coordinate representative.

## Actual proof chain

- `OriginalCleanColumnsPackage`: replay the d205 original clearing choice; consume
  ee9bcea733 to append native column independence while keeping the same c/J. Move
  the EXISTING Phi binder outward so the later chart and primitive conclusions share
  it. No ambient or source chart is independently reselected.
- The actual `originalStationaryOpenDomainsTarget_holds` supplies smooth open domains,
  MapsTo Phi.target and original arc injectivity for these same Bnew/cleared/Phi/c,
  using only the original boundary-chart facts and actual source germs.
- `nativeColumnChartTransportTarget_holds` transports the genuine original derivative
  columns through Phi.symm. Native rank and clean3 are consequences, not new inputs.
- Consume the existing a09 `actual_native_adapted_stationary_chart` directly. No
  cutoff/global-extension construction or duplicate local-chart proof is introduced.
- Consume a042 `actual_local_native_clean_stationary_chart_from_fibers`; derive its
  full original preimage condition from the existing fiber iff and c's actual inverse
  laws. The uniform axis condition follows from the D0 room theorem.
- `original_open_halfdisk_package_preserved` projects the strengthened theorem into
  the ACTUAL old `originalOpenHalfDiskPackageTarget`. Thus the old output and input
  specification is compiler-checked as a whole, rather than checked by text count.

## Original premises retained; remaining work

The explicit original RichBoundaryGeometry W, ProtectedGenericDisk W.collar F N,
original two sphere-tube identifications and the original sphere/arc conclusion remain.
No BoundaryAgreement, arbitrary D0, successful open smooth domain, clean3, endpoint
rank, or chart-existence premise is added to the final theorem: all are supplied
internally from these original data and previously proved constructors.

This closes the STATIONARY adapted-chart and complete-image consumer for that actual
cleared witness. It does not by itself construct the compatible moving side and both
corner band germs, a complete finite re-embedding, an embedded Whitney disk, the
prescribed-frame Whitney trick, infinite Casson standardness, DET, actual handle
cancellation, or the final topological Poincare theorem. The chart is not claimed to
be the separately prescribed normal framing.

## Validation

Lean 4.35.0. Frozen expanded target; actual Main and raw compilation; all owned
private/generated declarations audited for the standard three axioms and forbidden
unsafe/partial/implementation replacement declarations. A separate exact consumer
checks the old d205 target unchanged. Failed elaborations and source snapshots are
retained. Author validation only; independent semantic review not run in this packet.

New supplier paths were added as their actual objects became available. Each build's
immutable environment snapshot, compiler, source and output hashes are verified;
earlier successful receipts are not rewritten to pretend they used a later path.
Only this owned scope was written. No supplier rebuild, foreign edit, push or new
model launch was performed.

Final author gate: all 7 owned modules compile with exit 0 and zero warnings; ALL 7 / PRIVATE 0 / GENERATED 1. Expanded raw, unchanged full-original d205 consumer, standard-three-axiom and safety gates PASS.

New actual supplier proof pins: original open domains `40fb05663cb5103e6c698c3c7952b3144044b66c`; native derivative-column transport `ddb83fd993960c54a089bca1ce162de07e97e651`. Both are committed and their source/object bytes match the objects used here.
