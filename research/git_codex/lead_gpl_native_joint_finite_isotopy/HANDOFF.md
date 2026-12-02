# Original joint finite GPL isotopy

## Exact deliverables

- `Poincare4D.GPL.Global.jointCoveredPlan_holds (O : FiniteCoveredPlanOutcome cores upper) : JointCoveredPlan O`
  uses the actual ordered trace. Its ambient and native homeomorphisms
  are `O.jointH` and `O.jointLift`. If the trace has length `n`, position
  `k` is evaluated at `n * t - k`. For a time in that slot all earlier
  frames have their literal terminal values and all later frames have
  their literal identity values. The empty trace gives two identities.
- `Poincare4D.GPL.Global.finiteNativeHits_holds P I : finiteNativeHitsTarget P I`
  proves finiteness of the entire literal hit set
  `{p : A × B | f' p.1 = g p.2}` from exact native transversality and
  localization in the two original compact windows.
- `Poincare4D.GPL.Global.globalDiskTransversality_holds : globalDiskTransversalityTarget`
  consumes the actual original `Problem` and every field of the frozen
  `Result` is supplied. The target is defined in the original
  `GPLGlobalStatements` module.

## Construction

The scheduled ambient and native products use the same list and slot
clock. Continuity is joint in time and point, with inverse factors in
reverse order. The original markings commute with the product. The
two ordered fold equations identify the time-one maps with the exact
terminal marked state. Both products are constant with these values on
`[1, ∞)` and are the identity on `(-∞, 0]`.

At a composition point, each factor preserves the regular locus and
the intermediate point has its actual chart. The original chart
inverses cancel on a genuine open overlap near that point.
`transition_smooth_at` supplies the identity case in arbitrary source
and target charts. This gives time-dependent chart smoothness in both
directions. The compact support is the union of the original plan
outers. Its open complement contains the original fixed set and both
maps fix it. The original chart-small tolerance is imposed on this
compact union before choosing the finite run. For all real times the
metric displacement in either direction is bounded by the sum of the
step allowances and is strictly below the original common budget.

The terminal marking and the original separation inequality put every
actual hit in the two original windows. The hit set is closed by the
ambient Hausdorff metric and embedding and is compact inside the
product of those windows. At a transverse pair the local sheet
difference in the two true source charts and the shared ambient chart
has invertible derivative. The local inverse function theorem isolates
the pair on the open neighborhood where both source and ambient reads
are valid. Compactness and discreteness yield the actual finite
parameter set. The original `Poincare4D.GPL.finiteIncidence_native`
supplier gives the incidence enumeration and signs. The dependent
immersion and its identical source atlas are transported along
the equality to the literal `moved (O.jointLift 1) f`.

## Verification

`environment/build.py` runs the pinned official toolchain with a
240-second wall limit, 8 GiB memory limit and 8,000,000 heartbeats.
Successful official receipts and exact source snapshots live in
`build/`. `environment/verify.py` checks actual source, logs, objects
and receipt hashes against the selected search path and source
commits, including `5648563a1bce9b61f736ef3eb3c14d7ce7943c0e` and
`2c9b5812a2fd01df1857e92c78e07f83994b382a`. The Lean audit checks the
exact target types, supplier uses and the declaration safety closure.
Its result and the per-module bounds are in `build/VERIFIED.json`.
To reproduce in this scope, run the following commands while the
pinned input worktrees and their official objects are available.

```sh
for module in GPLJointPlanStatements GPLScheduledFrames GPLScheduledSmooth \
  GPLJointCoveredPlan GPLCompositeChartSmall GPLFiniteNativeHits GPLGlobalResult GPLJointPlanAudit
do
  python3 environment/build.py --probe "$module" &&
    python3 environment/build.py "$module" || exit 1
done
python3 environment/verify.py
```

The GPL theorem is an author-compiled candidate for independent
semantic review and integration. Application to the four-dimensional
Poincaré development is a separate obligation.
