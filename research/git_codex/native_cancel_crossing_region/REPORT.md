# LEAD-006 — both raw Core targets compiled; all-owned gate passed

The raw targets were frozen before proof work in
`source/NativeCrossingRegionTarget.lean`; Target001 compiled with exit 0.
Its SHA-256 remains
`88bd6d81f88ae4a5190d6adf1e0e86d5e2b0198c42815ccda5a63f09179fa7ac`.

Both exact frozen statements now have compiled Core proofs:

- `NativeCrossingRegionCore.nativeCrossingLyapunovAntitoneTarget_of_high`
  (`build/NativeCrossingRegionCore-003.json`, exit 0).
- `NativeCrossingRegionCore.nativeCrossingRegionHitTarget_of_high`
  (`build/NativeCrossingRegionHitCore-001.json`, exit 0).

Each has **only the exact frozen DS-203 Prop**
`NativeTubeHighQPositiveTargets.nativeTubeHighQPositiveTarget` as its
explicit temporary Core hypothesis. The raw targets themselves have no
added successful stay, exit, derivative or face certificate.
Both compiler axiom prints list only `propext`, `Classical.choice`,
`Quot.sound`. `build/AuditCrossingRegion-003.json` passed with exit 0: all
242 declarations in all 20 owned modules were checked, including 58 private
and 96 internal/generated declarations (these categories overlap). Every
owned declaration uses only std3 axioms and is neither an axiom, unsafe,
partial nor implementedBy. The audit includes its own declaration and all
three consumer examples. The exact raw antitone/hit consumers and actual
p-chart annulus hit consumer also compile separately in
`build/NativeCrossingRawConsumers-001.json` with exit 0.

`build/verification.json` records PASS after checking all 73 actual compiler
receipts, every snapshot/log/environment hash, all current source/object
bindings, complete owned-module/declaration coverage, and the unchanged raw
Target hash. `PROVENANCE.json` records the official compiler, reference and
read-only direct supplier source/object hashes.

Both earlier audit timeouts (001/002) remain preserved. Audit003 uses one
environment traversal; no safety condition or owned module was dropped.

The statements retain the original capped W, actual native C/K/G and
piecewise Lyapunov function, one supplied rhoS/control tuple and **any**
supplied Flow integral to the same canonical field. No Boundaryless instance
on W, replacement flow, new axiom or proof hole is introduced. The proofs
actually need only the supplied radius inequalities; the raw cut-control
premise remains exactly as frozen.

## Proof route and reference coverage

The geometry modules prove compactness of the literal crossing region,
closedness of the literal exit set, matching of the p/middle/q Lyapunov
formulas, continuity on crossing, and closed-interval antitonicity.
They consume the actual normalized p-defect producer, q-coordinate ODE and
q-positive Lyapunov producer, and the actual middle derivatives.

`NativeCrossingLocal` proves the p, middle and q local boundary barriers,
the until-exit-set confinement theorem and first-hit reduction from an
actual finite crossing exit. `NativeCrossingStrict`,
`NativeCrossingExceptional`, `NativeCrossingRates` and
`NativeCrossingLeaves` prove strict decrease on the relevant p/middle/q
pieces and outside the literal exceptional set. The q comparison uses an
actual positive-ray ODE argument and the literal product rate.

The finite-exit assembly differs from the reference's escape-first order.
A confined forward orbit in the compact crossing region gives a nonempty
compact limit set invariant under the actual Flow for all real times, with
constant Lyapunov value. Minimize the original height on that set. On the
p chart, the normalized-defect zero clauses force velocity into the span of
the radial and axial directions; zero height and normalized-defect rates
then force zero velocity, contradicting the actual p-model nonvanishing
producer. On the q chart, strict product decrease rules out the active
case, the q-positive rate rules out the remaining nonaxis cases, and the
actual signed axial rate handles the axis, including its origin. Outside
both chart balls, the actual middle derivatives rule out a height minimum.
Thus every actual orbit has a nonnegative crossing exit time
(`build/NativeCrossingExit-001.json`, exit 0). The local first-hit reduction
then produces the required hit and full preceding **closed** Icc stay.

The reference exceptional set is retained literally. `leaves_all`,
`leaves_shift`, `leaves_of_notMem_exceptional`, and the p-closed-ball,
q-positive, middle-zero, middle-outer and whole-crossing `leaves_*` results
are derived after finite exit, without a circular dependency
(`build/NativeCrossingLeaves-002.json`, exit 0).

## Honest remaining gap

DS-203's real committed high-face producer has not been consumed. Its
scope currently has a frozen Target001 exit-0 receipt, a timed-out Main001
receipt and a failed Main002 receipt (exit 1), with no successful proof receipt. Therefore **neither
unconditional raw target is claimed** and no unconditional Final is
fabricated. Discharging this single explicit Prop with the real committed
DS-203 theorem is the remaining proof integration step.

No Git operation, dispatch, integration write or push was performed. All
writes are confined to this owned scope; dependencies were read-only and
were not rebuilt. The leader handles commits; no LEAD-006 commit SHA is
claimed here. This task does not prove reaches_bottom/top, whole
cancellation, or the Poincare theorem.

## Current successful compiler receipts

All paths below are relative to this scope; each has exit 0 and matches the
current source and object hash. Failed attempts are retained separately.

| Module | Actual compiler receipt |
|---|---|
| `AuditCrossingRegion` | `build/AuditCrossingRegion-003.json` |
| `NativeCrossingCompactExit` | `build/NativeCrossingCompactExit-003.json` |
| `NativeCrossingExceptional` | `build/NativeCrossingExceptional-004.json` |
| `NativeCrossingExit` | `build/NativeCrossingExit-001.json` |
| `NativeCrossingFlowTools` | `build/NativeCrossingFlowTools-003.json` |
| `NativeCrossingGluing` | `build/NativeCrossingGluing-003.json` |
| `NativeCrossingInvariant` | `build/NativeCrossingInvariant-002.json` |
| `NativeCrossingLeaves` | `build/NativeCrossingLeaves-002.json` |
| `NativeCrossingLocal` | `build/NativeCrossingLocal-007.json` |
| `NativeCrossingLyapunov` | `build/NativeCrossingLyapunov-009.json` |
| `NativeCrossingMiddleGeometry` | `build/NativeCrossingMiddleGeometry-003.json` |
| `NativeCrossingQComparison` | `build/NativeCrossingQComparison-007.json` |
| `NativeCrossingQMinimum` | `build/NativeCrossingQMinimum-002.json` |
| `NativeCrossingRates` | `build/NativeCrossingRates-005.json` |
| `NativeCrossingRawConsumers` | `build/NativeCrossingRawConsumers-001.json` |
| `NativeCrossingRegionCore` | `build/NativeCrossingRegionCore-003.json` |
| `NativeCrossingRegionGeometry` | `build/NativeCrossingRegionGeometry-005.json` |
| `NativeCrossingRegionHitCore` | `build/NativeCrossingRegionHitCore-001.json` |
| `NativeCrossingRegionTarget` | `build/NativeCrossingRegionTarget-001.json` |
| `NativeCrossingStrict` | `build/NativeCrossingStrict-008.json` |

Reproduce the audit after building the owned modules in dependency order:

```sh
python3 environment/build.py NativeCrossingRawConsumers
python3 environment/build.py AuditCrossingRegion
python3 environment/verify_receipts.py
python3 environment/record_provenance.py
```

The wrapper reuses read-only supplier objects, saves every compiler attempt,
and never invokes Git. The complete owned-module build order is in
`environment/build_order.txt`. Non-proof linter warnings about intentionally
shared section arguments and tactic formatting remain in their actual logs.
