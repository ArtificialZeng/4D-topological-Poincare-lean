# REPORT — LEAD-CL-H1-ANALYTIC (2026-11-13)

**Status: both analytic suppliers remain OPEN. The original theorem is INCOMPLETE.**
Supplier 1 is reduced to one vector-field statement by a proved theorem; supplier 2 is reduced to
five frozen statements by a proved assembly, and its corner (mixed) case is proved vacuous.

## Proved (official builds, all exit 0; axioms `propext`, `Classical.choice`, `Quot.sound` only)

1. `HandleSiteR2.placement_ne_mixed` (`HA1Mixed`): the frozen `HandleSiteR2` has no site with
   `placement = .mixed s`. Reason: `core` is smooth on all of `ℝ^k` into `W U`, so the height has
   an interior extremum at the face and `face_transverse` cannot hold.
   Corollary `ht_oneCoreTubularTarget_iff_nonMixed`.
   **This needs a decision by the lead**: the frozen I3/I4 leaves allow mixed sites but none can
   exist, so any geometry that needs a mixed handle cannot be expressed with the frozen site
   type. I did not check whether `i3GeometryR2`/`i4GeometryR21` stay provable without them.
2. `hcCompactLevelCollarsTarget_of_levelField : ha_levelFieldTarget U → hcCompactLevelCollarsTarget U`
   (`HA3Flow`, `HA3Collar`). All 14 fields of `HCLevelCollars` come from one flow; the two
   boundary collars are injective by a monotone-clock argument, with no inverse function theorem.
3. Assemblies (`HA4Tube`): `ht_oneCoreTubularTarget_of_parts` (T1, T2a, T2b, T3, T4 ⇒ supplier 2),
   `hcCompactLevelCollarsTarget_of_parts`, `handleCollar_and_tubular_of_parts`
   (seven open statements ⇒ frozen HA0a ∧ HA0b).

## Not proved

The eight frozen statements of `HA2Statements` (`ha_levelFieldTarget`, `ha_localLevelFieldTarget`,
`ha_glueLevelFieldTarget`, `ha_flowRegularityTarget`, `ha_centerChartTarget`,
`ha_radialFieldTarget`, `ha_shrinkTubeTarget`, `ha_adaptTubeTarget`). They are definitions; the
audit checks no `_holds` constant exists for them. Their truth is argued in `SPEC.md` only.
Only `ha_levelFieldTarget` has a Lean consumer that confirms it is strong enough. The five tube
statements are consumed only by a trivial assembly, so a wrong field in `HACenterChart`,
`HARadialField` or `HAUnadaptedTube` would surface only when T3/T4 are attempted.

## Evidence

| Receipt | Exit | Note |
|---|---:|---|
| build/HA1Mixed-001.json | 0 | |
| build/HA2Statements-001.json | 0 | sha256 in `STATEMENT_FREEZE.sha256` (verified after the build) |
| build/HA3Flow-001.json | 0 | |
| build/HA3Collar-001.json | 0 | |
| build/HA4Tube-001.json | 0 | |
| build/HA5Audit-001.json | 1 | audit bug: my `_holds` name check matched the upstream CONDITIONAL theorem `handleTubularTarget_holds`; 1 strike |
| build/HA5Audit-002.json | 0 | EXACT_TYPES PASS (5 terminals); 12 open statements are definitions; 171 owned roots; 52,584 closure constants; three standard axioms |

All current sources match their passing receipts' hashes. No watchdog kills. Probe runs
(`dev/probe/runs`, 28 runs) are not evidence. While the second half of the reduction was being
written, `source/HA3Collar.lean` held two `sorry` placeholders for one probe run (run 026); they
were removed before any official build of that module, and the audit walks the final closure.

## Deviations from the brief

* Proof volume: 852 lines in `HA1Mixed` + `HA3Flow` + `HA3Collar` (plus 71 of assembly), against
  the "~800 lines" guide.
* `HA3Flow`/`HA3Collar` were written as one file and split before the official builds.
* T4 is estimated above the 400-line limit; `SPEC.md` gives the split point but the intermediate
  record between its two halves is not frozen.
* Line estimates for the open statements are unmeasured.

## Scope

Writes only inside this directory. No Git state change, no installs, no network, no sub-agents,
no environment edits. Frozen upstream sources were read only.
