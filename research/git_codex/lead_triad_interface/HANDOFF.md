# HANDOFF — LEAD-CX-TRIAD design package 1

Status: **DONE — design and conditional projection only**. 2026-11-11 (+08).
Ready for the requested independent review; no downstream integration or
construction was started. The original theorem remains INCOMPLETE.

Writes were confined to this scope. No Git operations, installations,
configuration/environment edits, dependency rebuilds, sub-agents or session
control were used. The other session's skeleton and the prior H7 scope were
read-only. All compiler processes for this packet have finished.

## Deliverables and scope

- `SPEC.md` resolves the proper-exhaustion/relative-triad distinction on paper,
  identifies the intended B/X triad roles and faces, and states precisely what
  R supplies and what it does not. It reports the intrinsic-face API gap.
- `CompactTriadGeometry.lean` defines compact smooth five-dimensional triads
  with genuine codimension-two corner charts, intrinsic collared faces,
  standard smooth disk-product handles, actual attaching adjunctions and
  their face/collar equations. The finite filtration has an initial collar,
  all 2-handles and then all 3-handles, on actual subsets of the same W.
- `TriadPresentationTarget.lean` ties orientation generators to actual
  handle-pair maps, defines incidence by the filtration's canonical relative
  connecting map, ties C3 cycles to H3(Z,lower) through a faithful canonical
  square, and marks the SAME cell/foot maps in the intrinsic middle. It also
  gives the explicit relative-function and original-stage comparison contract.
- `TriadPresentation.lean` proves the exact frozen conditional projection,
  uniqueness of the relative-class map, the definitional boundary equation,
  and closed embedding of both restricted sphere families.
- `AuditTriadPresentation.lean` throws on an exact-type mismatch, an owned
  axiom, an unsafe/partial/implemented-by owned constant, or a nonstandard
  transitive axiom. It includes private/generated declarations. It additionally
  rejects making the derived incidence/boundary/homology methods into stored
  structure projections.

The small deliverable is
`Poincare4D.CompactTriadInterface.triadSphereProjectionTarget_holds`, with
constructor/projection `ActualRelativePresentation.toSpheres`. Its output
retains literally the same marked tubes and class lift. No geometric existence
is inferred from this projection.

The mathematical modules total **404 Lean lines**, plus a **54-line audit**.
The two statement modules were compiled officially and recorded in
`TARGET_FREEZE.sha256` before the projection proof was written. They have not
changed since that freeze.

## Three points an independent reviewer should check FIRST

1. **Intrinsic geometry and feasibility of the face bridge.** Check the
   two-boundary-coordinate atlas, smooth face/handle embeddings and collars,
   initial collar marking, exact adjunction realization, and the open-foot /
   free-face formula for the new upper face. In particular compare
   `RelativeLayer` to the real finite attaching API. That API's cut `face` and
   physical-end traces are not this intrinsic outgoing face. No adapter or
   B/X triad producer is claimed; review whether any smooth compatibility
   needs strengthening before a native producer is attempted.
2. **Canonical incidence and relative classes.** Check the types and direction
   of `cellHomology`, both generator equations, `oldPull`, the pair connecting
   map in `incidence`, and the quotient in `lowerToMiddle`. The class map is
   ONLY on ker(incidence), and its square plus faithfulness fixes it uniquely.
   There is no independently erasable boundary matrix. Excision/basis and
   class-lift production are still obligations. Equality to signed geometric
   intersection counts and a basis in an improved tail pair are not proved.
3. **Meaning of the comparison with this R.** Check that the relative function
   has the right lower/upper/side values, stage sublevels, actual critical
   centers and indices, and the same-point equation through R's own finite
   stage and realization. The comparison homotopy does NOT certify a sequence
   of allowed handle moves, a protected global proper modification, or literal
   equality with g. Decide what additional trace comparisons the eventual H2
   producer will need. No relative normalization follows by restricting g.

## What remains OPEN (intentionally not a deliverable here)

A producer of these records from `OriginalRealization U`; improved ends and
native compact B/X carriers; the intrinsic-face adapter from modified finite
attachments; oriented handle excision/basis comparisons and the cycle-class
lift; any chain-level or geometric-intersection comparison theorem; allowed
relative move traces and protected proper control; infinite assembly,
pi1 improvements, cancellation, H2/H3/H4 existence and the original theorem.
The record `ActualRelativePresentation` is an explicit output contract, not a
new assertion that its fields have already been constructed.

## Official receipts, axioms and freeze

All commands were `python3 environment/build.py Module` in this scope, using
the prepared restored Lean 4.35.0 environment. No watchdog killed a job.

| Module | Receipt | Exit | Seconds | Peak RSS KiB |
| --- | --- | --- | --- | --- |
| `CompactTriadGeometry` | `build/CompactTriadGeometry-001.json` | 0 | 83.8 | 3946000 |
| `TriadPresentationTarget` | `build/TriadPresentationTarget-001.json` | 0 | 96.4 | 3957520 |
| `TriadPresentation` | `build/TriadPresentation-001.json` | 0 | 88.6 | 3902640 |
| `AuditTriadPresentation` | `build/AuditTriadPresentation-001.json` | 0 | 231.6 | 4225664 |

There were **zero failed official builds for every module**.
The gate passed for **332 owned declarations**: Geometry 159, Target 167,
Projection 6. It printed `EXACT_FROZEN_TYPE PASS` and all three `DERIVED_MAP`
checks passed. The printed axioms for the projection and class-lift uniqueness
are `[propext, Classical.choice, Quot.sound]`; every owned declaration has
transitive axioms contained in that set and passed the safety checks.
This is an automated gate, not the independent semantic review or a clean
rebuild of the historical dependency closure.

Frozen statement SHA-256:

- Geometry: `56e3ae9c3aaa68b97306d9bc326f1c77fbe7f73597e07076c20856778c3f883a`
- Target: `9947fdcc58afb409d968be846fafbc5150c9f6dfd461b1f78150398e85e2865b`

`python3 dev/verify_receipts.py` passed: final sources, snapshots, logs, objects,
environment hashes and target freeze all match their receipts. Details are in
`VALIDATION.json`.

## Exploratory failures and stop-rule accounting

Probe runs are not official evidence. All snapshots/logs are retained:
001-Api exit1 (unknown API lookup names); 002-Geometry exit1 (ModelProd chart
instance); 003-Geometry exit0; 004-CompactTriadGeometry exit1 (collar comparison
needed its local chart instances); 005-Full exit1 (the same collar issue plus
oldPull elaboration and a reserved field identifier); 006-Full exit0;
007-TriadPresentation exit0. Main's unused-instance warnings in 007 were
removed before its successful official build. The obsolete probe object from
003 is preserved in `dev/probe/archived-objects/` to avoid shadowing the final
official module.

Conservative failed-probe charges: Geometry 3 (002,004,005), Target 1 (005),
Projection 0, Audit 0; API-discovery-only 1. No module approached fifteen failed
probes or three failed official builds. No killed job was rerun.

## File hashes

`FILES.sha256` inventories every regular file in this scope, including this
HANDOFF, prepared environment files, all source/snapshot/log/object files,
receipts and exploratory archives. Only the inventory itself is excluded to
avoid self-reference. Read-only input hashes are in `INPUTS.sha256`. Key hashes:

| File | SHA-256 |
| --- | --- |
| `SPEC.md` | `de5d7684399fedd1111af43505fbc46134878346ced8725ce1d215a38909d26b` |
| `TARGET_FREEZE.sha256` | `f8f040cbedace81b75a1667aa5ae7784f035b9be9c2b06b1eab5149ae1e77278` |
| `INPUTS.sha256` | `2c35dc179b9c037639a748b6054f2b3d082d3518f1689cf8e0ee89ec418a925b` |
| `VALIDATION.json` | `dcbf19e086285f930e407a5ad13be49a1d21e7ea5a337341de6b635ac8f0a379` |
| `dev/verify_receipts.py` | `8f5c18c55740ab93136c1a85434731b86e2e65c4125ac9207ca6c3ece5183c44` |
| `source/CompactTriadGeometry.lean` | `56e3ae9c3aaa68b97306d9bc326f1c77fbe7f73597e07076c20856778c3f883a` |
| `source/TriadPresentationTarget.lean` | `9947fdcc58afb409d968be846fafbc5150c9f6dfd461b1f78150398e85e2865b` |
| `source/TriadPresentation.lean` | `3f9507b1cefd166a31138f03f14c4f8c46b91d86425ea56d12d005335313c769` |
| `source/AuditTriadPresentation.lean` | `235e053514a0a5f98ef80fd58e9c2e24b5076cea7a7bfc37fa2b8a54a64a8037` |
| `build/CompactTriadGeometry-001.json` | `e3d14ed602b17c1cfc7de8e1c028ad3f60c27cbb3c439bf2195ebff0e5184ed1` |
| `build/TriadPresentationTarget-001.json` | `858505ac9255da84d60f3a78268853c93895ad59f871909573c5faccd648c2df` |
| `build/TriadPresentation-001.json` | `bd826a56e77e82c1c5a683db264d3eb3adc3de04245e870b30374f6cd2dd1ec4` |
| `build/AuditTriadPresentation-001.json` | `23e5a9fba6a4d20a7fb5012e32d67b612d7fcbcfa0aedd7d606b71245ade7c93` |
