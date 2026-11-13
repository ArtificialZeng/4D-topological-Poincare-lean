# LEAD-CX-STAGE-BASE-A14 — final handoff to Claude

2026-11-13. Status: **complete for the frozen raw-block A4 and A1 leaves**.
No assigned frozen obligation remains open. The original Poincare theorem and
`stageBaseTarget` remain INCOMPLETE; StageBase/SeamCollar assembly is not claimed.

## Import and use

Import `SBaseBlockChartsFamily` for the completed raw-block obligations and
`SBaseChildTransitions` for the explicit transition identities. The principal
constants are:

* `Poincare4D.SBase.a4_holds : Poincare4D.SBase.A4`
* `Poincare4D.SBase.a1_holds : Poincare4D.SBase.A1`
* `Poincare4D.SBase.a1_block_family : Poincare4D.SBase.A1BlockFamily`
* `childChart`, `childChart_target`, `childChart_source`, `childChart_apply`,
  `childChart_symm_apply`, `childChart_good`, `childChart_normal_compat`
* `childF_coordinates`, `child_normal_coordinates`,
  `child_normal_chart_transition`, `child_normal_chart_local_branch`
* `BaseIndex`, `baseChart`, `baseChart_good`, `baseChart_compat`, `baseChart_covers`

All unqualified names in the last three bullets are in `Poincare4D.SBase`.
The child target is the explicit half-space window from the brief. Its source
is exactly the image of `childPiece ∩ phaseWindow`; the frozen evaluation
formula and closed normal sheet are proved. The transition module gives the
specified normal height/base and a fixed integer angle branch on each actual
overlap neighborhood for every NormalChart.

The A1 family contains outside normal, plumbing/concave corner, root outer,
convex rim, and port charts. Every chart is GoodChart; every pair is Compat;
coverage is of the literal finite-block boundarySet. No placeholder field,
new axiom, or unproved side condition replaces these obligations.

## Verification

All **19 current modules have official exit 0**, with no warnings. All 33
official builds in this scope succeeded. The current receipt for every
mathematical module is `build/<Module>-001.json`. The current audit receipt is
`build/SBaseAudit-015.json`, exit 0.

The final throwing audit checks 671 owned constants, 504 theorems and a closure
of 40,606 constants. Only Classical.choice, propext and Quot.sound occur.
It checks exact A1/A4 theorem types, ownership/safety and unknown constants.
`dev/verify_delivery.py` passed source/snapshot/object/log/environment hashes
for every current module and the forbidden-token scan. Full receipt mapping
is in REPORT.md and `dev/SOURCE_RECEIPT_CHECK.json`.

The statement freeze is unchanged:
`a6f05ffef85c3c232bdfafeb5d5af70d2f0eb437b9387ca6ca87bf0dc554d0d7`.
No module reached three failed official builds or fifteen failed probes.
The largest failed-probe count is eight (plumbing chart construction).
Compact family search timed out once; the final proof is explicit and passed.
An audit probe saw a stale family probe object; the refreshed object and final
expanded audits pass. All diagnostic runs remain archived in dev/probe/runs.

## Remaining work belongs to assembly

Transport/restrict this raw-block family through the A5 Stage carrier and
excision data, then instantiate the frozen StageBase/SeamCollar fields with
their exact carrier maps. The field-oriented comments and domains remain in
the accepted frozen SBaseStatements. No arbitrary StageBase compatibility is
presumed. This handoff proves leaves and supplies integration inputs; it does
not prove `stageBaseTarget` or `poincare_4d_topological`.

All writes were confined to this scope; no Git mutations, network, subagents,
installs, environment edits or supplier edits were performed.
