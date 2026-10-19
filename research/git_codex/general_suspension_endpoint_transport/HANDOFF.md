# Actual general suspension endpoint transport handoff

Task: general-suspension-endpoint-transport, CP1–CP3.
Owner: Codex subagent `/root/native_spatial_field_peer`.
Proof commit: **861fc5054fdf9e7fb19b3ae4de736b736cf90253**.

## Proven exact API

Import `GeneralSublevelTransport`, namespace `Poincare4D.NativeJointSuspension`.
The only additional explicit mathematical input of the following public API is
`S : GeneralComparisonSuspension U H ε` on the original `CappedCylinder U`:

```lean
S.endpointHomeomorph : CappedCylinder (U : Set P) ≃ₜ CappedCylinder (U : Set P)
S.endpoint_sublevel_iff x : H (S.endpointHomeomorph x,1) ≤ 0 ↔ H (x,0) ≤ 0
S.sublevelHomeomorph : {x | H (x,0) ≤ 0} ≃ₜ {x | H (x,1) ≤ 0}
```

Forward/inverse formulas use the actually constructed dynamics:
`(S.dynamics.flow (x,0) 1).1` / `(S.dynamics.flow (x,1) (-1)).1`.
`endpointHomeomorph_ends` and `endpointHomeomorph_inverse_ends` preserve each
original bottom/top end separately. The underlying complete flow, global joint
continuity, active invariance, off-active spatial stationarity, actual forward
and backward parameter tracking and arbitrary-H sign preservation are proved,
not external hypotheses. Global parameter speed one is not asserted.

## Verification

Official Lean 4.35.0; all five final mathematical sources plus Audit exit 0,
zero warnings. All 63 owned declarations including private/generated ones
pass transitive standard-three-axiom gate, rejecting owned mathematical axioms,
unsafe/partial/implementedBy. Exact types and principal explicit `#print axioms`
are in `build/Audit-001.log`; source hashes/commands in VERIFICATION.json.
Failed development receipts remain preserved, not accepted.

## Next actual consumer

The original-F suspension producer has meanwhile been frozen by the other
Codex author at `f814c71bcfe172c3ceda2db0bd968809c47c482b` (not proved or
modified by this worker). Feed its actual S into this API, then use the actual
normalized H endpoint identities to transport the literal rounded initial
sublevel to the original g upper sublevel. This removes S as an external
original-F input without repeating the dynamics proof. Complete local handle
pasting, cancellation, product, DET and Poincaré remain separate obligations.
No other author's mathematical source was edited; write scope is this directory.
