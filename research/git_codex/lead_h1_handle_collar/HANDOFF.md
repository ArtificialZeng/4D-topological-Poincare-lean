# Handoff — LEAD-CX-H1-HA0A

**CONDITIONAL RESULT; HA0a OPEN.** Claude leads. Original Poincare theorem
INCOMPLETE. Work is confined to this scope.

## Ready for consumption

Import `HCCollar` for:

```lean
Poincare4D.H1.Handle.handleCollarTarget_holds_of_compactLevelCollars
  : hcCompactLevelCollarsTarget U → handleCollarTarget U
```

The conclusion is the exact frozen target; no unconditional proof is claimed.
The missing input is defined in `source/HCCollar.lean`: for any compact subset
of a neat level, produce one open neighbourhood, one positive time, a smooth
frontier flow raising ρ exactly by time and preserving both faces, and smooth
injective inward collars of bottom/top preserving ρ. This hypothesis is not
proved. It is an explicit conditional input, not a new axiom.

Proved without that input: compactness of the finite cores, a relatively compact
open G with closure G ⊆ O, and uniform thin-band inclusion near a compact level.
Assembly supplies all frozen fields once the analytic germ is supplied.

Import `HCFlow` additionally for `hc_uniform_capped_flow`: a supplied smooth
compactly supported field tangent to both original ends has a uniform jointly
smooth flow near any compact K, with both-stratum preservation, zero time,
flow law and integral curves. It reuses CappedNativeCompleteness. Pointwise
normalized derivative directions at level/bottom/top are also proved.

## Remaining analytic work

Construct smooth normalized tangent fields / level coordinates from the three
NeatFrontier regularity hypotheses, and the injective inward boundary collars
that preserve ρ. Pointwise directions alone do not give these smooth maps.
Existing boundary ODE integration is available once the field is supplied.
The older whole-slab field producer needs product-germ equalities and compact
slabs/exhaustion absent from NeatFrontier, so it cannot directly close HA0a.

## Official receipts

- build/HCCompact-001.json: exit 0.
- build/HCUniform-001.json: exit 0.
- build/HCCollar-001.json: exit 0.
- build/HCFlow-001.json: exit 0.
- build/HCAudit-001.json, -002.json, -003.json: all exit 0.
- build/HCAudit-004.json (final, includes HCFlow): exit 0; 68 owned roots,
  52,205 transitive constants, standard three axioms only. Exact types PASS.

No failed official module attempts, no watchdog kills. Sources and objects
match receipt hashes. Probe runs are not official evidence.
See REPORT.md and PLAN.md for construction and field suppliers.
No changes outside the allowed scope; no Git mutations, sub-agents or network.
