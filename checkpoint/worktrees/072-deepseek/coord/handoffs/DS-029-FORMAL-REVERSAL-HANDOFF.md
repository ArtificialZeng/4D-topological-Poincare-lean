# DS-029 handoff — formal time reversal

**Source**: `research/git_deepseek/DS-029-formal-reversal/FormalPathReversal.lean`
**Receipt**: `DS-029-REVERSAL` (13 declarations, `AUTHOR_KERNEL_PASS_PENDING_PEER`, standard three
axioms, no sorry)
**Environment**: `coord/handoffs/DS-029-environment.json`
**Reused**: the fixed `DS-028-formal-path-concat/TimeMaps.lean` at `46f0744f` (namespace `DS028`,
unchanged) and Codex's `formal_spatial_germs` reparam/restrict API; no library re-audit.

## What is proved

For the original `LashofFormalSpatialGerms.FormalGerm (P × unitInterval) M Q X`:

```lean
def reverse (H) : FormalGerm (P × unitInterval) M Q X := reparam H DS028.timeReverse

theorem timeReverse_comp_timeReverse : timeReverse.comp timeReverse = ContinuousMap.id _
theorem timeReverse_comp_atTime_zero   : timeReverse.comp (atTime 0) = atTime 1
theorem timeReverse_comp_atTime_one    : timeReverse.comp (atTime 1) = atTime 0
theorem reverse_reverse (H)            : reverse (reverse H) = H
theorem reparam_reverse_atTime_zero (H) : reparam (reverse H) (atTime 0) = reparam H (atTime 1)
theorem reparam_reverse_atTime_one (H)  : reparam (reverse H) (atTime 1) = reparam H (atTime 0)
theorem restrict_reverse (hXK) (H)     : restrict hXK (reverse H) = reverse (restrict hXK H)
def paramPull (q) : C(P' × unitInterval, P × unitInterval)   -- (p,t) ↦ (q p, t)
theorem timeReverse_paramPull (q) : timeReverse.comp (paramPull q) = (paramPull q).comp timeReverse
theorem reverse_paramPull (q) (H) : reparam (reverse H) (paramPull q) =
  reverse (reparam H (paramPull q))
```

(the six items of the packet: double reversal, the two endpoint laws, involution, the two reparam
endpoint laws, spatial restriction commutation, and parameter naturality — with the last stated as
`reparam (reverse H) (paramPull q) = reverse (reparam H (paramPull q))`, which is the well-typed
form: `reverse` acts on `(P' × I)`-germs, so the right side is the reversal of the pulled-back germ.)

## Assumptions (exact)

No `CompactSpace P`, no closedness of `X`, no representative choices, no additional path axioms; the
only inputs are the fixed `TimeMaps` maps and the `FormalGerm` reparam/restrict API.  The parameter
naturality uses the actual map `(p,t) ↦ (q p, t)`.

## Consumer and limits

Consumer: actual formal relative paths at a common endpoint, preserving the same spatial trace under
time reversal.  Elementary supporting work; **no S2 and no original-theorem claim**.  No acceptance
claimed.
