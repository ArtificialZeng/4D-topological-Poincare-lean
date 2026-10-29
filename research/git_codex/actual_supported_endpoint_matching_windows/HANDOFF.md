# CX-SUPPORTED-ENDPOINT-MATCHING-WINDOWS author handoff

Proof commit: `1d00ba2f268bc9d8dc81f8e3e903ee9a82cf2da7`.
Raw freeze: `9659ae510`.
Status: author verified; independent major semantic review pending.
Full original Freedman4D theorem remains unproved.

Import `SupportedMatchingWindowsMain`; namespace
`Poincare4D.ActualSupportedEndpointMatchingWindows`.

Bounded actual API:

```
obtain ⟨M⟩ := supportedEndpointMatchingWindowsTarget_holds
  X cap g S C J D B H Q P RC RO E epsBound etaBound heps heta
```

Both bound functions need only be positive. New cuts are strictly below caller
bounds AND E_i AND old H.shrink. Default API is
`supportedEndpointMatchingWindowsDefaultTarget_holds`, taking E_i cuts as bounds.

NEW metadata:

- M.separated : SeparatedOriginalCollars D B
- M.separated_V : M.separated.V = H.V
- M.windows : FiniteAttachingWindows D B M.separated

Original H remains literally bound in P, RC/RO and endpointPhysical. Same B,
actual K/maps and local self-branch sources are retained. New whole closed
collars lie inside LARGER branchEndpointDomain; endpointPhysical agrees pointwise
with the SAME old bundleMap. True ambient closure equals the whole actual
closed endpoint image. Nested M.windows supplies genuine openness, compact
closures/finite support and pairwise window/closure disjointness, EMPTY included.

Reuse the existing boundary/caller census directly:

```
caller_sets_open D B M.separated M.windows
cap_zero_in_caller D B M.separated M.windows hSource
opposing_zero_in_caller D B M.separated M.windows hSource
```

For any actual y in `oldWindow M.separated i`,

```
matchingParameter D B M.separated M.windows i y
matchingInverseSource D B M.separated M.windows i y
```

are the actual strict original u/cut/w and its source point q. M.inverse_source
gives q in the LARGER original endpointDomain, and M.inverse_endpoint gives
endpointPhysical(q)=y.val. M.inverse_native_chart/inverse_cell/inverse_frontier
are actual native chart and physical cell/frontier cut laws. Root can use its
already proved larger endpoint InjOn to recover arbitrary input source points
after proving their images lie in these matching windows. No successful full
source inverse is assumed.

Final clean receipts:

- SupportedMatchingWindowsTarget-002.json
- EndpointMatchingCollarCore-001.json
- NewSeparatedWindowCore-002.json
- SupportedMatchingWindowsMain-001.json
- AuditSupportedMatchingWindows-001.json

ALL 99 owned/private 0/generated 28, closure 29,961, STD3, 46 actual supplier
checks, 2 exact literal raws unchanged. VERIFICATION.json rehashes those final
source/snapshot/olean/log/environment/wrapper receipts and four real endpoint/
ambient-window supplier modules. Aliases and provider order preserved.

Root retains actual tube/cell intersection localization, larger-source recovery,
whole-U compatibility and original ledger/main. No other scope, shared
integration state or external model/session/UI was touched.
