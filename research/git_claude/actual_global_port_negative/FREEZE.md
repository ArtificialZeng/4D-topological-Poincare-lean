# Freeze — CL-ACTUAL-GLOBAL-PORT-NEGATIVE

Built by `environment/build.py`: Target-001 and Raw-001, exit 0, zero warnings, std3 axioms. Hashes are in
`TARGET_FREEZE.json`; the generator is `spec/gen_target.py`.

**Definitions** (literal, as in the contract):
- `expandedEdge sign := {b : Cut sign | b.val.val ∈ negativeFace sign}`;
- `expandedCoreEdge sign := {c : allPortSpine sign | c.val ∈ coreBoundary sign}`;
- `expandedNegativeCylinder sign W R hscope hr hRW := mappingCylinderProduct globalProjection '' (expandedEdge ×ˢ univ)
  ∪ mappingCylinderOriginal globalProjection '' expandedCoreEdge`.

**`globalPortNegativeTarget`**, for all `n`, `sign`, `W`, `R`, `hscope`, `hr`, `hRW`:
- `Subtype.val '' expandedEdge sign = edge sign`;
- `MapsTo (globalProjection …) (expandedEdge sign) (expandedCoreEdge sign)`;
- `globalRealization … '' expandedNegativeCylinder … = negativeFace sign`.

`globalProjection` and `globalRealization` are root's ACTUAL glued objects (`GlobalPortRayGeometry`, checkpoint
`a9d555fd3`). No new premise. The raw consumer is `exactRaw`.
