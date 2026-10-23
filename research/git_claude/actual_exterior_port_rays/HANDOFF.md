# HANDOFF — CL-ACTUAL-EXTERIOR-PORT-RAYS

Status: **DONE (author-compiled).**
- ACK `f0d6c4c66`, freeze `77d8a9fb2`, proof `260f2fa89`; this handoff commit follows.
- Gate-001: ALL10, std3, `@exactRaw`, zero warnings.

## Consumer API (for root's continuous global glued ray map)

Import `ExteriorPortRays` from this scope's `objects/`. `LEAN_PATH`: this scope's `objects`, then root's committed MC
environment, then `actual_multiport_annular_cover/objects`; see `environment/environment.json`.

In `Poincare4D.ActualExteriorPortRaysProof`, with `sign W R hr hRW hscope`:
- `exterior_avoids b hb t`: exterior old rays avoid `allPortSpine`;
- `cover_off_spine x hx`: everything off the spine is an exterior old ray or a local `positivePortRay`;
- `exterior_collision b hb s k z θ u t he`: `u = 1 ∧ s = t ∧ b = e_k (z, normalPoint … θ 1)`;
- `negative_mem_exterior b hb`: the negative edge lies in the exterior;
- `center_mem_wideOpen k z`: every port center lies in its `wideOpen`.

## Open

The glued global map (root), the full Stage MC, smooth/Kirby, 4.3–5.1, infinite Casson, DET, the product. No push. No
agents or other models.
