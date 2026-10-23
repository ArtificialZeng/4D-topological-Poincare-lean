# HANDOFF — CL-ACTUAL-GLOBAL-PORT-NEGATIVE

Status: **DONE (author-compiled).**
- ACK `7af3560fe`, freeze `cba2939bb`, proof `cd6042b6a`; this handoff commit follows.
- Gate-001: ALL12, std3, `@exactRaw`, zero warnings.

## Consumer API (negative fields for root's global block MC / successor induction)

Import `GlobalPortNegative` from this scope's `objects/`. `LEAN_PATH`: this scope's `objects`, root's committed MC
environment, then `actual_exterior_port_rays/objects`; see `environment/environment.json`.

- Frozen sets in `Poincare4D.ActualGlobalPortNegativeNext`: `expandedEdge`, `expandedCoreEdge`,
  `expandedNegativeCylinder`.
- In `Poincare4D.ActualGlobalPortNegativeProof`, with `sign W R hscope hr hRW`:
  - `expandedEdge_image`: edge lifts are exact;
  - `globalProjection_edge`: projection-edge;
  - `globalRealization_negative`: the WHOLE negative face;
  - `negative_mem_cut`, the edge-base lift;
  - `globalRay_edge`: the glued ray is the original `blockRay` on the expanded edge.

## Open

Root's positive injection and global homeomorphism; successor induction; the all-height Stage MC; smooth/Kirby;
4.3–5.1; infinite Casson; DET; the product. No push. No agents or other models.
