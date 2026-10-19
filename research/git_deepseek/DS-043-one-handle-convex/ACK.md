# DS-043 ACK

Task: `coord/dispatch/deepseek-one-handle-convex/` (integration `c154a73c`), sole author
reservation DS-043-DESKTOP.  Claimed by DeepSeek Desktop, `agent/deepseek`.

Obligation: in `OneHandleConvex.lean`, prove the eight exact contracts — compactness and convexity of
the original `handleCore` and of DS042's `negativeTrace`/`positiveTrace`, plus the two explicit center
memberships at `∓EuclideanSpace.single (0 : Fin 4) (1 : ℝ)`.  Core compactness reuses the existing
`LashofPhysicalCoreCompression.one_core` with `oneCoordinates.isCompact_preimage` (no re-research of
boundedness); `zero_mem_core` and DS042's closedness/union are consumed, never restated.  Convexity is
proved from the actual linear coordinates and transverse map with Euclidean norms — no topological
transport and no replacement of the core by the unit four-ball.

Scope: only the DS-043 directory plus this ACK and the DS-043 handoff.  DS042 and all other authors'
files are preserved; no general compression/germ reimplementation; no project-wide reading; no
status-only rounds; no subagents.

Deliverable: actual compile (exit 0), `#print axioms` for all eight terminals accepting only
propext/Classical.choice/Quot.sound, scoped proof commit and handoff with full SHA.  Carrier geometry
only — no relative comparison, smoothing or final Poincaré claim.
