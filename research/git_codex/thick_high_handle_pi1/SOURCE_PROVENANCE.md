# Source provenance and exact object dependency

New author internal Codex progress_deepseek. The general radial quotient geometry is adapted from the Apache2.0 reference `DifferentialGeometry/Topology/VanKampen/CellAttachment.lean` (copyright2026 BennettChow, authorsBennettChow/OpenAI) and uses its existing public scalar/core-radial lemmas. Those original sources and histories are unchanged. The new arbitrary attaching map is on the WHOLE original `CellBoundary k x ClosedCell l`; no coreProjection restriction is imported or used.

Prior actual high-cell theorem/SC boundary helper proof ddd4ad297adfde960ecd066eabba0cafb3d87e17, independent review5668726e192b561858601a58f8f1f2ac767bbde3, handoff16f626368cb608d3dcc8c0d1ff455c805cc1a39d. That helper and the prior3 compiled direct references are reused via actual objects, not recompiled or recounted as new math. End APIcompatibility remains exactly the existing isolated prior reference copy, not a newly changed source.

`CoreInner/CoreOverlap` use the Unit cell only as a PURE coordinate-domain predicate/homeomorphism template. The ACTUAL quotient, all global maps, homotopy, retraction and group theorem always use the given arbitrary phi(u,y). The y coordinate remains unchanged in radial pushing/normalization; on the attaching boundary the proof uses the genuine equality `Handle.cell phi (attachingInclusion(u,y)) = Handle.lower phi (phi(u,y))`. A continuous genuinely y-dependent example is explicitly proved, so this cannot be confused with the old coreProjection special case.

Exact principal unchanged reference source hashes are stored in verification.json. Final new7 source SHA values and actual build/audit records are separate. Prior failed source attempts/logs are preserved; no old library is rebuilt.
