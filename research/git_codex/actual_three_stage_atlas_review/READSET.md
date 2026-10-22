# Bounded read set

All paths below use author repository `/Users/zeng/Lean4D-worktrees/claude`, Git snapshot `ff5806706`; full commit and per-file SHA256 are in SOURCE_EVIDENCE.json. No whole-bank scan or recompile.

| File | Read range/purpose |
|---|---|
| actual_three_stage_smooth_atlas/source/SmoothAtlasTarget.lean | whole248lines; actual original definitions, all4rawtargets |
| source/KinkCharts.lean | whole562lines; quotient continuity/openness/injection and signed overlaps |
| source/BlockAtlas.lean | whole518lines; explicit model chart, generic actual atlas and actual block instantiation |
| source/MarkedAtlas.lean | whole442lines; original openW, off-spine charts, exact marking/inverse |
| source/AuditSmoothAtlas.lean | whole; origin/safety/axiom enumeration and3expandedconsumers |
| REPORT.md / TARGET_FREEZE.sha256 | current scoped author claims and frozen raw source |
| actual_torus_product_neighborhood/source/InnerChart.lean | lines43–148,305–340 signatures; true quotient openness/actual off-spine product |
| same/source/TorusNeighborhoodTarget.lean | lines1–160; actual collar/innerOpenPoint and original radii |
| actual_distinguished_torus_pi1/source/TorusEmbedding.lean | lines1–46; actual blockIn embedding |
| actual_three_stage_meridian/source/ThreeStageMeridianTarget.lean | literal prefix/core/spine/attach-cylinder definitions, no topology replacement |
| native_torus_generator_immersed_cap/source/ImmersedCapTarget.lean | lines1–125; actual cutLoop/nullhomotopy consumer |
| stable435/formal/Poincare4D/FiniteKinkBoundaryDefs.lean | lines1–80; original boundary subtype/trace predicate |
| stable435/formal/Poincare4D/Freedman/Casson/TreeRealization/InfiniteCorrectedBlockQuotient.lean | lines1–87; actual EqvGen quotient and derived comparison |

Build evidence read: accepted Target001/Kink001/Block001/Marked002/Audit003 JSON+logs+source snapshots, historic Marked001warning JSON/log. Only5currentowned .olean files hashed; original upstreambank objects not rehashed.
