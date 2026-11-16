# H456 owner adoption — RR4-3 / RR4-4 / RR4-5

Status: migration in progress; no owner files changed. Original theorem INCOMPLETE.
All paths below resolve under /Users/zeng/Lean4D-worktrees/claude-q/research/git_claude.
The replacement frozen sources are local to this task; adoption remains Claude's decision.

## Quantification and normalization change

The new H4StatementR4/H5StatementR4/H45StatementR4 quantify JointExportR4 and PackageR4, then project PackageR4.toR3. They do not assert that every old FlowExportR3/PackageR3 admits the stronger joint export. This restriction is the accepted H3 revision-4 normalization and same-export design, not a proof of its existence. Likewise, both new H6 action domains require normalized initialEmpty and final geometric data; no arbitrary old action is silently placed in that domain.

## H4 / H5 consumer changes

- lead_h45_design/source/H45Target.lean:121–132: reuse H4Output through PackageR4.toR3, including J.toLegacy returned families and MinusReturned d.base. H4 requests and threading/return hypotheses are unchanged.
- lead_h45_design/source/H45Target.lean:201–232: replace BSide by OneMoveActionR4 plus the existing Whitney boundary condition. Delete plus_transport: final plus spheres are honest flow pushes, not global images of nonspherical K carriers.
- lead_h45_design/source/H45Assembly.lean:158–203: switch ofOneMove/toOneMove/asOneMove to R4. Support is already stored by the action; no extra support assumption is needed to project it.
- lead_h45_design/source/H45Target.lean:237–272: keep XSide and complex delta as intermediate geometry, and add FinalBeltDataR4, embedding, M2-level and FinalPairingR4 fields to H5 output. These are new OPEN producer obligations, not theorems of AlongFlow. Transfer both matched transverse crossings and unmatched disjointness to final belts.
- lead_h45_design/source/H45Assembly.lean:230–288: keep the conditional complex port with whole-motion support, boundary, level and abstract whitney_formula hypotheses. Rename its ascending adapter to complexAscending. The new H6-facing action carries final belts; its finalAscending is their range for every column. Do not assert global equality with the complex carriers. The old SAME-sets comment applies only to the intermediate complex port.

## Both H6 consumers

- lead_h6_one_chunk/source/OneChunkTarget.lean:129–235 and lead_h2_export_r5/source/H2R5PortOneChunk.lean:132–238: thread a final-belt action through exchange, product, finite iteration and certified-chunk interfaces.
- Replace the honest-only ascending_eq with the all-column presentation.beltSphere = range(belt(twoIndex j)) equation. Kept points and their standard transverse data must refer to those final belts.
- Preserve exchange carriers, threeIndex/twoIndex, matching_eq, descending_eq, side_eq, side_chart_eq, successor additions and all existing product/seam/trajectory conclusions.
- Derive removed 0 = empty by finite-index elimination using the actual normalized initialEmpty input; do not assume the removal equation itself. Arbitrary old blueprints are not normalized by this adapter.
- BlueprintR3 (original H6) and BlueprintCore (port H6) are different types. A parallel legacy sphere-belt interface is needed unless a genuine whole-data transport is supplied; no definitional coercion is claimed.
- lead_h2_export_r5/dev/port/gen.py:22,45: adopt through the original generator input and the blueprint binder replacement; do not patch the generated owner port file directly.

## Explicit limits

The revised existence targets require new final geometric data and initial normalization. Old existence targets alone do not supply those data or the all-column presentation equation. Adapters must retain the extra premises. No H2/H3/H4/H5/H6 geometric producer or unconditional Poincare theorem is proved by this migration.

## Frozen local implementation map

- source/H456H4H5.lean:23 H4 projection; :26 typed returned-family/minus bridge; :28 original H4 assembly reuse.
- source/H456H4H5.lean:36 R4 B-side; :50 H5 output; :59 explicit H5 assembly; :84 conditional complex port; :120 renamed complex ascending equation; :131 conditional portH5; :142 transferred final delta; :164 R4 quantified statements.
- source/H456H6.lean:34 legacy normalized action; :92 derived removal; :105 migrated chunk; :126 and :148 same-triad adapters; :186 migrated targets; :225 certified chunks.
- source/H456H6.lean:265 port normalized action with actual H3 belt data; :328 derived removal; :341 migrated chunk; :362 and :384 adapters; :422 targets; :461 certified chunks.
- source/H456H6.lean:504 actual H5-to-H6 action; :515 final-belt carrier equation; :518 derived initial removal; :521 initial exchange with addition retained.

The legacy H6 action is the consumer projection of final geometry: its fields do not repeat H3-specific AlongFlow/phase laws, whose types depend on BlueprintCore. Those must still be produced on the original blueprint side or transported by a genuine full-data adapter before claiming a full legacy H5 producer. This task supplies no such transport or producer.

- source/H456Gate.lean:92 compiles the revised H45→H6 statement with support/boundary/level/whitney_formula explicit; :100 checks the actual final-belt equation; :115 checks every presentation column; :118 checks transverse kept points; :129 checks initial exchange with successor addition retained. The unchanged R3 regression occupies :5–47.
