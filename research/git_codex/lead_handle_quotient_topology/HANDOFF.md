# HANDOFF — LEAD-CX-OB-QUOTIENT

**Status: DONE.** Exact frozen target proved and audit passed. The original theorem remains INCOMPLETE.

Scope: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_handle_quotient_topology`. Claude remains lead.

```lean
Poincare4D.IdealHandleModel.handleQuotientTopology_holds
  : Poincare4D.IdealHandleModel.handleQuotientTopologyTarget
```

The complete target is proved with no added hypotheses and no frozen-source changes. The signature retains its leading c1 premise; actual proved c1 is consumed. No Step3 or whole-handle recognition hypothesis is used. REPORT.md explains the construction and scope.

## Official endpoints and failed-build counts

| Module | Receipt | Exit | Failed official builds | Failed probes |
|---|---|---:|---:|---:|
| AuditHandleQuotientTopology | build/AuditHandleQuotientTopology-001.json | 0 | 0 | 0 |
| HandleAnnularComparison | build/HandleAnnularComparison-001.json | 0 | 0 | 0 |
| HandleCompactGeometry | build/HandleCompactGeometry-001.json | 0 | 0 | 1 |
| HandleCompactRelation | build/HandleCompactRelation-001.json | 0 | 0 | 1 |
| HandleEnds | build/HandleEnds-001.json | 0 | 0 | 0 |
| HandleKernel | build/HandleKernel-001.json | 0 | 0 | 0 |
| HandleMetricQuotient | build/HandleMetricQuotient-001.json | 0 | 0 | 0 |
| HandleQuotientTopology | build/HandleQuotientTopology-001.json | 0 | 0 | 0 |

All eight official builds exit0; no watchdog kills. Imp probe also exits0. All modules were compiled officially before proceeding to the next; this handoff was updated after each. The final audit covers all 89 constants in the seven proof modules, including generated/private declarations, and reports only the standard three transitive axioms. Exact frozen type and IdealHandleTargets provenance are checked by a throwing run_cmd gate.

Last failed Lean compile: probe006 HandleCompactRelation, exit1. The three errors were ambiguous subtype coercions in congrArg Subtype.val; explicitly typing the coercion as ClosedHandle → ℂ × ℂ fixed them. Successful probe007 and official001 supersede it. Earlier probe004 geometry failure was a namespace/API application issue fixed by probe005. Full retained failures and every receipt are in REPORT.md.

## What the next reader should check

1. The compact auxiliary relation is diagonal ∪ central-cell-square ∪ transported compact Ambient kernel. Zero-height preservation makes it transitive across the central seam; one-height preservation makes the deleted outer boundary saturated. Check compact_rel_on_handle for exact equality with the frozen generated relation.
2. Metric/proper quotient construction uses the proved compact kernel and quotient-support tools, then restriction to a saturated open subset, not compactness of H. Quotient uniqueness transfers properness to every metric realization.
3. The annular homeomorphism is obtained from two quotient maps with exactly the same kernel and the literal chartRangeHomeo; its equation is the exact frozen commuting equation. The collar is singleton by strict norm<3 support, and the central fibre is exactly the product cell.

## Leaf lemmas for a weak prover

None pending. Every required auxiliary is proved. The unproved remaining Theorem8.1 obligations, actual heightwise branch comparison, beta side and original theorem are outside this task. This proof supplies no actual Casson recognition or prescribed consumer collar normalization.

## Hashes

Primary authored sources and report SHA256 are below. ARTIFACTS.sha256 hashes every created/generated file, including this HANDOFF, all receipts, snapshots, logs, probe files and objects; it excludes only itself and the three unchanged prepared environment/runner files. There is no recursive self-hash claim.

| File | SHA256 |
|---|---|
| source/AuditHandleQuotientTopology.lean | `a49659d37dce1534bb5ecb5308d5876ed80b5288e3ac7ed9ca76db4fa0c21bf9` |
| source/HandleAnnularComparison.lean | `70b50e12b603983db030b6e5b32a8499ce2c7b1104bbdc57a4faaa7ca189dadb` |
| source/HandleCompactGeometry.lean | `5a984d5e4deeecce7b9f2af58d471d5aebe2b8402c366b3772cf13ef3170a7d5` |
| source/HandleCompactRelation.lean | `9386dfa5d8c833d1d6ece515e7a2ca6ea32f6a8f021a38c16dced0dbe0bcbc9f` |
| source/HandleEnds.lean | `b6ebe5138014e0273ef8f83da84c4b2a8970b5cc1d33c68411565847f0da3b4c` |
| source/HandleKernel.lean | `34a5b0874f8930fca7c16535770e5d4e067cf91bf2d8adff95626170c0aeed87` |
| source/HandleMetricQuotient.lean | `63b64cb6087e12f16136216c4ace5b23b3fd28ad46b2820fe8bb11cab9faf72c` |
| source/HandleQuotientTopology.lean | `1b16f95bd3fbaf2b5c0f5d7acf2eed33462737c41d48690841dc35eeeeccaaf4` |
| REPORT.md | `45b8181938f89f25a973c70bdd74b9214a0690e02b5aa200542036be7e6cc0b8` |

The final exact-type/axiom audit is build/AuditHandleQuotientTopology-001.json, exit0. Current sources, latest official snapshots and objects match their receipts. All final artifact hashes were verified. No writes outside this scope or Git state changes occurred.
