# LEAD-CX-ROWS34-LEAVES

All four leaves and the throwing audit are complete and author-compiled. Claude leads. Theorem 5.1 and `poincare_4d_topological` remain incomplete. Independent semantic review is pending.

## Delivered results

All names are in `Poincare4D.Thm51Rows34`. Exact types and proof descriptions are in REPORT.md.

| Leaf | Source | Result | Official receipt | Exit |
|---|---|---|---|---|
| A1 | `source/R34SpineConverse.lean` | `spine_pushforward`, `rootSpine_pushforward` | `build/R34SpineConverse-001.json` | 0 |
| A2 | `source/R34LowSpinePi1.lean` | `lowSpinePi1_of_noTerminal` | `build/R34LowSpinePi1-001.json` | 0 |
| A8 | `source/R34CylinderSphere.lean` | `cylinderSphereHomeomorph` | `build/R34CylinderSphere-001.json` | 0 |
| B1 | `source/R34ZeroNegligible.lean` | `zeroInternal_negligible` | `build/R34ZeroNegligible-001.json` | 0 |
| Audit | `source/R34LeavesAudit.lean` | exact types, safe/std3, explicit closure walks | `build/R34LeavesAudit-001.json` | 0 |

The audit checks all 122 declarations of the four mathematical modules, with 83,340 transitive constants. It also walks each of the five named roots independently. Every root has exactly `propext`, `Classical.choice`, `Quot.sound`. Unknown constants throw. Owned compiler overrides, unsafe/partial declarations and owned axioms throw.

## Remaining mathematical gap

A2 retains `CoreCassonTarget.NoTerminalVertices T`. The frozen `lowSpinePi1Target` asks for the weaker `LowNonterminal T 2`. The bridge remains open and is described in REPORT.md.

B1 uses the corrected inward-base/outward-normal homotopy. Its endpoint is the rim circle over base zero. It proves a path-connected exterior and a homotopy equivalence whose forward map equals the literal exterior inclusion.

## Attempts and resource limits

| Leaf | Failed official builds | Failed probes | Passing probe |
|---|---|---|---|
| A1 | 0 | 1 | 005 |
| A2 | 0 | 4 | 010 |
| A8 | 0 | 2 | 013 |
| B1 | 0 | 5 | 019 |
| Audit | 0 | 0 | 020 |

Failed probes remain archived under `dev/probe/runs/`. All errors were repaired before official builds. The largest official peak RSS was below 4.6 GiB. Every official build stayed within 240 seconds and the supplied 8-GiB/8-million-heartbeat caps.

## Files and next consumer

PLAN.md records the exact A1 statements before implementation. REPORT.md gives all result types, proof routes, hypothesis gap and verification counts. Every official receipt binds the current source snapshot and object bytes. All supplied objects are in `objects/`.

The lead can review and import these four modules. Removing A2's all-level nonterminal hypothesis remains a separate leaf. The full original theorem remains incomplete.
