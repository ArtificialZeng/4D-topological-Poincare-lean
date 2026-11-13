# FINAL R2 HANDOFF — StageBase built; A5 conditional

Authority remains Claude. Scope and all original boundaries were respected. No network, sub-agents, Git mutation, environment edit or supplier write occurred. R1 modules and original freeze manifests are byte-for-byte preserved. The original Poincare theorem remains INCOMPLETE.

## Concrete result

SBA5BaseR2 constructs `BaseR2.baseOfA1 T m hA1 : StageBase T m` from SBase.A1 alone. `stageBaseData_of_A1R2` has precisely that one hypothesis. Canonical interior charts and A1 boundary charts are restricted away from all closed seams and transported through the A0 open embedding. Every StageBase field has its own small lemma.

SBA5AssemblyR2 re-bases all parent data onto ParentCollarR2 and the exact R2 A2/junction/plug targets. The actual base is constructed internally. All collar fields are proved/constructed except the three residual families below. R1's false junction statement is not used: the final throwing audit checks the entire new theorem-root closure for forbidden R1 constants.

## Exact final theorem

`Poincare4D.SBA5.stageBase_of_leavesR2` concludes SmoothStageLead.stageBaseTarget with exactly these hypotheses:

1. Poincare4D.SBase.A1
2. Poincare4D.SBase.A4
3. Poincare4D.ParentCollarLead.pcollA2TargetR2
4. Poincare4D.ParentCollarLead.pcollCornerSmoothTarget
5. Poincare4D.ParentCollarLead.pcollA3OutsideTarget
6. Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2
7. Poincare4D.ParentCollarLead.pcollParentHalfTargetR2
8. Poincare4D.SBA5.R2.CollarResidualTargetR2 — extra, OPEN.

The SmoothStage corollary has the same eight hypotheses. The unchanged corner/outside A3 statements and the R2 junction statement are forwarded explicitly to the remaining interface. No claim is made that the frozen leaves alone close A5.

## Remaining frozen interface

`source/SBA5GapR2.lean`, frozen in GAP_R2_FREEZE.sha256, requests only joint selection of valid leaf witnesses with:

- phase-window IsOpenMap for the fixed glued map;
- parentChart compatibility with the concrete A1 base;
- explicit childChart compatibility with that same base.

Continuity and strict window injectivity are proved; they turn IsOpenMap into the required IsOpenEmbedding. Halves and parent-chart existence are supplied by the proved A4/A2R2/plugR2 transports. Boundary, seam avoidance, other-seam avoidance, traces, periodicity, injectivity, child/parent formulas and both piece-chart source/apply constructions are proved. The final residual permits a suitable choice of leaf witnesses rather than requiring every admissible profile to work. It supplies no StageBase or arbitrary collar-map replacement. No residual inhabitant is provided.

## Official verification

All eleven new official module builds return exit 0. Final GapR2 and AssemblyR2 are -002; the other nine are -001. Exact receipts are in REPORT.md and VERIFICATION_R2.json. Audit: 234 owned constants, 145 theorem declarations, closure 82,430; new theorem-root closure 82,316; exactly propext, Quot.sound, Classical.choice. Unknown constants throw; owned unsafe/partial/axiom/implemented_by declarations throw; unsafe/partial or non-std3 closure dependencies throw. The new-root closure contains no R1 collar, R1 A2/junction/plug target, R1 assembly theorem or old residual.

Current source/snapshot/object/log hashes, R1 and R2 source/gap freeze manifests, and frozen input hashes all match. Only SBA5BaseR2 has a harmless unused-tactic warning. No failed module was consumed as proof.

## Attempts and provenance

BaseR2: probe 023 success. TransportR2: 024 success. IncidenceR2: 025/027 failed, third probe 032 succeeded; no fourth attempt. ChildChartsR2: 026/028 failed, third probe 029 succeeded. OpenSeamsR2: 030 failed, 031 succeeded. AvoidanceR2: 033 success. BoundaryR2: 034 success. TopologyR2: 035 failed, 036 succeeded. Gap/Assembly first probes 037/038 succeeded; a weaker existential witness selection was then checked in 040/041 and officially rebuilt -002. Audit probes 039 and final 042 both passed; final official audit -001 passed. All runs stayed under the prepared caps.

The old failed SBA5Base candidate remains untouched and uncompiled. The new module name was explicitly authorized in this continuation. REPORT_R1.md preserves the previous report; HANDOFF_CHECKPOINT_HISTORY.md preserves per-module checkpoints. INPUTS_R2.json records principal read-only suppliers. No new task allocation or proof-route authority is asserted here.
