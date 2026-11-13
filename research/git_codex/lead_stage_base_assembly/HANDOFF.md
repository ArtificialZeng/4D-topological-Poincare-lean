# FINAL HANDOFF — PARTIAL / A5 still open

Authority remains Claude. No dispatch or state-changing Git operation was made.

The seven frozen leaf Props plus the explicit extra `Poincare4D.SBA5.AssemblyResidualTarget` imply `stageBaseTarget` in the officially compiled `source/SBA5Assembly.lean`. The same inputs imply `smoothStageTarget` conditionally. **This is not the requested leaf-only completion.** The original Poincare theorem is INCOMPLETE.

The extra Prop includes actual StageBase existence and all fields listed in `CollarRemainder`: emb, off_seams, off_others, boundary, parent and child piece charts/source/apply/base compatibility. It is much broader than parentChart_base. These are unfinished construction obligations, not a theorem of logical insufficiency of the frozen leaves.

All eight official modules, including the throwing audit, have -001 exit 0 receipts. The audit covered 121 owned constants / 72 theorem declarations / 82,178 closure constants, with exactly the three standard axioms. Source/snapshot/object/log SHA checks and both manifests passed. See REPORT.md and VERIFICATION.json for the exact hypothesis list and receipts.

`SBA5Base` stopped after three failed probes (011/012/013), with only the source-membership rewrite at line 109 still failing. The candidate is preserved at dev/probe/SBA5Base.lean and has no accepted object. No fourth attempt was made. Lead review can inspect the source-membership conversion and then the remaining geometric and relative-compatibility constructions. Do not import the failed candidate or discharge AssemblyResidualTarget by assumption silently.

GAP_FREEZE.sha256 freezes source/SBA5Gap.lean. SOURCE_FREEZE.sha256 freezes the seven successful mathematical sources. All writes stayed inside this authorized scope; suppliers and environment were unchanged.

---
Prior per-module checkpoints follow.

# A5 handoff checkpoint: Transport

SBA5Transport probe 004 failed (two elaboration issues), probe 005 succeeded. Official source copied unchanged; official build SBA5Transport-001 exit 0.

Proved: extract every frozen A4 conjunct into ChildHalf; choose common minimum width; define the adjacent parent/child glued map; prove positive width, width bound, parent membership, exact positive child coordinates, child interior formula, corrected seam trace, and equality of the two raw transports on the closed core. The trace equality uses the actual adjacent-block mark equality proved in A0.

Not yet proved: global periodicity/injectivity/openness and boundary/off-other-seams; StageBase atlas; relative piece-chart compatibility; final assembly. No unconditional stageBaseTarget or Poincare theorem claim. Continue in SBA5Gluing / SBA5Assembly.

SBA5Gluing-001 exit 0: periodicity on the whole seam model and injectivity modulo integers on the parent-parent branch. SBA5AtlasTransport-001 exit 0: restriction and transport along an open embedding preserves compatibility; exact A1 supplies a raw block atlas covering boundary and interior, with boundary reading and pairwise/canonical compatibility. Atlas probes: 007/008 failed, 009 succeeded (third construction attempt; module complete).

## SBA5Base STOPPED at three failed construction attempts
Probes 011,012,013. Last remaining error at line 109: membership in `(e.subtypeRestr hU).source` is not definitionally raw membership; a theorem-based rewrite using `OpenPartialHomeomorph.subtypeRestr_source` is needed. All other StageBase fields in that candidate elaborated, but the module as a whole DID NOT compile. No SBA5Base official receipt, no accepted olean, and no claim that StageBase was constructed. Candidate preserved in dev/probe/SBA5Base.lean; do not consume as proof. User three-strike rule forbids further edits to that module in this run.

SBA5ChildInjectivity-001 exit 0: explicit child coordinates are injective modulo integer phase; this transfers through outsideInclusion and blockIn to the positive-positive branch. No extra geometric hypothesis beyond positive delta and the A4 witness.

SBA5Injectivity-001 exit 0: full glued-map injectivity modulo integers. The cross-side case uses adjacent_block_equal_iff and proves a positive child point cannot equal any corrected outer mark.

SBA5Gap probe 017 exit 0. Its AssemblyResidualTarget deliberately records ALL unresolved A5 data: an actual StageBase, phase-window open embeddings, off-seam/other-seam avoidance, physical-boundary equivalence, parent/child piece charts and their relative compatibility. This is much broader than the parentChart_base omission in the frozen parent plug. It is NOT proved that these other residual fields are logically absent from the frozen leaves; they are unfinished construction work. The requested leaf-only A5 theorem has NOT been completed.

SBA5Gap-001 official exit 0; exact bytes frozen in GAP_FREEZE.sha256. SBA5Assembly probe 018 exit 0. Final theorem has seven exact frozen leaf Props plus the one explicit AssemblyResidualTarget. A conditional SmoothStage corollary uses the existing rounding/reduction, with the SAME remaining extra input.

SBA5Assembly-001 official exit 0. All seven successful mathematical module sources match their source-bound official receipts. SBA5Audit probe 019 failed on inferred meta-level counter type (MessageData rather than Nat); correcting within its three-attempt budget.

Audit probe 020 rejected an overstrict check of imported compiler mappings: Lean.Name.num has a core implementation mapping. No owned mapping was allowed or introduced. The final audit follows kernel type/body constants, constructors and recursor RHS, rejects every unknown/unsafe/partial constant and every non-std3 axiom; owned declarations additionally reject implemented_by. Core compiler execution mappings are not treated as new mathematical axioms. Third audit probe follows.

SBA5Audit probe 021 passed: 121 owned constants, 72 theorem declarations, explicit closure walk of 82,178 constants; exactly propext, Quot.sound, Classical.choice. Every unknown closure constant throws. All owned declarations are safe, total, axiom-free and have no implemented_by. Official audit build launched from byte-identical source.
