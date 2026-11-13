# FINAL HANDOFF — continuation 2 PARTIAL / BLOCKED

Authority remains Claude. No accepted R1/R2 source, frozen target or manifest was changed. No network, sub-agent, Git mutation, installation, environment edit or write outside this scope occurred. The original Poincare theorem remains INCOMPLETE.

## Completed part (a)

`Poincare4D.SBA5.R2.collarOpenness_holds` in source/SBA5ResidualR2OpenCover.lean proves `CollarOpenness s H` for every seam s and every valid R2 Halves H. The exact input is the structure H; there is no new A1, A3 or openness hypothesis. It constructs the closed-child open embedding including depth zero, proves exact parent/child block preimage identities and uses the finite compact closed block cover. All previous continuity/injectivity fields now give full CollarEmbedding without a residual openness assumption.

## Blocked parts (b)/(c)

The proposed literal-chart reduction requires a chart-shape or actual raw-transition certificate for the SELECTED atlas used in BaseR2.baseOfA1. The accepted RawAtlas type stores exactly I/chart/cover/good/compat. The A1 literal-shape conjunct was discarded by rawAtlas_of_A1; rawOfA1 uses Classical.choice of Nonempty of that weaker type. The prior description that this selection retained the particular literal A1 family was not justified. The accepted StageBase result is valid, but that certificate is not in its selected atlas type.

SBA5ResidualR2Choice formally checks proof-insensitivity of that selection. SBA5ResidualR2Transport proves the exact raw-compatibility-to-selected-base reduction and the completed A4 normal-chart transport. They do not invent a NormalChart/literal-shape premise for an arbitrary selected chart. SBA5ResidualR2Certified constructs a stronger CertifiedRawAtlas from the SAME frozen A1 and proves its selected value retains its literal/canonical certificate. This is a reviewable repair candidate, not an equality with the old chosen value and not a replacement of the frozen consumer.

See BLOCKER_RESIDUAL_R2.md for exact source locations and limits. This is not a compiled counterexample or a non-derivability theorem for the residual. The direct literal, interior GoodChart and retained-certificate routes were examined; the current frozen selected-family comparison is not proved. Under the non-interactive blocking instruction, compatibility work stops at this interface issue rather than changing the frozen target or hiding a new assumption.

## Exact remaining target

SBA5ResidualR2Reduction proves `CollarResidualTargetR2 ↔ CompatibilityOnlyTargetR2`, which removes the now-proved openness field and leaves exactly the two compatibility families against the unchanged base. Neither side is inhabited in this delivery. No `collarResidualTargetR2_holds` or `stageBase_of_leavesR3` is asserted.

The final available full assembly remains the accepted `Poincare4D.SBA5.stageBase_of_leavesR2`, with EXACTLY:

1. Poincare4D.SBase.A1
2. Poincare4D.SBase.A4
3. Poincare4D.ParentCollarLead.pcollA2TargetR2
4. Poincare4D.ParentCollarLead.pcollCornerSmoothTarget
5. Poincare4D.ParentCollarLead.pcollA3OutsideTarget
6. Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2
7. Poincare4D.ParentCollarLead.pcollParentHalfTargetR2
8. Poincare4D.SBA5.R2.CollarResidualTargetR2 — still OPEN.

Conclusion: SmoothStageLead.stageBaseTarget. The same-gap SmoothStage corollary is unchanged. No renamed compatibility hypothesis is presented as a residual-free R3 theorem.

## Official builds and audit

All seven new modules have -001 official receipts with exit 0: Choice, ChildClosed, OpenCover, Transport, Certified, Reduction and Audit (each prefixed SBA5ResidualR2). The exact receipt paths are listed in REPORT.md and VERIFICATION_RESIDUAL_R2.json.

Throwing audit: 308 owned constants, 195 theorem declarations, closure 82,681; new-root closure 81,845; exactly propext, Quot.sound, Classical.choice. Unknown constants throw; all owned declarations are safe/total/axiom-free with no implemented_by; unsafe/partial or non-std3 closure constants throw. The new-root closure has no forbidden R1 dependency. Exact-type checks also verify the now-completed SBase.a4_holds and pcollCornerHomeo_holds suppliers. The audit confirms exactly five weak RawAtlas fields and rejects any unexpected residual inhabitant or R3 claim.

All final source/snapshot/object/log hashes, unchanged R1/R2 source/gap/input freezes, the six new source freezes and current supplier source/object hashes verify. No new module reached three failed attempts. The only failed probes were ChildClosed 046 (then 047 passed), OpenCover 048 (then 049 passed), Audit 053 (then 054 passed); all official builds passed first attempt. All runs stayed under the prepared caps.

REPORT_R2_ACCEPTED.md preserves the previous report. HANDOFF_RESIDUAL_CHECKPOINT_HISTORY.md preserves per-module checkpoints. SOURCE_RESIDUAL_R2_FREEZE.sha256 and INPUTS_RESIDUAL_R2.json record current proof sources/suppliers. The original R1/R2 accepted consumer files remain unchanged. No new task allocation, priority change or interface revision is asserted; the certified-selection candidate is left for the lead's review.

# Continuation 3 checkpoints
Lead authorized certified-base revision. SBA5BaseR3 probe 058 and official -001 exit 0. The selected family retains CertifiedRawAtlas in its type, exposes rawFamily_literal, and only projects its raw field at baseOfRaw. Probe 057 confirms all three accepted PCS targets and SBase.a1_holds/a4_holds import; two guessed auxiliary coordinate names were unavailable and removed from the API probe. New gap is the exact R2 residual with the certified base substituted.

Continuation 3 checkpoint. SBA5GapR3 probe 059 and official -001 exit 0. Exact bytes frozen in GAP_FREEZE_R3.sha256. The new definition substitutes baseOfA1Certified into the existing residual. API probe 060 verifies all three accepted PCS producer theorems and a1_holds/a4_holds. ChartTools probe 061 had a local identity-restriction rewrite and a missing helper import, then 062 passed. It proves compatibility through inverse extensions and through canonical charts when the overlap avoids the boundary. Halves probe 063 exposed an unqualified Parent resolving to the R1 abbreviation. The next probe explicitly uses R2.Parent.

Continuation 3 checkpoints. ChildGeometry-001, RimFacts-001, RimCompat-001, OuterCompat-001 and ChildRaw-001 all officially passed. They prove all five A1-shape child compatibility cases, including rim eta up to normalRadius, plus canonical charts. ChildTransport probe 071 failed and timed out after unresolved implicit radius/section variables, 072 left one source-membership side goal, 073 passed. ChildTransport-001 official exit 0 proves the full Stage child/base compatibility for concrete childMap witnesses at the parent width. Halves-001 and ParentFacts-001 also pass. ParentFacts proves cutoff independence in an inner junction interval and flatness/smallness of profile derivatives at the attaching radius. ParentClip-001 passes and supplies a smooth clipping construction with a uniform derivative bound.

ParentExtension is STOPPED after three failed probes 080/081/082. Last remaining error is the real coefficient of the Lipschitz estimate versus the coercion of its NNReal coefficient at line 79. No fourth attempt or renamed retry is made. The candidate is preserved in dev/probe/SBA5R3ParentExtension.lean and is not consumed by an official module. This is one preliminary profile lemma, not the complete parent compatibility proof. Parent/base raw transitions remain to be proved.

ParentReduction probe 075 had a definitional rewrite mismatch, 077 passed, official -001 exit 0. It proves CollarResidualTargetR3 equivalent to a single parent compatibility family because the child family and openness are now supplied. Assembly probe 076 was premature before its dependency object existed, 079 passed. Conditional AssemblyR3 official build launched, retaining the explicit parent/residual input. No residual-free R3 theorem or two-hypothesis terminal is claimed. One initial batched inspection exceeded the 8 KB output limit, and subsequent inspection output was kept bounded.

AssemblyR3-001 official exit 0 confirmed. It supplies eight-premise stage/smooth targets and the three-premise terminal via accepted PCS producers. AuditR3 probe is next.

AuditR3 probe 083 failed because base_exact was declared a theorem returning StageBase data. The throwing walk also rejected the elaborator-generated failed-declaration placeholder. Changed the exact-type check to Nonempty (StageBase T m) for the next probe.

AuditR3 probe 084 completed both throwing closure walks successfully, then failed writing its probe object because the optional output argument included the already-prepended dev/probe/objs path. Probe 085 uses the documented basename SBA5AuditR3.olean. Another inspection printed the oversized LEAN_PATH before truncation, breaching the requested output cap. The report must disclose the output-cap breaches.

AuditR3 probe 085 exit 0. It checks 387 owned constants, 262 theorem declarations, closure 83,527 and R3-root closure 83,243. Both closures use exactly the three allowed axioms. New root closure excludes the R1 parent collar, old weak selected base, old residual and old assembly theorems. CertifiedRawAtlas has exactly raw/literal. The gap inhabitant and requested residual-free theorem names are absent. Official audit build follows with the same source bytes.

AuditR3-001 official exit 0 confirmed, peak RSS 4,815,456 KiB. Fifteen new official modules now have first receipts with exit 0. Final verification and R3 handoff are next.
