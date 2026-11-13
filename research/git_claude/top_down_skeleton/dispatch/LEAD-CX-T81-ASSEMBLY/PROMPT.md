# LEAD-CX-T81-ASSEMBLY (follow-up from the lead, 2026-11-11): prove the reduction R2 and the conditional Theorem 8.1

You proved `majorantTransport_holds` and `annularCollarGluing_holds` and reviewed the whole-model statements. All
eight obligations of the handle model except the majorant restriction are proved and accepted. The unprovable
`majorantOpenRestrictionTarget` was replaced by `annularMajorantTarget`; the revised reduction
`idealTheorem81ReductionR2Target` is frozen in
`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_handle_annular_majorant/source/` (read `SPEC.md` there, sections
"Exact old use" and "Reduction R2"). Another session is proving `annularMajorantTarget` now; a third reviews the two
statements. Your task is the reduction and the assembly, so that Theorem 8.1 for the ideal design follows the moment
`annularMajorant_holds` exists.

## Boundaries (no sandbox; binding)
- Write ONLY inside the NEW scope `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_theorem81_assembly`
  (prepared and tested by the lead). Everything else is read-only. No Git state changes, no installs, no config or
  environment edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe). First run `python3 dev/probe/run.py dev/probe/Imp.lean`:
  it passes and shows that the R2 target and the ten proved premises are importable together under these module
  names: `IdealStepThree` (`idealStepThree_holds`), `IdealAmbientRelation`, `IdealAmbientLocalization`,
  `AnnularSaturation`, `HandleTypeIIIFlat`, `HandleQuotientTopology`, `AmbientManifold`, `MajorantTransport`,
  `AnnularCollarGluing`, `SingleFlatCellCompletion`. Caps 240 s / 8 GiB: split modules, never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. Frozen statements must not change.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module and
  write the last error and your diagnosis in `HANDOFF.md`.
- Guidance below may be weakened or restated; the frozen targets may not. If a sentence of this brief is false, say
  so in `HANDOFF.md`, repair and continue.
- The original theorem stays INCOMPLETE. Theorem 8.1 for the ideal design is one link (link 4 of the chain in
  `/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_review_threading/REVIEW.md` section (d)).

## Deliver, in this order
1. Module `IdealTheorem81ReductionR2`: `idealTheorem81ReductionR2_holds : idealTheorem81ReductionR2Target`
   (namespace `Poincare4D.IdealHandleModel`). Proof plan: `PROOF_DAG.md` and `SPEC.md` of
   `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_ideal_handle_model` and section (e) of the review
   `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_review_handle_model/REVIEW.md`, with premise 8 replaced:
   - quotient existence and properness of every handle quotient `q`: `handleQuotientTopologyTarget` (it needs
     `idealAmbientRelationTarget`);
   - choose a metric Ambient quotient `qa` by the first conjunct of `idealAmbientLocalizationTarget` (it needs Step 3
     and the unpacked `AdmissibleDesign`);
   - `annularMajorantTarget` gives
     `MajorantNearHomeomorphismRel (imageRestriction qa annularDomain) (Subtype.val ⁻¹' coreUᶜ)`;
   - transport it through the chart `chart : Annular → Handle` and the comparison homeomorphism
     `↥(qa '' annularDomain) ≃ₜ ↥(q '' annularImage)` of `handleQuotientTopologyTarget` by `majorantTransportTarget`,
     and weaken the relative set to `Subtype.val ⁻¹' protectedCollar` (the chart sends `‖w‖ ≥ 7/2` to the protected
     collar; `7/2 ≥ 3`). You need a homeomorphism `Annular ≃ₜ ↥annularImage` induced by `chart`: take it from the
     sanity module `IdealHandleSanity` if it is there, otherwise prove it;
   - `annularCollarGluingTarget`, then `singleFlatCellCompletionTarget` with `C = typeIII`, `A = protectedCollar`
     (`typeIIIFlatTarget`; disjointness: `‖z.1‖ ≤ 3 < 7/2`);
   - the second conjunct of `idealTheorem81Target` (a homeomorphism onto the canonical `Quot` that equals the
     projection on the protected collar): from one majorant approximation of a metric realization and the
     homeomorphism between that realization and the canonical quotient (both have the quotient topology and the same
     fibres).
   If a premise of the frozen R2 turns out to be insufficient, do NOT change R2: record the exact gap with the
   smallest additional statement that would close it, and prove everything else.
2. Module `IdealTheorem81Conditional`:
   `idealTheorem81_of_annularMajorant : annularMajorantTarget → idealTheorem81Target`, obtained by applying
   `idealTheorem81ReductionR2_holds` to the ten proved premises listed above (this is also the instantiation of the
   Ambient statements with `idealStepThree_holds` that nobody has compiled yet).
3. An audit module that THROWS unless both theorems have exactly these types (compare with `mkConst` of the frozen
   targets, respectively with the arrow built from them), the targets come from modules
   `IdealTheorem81ReductionR2Target`, `AnnularMajorantTarget`, `IdealHandleTargets`, every constant of your modules is
   safe and on the three standard axioms, and `idealTheorem81_of_annularMajorant` consumes
   `idealTheorem81ReductionR2_holds` and each of the ten premise proofs (follow generated auxiliary constants).
4. `REPORT.md` (what is proved, receipts with exit codes, failures, line counts) and `HANDOFF.md` (status
   DONE / PARTIAL / BLOCKED, sha256 of every file, failed-build counts).
Work module by module, each officially compiled before the next. Continue until the audit passes; stop early only
on three strikes or a concrete mathematical obstruction (then give the exact missing statement).
Final message: status, exit codes, the path of `HANDOFF.md`.
