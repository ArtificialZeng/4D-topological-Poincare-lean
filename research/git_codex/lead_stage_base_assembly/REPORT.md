# LEAD-CX-STAGE-BASE-A5 — PARTIAL / conditional scaffold

The requested theorem from the frozen leaves alone is **not completed**. There is an officially compiled conditional `Poincare4D.SBA5.stageBase_of_leaves`, but its last hypothesis is the extra `AssemblyResidualTarget`, which still includes substantial unfinished A5 construction work. It is not merely the known `parentChart_base` omission. No inhabitant of that extra Prop is supplied. The original `poincare_4d_topological` remains INCOMPLETE.

## Deliverables

| Item | Status |
|---|---|
| PLAN.md | Field-by-field suppliers and observed dispositions recorded |
| SBA5Transport.lean | Official exit 0: exact A4 witness extraction, common width, literal parent/child gluing, core trace equality, seam, child, child_interior, parent |
| SBA5Gluing.lean | Official exit 0: periodicity and parent-parent injectivity |
| SBA5AtlasTransport.lean | Official exit 0: open-subset transport preserves compatibility; A1 supplies a covering raw block atlas by adding canonical interior charts |
| SBA5ChildInjectivity.lean | Official exit 0: child coordinate and child-child injectivity modulo integer phase |
| SBA5Injectivity.lean | Official exit 0: cross-side equality excluded using adjacent_block_equal_iff and the outer-radius calculation; full injectivity proved |
| SBA5Base candidate | STOPPED at three failed probes; no official receipt or accepted object |
| SBA5Gap.lean | Official exit 0; bytes frozen in GAP_FREEZE.sha256; residual interface only |
| SBA5Assembly.lean | Official exit 0; fills every SeamCollar field from proved fields plus explicit residual record; StageBase comes from residual hypothesis |
| SBA5Audit.lean | Throwing audit; official result and counts below |

## Exact final theorem hypothesis list

`Poincare4D.SBA5.stageBase_of_leaves` has, in order:

1. `Poincare4D.SBase.A1`
2. `Poincare4D.SBase.A4`
3. `Poincare4D.ParentCollarLead.pcollA2Target`
4. `Poincare4D.ParentCollarLead.pcollCornerSmoothTarget`
5. `Poincare4D.ParentCollarLead.pcollA3OutsideTarget`
6. `Poincare4D.ParentCollarLead.pcollA3JunctionTarget`
7. `Poincare4D.ParentCollarLead.pcollParentHalfTarget`
8. **`Poincare4D.SBA5.AssemblyResidualTarget` — extra, OPEN.**

Conclusion: `Poincare4D.SmoothStageLead.stageBaseTarget`.

The A3 and parent plug hypotheses are forwarded unchanged to the residual interface. Their use does not constitute a proof that they imply the missing relative fields. `smoothStage_of_leaves` has exactly the same eight hypotheses and concludes `smoothStageTarget` via the accepted rounding/reduction.

## Remaining fields / exact extra Prop

`AssemblyResidualTarget` takes the exact frozen local smoothness, outside, junction and parent plug Props; for every Stage, raw block atlas family, and families of ParentCollar/A4 ChildHalf witnesses, it requests a StageBase and `CollarRemainder` for each seam at the fixed map `glued` and fixed width `min P.epsilon C.epsilon`.

`CollarRemainder` contains exactly:

- phase-window `emb`;
- `off_seams`, `off_others`, `boundary`;
- `parentChart`, `parentChart_source`, `parentChart_apply`, `parentChart_base`;
- `childChart`, `childChart_source`, `childChart_apply`, `childChart_base`.

The actual StageBase is also still in the residual Prop. These obligations are explicitly **unfinished proofs**, not a claim that every one is logically absent from the frozen leaves. Only `parentChart_base` is expressly excluded by the frozen parent plug; additional compatibility construction must still be checked. This run therefore does not meet the intended leaf-exact A5 completion criterion.

## Three-strike stop

`dev/probe/SBA5Base.lean` was tried in runs 011, 012, 013. The last remaining error is line 109: raw membership cannot be obtained by definitional `change` from membership in `(e.subtypeRestr hU).source`. The existing theorem `OpenPartialHomeomorph.subtypeRestr_source` is the relevant next rewrite to inspect. No fourth attempt was made and the failed candidate is not imported by any accepted module. Other obligations in the candidate elaborated, but that does not make the module a proof.

## Verification and provenance

All official commands are `python3 environment/build.py MODULE`; all probes are through `python3 dev/probe/run.py`. No dependency rebuild, network, sub-agent, Git mutation, environment edit or write outside the authorized scope was performed. Official receipts and source snapshots are only in build/. Source hashes are frozen in SOURCE_FREEZE.sha256; the gap has its separate GAP_FREEZE.sha256. INPUTS.json records the read-only source/object hashes of the principal frozen suppliers. The transport receipt has a harmless deprecated `if_neg` warning.

The audit checks every declaration in the seven accepted mathematical modules, including generated declarations, plus its exact-type theorem. Owned declarations reject axioms, unsafe, partial and implemented_by. Its explicit transitive walk follows types, opaque bodies, inductive constructors and recursor RHS; every unknown constant throws. Closure constants reject unsafe/partial and nonstandard axioms. Imported Lean core compiler implementation mappings are not classified as new mathematical axioms (probe 020 exposed Lean.Name.num); no owned mapping is accepted. The frozen gap must remain a Prop-valued definition and no owned unconditional inhabitant is allowed. The final theorem must retain the explicit residual hypothesis.

## Final official results

| Module | Receipt | Exit |
|---|---|---|
| SBA5Transport | build/SBA5Transport-001.json | 0 |
| SBA5Gluing | build/SBA5Gluing-001.json | 0 |
| SBA5AtlasTransport | build/SBA5AtlasTransport-001.json | 0 |
| SBA5ChildInjectivity | build/SBA5ChildInjectivity-001.json | 0 |
| SBA5Injectivity | build/SBA5Injectivity-001.json | 0 |
| SBA5Gap | build/SBA5Gap-001.json | 0 |
| SBA5Assembly | build/SBA5Assembly-001.json | 0 |
| SBA5Audit | build/SBA5Audit-001.json | 0 |

SBA5Audit-001: owned=121; theorems=72; closure=82178; exactly propext, Quot.sound, Classical.choice. Source, snapshot, object and log hashes verified against every official receipt; both freeze manifests verified. No failed SBA5Base object exists. Final verification is recorded in VERIFICATION.json.
