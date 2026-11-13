# A5 continuation 2 — PARTIAL / BLOCKED on selected-atlas compatibility

**Part (a) is proved. The frozen residual is NOT discharged and no R3 theorem is produced.** Parts (b)/(c) have precise transport reductions, but their use against the frozen selected base is blocked by a lost chart-shape certificate. See BLOCKER_RESIDUAL_R2.md for exact source locations, compiled choice facts and the certificate-retaining repair candidate.

## Proven modules

| Module | Exact result / scope |
|---|---|
| SBA5ResidualR2Choice | The weak rawOfA1 choice is insensitive to its Nonempty proof; this is not an equality with the supplied witness |
| SBA5ResidualR2ChildClosed | Open embedding of the entire closed child half, including depth zero, into the raw child block; explicit inverse on a relatively open outside target |
| SBA5ResidualR2OpenCover | `collarOpenness_holds` for every Halves witness: exact parent/child block preimages, no other block image, finite compact closed block-cover openness |
| SBA5ResidualR2Transport | Same-block raw transition compatibility implies compatibility with every transported base chart; completed A4 normal-chart compatibility transports for literal normal charts |
| SBA5ResidualR2Certified | From the exact frozen A1, constructs a stronger CertifiedRawAtlas retaining the A1 shape/canonical chart certificate. Diagnostic candidate only; no frozen consumer is changed |
| SBA5ResidualR2Reduction | Frozen CollarResidualTargetR2 iff the two compatibility families, with openness now supplied by its proved theorem |
| SBA5ResidualR2Audit | Throwing full-closure safety/std3 audit, exact-type checks, no R1 dependencies for new roots, and exact weak RawAtlas field check |

The openness proof assumes only `s : SeamIndex T m` and `H : Halves s`. It needs no A1 or extra A3 hypothesis. ParentCollarR2 already contains the parent-side open embedding; the closed child-side embedding is proved from its explicit A4 coordinate data. `SBase.a4_holds` and `ParentCollarLead.pcollCornerHomeo_holds` were probed and audited as available suppliers; the openness theorem does not need to re-assume their conclusions once H is given.

## Compatibility blockage and corrected prior description

RawAtlas has exactly `[I, chart, cover, good, compat]`. The A1 shape conjunct is discarded when proving Nonempty RawAtlas, and `rawOfA1` takes Classical.choice of that WEAKER type. The prior explanation that baseOfA1 directly retained the literal A1 family was not justified. The existing StageBase result is still valid; the type does not retain the certificate needed for the proposed boundary-compatibility proof.

No assertion is made that the frozen residual is false, that the selected atlas is incompatible, or that no other proof route could work. The unresolved point is an actual comparison/certificate for the selected raw boundary charts. Interior GoodChart compatibility and the completed A4 normal-chart theorem do not supply that comparison through the current interface. The new CertifiedRawAtlas construction demonstrates a concrete way to retain the missing data from the same A1. It is not substituted into BaseR2.baseOfA1.

## Final theorem and exact hypotheses

There is no `collarResidualTargetR2_holds` and no `stageBase_of_leavesR3` in this delivery. The latest available full assembly remains the accepted `Poincare4D.SBA5.stageBase_of_leavesR2`, unchanged, with exactly:

1. `Poincare4D.SBase.A1`
2. `Poincare4D.SBase.A4`
3. `Poincare4D.ParentCollarLead.pcollA2TargetR2`
4. `Poincare4D.ParentCollarLead.pcollCornerSmoothTarget`
5. `Poincare4D.ParentCollarLead.pcollA3OutsideTarget`
6. `Poincare4D.ParentCollarLead.pcollA3JunctionTargetR2`
7. `Poincare4D.ParentCollarLead.pcollParentHalfTargetR2`
8. **`Poincare4D.SBA5.R2.CollarResidualTargetR2` — still OPEN.**

It concludes SmoothStageLead.stageBaseTarget. The residual can now be equivalently presented as just its two compatibility families, but neither is silently assumed or renamed into an allegedly complete R3 result. The original `poincare_4d_topological` remains INCOMPLETE.

## Verification and preserved boundaries

Every new mathematical module is officially compiled through environment/build.py. All development runs use dev/probe/run.py; no raw Lean invocation, network, sub-agent, Git mutation, install, configuration/environment change or write outside the authorized scope occurred. Accepted R1/R2 sources, frozen targets, source manifests and gap manifests were preserved unchanged. No new compatibility axiom or hypothesis is introduced into a purported final theorem.

SOURCE_RESIDUAL_R2_FREEZE.sha256 records the six new mathematical sources. INPUTS_RESIDUAL_R2.json records the read-only completed A4/family/homeomorphism suppliers. REPORT_R2_ACCEPTED.md preserves the previous report. All successful evidence remains in build/ and per-probe archives. The certificate repair is a local review artifact; leadership and interface decisions remain with Claude.

Probe history: API 044 passed; Choice 045 passed; ChildClosed 046 had one complex-imaginary-part error, 047 passed; OpenCover 048 had two finite-cover complement errors, 049 passed; Transport 050 passed; Certified 051 passed; Reduction 052 passed; Audit 053 had a record-layout syntax error, 054 passed. No module reached three failed attempts.

## Final official receipts

| Module | Receipt | Exit |
|---|---|---|
| SBA5ResidualR2Choice | build/SBA5ResidualR2Choice-001.json | 0 |
| SBA5ResidualR2ChildClosed | build/SBA5ResidualR2ChildClosed-001.json | 0 |
| SBA5ResidualR2OpenCover | build/SBA5ResidualR2OpenCover-001.json | 0 |
| SBA5ResidualR2Transport | build/SBA5ResidualR2Transport-001.json | 0 |
| SBA5ResidualR2Certified | build/SBA5ResidualR2Certified-001.json | 0 |
| SBA5ResidualR2Reduction | build/SBA5ResidualR2Reduction-001.json | 0 |
| SBA5ResidualR2Audit | build/SBA5ResidualR2Audit-001.json | 0 |

Final audit: 308 owned constants / 195 theorem declarations / 82,681 closure constants. New-root closure 81,845. Exactly propext, Quot.sound, Classical.choice; no forbidden R1 dependency. RawAtlas fields are exactly [I,chart,cover,good,compat]. All final source/snapshot/object/log hashes, all six manifests and current supplier source/object hashes verify. See VERIFICATION_RESIDUAL_R2.json.
