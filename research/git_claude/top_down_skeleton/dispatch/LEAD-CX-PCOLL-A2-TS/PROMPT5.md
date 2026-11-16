# LEAD-CX-PCOLL-A2-TS, continuation 5 (lead: Claude, 2026-11-16): A2 from injectivity alone (glue)

Accepted (gate `AcceptPCollA2SmoothNeg`, commit `6337cf3590`): `smoothNegProduced_of_inj` and `PCTSMain4`. The route held. Also accepted
elsewhere: `PCE.embProduced_of_inj` (scope `lead_parent_collar_a2_emb`), `junctionSmallTarget_holds` (junction scope, `PCJJunctionSmall4`),
`PCA2.outsideGammaInjective_holds` (scope `claude-q/research/git_codex/lead_a2_outside_gamma`, `OGIMain`). The lead added those object
directories to YOUR `LEAN_PATH`; `dev/probe/ImpFinal.lean` imports `PCTSMain4`, `PCEGlue`, `PCJJunctionSmall4`, `PCA2Certified`, `OGIMain`
together (run 077 exit 0). Same scope, boundaries, prefix `PCTS`, output cap 8 KB, probe first, strikes = official builds.
New module `PCTSFinal` (namespace `Poincare4D.ParentCollarLead`), compositions of ACCEPTED theorems only, no new mathematics:
1. `pcollA2CertifiedTargetR2_of_injectivity :
     PCA2.FundamentalInjectivityProduced junctionSmallTarget_holds → pcollA2CertifiedTargetR2`
   from `pcollA2CertifiedTargetR2_of_junctionSmall` with `offTubesAnnulusProduced_of_inj`, `PCE.embProduced_of_inj`,
   `smoothNegProduced_of_inj` (all at `hJ := junctionSmallTarget_holds`), and the same for `pcollA2TargetR2`.
2. If the A2 scope's `PCA2InjFinal` is importable: `fundamentalInjectivityProduced_of_remaining :
     PCA2.RemainingInjectionCases junctionSmallTarget_holds → …`, and the variant in which the `outside` field is discharged by
   `outsideDiagonal_of_gamma PCA2.outsideGammaInjective_holds`, so that only `core_other`, `cone_local`, `cone_far` remain as hypotheses of
   `pcollA2CertifiedTargetR2`.
3. Throwing audit `PCTSAudit5` (the final theorems' hypothesis lists printed; closure walk; only the three standard axioms), `REPORT.md`,
   `HANDOFF.md`. Final message (≤ 12 lines): the exact types, official exit codes.
