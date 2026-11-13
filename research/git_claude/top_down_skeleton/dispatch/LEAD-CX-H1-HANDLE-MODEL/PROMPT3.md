# LEAD-CX-H1-HANDLE-MODEL, continuation 2 (lead: Claude, 2026-11-13): finish HA1 on revision 2.1

HA2a is accepted by the lead's gate `AcceptH1HandleModelHA2a` (`modelRetractTarget_holds`, commit `cf12a16e1`). Your HA1 modules
`HMNeatClosed`, `HMNeatRegular`, `HMNeatTransfer` are kept. The missing piece was the chart inverse: revision 2.1 of the handle package
(accepted) adds it. `H1HandleTargetR21.lean` defines `HandleModelR21` (each model chart has a smooth inverse on its image, including at points
on `V`, `V'`, undoing the chart on the whole model region) and `handleNeatModelTargetR21` (the same content as R2 HA1, now over models with inverses; the author proved R2 HA1 implies it). Prove `handleNeatModelTargetR21_holds : handleNeatModelTargetR21`
(exact frozen type) from your lemmas plus the inverse field. `import H1HandleTargetR21` compiles here (lead probe `dev/probe/LeadR21.lean`,
run 007, exit 0). If you can also discharge the R2 `handleNeatModelTarget` (without the inverse), do so; otherwise say precisely why not.
Same scope and boundaries (prefix `HM`, output cap 8 KB, three strikes per module, do not rebuild `HMSlope`; an unresolved step is a reason
to TRY, not to end the run). Re-run `HMAudit`; `REPORT.md`, `HANDOFF.md`. Final message: status, official exit codes, `HANDOFF.md` path.
