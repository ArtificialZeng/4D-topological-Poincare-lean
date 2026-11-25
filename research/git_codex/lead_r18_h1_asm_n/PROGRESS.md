05:20:23 start LeadImport.lean
05:25:34 LeadImport.lean exit=1 (272s, missing NegDual.olean in lead_h1_i5_chain_r16_cx/dev/staging/union)
05:34:24 created nested scope asm/ with H1ADependencyOverlay (1881 symlinks, 0 copies)
05:41:25 H1AProbe.lean exit=1 (356s, missing .olean.server companion symlinks in overlay)
05:54:21 H1AProbe run 002 (672s): 4-way import SUCCEEDED; T1 & T2 proved (std 3 axioms); fixed H9Target namespace for T3
06:04:00 H1AProbe run 003 exit=0 (528s, EXACT_SIGNATURES PASS, std 3 axioms); starting official build H1AClose
06:09:58 official build asm/H1AClose exit=0 (receipt asm/build/H1AClose-001.json); starting H1AAudit probe
06:20:25 H1AAudit run 004: CLOSURE PASS (owned=3, closure=127774, std 3 axioms); fixing private T1_spec name for exit=0
06:35:45 H1AAudit run 005 killed=TIME (901s, heavy machine load); retrying unchanged
06:51:56 H1AAudit run 006 killed=TIME (901s); switched to Lean.Elab.Command + reducible transparency and re-running
07:07:58 H1AAudit run 007 exit=0 (898s, CLOSURE PASS 127774, ALL_CHECKS PASS, std 3 axioms); wrote HANDOFF.md
