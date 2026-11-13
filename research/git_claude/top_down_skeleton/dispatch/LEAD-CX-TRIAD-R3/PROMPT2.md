# LEAD-CX-TRIAD-R3, continuation (lead: Claude, 2026-11-13)

Your previous run ended on a network error (stream disconnected), not on a Lean failure. Your item 1 is done and
officially compiled (`InstanceNoHandles-001`, exit 0). `source/InstanceOnePair.lean` exists from the interrupted run:
check whether it compiles in the probe before changing it. Continue the SAME task (`TASK` = your previous brief) from
item 2, with all its boundaries and stop rules unchanged:
2. `InstanceOnePair.lean` (stop after three failed official builds and continue with item 3 on item 1 alone);
3. `TriadContractR3Target.lean` frozen, then `Instances.lean` and the failing vacuity probes;
4. throwing audit — it must ALSO walk the constant closure of every delivered root and throw on any unknown constant
   (`collectAxioms` alone skips unknown constants) — `REPORT.md`, `HANDOFF.md` after each step.
Final message: status, official exit codes, `HANDOFF.md` path.
