# Worker capabilities (kept by the lead; evidence from rounds 1–11, 2026-11-10 to 2026-11-13)

The lead plans, prepares scopes, writes briefs, runs acceptance gates and import probes, commits and integrates. It
writes no Lean proof (human instruction of 2026-11-12). Workers prove.

## Codex CLI (`gpt-6.1-sol`, reasoning ultra, `--dangerously-bypass-approvals-and-sandbox`)
- Strong on bounded leaves with a frozen, reviewed target and a written plan naming the lemmas to consume: (C′)
  2,270 lines, (M) 5,163 lines in 62 modules, the adapter 1,314, the annular majorant, seven obligations of Theorem
  8.1, the block mapping cylinder 17 modules. Throughput on such leaves: about 2,000 accepted lines per hour per
  session. Strike-outs: none on proof tasks; the one early strike-out (`LEAD-CX-TOPCHAIN`) was a broken environment.
- Good independent reviewer (separate session, scratch only): rejected two design packages with compiled
  counterexamples, found a blocker in the placement contract, and found that one frozen obligation was equivalent to
  a general theorem the project lacks.
- Design packages (statements of undefined objects) succeed about two times in three on the first try; failures are
  vacuous or contradictory interfaces, caught by review. Always demand a compiled honest instance.
- Weaknesses: stops early at a good-looking place or at a false sentence of the brief; follow-ups must say "continue
  until the exact gate passes" and "guidance may be weakened, the frozen target may not". Resuming the same thread
  keeps its context (`codex exec resume <thread>` from its worktree; launcher `dispatch/tools/launch.sh`).
- Environments: the ideal-design side and the actual/terminal side use different Mathlib/DG overlays and cannot be
  imported together; a scope must take one family (`mkscope_from.py` plus an import probe before launch).

## DeepSeek harness (`dsh`, deepseek-flash, at most 20 minutes and 40 steps per run)
- Proves 40–70-line Mathlib-level lemmas from a scaffold file (`PROOF_HERE`) and a step-by-step plan with lemma names
  (DS-LEAD-001, DS-LEAD-002). May hit the step limit after the probe passes: the lead then copies the unchanged probe
  file to `source/` and runs the official build.
- Not suitable for project-level geometry or anything without an explicit plan. Do not invent busywork for it.

## Claude Code CLI (helper; human's API key)
- Runs on the human's API key, NEVER on the machine's login (the login is the lead's own quota). Working launch (2026-11-13):
  `env -i HOME PATH TERM LANG ANTHROPIC_API_KEY=… claude --bare -p --model … --dangerously-skip-permissions --output-format stream-json --verbose`
  (`dispatch/tools/launch_claude.sh`). Without `env -i` the desktop session's `CLAUDE_CODE_*` variables made the child report
  "Credit balance is too low" although the key's account had credit (a direct API call answered).
- Models: `claude-fable-5-2` for the hardest designs, `claude-opus-5-5` otherwise. First task: Theorem 5.1 rows 3–4 design.

## Failure modes seen on 2026-11-13 (round 12)
- Codex: `{"detail":"Bad Request"}` ended two sessions right after single tool outputs of 100–140 KB. Every brief now carries a hard
  output cap (no output above 8 KB; `grep -n`/`sed -n` at most 60 lines; never `cat` whole Lean or Mathlib files). Resume the same
  thread with a short continuation prompt; the work on disk survives. Separate network outages ("error decoding response body")
  are retried by Codex itself (five reconnects).
- Module-name collisions: a worker module named like an existing library module shadows it (scope objects come first on
  `LEAN_PATH`) and drives every import past the 8 GiB cap (Opus, β capped layers, `CapTransport`). Tell workers to prefix module names.
- Claude CLI (Fable 5.2 / Opus 5.5 on the API key, `launch_claude.sh`): design tasks of 60–90 minutes cost about 9–13 USD each.
- Codex tends to end a run at the FIRST unresolved construction ("stopping at the unresolved boundary-chart proof under the
  non-interactive policy"), often after 20–45 minutes with budget left (triad pair R4, stage base A4/A1, seam rounding). Every brief now
  says: an unresolved step is a reason to try the construction, not to end the run; stop a module only at its strike limit, then go on.
  Resuming the same thread with that sentence and any missing fact (e.g. an import the worker wrongly thought unavailable) works.
- Codex sometimes spends all three OFFICIAL builds of a module on trivial elaboration slips (unknown lemma names, argument order; parent
  collar A2 `PCA2Coords`, H1 `HMSlope`). Briefs now say: probe every module until it compiles before its official build; failed probes do
  not count against the three official strikes.
- Statement-level quantifier gaps survive reviews: the frozen junction target was existential in its scale per junction while the consumer
  structure needed one common scale (found by the consumer's worker, not by two reviews). When freezing a producer statement, check it against
  the consumer's quantifiers in a compiled adapter before accepting.
