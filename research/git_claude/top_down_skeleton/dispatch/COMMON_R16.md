# Round 16 common rules (lead: Claude, 2026-11-21) — binding for every worker of this round

Project: Lean 4.35.0 formalization of Freedman's proof of the 4-dimensional TOPOLOGICAL Poincaré conjecture; final theorem
`poincare_4d_topological` is INCOMPLETE. Authority: `/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json` (leader: Claude).
You are a proof engineer / analyst under the lead. Non-interactive run: nobody answers questions; decide, record the decision, go on.

State of the repository: the integration worktree `/Users/zeng/Lean4D-worktrees/integration` (branch `integration`, head `32ca0c1273`)
contains everything accepted up to the pause of 2026-11-19, including the 250 commits of the Codex-led continuation of 2026-11-18
(inventory: `integration/coord/resumptions/20261118-return/CURRENT.md`, task records in the timestamp directories beside it,
checkpoint note `integration/coord/checkpoints/20261119-verified/README.md`). Earlier lead records:
`integration/coord/resumptions/20261116-checkpoint/CHECKPOINT.md`, obligation register and leaf inventory in
`/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_obligation_register/` (snapshot of 2026-11-16, now out of date).
Unintegrated author work may exist in the worktrees under `/Users/zeng/Lean4D-worktrees/` (`codex*`, `auto-codex*`).

Boundaries
- Write ONLY inside the scope directory named in your brief. Everything else is read-only (reading any worktree is allowed).
- No Git command that changes state (no commit, checkout, reset, stash, push, worktree add), no installs, no network, no sub-agents,
  no dispatch of other models. Read-only Git (`log`, `show`, `diff`, `grep`, `ls-tree`) is fine.
- Formal proofs: no `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`. Never weaken or edit a frozen statement; if you believe one is false or
  unsatisfiable, prove that (a compiled refutation or an exact argument with the offending clause) and report it.
- A conditional reduction is NOT the target: name every remaining hypothesis exactly and say it is open.
- Lean only through a scope created with the lead's tool
  `python3 /Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/tools/mkscope_from.py <your scope> "<purpose>" <base environment.json> [extra object dirs …]`
  (base = the `environment/environment.json` of the predecessor scope you build on; extra = `objects` directories of accepted
  scopes you need). Then `python3 dev/probe/run.py dev/probe/X.lean` (probe, no receipt) and `python3 environment/build.py <Module>`
  (official, receipt). Probe before every official build; at most three official builds per module; caps 240 s / 8 GiB per build;
  modules ≤ 300 lines; prefix every module name with the prefix given in your brief (a module named like an existing library module
  shadows it).
- HARD OUTPUT CAP: no single tool output above 8 KB (`grep -n … | head -40`, `sed -n` ranges ≤ 60 lines, logs through `tail -20`;
  never `cat` a whole Lean file, log or JSON). Oversized outputs kill the session.

Time and reporting (the human wants prompt replies and compares models by time and completion)
- Run `date -u +%H:%M:%S` first and write it to `PROGRESS.md` in your scope; append one line (UTC time, what finished, exit code)
  after every finished item. HARD TIME BOX: the number of minutes in your brief. At 80% of it, start nothing new: finish the module
  in hand, write `HANDOFF.md`, and send the final message.
- An unresolved step is a reason to TRY, split and try again — not to stop early. Stop a module only at its strike limit.
- Final message (≤ 20 lines, plain text): (1) each target of the brief: DONE (theorem name, module, official exit 0) / REDUCED (to
  which named open statements) / NOT DONE (why, in one line); (2) your own completion estimate in percent of the brief's targets;
  (3) what the lead must decide, if anything; (4) the path of `HANDOFF.md`.

Non-vacuity rule (added 2026-11-20T21:10Z after four findings of this kind in one day: `Graft`, `subTowerTarget`, the universal
B2 leaves, `Row3Geometry`): a frozen structure or hypothesis used as an INPUT may be empty or far too general. Before proving a
leaf of the form `∀ (E : S …), …`, find or prove the inhabitance of `S` by the ACTUAL object of this proof (name the producer
theorem), or prove `IsEmpty`. A leaf proved over an empty input is reported as VACUOUS, not as progress. A new frozen statement
must come with a compiled non-vacuity fact (an inhabitant, or the actual producer) and a check that no degenerate input makes it
false.

## Two gate rules added 2026-11-21T02:00Z (two packets were sent back for these)
- ONE environment per scope. Every source module of a scope (and of its sub-scopes, each with its own environment) must build
  under the scope's CURRENT `environment/environment.json`; the lead's gate imports them all together. Never switch a scope to
  another environment to get under a time cap — if an official build times out because the machine is loaded, wait and retry
  it once unchanged, and say so. If the environment must change, rebuild every module of the scope under the new one.
- No `partial`, `unsafe`, `implemented_by`, and no well-founded recursion (`termination_by`, or anything that leaves an
  `_unsafe_rec` constant) in ANY owned module — audit and meta helpers included. Use structural recursion or explicit fuel.
  The gate rejects the whole packet for one such constant.
