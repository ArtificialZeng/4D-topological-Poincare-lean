# DS112 guidance 02 — fix the two ACTUAL compiler diagnostics, then finish

Your first bounded run stopped after one actual compile. The entire mathematical draft is preserved in /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-112-native-literal-complement-pi1/NativeLiteralComplementPi1.lean. Most obligations have elaborated. This is not an authentication, quota or billing fault. No change of goal, hypotheses, account, model or mathematical conclusion.

FIRST tool: edit this existing file in its existing scope and invoke its existing build.py. NO further discovery, file location search, README, planning, line counts, environment dump or framework inventory. All required imported definitions and objects are already present. Preserve every theorem signature.

Exact diagnostic 1: `subsetToAmbient` is unknown. Add `open DifferentialGeometry.Topology.VanKampen` with the other namespace opens. The definition is already imported; no new theorem is missing.

Exact diagnostic 2: final `simpa only [incomingLiteralOpen]` leaves a bundled Opens subtype rather than reducing its carrier. Replace that final proof body with explicit definitional reduction:
```
  change SimplyConnectedSpace (incomingTubeComplement Dq (ρ := ρ))
  exact incomingTubeComplement_simplyConnected Dq hρ hρr
```
If `change` itself reports an actual diagnostic, use the point-preserving Homeomorph whose toFun/invFun copy subtype values, with both carrier predicates definitionally the same, to transport the already proved simply-connected instance. Do not weaken a hypothesis or assume SC complement. One narrow API lookup only if a real compiler diagnostic requires it. The `Opens` bundle carrier is exactly `incomingTubeComplement`, as its existing definition shows.

Build immediately with `python3 /Users/zeng/Lean4D-worktrees/deepseek-4/research/git_deepseek/DS-112-native-literal-complement-pi1/build.py NativeLiteralComplementPi1`. Use existing environment and object prefix unchanged. If this succeeds, write a single all-owned Audit using your own DS111 Audit template, import only NativeLiteralComplementPi1 and Lean, replace owned module name; audit every module-owned declaration/private/generated and allow only standard3, no unsafe/partial/implementedBy. Compile Audit once. Do not recompile dependency libraries or unchanged mathematical sources. Preserve first failed receipt.

Then SMALL REPORT and correct shared host manifest. Primary math receipt must be successful, current source-stable and bind argv/cwd/finished_at/log_path/log_sha256. `source_files` is a DICTIONARY with full repository-relative file names -> SHA256. `files` is a LIST OF STRINGS, each full repository-relative name. List every own Lean file in both. `build` is the full successful primary mathematical receipt, not an abbreviated primary_build. `next_step` is a nonempty string. Do not repeat DS111's local-list manifest schema. The actual original next consumer is Codex's upper-level41, host a38f1236db2fe560540ec8bae55d73653f337970. You are supplying its incomingLiteralSC from genuine original incoming-levelSC, not proving the original global incoming-levelSC or full Poincare theorem.

No model calls for administrative summaries. Stop after actual math+Audit+minimal manifest; no Git/index/state or other-worker writes. Root will perform scoped host commit. Keep all per-run bounds and historical counters. No ordinary review wait. If either exact fix fails, save the exact compiler message promptly; do not spend another run on unchanged API speculation.
