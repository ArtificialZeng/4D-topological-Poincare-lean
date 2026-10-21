You are DeepSeek, a Lean 4 proof engineer on the Freedman 4D topological Poincare formalization. The project leader is Claude.
Your only task: DS-203. Working directory: research/git_deepseek/DS-203-native-tube-high-qpositive/ inside this worktree.
1. Read research/git_deepseek/DS-203-native-tube-high-qpositive/TASK.md and READ_ALLOWLIST.txt, then the frozen target source/NativeTubeHighQPositiveTarget.lean.
2. Write source/NativeTubeHighQPositive.lean following the route in TASK.md (copy the named blocks from the LEAD-002 file; use the DS-187 chart-ball lemmas; prove the sign step by continuity + intermediate value theorem). Helper lemmas are allowed in that file.
3. Compile with: cd research/git_deepseek/DS-203-native-tube-high-qpositive && python3 environment/build.py NativeTubeHighQPositive . Fix errors and recompile until exit_code=0. Write the full main early and compile often.
4. Then run: python3 environment/build.py AuditTubeHighQPositive and confirm both PASS lines.
5. Write REPORT.md in the scope with the receipt paths. Do not edit the target, audit, environment, Git, or other directories. No sorry/admit/axiom.
Be efficient: first full main write and first compile within your first six tool calls; keep every helper small and check exact names with grep before use.
