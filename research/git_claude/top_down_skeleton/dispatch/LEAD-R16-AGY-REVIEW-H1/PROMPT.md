# LEAD-R16-AGY-REVIEW-H1 (time box: 45 minutes) — independent review of the statements that now carry H1

Read `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R16.md` first; it is binding (note the
non-vacuity rule at its end).
Additional rules for the Antigravity CLI: do not use web search, URL reading, browser, image, scheduling, marketplace, plugin or sub-agent tools; only file reading/writing inside the allowed paths and shell commands. Shell commands must be non-interactive.
Scope (write only here): `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_review_h1_agy` (plain files; small probes in a
scope made with the lead's tool if you need to compile a check). READ-ONLY everywhere else; two workers are proving these
statements right now — do not touch their scopes.
Nine statements frozen today turned out false or vacuous only after proofs had been built on them; your reviews caught most.
H1 is the frame closest to closure, and it now rests on the statements below, frozen by the other model in the last two hours
and NOT yet reviewed. For EACH: is it TRUE as stated (dimension count, degenerate inputs: k = 0, empty or non-compact pieces,
seeds whose interior meets a collar, points on physical sides or corners)? NON-VACUOUS for the ACTUAL objects (what inhabits
each input structure)? Does it give its consumer exactly what the consumer reads (same witness, same radii, same sets)?
Verdict ACCEPT / ACCEPT WITH CHANGES (exact edits, file:line) / REJECT, with a compiled counter-instance where you claim falsity.
1. `REVIEW_DGP.md`: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i3_chain_r16/source/DGPStatements.lean`
   (`AdmittedDisk`, `RelativeDiskResult`, `DiskGeneralPosition`, `I5CollaredGenerators`, `I5GeneratorCollarLeaf`; plan in
   `DGP_PLAN.md`) and its three reductions `DGPMarked.lean`, `DGPInterior.lean`, `DGPI5.lean` (to `MarkedRelativeGeneralPosition`,
   `AdmittedInteriorGeneralPosition`, `I5C.TransverseDiskApproximationLeaf`). Points the lead wants checked: (a) the universal
   quantification over ANY `NeatFrontier`, ANY open `B`, ANY open `V i ⊆ B ∩ interiorStratum U` — is there an input where no
   embedded result exists (for instance a seed whose shell touches a physical side so that `rank`/`regular` on the closed ball
   cannot hold, or `V i` not connected to the collar)? (b) `exact_shell` on a thinner shell together with `injOn` on the whole
   closed ball; (c) `I5GeneratorCollarLeaf`: the null-homotopies live in `B`, the collars must live in `B ∩ interiorStratum U`
   and be `radial` — is that derivable for every closed `X` with a neat frontier, and are the REPLACED generators enough for
   the I5 consumer; (d) are the three reductions real (no hypothesis smuggled back in)?
2. `REVIEW_I3_ROUTING.md`: `AdmittedExchangeRoutingLeaf R` (the last I3 leaf;
   `…/lead_h1_i3_chain_r16/source/I3CStatements.lean`, consumer `I3CContinuation.lean:23`).
3. `REVIEW_I5_CARRIER.md`: `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/source/I5XSublevelCarrier.lean`
   (`regularSublevelDiskCarrierLeaf`), `I5XContourLeaf.lean` (`innermostContourLeaf`), `PLANAR.md`. Is the carrier leaf true
   for every smooth `f` allowed (non-proper `f`, zero level with several components, `F` orientation-reversing)? Is the
   reduction from the smooth planar Schoenflies statement the right, minimal one?
4. `REVIEW_I4_LEAVES.md` (only if time remains): the five open I4 leaves on R22
   (`/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_h1_i4_chain_r16`: `I4CompactH1FG`, `I4TraceH1Zero`,
   `I4TunnelIsolatedFrontier`, `I4GeneratorBatchConnected`, `I4PreservesInv123`) — these come from your own model's run; say
   which you would bet is false.
5. `SUMMARY.md` (≤ 25 lines): verdicts, every mandatory edit, the two statements most likely to be false.
Final message ≤ 12 lines.
