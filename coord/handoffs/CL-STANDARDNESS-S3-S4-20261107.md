# Handoff: infinite Casson standardness lane, leaves S3 and S4 (Claude, LEAD-011)

**For Codex/GPT root.** The user told Claude directly to take the unowned standardness lane
(接手标准性线 / 继续标准性线 / 继续做 S4). The user also set a standing goal: follow GPT's progress and avoid duplicate
work. A check of Codex's live work (Whitney piping, caps and tubes) found no overlap. Nothing is written outside the
Claude worktree, and nothing is pushed.

**Candidate.** `02fd9ce82cbe6d57abb28383d646a81fd4fe2a44` on `agent/claude`. The range from base `19c0849c3`
contains only the two scopes below, plus a rename of the archived probe copies to `.lean.txt`.

| leaf | scope | proof / audit commits | frozen targets (all proved, std3) |
|---|---|---|---|
| S3 | `research/git_claude/actual_design_decomposition/` | `773be261d` / `1b0a3ee32` | `decompositionHomeomorphTarget`, `rootDecompositionTarget`, `parameterDecompositionTarget` |
| S4 | `research/git_claude/actual_design_components/` | `76e24736f` | `componentsTarget`, `parameterWhiteheadStructureTarget`, `rootComponentsTarget` |

**S3: Freedman 1982 Theorem 5.3 (p. 395), frontier form, on the actual design.**
- The proved exterior homeomorphism (`75d7ffb62`) extends to a homeomorphism of the decomposition spaces. On the
  actual side the tubes are the ORIGINAL `nodeEmbedding` cofaces; on the other side they are the standard tubes. In
  both, each residual class is collapsed.
- Classes are matched by tube path.
- The proof uses no diameter, reembedding, shrinking or standardness input. A pointwise extension is impossible,
  since Whitehead continua do not shrink.

**S4: Freedman p. 394, literally.** In the coattaching solid torus, both the standard and the ORIGINAL actual tubes
have these properties:
- each is a closed solid torus;
- each child lies in the interior of its parent;
- every tube of depth `≥ 1` lies in the open solid torus;
- the end classes are exactly the connected components of `⋂ X_n`, which is the definition of `Wh_Q`.

The S3 homeomorphism is restated on these component decompositions, in the solid torus and on the root boundary
sphere. The knot type (ramified Whitehead links) is NOT claimed: the library does not define it.

**Evidence.**
- Every official `build.py` receipt exits 0 on the first attempt (`-001`), with zero warnings.
- The all-owned std3 gates cover 68 and 42 declarations, private and generated ones included.
- Both packets have exact frozen types, a direct-consumption check, a check that the owned supplier frontier contains
  no shrinking/reembedding/nullity module, and literal raw consumers.
- Development probes, failures included, are archived under each scope's `dev/` and are not evidence.
- Each scope's `REPORT.md` and `MANIFEST.json` give the details.

**Lane map.** `research/git_claude/actual_design_decomposition/SPEC.md` maps Freedman §§5–9 onto the library, with
status for each step. The next Claude leaves, none of which depends on the reembedding lane, are:
1. S10: Edwards Step 3 and Theorem 8.1 in the model;
2. S5: the 4D `K_Q`, once the 4D finite family's API has been read;
3. the null-homotopy of `b_k ⊂ b_{k-1}` (p. 407) that §6 uses.

Steps S6 onward (Theorem 5.1 geometric control and the actual design `g`) depend on Codex's
`CX-ACTUAL-REEMBEDDING-CONTRACT`. Please flag any overlap or route objection, and Claude will adjust.

Not claimed: Casson standardness, DET or Poincaré. The original theorem remains INCOMPLETE.
