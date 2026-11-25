# LEAD-R18-C — H3: build the B-active MODEL package of the statements R5F

Round 18, paired comparison (lead: Claude, 2026-11-25). Read FIRST and completely — it is binding:
`/Users/zeng/Lean4D-worktrees/claude/research/git_claude/top_down_skeleton/dispatch/COMMON_R18.md`.

- Your scope (the only place you write): `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_r18_h3_pkg_n`
- Module prefix: `H3Y`. Namespace `Poincare4D.H3Y` (model helpers `Poincare4D.H3Y.Model`), as in the lane.
- Time box: 180 minutes, hard. If you close everything earlier, stop and report at once: the time is measured.

## State (accepted by the lead's gates; not to be re-proved, copied or rebuilt)

The H3 statements were revised to R5F in round 17: `H3SceneR5F`, `MiddleR5F`, `PassR5F`, `TowersR5F`, `PackageR5F`,
`ActivePackageR5F` (module `H3YSceneR5F`), the anchored versions (`H3YStatementsR5F`) and the compiled obstruction checks
(`H3YChecksR5F`). R5F is only PROPOSED: nobody has built one inhabitant of `PackageR5F`, so the contract may be
contradictory. The lane can neither freeze its statements nor start on its twelve leaf groups before one coherent B-active
inhabitant exists.

Read `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_h3_chain_r16/agy4/HANDOFF.md` (55 lines) and `CHANGES_R5F.md` in the same directory (the
obstructions the package must avoid). Built there and in your environment: the 14 modules of the handoff, among them the
MODEL foundations `H3YModelContract`, `H3YModelSvK`, `H3YModelPsi`, `H3YModelSpace`, `H3YModelSheets`, `H3YModelTower`
(the ambient `ModelFour`, the two-hit spheres, the arcs, the boundary loop, the collar frame with zero framing defect).

Your scope's environment is the one of `agy4` with your `objects/` first. The lead's import probe `dev/probe/LeadImport.lean` did not finish before your launch: the machine is slow today and the probe was stopped while still loading, without any error message (its unfinished log is `dev/probe/runs/001-LeadImport`). The path is `agy4`'s path with one empty directory in front, so no clash is expected. Run that probe as your first Lean action (the cap is 900 s) and read while it runs.

DRAFTS. Ten zero-`sorry` modules of the previous session, never built, sit in `agy4/source/`; in import order:
`H3YModelNegHelper` (300 lines), `H3YModelNegDomains` (298), `H3YModelNegligible` (282), `H3YModelNegChain` (279),
`H3YModelBMono` (225), `H3YModelBStage` (267), `H3YModelBCompl` (181), `H3YModelLift` (269; it defines the scene
`bActiveModelSceneR5F`), `H3YModelMiddleR5F` (297), `H3YModelPackageR5F` (122) — 2,520 lines in all. The logs of their last
probes are in `agy4/dev/probe/runs/` (045 to 059). They are unreviewed and may be wrong in substance, not only in syntax.
Copy what you use into YOUR `source/` — never build inside `agy4`. You may repair, split, rewrite or discard them; you are
responsible for what you submit.

## Targets — gate roots

T1. `Poincare4D.H3Y.activePackageR5F_inhabited : ∃ S : Poincare4D.H3Y.H3SceneR5F, Poincare4D.H3Y.ActivePackageR5F S` (exact).

T2. Closed terms with no hypotheses: a scene `bActiveModelSceneR5F : H3SceneR5F` and a package
`bActiveModelPackageR5F : PackageR5F bActiveModelSceneR5F` (in `Poincare4D.H3Y` or `Poincare4D.H3Y.Model`), and
`Poincare4D.H3Y.bActiveModel_is_active : ActivePackageR5F bActiveModelSceneR5F`.

T3. `Poincare4D.H3Y.bActiveModel_obstruction_free`, with EXACTLY this statement about YOUR scene and package:
```lean
5 ≤ bActiveModelSceneR5F.slabCount ∧
(0 < bActiveModelSceneR5F.Bcount 1) ∧
(∀ i, PathConnectedSpace (bActiveModelSceneR5F.Xmiddle i)) ∧
(bActiveModelPackageR5F.middle.Bpair 1 0).first ≠ (bActiveModelPackageR5F.middle.Bpair 1 0).second ∧
(∀ i x, bActiveModelSceneR5F.charBHeight i x = bActiveModelSceneR5F.Bcut1 i) ∧
(∀ i x, bActiveModelSceneR5F.charXHeight i x = bActiveModelSceneR5F.Xcut1 i) ∧
(∀ i, Bijective (bActiveModelSceneR5F.unverifiedMap i)) ∧
(∀ i j, RelativeGaugeExtension (rootR_pos _)
  (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.seamGauge
  (bActiveModelPackageR5F.towers.minusSourceFraming i j).read.outerGauge) ∧
(∀ i j, RelativeGaugeExtension (rootR_pos _)
  (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.seamGauge
  (bActiveModelPackageR5F.towers.minusTargetFraming i j).read.outerGauge) ∧
(∀ i j, range (bActiveModelPackageR5F.middle.BminusCollar i j).frame ⊆
  bActiveModelPackageR5F.middle.BminusCarrier i j)
```
T3 is what makes the witness non-degenerate (its conjuncts are the positive forms of the obstruction checks). A package on a
degenerate scene — an empty ambient space, a zero B count, a single slab, equal sheets — is worth nothing: T1 without T3 is
reported `REDUCED`, never `CLOSED`.

## Rules specific to this brief

- HONESTY LABEL, in the first lines of your final message and of `HANDOFF.md`: this is a MODEL in `ModelFour`. It shows that
  the contract R5F is not contradictory on a B-active configuration. It is NOT the anchored H2/H3 object and closes no leaf
  of H3.
- Never change a definition of `H3YSceneR5F`, `H3YStatementsR5F` or `H3YChecksR5F`: they are frozen for this run. If a field
  of the contract can be satisfied by NO B-active scene, prove exactly that (a compiled refutation naming the field) and
  report `REFUTED` — that is a full result of this brief, worth as much as the package.
- The recursion rule of COMMON §2 (no `_unsafe_rec` constant) matters here: the towers and stages of the model are where a
  recursive `def` is tempting.
- Audit, as a probe in `dev/probe/`: the constants of your modules (three standard axioms; nothing unsafe) and
  `#print axioms` of T1–T3.
- Not in scope: the master frame, the leaves of H3, H2.

## Final message

As in COMMON §6. First line `CLOSED` only if T1, T2 and T3 are official exit-0 results as specified; otherwise `REDUCED`
(which modules are built, the exact first failing obligation), `REFUTED` or `NOT DONE`.
