# LEAD-CX-BLOCK-SPINE (2026-11-12): the block mapping cylinder of Freedman p. 379 for actual kink blocks

You are Codex, a proof engineer under the lead (Claude). Authority:
`/Users/zeng/Lean4D-worktrees/integration/coord/LEADERSHIP.json`. Non-interactive run, NO sandbox; the boundaries
below are binding. Nobody answers questions; when blocked, write `HANDOFF.md` and stop.

## Where this sits
The project formalizes Freedman's proof of the 4-dimensional topological Poincaré conjecture in Lean 4.35.0. The
original theorem `poincare_4d_topological` is INCOMPLETE. The open critical path is Freedman's Theorem 5.1
(controlled reembedding, ledger row 8). Its contract (`PlacementGeometry.lean`, scope
`/Users/zeng/Lean4D-worktrees/codex-3/research/git_codex/lead_placement_contract`, READ-ONLY for you) contains the
structure `Poincare4D.PlacementContract.BlockSpine s`: the presentation of one actual kink block as the mapping
cylinder of a collapse of its positive boundary onto its actual core (Freedman 1982 p. 379, first paragraph after
Diagram 2.6; text file
`/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/sources/freedman1982.txt`, lines
945–956). No instance of `BlockSpine` exists. An older, equivalent frozen target and its plan are in
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_reembedding_contract` (READ-ONLY): read its
`NEXT_TASK.md`, `SOURCE_MAP.md`, `source/ReembeddingCoreTarget.lean` and the six proved consistency lemmas in
`source/ReembeddingCoreConsistency.lean` (they are importable in your scope).
The independent review that ordered this work is
`/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_placement_collar/REVIEW.md`, section (e) item 3,
and the table "Remaining Theorem 5.1 work", row 2. Read both passages.

## Your task
Construct genuine instances of `BlockSpine s` for the literal objects
`Block s = FiniteKinkPlumbing.Space s`, `ActualCore s = range (FiniteKinkCore.coreDisk s)`,
`positiveFace s = closure (FiniteKinkBoundary.boundarySet s \ negativeFace s)`,
`negativeFace s = range (FiniteCorrectedOuterMark.correctedMark s)`. All seven fields must be proved:
`collapse`, `cylinder`, `core_eq`, `boundary_eq`, `corner_eq`, `projection_edge`, `negative_eq`.
The structure and its field statements are frozen: you may not change, weaken or re-state them.

Milestones, in this order; each is officially compiled before the next begins:
- **M0 (reading, no Lean):** `NOTES.md`: the exact definitions of `FiniteKinkPlumbing.Space`, the plumbing
  identifications, `coreDisk`, `boundarySet`, `correctedMark`, `torusBoundary`, `outerRadius`, the local model at a
  kink (closed cross set `{‖w‖ ≤ r} ∪ {‖z‖ ≤ r}` with its concave corner torus), and what
  `FiniteKinkRetraction.strongDeformationRetractActualCore` does near a kink. File and line for each.
- **M1:** `blockSpineZero : BlockSpine (s : Fin 0 → Bool)` (no kink: the block is the standard handle, the collapse is
  the normal projection). This fixes all conventions of the seven fields, including the convex outer corner.
- **M2:** `corner_eq` and the closure description of `positiveFace s` for every `n` and `s` (substep 1 of
  `NEXT_TASK.md`): `positiveFace s ∩ negativeFace s = correctedMark s '' torusBoundary n`, and an explicit description
  of `positiveFace s` in the original outside and local boundary coordinates.
- **M3:** `blockSpineOne : ∀ s : Fin 1 → Bool, BlockSpine s` (one kink, both signs).
- **M4 (only if M3 is done and the construction is local at each kink):** `blockSpine : ∀ {n} (s : Fin n → Bool),
  BlockSpine s`.
If the run ends before M3, a proved M1 and M2 with an exact description of the remaining construction is a useful
result; say precisely where M3 stands.

## Mathematical plan of the lead (guidance; improve it where it is wrong, and say so)
- Away from the kinks the block is a product `core × normal disk` and the collapse is the normal projection
  `(z, w) ↦ (z, 0)`; the cylinder coordinate is the normal radius. At the outer rim the common edge
  `positiveFace ∩ negativeFace` (the corner torus) is sent to the core boundary circle, and the cylinder over it is
  the whole negative face (the solid torus is the mapping cylinder of the torus over the core boundary circle).
- At a kink the block is locally the cross set `C = {‖w‖ ≤ r} ∪ {‖z‖ ≤ r}` in `ℂ × ℂ`, the core is `{z w = 0}` and the
  boundary is `{‖w‖ = r, ‖z‖ ≥ r} ∪ {‖z‖ = r, ‖w‖ ≥ r}` with the concave corner torus `{‖z‖ = ‖w‖ = r}`. The plain
  normal projection CANNOT work there: its cylinder lines over the corner torus sweep only a 3-dimensional set and
  miss the open bidisk `{‖z‖ < r, ‖w‖ < r}`. Use a radial stretch on a collar of the corner: on the arm
  `‖w‖ = r, r ≤ ‖z‖ ≤ 2r` put `collapse (z, w) = (μ(‖z‖) · z/‖z‖, 0)` with `μ : [r, 2r] → [0, 2r]` an increasing
  homeomorphism (`μ r = 0`, `μ (2r) = 2r`, for instance `μ ρ = 2 (ρ − r)`), the identity radius for `‖z‖ ≥ 2r`, and
  symmetrically on the other arm. The whole corner torus goes to the double point. The cylinder line of `(z, w)` is
  the straight segment `t ↦ ((1 − t) z + t · collapse(z, w)₁, (1 − t) w)`. At height `‖w'‖ = (1 − t) r` the lines of
  the first arm cover exactly `{‖z'‖ ≥ ‖w'‖}`, those of the second arm `{‖w'‖ ≥ ‖z'‖}`, and both arms give the same
  segment through a corner-torus point (the straight segment to the origin). Check that `2r` fits in the actual
  local chart (use the actual radii of the library; shrink the collar if needed).
- Bijectivity and continuity of the cylinder map on the compact mapping cylinder, then the homeomorphism from a
  continuous bijection of a compact space onto a Hausdorff space (substep 3 of `NEXT_TASK.md`). Do not derive the
  homeomorphism from the strong deformation retraction: an SDR does not give it.
- The sign of a kink enters only through the plumbing identification of the two local sheets; the construction
  above is symmetric in `z` and `w`, so both signs should be handled by one argument.

## Boundaries
- Write ONLY inside `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_block_spine` (prepared and
  tested by the lead). Everything else is read-only. No Git state changes, no installs, no config or environment
  edits, no sub-agents.
- Lean 4.35.0: `python3 environment/build.py <Module>` (official; receipt in `build/`) and
  `python3 dev/probe/run.py dev/probe/X.lean [X.olean]` (probe; iterate there). First run
  `python3 dev/probe/run.py dev/probe/Imp.lean`: it passes and shows that `PlacementGeometry`,
  `ReembeddingCoreConsistency` and `Poincare4D.FiniteKinkRetraction` import together. Caps 240 s / 8 GiB: split
  modules (one construction step per module), never raise caps.
- No `sorry`, `admit`, `sorryAx`, `unsafe`, `partial`, `implemented_by`, `native_decide`, no new axioms; only
  `propext`, `Classical.choice`, `Quot.sound`.
- Three strikes: at most three failed OFFICIAL builds and fifteen failed probes per module; then stop that module,
  record the last error and your diagnosis in `HANDOFF.md`, and go on with a module that does not depend on it, if
  there is one.
- Guidance in this brief may be weakened, corrected or replaced; the frozen structure `BlockSpine` may not. If a
  field of `BlockSpine` is FALSE for the literal objects (for example the corner equation), that is a major
  result: prove the negation or give the exact counterexample point, write it at the top of `HANDOFF.md`, and stop
  that milestone.
- This task does not prove Theorem 5.1, the multistage spines (`SpineData`, `lowerSpine`), smoothness of the
  presentation, or anything about Casson handles. Do not claim more than the instances you compile.

## Deliver
1. `NOTES.md` (M0).
2. Modules for M1–M4, each officially compiled; the final statements in a module `BlockSpineInstances`.
3. `AuditBlockSpine`: THROWS unless each delivered instance has exactly the type `BlockSpine s` for the stated `s`
   (the structure constant from module `PlacementGeometry`), every constant of your modules is safe and on the three
   standard axioms; prints `BLOCK_SPINE_EXACT_TYPE_STD3_PASS` and the list of delivered instances.
4. `REPORT.md` (what is proved, receipts with exit codes, line counts, failures, what is not proved) and
   `HANDOFF.md` (status DONE / PARTIAL / BLOCKED per milestone, sha256 of every file, failed-build counts, and a
   section "Leaf lemmas for a weak prover": Mathlib-level statements you still need, each with exact Lean text and a
   proof plan of at most ten steps — or "none").
Continue until M3 and the audit pass; go on to M4 if time allows. Stop early only on three strikes or a proved
obstruction. Final message: status per milestone, exit codes, the path of `HANDOFF.md`.
