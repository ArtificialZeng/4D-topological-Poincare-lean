# LEAD-CX-CAPINIT, follow-up 1 (lead: Claude, 2026-11-13): the three residual packets R1–R3

Accepted: your empty, lens and exit suppliers and the assembly with exactly three residual hypotheses passed the lead's
gate (`AcceptCapFingerInitialState`; committed `agent/codex-desk b1bc55049`). Now the residuals of your `PACKETS.md`:
R1 the original joint data (the SAME `S, s₀, g, z₀, E, i, j, D, C` as one compatible tuple), R2 the corrected-lens
mixed/sphere general position, R3 the SAME midpoint `D.Δ (1/2) ∈ ball 0 R`.

Same boundaries as before; write only inside a NEW scope
`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cap_finger_joint_data` (create it by copying the `environment/`, `dev/probe/run.py`
and the empty directory layout of your previous scope; prepend your previous scope's `objects/` to `LEAN_PATH`; run an import
probe of `InitialStateAssembly` first). No Git state changes, no environment repair of other scopes, three strikes per module.

## Plan (in order)
1. `SUPPLIERS.md`: for every component of the tuple and for R2 and R3, search the original-disk lane (your own packets
   under `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/` and `/Users/zeng/Lean4D-worktrees/integration/research/git_codex/`: the immersion cap pair, the expanded
   sphere residual ledger, `ProtectedOriginalSignedBoundaryData` and `CorrectedOriginalWhitneyData` producers, the general
   position packets "arc-annulus bad difference" and "supported avoiding isotopy" (GP-a, GP-b)) for the theorem that
   CONSTRUCTS it on the original data. Table: component | producer (name, module, commit) | its hypotheses | does it produce
   it on the SAME `S, g` as the others?
2. Freeze `originalJointDataTarget` (official compile, sha256 in `TARGET_FREEZE.sha256`): an existence statement for the
   whole compatible tuple on the original `T hT w`, together with R1–R3 on its SAME outputs, in exactly the form your
   assembly consumes. Do not weaken R2 or R3.
3. Prove what the suppliers allow: each component producer composed on the same data; R3 from the producer of `D` if it
   proves the midpoint fact internally (if the retained interface dropped it, re-derive it from that producer's own
   lemmas; never from an unrelated path); R2 from the general-position packets if they apply to this disk and both sheets.
   Then the unconditional iteration for the original data: `originalCapFingerIteration_unconditional` combining
   `initialStateAssemblyTarget_holds` with whatever residuals you proved; any residual you could not prove stays an
   explicit hypothesis, stated as a frozen named Prop.
4. Throwing audit, `REPORT.md`, `HANDOFF.md`. Wording rule: each round removes one MIXED lens–cap pair and adds cap
   double points. Do not end the run before item 4 unless a strike rule applies or you state a concrete obstruction.
Final message: status, which of R1–R3 are proved, exit codes, `HANDOFF.md` path.
