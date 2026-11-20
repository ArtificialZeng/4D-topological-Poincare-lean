# LEAD-R16-CX-A9, continuation 3 (time box: 100 minutes) — the A9 leaves of the R3 contract

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `A9X`.
The rows 3–4 contract R3 ("inward") is accepted (gate AcceptRow34ContractR3): `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_row34_contract_r3`
(`source/R3CStatements*.lean`, `R3CAssembly.lean`, `R3CInhabit.lean`, `LEAVES_R3.md`; namespace `Poincare4D.Row34R3`; base your
environment on its `environment/environment.json` and add its `objects`). Its A9 block: `a9Target_of_parts` needs
`CompatibleInwardGeometryTarget`, `CapInteriorSmoothingTarget`, `ParallelCapWhitneyPairingTarget`; the leaf ledger says for each
"ACTUAL ROW3GEOMETRY WITNESS MISSING". You proved `pinnedOneSidedCompressionTarget_holds` with an inhabitant at an actual pinned
port and `collarWindow_native_regular`; the other model's packet
(`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_row4_a9_r16_agy`) has the unfolded cap with rank two and
`a9_transverse_step_from_unfolded`.
Targets, in this order; stop one only at its strike limit; state VACUOUS / NON-VACUOUS for every proved statement:
T1. An ACTUAL inhabitant of the R3 `Row3Geometry` on the pinned tower (`pinnedTower_nonempty`): the inward torus with its
    immersion and regularity clauses — this removes "ACTUAL ROW3GEOMETRY WITNESS MISSING" from the ledger. If a clause cannot be
    met, prove which and propose the smallest change to R3 (do not edit R3).
T2. `CapInteriorSmoothingTarget` (the inner caps on ρ ≤ 3/4), reusing your window lemma and the unfolded cap.
T3. `CompatibleInwardGeometryTarget` (compatible regular extended cores with crossings).
T4. `ParallelCapWhitneyPairingTarget` as far as the box allows; then `a9Target` on R3 by `a9Target_of_parts`.
Audit `A9XAudit3`. Final message ≤ 15 lines.
