# LEAD-R16-H2-E1-A1, continuation 2 (time box: 100 minutes) — H2 leaf A3: rounding the A1 shells

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `E1A` (or `A3R`).
Run 1 is accepted (gate AcceptH2E1A1): `e1a_selection_holds`, `e1a_a1`. `E1Between` stays open by decision of the lead: by your
`e1a_between_iff_core_escape` it is exactly a bound on the B/X carriers, so it is an obligation of the leaves that construct
those carriers (B3, D1), not of E1; note it in `LANE_STATUS.md` as such.
Next row of the H2 work queue (`codex/research/git_codex/lead_h2_frame_r16/WAVE.md`): Core A3 (XL): "Use the A1 corner charts and A2
carving. Prove the local chamfer, patch it at the ridges and prescribe the regular germ. Deliver one RoundedInput with two face
residents and seed room." The A2 carving is being built by another worker
(`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_a2a_r16_cx`: `boundaryCollar U` accepted; `SlabPushR2`/`A2TargetR2`
in progress) — take the carving as a named input where it is not yet proved.
`RoundedInput` carries `admissible : AdmissibleInput Z boundaryData`; the B2 lane is refreezing admissibility as R3 (collar-band
form: `codex-3/research/git_codex/lead_h2_b2_chain_r16`, `B2CStatementsR3.lean`, `REFREEZE_NOTE_R3.md` when present) — build the
rounded input so that the R3 clauses hold too (frontier inside the protected set, lower/upper δ-collars, bi-invariant side collar).
Targets, in this order; stop one only at its strike limit:
T1. The local chamfer: in the two-inequality corner chart of your A1 shells, a smooth rounding with prescribed regular germ,
    equal to the original outside a neighbourhood of the corner locus (one compiled local theorem, no carving needed).
T2. Patching along the ridges (finite cover of the compact corner locus) to a global rounded shell.
T3. `RoundedInput` for one shell with two face residents and seed room, from T2 and the named carving input; non-vacuity: the
    seed room is nonempty; the admissibility clauses (R2, and R3 if frozen by then) hold.
T4. The frozen A3 target of `H2FStatementsR2.lean` for that shell, or the compiled reduction with the residual frozen; audit.
