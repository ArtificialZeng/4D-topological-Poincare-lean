# LEAD-R16-H2-E1-A1, continuation 3 (time box: 110 minutes) — ONE canonical H2 layout on which A2 and A3 both hold

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `A3R` / `H2L`.
Run 2 is accepted (gate AcceptH2A3Parts). Your finding is the important one: the "standalone" Q⁺ of the accepted A2 witness
(`/Users/zeng/Lean4D-worktrees/codex/research/git_codex/lead_h2_a2a_r16_cx`: `actualA2_at`, `A2XLayout`, `A2XSlabs`, `A2XPush`) has no
`RoundedInput` (interior seam in the upper mark; unmarked frontier point). `A2TargetR2` is true and inhabited, but that witness is
useless downstream: an existential leaf was proved on a witness its consumer cannot use.
Decision of the lead: the H2 leaves are proved on ONE canonical layout, defined once and named, and every later leaf (A3, B1,
B2 input, B3, …) is stated and proved for THAT layout. You define it.
Targets, in this order; stop one only at its strike limit; state VACUOUS / NON-VACUOUS for every proved statement:
T1. `H2LCanonical.lean`: `canonicalLayout`, `canonicalSlabs`, `canonicalPush` on the anchored H1 output with INTRINSIC marks —
    the marks cover the frontier of each carved piece and no mark contains an interior seam where the prescribed height would
    have to be both locally maximal and regular (exactly the two defects you proved for the standalone one). Reuse the accepted
    `boundaryCollar U`, the push machinery of `A2X*` and your A1 shells; reshape the literal A2 carrier if needed and say what
    changed.
T2. `a2_on_canonical`: the frozen `A2TargetR2` for the canonical layout (port of `actualA2_at`'s proof).
T3. `roundedInput_on_canonical`: `RoundedInput` for the canonical Y⁺ and Q⁺ (two face residents, seed room, admissibility in the
    R2 form and in the collar-band R3 form of `codex-3/research/git_codex/lead_h2_b2_chain_r16`), discharging "compatible marked
    collars, protected product bands, middle-height seed resident" of your `A3RResidual`; then `a3_on_canonical` (the frozen A3
    target).
T4. `CANONICAL.md` (≤ 40 lines): the canonical definitions by name, the interface each later leaf must use, and what the B1 worker
    (same A2 scope, currently building on the standalone layout) has to re-base. If a clause of the frozen A3 or A2 target
    cannot hold for ANY layout, prove that and propose the smallest repair of the statement.
Audit `H2LAudit`. Final message ≤ 15 lines.
