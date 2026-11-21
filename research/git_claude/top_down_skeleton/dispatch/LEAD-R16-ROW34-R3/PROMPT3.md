# LEAD-R16-ROW34-R3, continuation 3 (time box: 100 minutes) — B4a: the actual moved cores

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `R3C`. Run 2 is accepted (gate AcceptRow34B4Block):
B4b is proved on R3 but its ACTUAL input (positive-port `MovedCores`) has no inhabitant; that inhabitant is exactly what B4a
produces, so B4a is now the leaf that turns the B4 block from vacuous into real.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. `B4InitialConfigurationTarget`: the controlled immersed disk configuration from `r2_row3OutputTarget_holds` and the A9 dual
    conversion (the A9 block is in progress in `codex-4/research/git_codex/lead_row4_a9_r16_cx`; take its R3 leaves as named
    inputs where they are not yet proved, and say exactly which).
T2. `B4WeakWhitneyStepTarget`: one weak Whitney move with the compiled pair selection, loop nullity and compact-support gluing.
T3. `lemma31MovesTarget` on R3 from T1–T2, and with it an ACTUAL inhabitant of positive-port `MovedCores` on the pinned tower;
    check the positivity of the moved cores' crossing counts that you flagged for B5; then `geometricDualNegligibleTarget_holds`
    applied to that inhabitant (non-vacuous).
T4. As far as the box allows: `B5MarkedNeighbourhoodTarget`.
Audit `R3CAudit3`. Final message ≤ 15 lines.
