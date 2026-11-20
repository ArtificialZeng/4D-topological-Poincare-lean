# LEAD-R16-H2-B2, continuation 4 (time box: 90 minutes) — the collar decision, CORRECTED after independent review

`COMMON_R16.md` stays binding (note its last paragraph, the non-vacuity rule); same scope, prefix `B2C`. The lead stopped your run 3
on purpose: an independent review found the decision of PROMPT3 unsound as written. Keep whatever you built in run 3 that survives.
Read the review first: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_codex/lead_xreview_r16_agy/REVIEW_B2R2.md` (§2.2 the positive
argument, §2.3 four breaks, §2.4 the minimal repair). Verify each of its claims before relying on it; where you disagree, compile
the counter-instance.
What was wrong in PROMPT3: (1) "`D.N` contained in a saturated collar" does not constrain the field outside `closure D.N` — the
saturation must be a property of `closure D.N` itself; (2) the strip field of a crossing (`C.strip.V`) was not tied to `S.V` on
`D.N`; (3) avoiding the collar by CONNECTING orbits does not give `hOld` nor the trajectory cut-off for B2S2, which concern
non-connecting flow lines — on an ideal product collar a critical value below δ breaks both; (4) `frontier Z.carrier ⊆ D.N` was
missing.
Corrected decision (the standard collar-band convention of relative Morse theory):
R1. `B2CStatementsR3.lean` (frozen, official compile, freeze file):
    (a) `AdmissibleInputR3 Z D` = your `AdmissibleInput` plus `frontier Z.carrier ⊆ D.N` and a decomposition
        `closure D.N ∩ Z.carrier = L ∪ U ∪ Sd` for some `0 < δ < 1/2`: `D.base ≤ δ` on `L`, `D.base ≥ 1 − δ` on `U`, `L` forward-
        saturated to `Z.lower` and `U` backward-saturated to `Z.upper` inside `closure D.N`, and the side collar `Sd` bi-invariant
        under `D.Vref` with `dfV(D.base, D.Vref) = −1` there;
    (b) the state invariant `∀ x ∈ Crit S, S.f x ∈ Ioo δ (1 − δ)` (as a field of an `AdmissibleState` over `MorseState`, or as a
        hypothesis of each leaf — choose the form that changes the fewest declarations), preserved by every leaf's output;
    (c) crossings and trajectory cut-offs carry `EqOn strip.V S.V D.N`, windows `(a, b) ⊆ (δ, 1 − δ)`, and the unit defect inside
        `interior Z.carrier \ closure D.N`;
    (d) `B2S1R3 … B2S8R3`, `B2R3`, `b2R3_of_leaves` on these.
R2. Theorems, not premises: under R1, `hmark`, `hclear`, `hOld` of the cancellation and the room germ of the trajectory cut-off
    hold (flow lines starting outside the bi-invariant side collar never enter it; the windows miss `L` and `U`).
R3. Non-vacuity and the old counter-instances (compiled): an inhabitant of `AdmissibleInputR3` with an admissible seed; the
    two-band example of `exists_admissible_not_b2s2_R2` and the review's low-critical-value example are NOT admissible; where the
    actual H2 slab supplies each clause (A3 of `codex/research/git_codex/lead_h2_frame_r16`, `exists_buffered_admissible_boundary`).
R4. Prove `B2S7R3`, then `B2S2R3`. Stop a leaf only at its strike limit.
`REFREEZE_NOTE_R3.md` (≤ 60 lines) for a second independent review. Final message ≤ 20 lines.
