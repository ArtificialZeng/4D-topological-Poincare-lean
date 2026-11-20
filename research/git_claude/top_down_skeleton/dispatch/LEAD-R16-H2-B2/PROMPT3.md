# LEAD-R16-H2-B2, continuation 3 (time box: 90 minutes) — the lead's decision on clearance: put it into the admissible collar

`COMMON_R16.md` stays binding; same scope, prefix `B2C`. Run 2 is accepted (gate pending). `exists_admissible_not_b2s2_R2` shows that
per-leaf patches are not enough: with an arbitrary protected open set `D.N`, a protected regular band blocks an exchange.
Decision. The protected set of the real H2 input is a COLLAR of the marked faces, not an arbitrary open set. Make that the
admissibility, once, so that clearance becomes a theorem instead of a premise of every leaf:
R1. `B2CStatementsR3.lean` (frozen, official compile, freeze file): `AdmissibleInputR3 Z D` = your `AdmissibleInput` plus: `D.N`
    is contained in a product collar of the marked faces on which the reference height has no critical point and the reference
    gradient-like field is the collar's product field, and the collar is saturated towards the faces (a flow line that enters it
    leaves through the face and does not return). State it with the fewest clauses the proofs below need; say for each clause
    where the actual H2 slab supplies it (`H2R5TargetR21`, the slab/collar provenance, A2/A3 of the frame in
    `codex/research/git_codex/lead_h2_frame_r16`).
R2. `connecting_orbits_avoid_collar`: under `AdmissibleInputR3`, for every state `S` (with the state invariant that its field is
    the reference field on `D.N`), every flow line joining two critical points of `S` is disjoint from `closure D.N`. From it:
    the clearance premises of `b2s7R2` (`hclear`, `hOld`, `hmark`) and the ordering clearance needed by B2S2 are THEOREMS.
R3. Check the counterexamples: the protected band of `exists_admissible_not_b2s2_R2` is not `AdmissibleInputR3` (compiled).
    `B2S2R3`, `B2S3R3`, `B2S6R3`, `B2S7R3`, `B2S8R3`, `B2R3`, `b2R3_of_leaves`: the leaves with clearance no longer a premise.
R4. Prove `B2S7R3` (from R2 and `b2s7R2_holds`) and `B2S2R3` (from R2 and `b2s2_of_marked_trajectory_cutoffs`: supply
    `B2CMarkedTrajectoryCutoffSupply` for admissible inputs). Stop a leaf only at its strike limit.
If the collar-saturation route fails at a definite point, report the exact failing step with a compiled counter-instance and the
smallest alternative. `REFREEZE_NOTE_R3.md` (≤ 50 lines) for the independent reviewer.
