# LEAD-R16-H7-SEAM, continuation 9 (time box: 100 minutes) — MASTER FRAME R4: belts R3 and selected IDENT

`COMMON_R16.md` stays binding (read its last section: two gate rules added at 02:00Z). Same scope, new modules with suffix
`R4`. Run 8 is accepted (gate AcceptH67Exchange). `live_active_empty` settles the order of work: no H6–H7 leaf can be credited
before the frame admits a B-active certificate. Both inputs of R4 are now available.
(1) Belts R3 — accepted (gate AcceptRow11BeltsR3): `codex-3/research/git_codex/lead_row11_frame_r16/continuation4`,
    `FOR_MASTER.md` (ten lines: what to import and which declarations to switch), `CHANGES_BELTS_R3.md`. Plus reads the inverse
    full B endpoint, minus the forward one; the three trap premises are vacuous under the signed window; the active
    reference output is inhabited. The fit leaves now rest on ONE named leaf `H4WhitneyFramingLeaf`.
(2) H3 R5, "selected IDENT" — compiled (gate AcceptH3R5): `codex-desk/research/git_codex/lead_h3_chain_r16`
    (`source/H3XStatementsR5.lean`, `CHANGES_H3_R5.md`, `FREEZE_H3_R5.md`). Its owner is freezing the FINAL R5 in parallel
    (merging a second audit; it adds hypotheses to the H3 leaves — connected middle, at least five slabs, joined B towers,
    constant heights — but does not change the shape of the package: one named selected middle carried through H3c/H3d,
    IDENT on that middle only). Adopt the selected-IDENT shape now; keep the H3 leaf types as parameters of your contract so
    the final R5 can be substituted without another revision.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. `H345LeavesR4.lean`, the R4 port of the H6 action read and of your `H67…R3` modules; `CHANGES_MASTER_R4.md`; freeze file.
T2. `poincare_of_all_named_leaves_R4 : H9Target`.
T3. Soundness, in the form decided earlier (a fully shared finite model is impossible by your
    `jointActiveModel_populated_unbounded`): (a) `live_active_nonempty_R4` — a compiled B-ACTIVE certificate model of the R4
    H345 contract (so `live_active_empty` no longer holds), with a genuinely moved plus source; (b) every PAIR of the four
    contracts jointly inhabited on a model; (c) each of your earlier refutations (`jointActiveModel_empty`,
    `…_trapped_plus_empty`, the orientation clash, `live_active_empty`) shown NOT to apply to R4, or the next obstruction,
    proved.
T4. `MASTER_R4.md` (≤ 80 lines): open counts per contract, named canonical witnesses, and which of your six H6–H7 leaves
    become non-vacuous on R4. Audit `H345AuditR4` (no well-founded recursion in helpers).
Final message ≤ 15 lines, starting with "R4 B-active model: EXISTS" or "R4 B-active model: obstructed — <exact pair>".
