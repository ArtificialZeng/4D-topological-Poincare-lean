# LEAD-R16-H2-E1-A1, continuation 6 (time box: 110 minutes) — A3 on `H2K.jointLayout`: the fresh mark supply

`COMMON_R16.md` stays binding (read its last section: two gate rules added at 02:00Z). Same scope, new sub-scope `marks/` based
on `fit/`, prefix `H2K`. Run 5 is accepted (gate AcceptH2JointLayout): `H2K.jointLayout` is the layout of the H2 frame from
now on, and `a2_on_joint` is the first H2 geometry leaf proved on an object every later leaf can use. Do not change the
three closed definitions any more — downstream workers start importing them.
This run is measured by ONE theorem: `a3_on_joint` (frozen `A3Target` type) with its compiled inhabitants.
Targets, one at a time, in this order; VACUOUS / NON-VACUOUS for every proved statement:
T1. The smooth atlas of the designed Y⁺ and Q⁺ (cornered pieces): charts at interior points, face points, ridges and rims,
    read off the defining functions of the designed fit (smooth squeeze, bevel) — no motion, no transported marks.
T2. The three face collars (lower, upper, side) on the fresh marks, with the nonempty side, and the product germ.
T3. The protected product bands (two endpoint bands, the bi-invariant side band), compatible with the collars; the
    middle-height seed points you already have, outside the side band.
T4. `JointMarkSupply` on `jointLayout` at EVERY index including zero; `a3_on_joint`; compiled inhabitants of `RoundedInput`,
    the R2 data and the collar-band R3 data (`AdmissibleInputR3` of the B2 lane:
    `codex-3/research/git_codex/lead_h2_b2_chain_r16/r3b_reviewed/source/B2CStatementsR3b.lean`, read-only) at the corner that
    was empty on the old layout. `CANONICAL.md` updated with the names B1, B2 and B3/D1 import.
If one supply strikes out, say which field and why (a compiled obstruction if the design is at fault — then the smallest
change of the DESIGN, stated, not made, since the definitions are now fixed).
Final message ≤ 12 lines, starting with "A3 on jointLayout: PROVED" or "A3 on jointLayout: open — <exact field>".
