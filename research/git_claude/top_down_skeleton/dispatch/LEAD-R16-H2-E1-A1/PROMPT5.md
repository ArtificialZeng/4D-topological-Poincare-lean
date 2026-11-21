# LEAD-R16-H2-E1-A1, continuation 5 (time box: 110 minutes) — a fit DESIGNED for the joint certificate

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new sub-scope `fit/` based on `joint/`, prefix `H2K`.
Run 4 is accepted (gate AcceptH2JointCorrections). Your three obstructions settle the question you asked.
LEAD DECISION: a CERTIFIED REPLACEMENT of the fit is authorized. The accepted fit came out of an existential supplier and
was never designed for rounding; certifying it would mean proving properties it does not have
(`fitted_interface_allows_shared_collision`). What is fixed and may NOT change: the frozen types `A2TargetR2` / `A3Target` (and
the frame R3 around them), the anchored H1 output, the E1 windows (`e1a_selection_holds`), A1 (`e1a_a1`), and the collar
`A2X.boundaryCollar U`. Everything else about the layout is yours to DESIGN — the earlier A2 proof on the old fit is not
sacred; A2 is re-proved on the new fit. Design it so that the joint certificate holds BY CONSTRUCTION:
  (a) a SMOOTH squeeze profile (strictly monotone, C^∞, equal to the affine pieces away from the two levels) — the
      piecewise squeeze is the source of the non-differentiable reads at `b` and `1 − b`;
  (b) coordinate-ball footprints with STRICT clearance from all four slabs and from one another, and the base of the paired
      slit at index zero outside the away footprint (`indexZeroShared_requires_away_clearance`);
  (c) carriers rounded from the start where that is simpler than moving them: if Y⁺ and Q⁺ are defined as sublevel sets of
      chamfered global depths, no motion and no transported marks are needed at all — only FRESH marks, collars, protected
      bands and seed points, read off the defining functions. Use your motion machinery only where a push is really part of
      the frozen A2 type.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 30 minutes). `FIT_DESIGN.md` (≤ 60 lines) and `H2KStatements.lean` (official compile): the designed fit as
    DEFINITIONS, and for each downstream reader the property it reads — A2, A3 (`RoundedInput`, R2, collar-band R3, seeds),
    B1 (face maps, corner retractions, `Pi1Data`), B2 (`AdmissibleInputR3` of
    `codex-3/research/git_codex/lead_h2_b2_chain_r16/r3b_reviewed/source/B2CStatementsR3b.lean`), B3/D1 — with a line saying
    why the design gives it. Check the design against your own three obstructions (compiled: they do not apply).
T2. `H2K.jointLayout O B X`, its slabs and push as CLOSED definitions; `a2_on_joint` (frozen type).
T3. Fresh marks: `JointMarkSupply` on the designed Y⁺ and Q⁺, then `a3_on_joint` (frozen type) and compiled inhabitants of
    `RoundedInput`, the R2 data and the collar-band R3 data at EVERY index including zero.
T4. `CANONICAL.md` rewritten for `H2K.jointLayout`; one line each for B1, B2, B3/D1 on what to import.
If a design choice above turns out impossible, prove it and choose the nearest that works — but keep ONE named layout.
Final message ≤ 15 lines, starting with "jointLayout: CLOSED DEFINITION" or "jointLayout: open — <exact residue>".
