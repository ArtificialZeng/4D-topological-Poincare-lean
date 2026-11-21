# LEAD-R16-CX-A9, continuation 6 (time box: 110 minutes) — close the two inhabitants: three residues

`COMMON_R16.md` stays binding (read its last section: two gate rules added at 02:00Z). Same scope, new sub-scope `cont6/`
based on `cont5/`, prefix `A9X`. Run 5 is accepted (gate AcceptRow4GeometryParts). Neither closed term exists yet, and
everything in rows 3–4 downstream of A9 waits for them, so this run is measured by ONE thing: closed terms of
`Row3GeometryR32` on the canonical `joinSupport`.
LEAD DECISION on the atlas: STAGE the missing library modules. You report that the local-degree supplier (`ChartParity`,
`EmbeddingParity`, about ten dependencies) exists in source but is not built in the frozen environment. Do what the I5
worker did an hour ago for the smooth planar provider (70 modules staged in four minutes;
`codex-2/research/git_codex/lead_h1_i5_chain_r16_cx/STAGING.md` shows the procedure): first a source audit of exactly the
modules to be staged (`sorry`, `admit`, `axiom`, `unsafe`, `partial`, `implemented_by`, `native_decide`: none), then build
them into a union overlay INSIDE your scope (never into the shared library; first `DifferentialGeometry` directory on the
path wins), 600 s / 8 GiB per staged library module, at most two at a time, and a throwing audit whose closure walk goes
through the staged modules. If the audit finds a forbidden token, stop staging and prove the parity fact you need directly.
Targets, one at a time, in this order; VACUOUS / NON-VACUOUS for every proved statement:
T1. The oriented atlas: parity of each connected ball chart relative to `stageInteriorReference` is constant
    (`chartOrientationParity_eq_of_isPreconnected`), reflect where it is one; `charts.positive_transition`, `compatible`,
    `interior_covered` on both pins.
T2. `JoinedCoreStageRegular` globally: regularity of the joined core across the finite attaching circle (the one place your
    tracks do not yet cover), then `core_immersion`, `core_regular`.
T3. `NormalCrossings` (`crossings`), then `torus_immersion`, `torus_regular` on the same atlas and `single` from your
    `joinedCoreContact_existsUnique` and `joinedSingleOfStage`.
T4. `positivePinnedGeometryR32` and `negativePinnedGeometryR32` as CLOSED TERMS, with a throwing audit. The moment one of them
    is closed, say so even if the other is not.
If a field cannot be inhabited, prove the obstruction and name the field.
Final message ≤ 14 lines, starting with "closed terms: positive YES/NO, negative YES/NO".
