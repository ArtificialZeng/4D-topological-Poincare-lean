# LEAD-R16-ROW34-R3, continuation 4 (time box: 110 minutes) — revision R3.1 for B7, then the Theorem 4.3 chain (B8)

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `R3C`. Run 3 is accepted (gate AcceptRow34B4a).
State of the contract. (i) The A9 geometry record is under revision R3.2 and is now OWNED by the A9 worker
(`codex-4/research/git_codex/lead_row4_a9_r16_cx/cont4`, in progress: `Row3GeometryR32` with a proper smoothing track instead
of the exact `core_image`, closed-term inhabitants on both kink signs). Do NOT touch B4a, B4b, B5 or the A9 leaves in this
run: they wait for that record; you will re-base `row4_of_leaves` on it in a later continuation. (ii) The independent review of
R3 (`claude-q/research/git_codex/lead_review_r3_agy/REVIEW_ROW34_R3.md`, `SUMMARY.md`) is adopted as R3.1: `graftTarget` was
probed FALSE as stated (an arbitrary non-smooth reparametrised topological sub-tower puts a V-crease on the upper boundary).
(iii) Row 10 now waits for exactly one thing from you: the thirteen-layer placement family
(`codex-4/research/git_codex/lead_row10_frame_r16/continuation4/LEAVES_ROW10.md`: `PlacementFamilyLeaf`, seven applications of
`theorem44Strong`, THREE protected spines suffice — R4.1). So the chain 4.3 → 4.4 is the critical path of this contract.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 30 minutes) — R3.1 for B7. Reproduce the reviewer's probe against `graftTarget`. Then `R3CStatementsR31.lean`
    (frozen, official compile, freeze file, `CHANGES_R31.md`): `SubTower` carries block-interior smoothness (your
    `actualSubTower_block_interior_smooth` shows the actual one has it) and `Graft` carries thinned-root provenance — OR both
    leaves are specialised to the actual objects (`B7A.topologicalSubTower`, `B7Theorem42Actual.actualPlacement`); choose the
    version with a compiled inhabitant and say why. Answer your own open review question on B7c (root-thinning read versus
    specialisation to the actual paste) the same way. `subTowerTarget_holds` re-proved on R3.1; the assembly re-compiled.
T2 — B8s `embeddedShadowStrong` on the actual placement (the `CleanAnnulus` / `CleanCollar` read is unchanged).
T3 — B8c `collarCorrectionTarget` (your `actualCollarTorusPush` gives the torus in every internal four-stage collar): the
    corrected annulus and the immersed clean collar as ACTUAL witnesses.
T4 — `collarChainStepTarget` (a matched successor for each step), then `collarChainTarget`; B9 `triangularStageTarget` only
    with time left. Every residue a NAMED leaf with exact type.
`LEAVES_R3.md` updated to R3.1 with the count OPEN before / after. Final message ≤ 15 lines.
