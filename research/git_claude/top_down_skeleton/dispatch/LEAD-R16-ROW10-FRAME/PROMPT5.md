# LEAD-R16-ROW10-FRAME, continuation 5 (time box: 110 minutes) — start PROVING row 10 leaves; three design decisions

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new sub-scope `continuation5/`, prefix `R10F`. Run 4 is
accepted (gate AcceptRow10NamedLeaves): the frame is right; from now on the count of open leaves must go DOWN. Sixteen own
leaves are listed with "actual inhabitance UNKNOWN" — every one of them is stated for the selected source, so prove them for
EVERY source satisfying the contract (universal in the source and in the placement family `P`), which needs nothing from Row 8.
LEAD DECISIONS on your three old design questions, after an independent review with text citations
(`/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/lead_master_hunt_r16_agy/ROW10_ANSWERS.md`; read it, verify each
claim it makes about your files before using it, and rebut with compiled evidence where it is wrong):
(Q3) Frontier identity: `frontier_overlap_control` (⊆) stays the assembly leaf. The equality `frontierIdentitySpecification`
     is NOT promoted to a leaf unless you first prove `nextOpenPorts` disjoint from the positive-frontier preimage; the layer
     index `6(n+1) − 1` and the open attaching interior are confirmed against F:1854–1872.
(Q4) Closed design: ONE canonical closed design model from `closedDesignWhGen` (the formula of `designWhGen` on the closed
     bidisk, radial level `c = 1` on the rim) — no arbitrary `ClosedDesignModel` parameter and no trivial rim relation (that
     version cannot be homeomorphic to the design: `Wh_{c=1}` is collapsed on one side only). Check `BranchBinding` at the
     constant-true branch (`frontierSlice … = ∅`?) with a compiled fact.
(Q5) Sphere: split `SphereChoice`. B6.TARGET (`B.SphereQuotient ≃ₜ DiagramSphere`) becomes a LEMMA from
     `actualAlphaRecognition_holds`, the full collar binding and the beta geometry (one-point compactification of the image of
     the interior); B6.SOURCE (`OnePoint B.Interior ≃ₜ DiagramSphere`, Freedman's Theorem 2.1) stays a leaf, stated under
     `DefinesActual`; B8 is stated on that alpha-induced target chart.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1. The three decisions as `R10FStatementsR42.lean` (frozen, official compile) with `row10Target_of_named_leaves` re-compiled;
    then B6.TARGET PROVED.
T2. Leaves about the meeting and beta, universal in the source: `MeetingChoice`, `Proper`, `Sep`, `Diagonal` — prove what the
    accepted R4 packets (`RGX…`, `RGC…`, `R4NonVacuity`) already give; each remaining one gets its exact residue.
T3. `RelativeEngulfingLeaf P` for an arbitrary placement family (engulfing a placed compact tower into small closed 4-balls
    in the standard chart; Freedman F:1673–1717), then `FrontierControlLeaf` / `RegularChartLeaf` as far as the box allows.
T4. `LEAVES_ROW10.md` updated: PROVED / OPEN counts before and after this run.
Final message ≤ 15 lines, starting with "open own leaves: 16 → N".
