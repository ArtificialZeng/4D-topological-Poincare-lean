# LEAD-R16-H1-I3, continuation 2 (time box: 90 minutes) — the canonical I3 chain: next leaves

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, prefix `I3C`. Run 1 is accepted (gate AcceptH1I3ChainCx).
Lead decisions: (1) YOUR chain is the canonical I3 chain; the paired run (`codex-4/research/git_codex/lead_h1_i3_chain_r16_agy`,
gate AcceptH1I3ChainAgy, now readable) proved `markedStripGermLeaf_holds` with a self-contained ambient extension and
`twoHandleInv2PreservationLeaf_holds` — port what your chain lacks instead of re-proving it; (2) mixed placement being impossible
in `HandleSiteR2`, boundary-touching moves go through interior and half sites; (3) the I4 leaf is now `i4GeometryWR22`
(subtracted handles of index 1 or 2), which does not change your target.
Targets, riskiest first; stop a leaf only at its strike limit:
T1. `MarkedRelativeGeneralPosition U` and `AdmittedInteriorGeneralPosition U` — use the proved chart-level general position
    (`integration/research/git_codex/lead_row4_general_position`: the five `…Target_holds`, `globalDiskTransversality_holds`) and
    the paired run's reduction of the embedded transverse disk family to its two sub-leaves, if that splits the work better.
T2. `FiniteLoopPresentationLeaf R` (compact frontier ⇒ finitely many generators: compare the I5 packets
    `codex-2/research/git_codex/lead_h1_i5_chain_r16_cx`, which prove compact-frontier finite generation).
T3. `AdmittedExchangeRoutingLeaf R`. Then `i3GeometryW_holds R` if all four are proved; audit `I3CAudit2`.
