# LEAD-R16-H1-I3, continuation 3 (time box: 110 minutes) — ONE disk-embedding theorem for I3 and I5

`COMMON_R16.md` stays binding (non-vacuity rule at its end). Same scope, new modules with prefix `I3C` / `DGP`. Run 2 is accepted
(gate pending): `finiteLoopPresentationLeaf_holds`; `i3GeometryW_of_remaining_three_leaves`. Three leaves are left; two of them
are general position, and you report they "need a multi-chart embedding argument". The I5 chain
(`codex-2/research/git_codex/lead_h1_i5_chain_r16_cx`: `i5GeometryW_of_disk_approximation_and_smoothPlaneSchoenflies`) is down to
the SAME need: `I5C.TransverseDiskApproximationLeaf U` (statement in `codex-desk/research/git_codex/lead_h1_i5_chain_r16/source/I5CStatements.lean`).
Decision of the lead: prove the multi-chart disk embedding ONCE, in the generality both chains need, then derive the three leaves.
Targets, in this order; stop one only at its strike limit; VACUOUS / NON-VACUOUS for every proved statement:
T1 (first 25 minutes). `DGP_PLAN.md` and `DGPStatements.lean` (frozen, official compile): the common statement — a continuous
    (or smooth) map of a compact 2-disk into the interior stratum of the 5-dimensional `W U` (and the half-site version on a
    4-dimensional face), with prescribed embedded transverse boundary germ (an "admitted crossing collar"), is homotopic rel a
    neighbourhood of the boundary, inside a prescribed open set, to a smooth EMBEDDING transverse to a given closed frontier
    hypersurface, and a finite family can be made pairwise disjoint (2 + 2 < 5). State exactly what each of
    `MarkedRelativeGeneralPosition U`, `AdmittedInteriorGeneralPosition U`, `TransverseDiskApproximationLeaf U` needs from it
    and prove the three compiled reductions.
T2. The multi-chart induction: finite cover of the compact disk by chart pieces; in one chart use the accepted chart-level
    theorems (`integration/research/git_codex/lead_row4_general_position`: `translationAvoidanceTarget_holds`,
    `supportedAvoidanceTarget_holds`, `diskTransversalityTarget_holds`, `c1_sheet_stability`) and the global layer
    (`globalDiskTransversality_holds`, pasting/transport/update modules); embeddings are stable under small C¹ perturbations on a
    compact set (already used in your one-chart site), so the already-embedded part stays embedded while the next piece is
    perturbed with support in its chart; injectivity between pieces by avoidance of a compact 2-dimensional image in dimension
    5 (dimension count: the bad translations form a null set).
T3. Boundary: keep the embedding and the prescribed collar during the frontier regularisation (the point you flagged).
T4. The two I3 leaves and the I5 leaf from T2–T3; then `i3GeometryW` from the exchange-routing leaf alone. Audit `I3CAudit3`.
