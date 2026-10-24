# CL-ACTUAL-SMOOTH-PIECE-LOCALIZATION

Owner Claude-Q, existing session only after completed support-cover handoff b3f9f9257. READY. Exclusive write scope: `/Users/zeng/Lean4D-worktrees/claude-q/research/git_claude/actual_smooth_piece_localization/`. Keep all other authors and sources unchanged. Commit on agent/claude-q; no push, new model or whole-repository census.

## Actual consumer and scope

Freedman1982 p389, arc/annulus general position in the proof of4.3. Root now has compact old-pair protection (8a1aaa86d/019cb43cd) and same-isotopy smooth-piece preservation (06e3707c9/182728012). The current arcs after each supported move may occupy different original canonical charts. Before the next local move ALL current smooth pieces must be restricted to a chosen actual compact chart region, preserving their ORIGINAL parameter points. Your cf1c23d39 `block_local` proves this for the original annulus only; supply the arbitrary smooth-piece version needed for current arcs. Do not rewrite native annulus geometry, support cover, generic GP, or CP2 transport.

## Correction to support-cover handoff usage

Your support-cover theorem06f377a51 correctly proves coverage of the whole old intersection by the UNION of open inner balls. It does NOT imply that the whole intersection is in EACH selected ball. Thus the handoff sentence suggesting the local producer's intersection premise is automatically supplied per chart must not be used. Root will localize to a fixed target core, include all potentially incoming arc points in a larger compact region, and use a displacement margin; root owns this step and the finite induction. No change to your proved support-cover statement is requested.

## Freeze exact target before proof

Use the ORIGINAL `FiniteKinkPlumbing.Space sign`, `FiniteOrientationTransitions.ChartIndex/sourceSet/chartMap/transition`.
Let E:Type with NormedAddCommGroup E and NormedSpace ℝ E, ι:Type with Finite ι, n:ℕ, sign:Fin n→Bool,
c:ι→ChartIndex n, D:ι→Set E, f:ι→E→Ambient, chosen i:ChartIndex n, compact K⊆sourceSet i.
Inputs ONLY:
- each D j compact;
- each f j globally ContDiff ℝ ∞;
- each f j '' D j ⊆ sourceSet (c j);
- K compact, K⊆sourceSet i.

Prove existence of D':ι→Set E and b:ι→E→Ambient satisfying ALL:
1. each D' j compact and D' j⊆D j;
2. b j = transition sign (c j) i ∘ f j, globally ContDiff ℝ ∞;
3. b j '' D' j ⊆ K (therefore in sourceSet i);
4. for every ORIGINAL x∈D j, x∈D' j iff `chartMap sign (c j) ⟨f j x, original_source_proof⟩ ∈ chartMap sign i '' (Subtype.val ⁻¹' K)`;
5. for every ORIGINAL x∈D' j, the pointwise mark in chart i equals the original chart-c-j image of f j x; no reparameterization;
6. EXACT physical union equality:
   `(⋃ j, chartMap sign i '' (Subtype.val ⁻¹' (b j '' D' j))) =
    (⋃ j, chartMap sign (c j) '' (Subtype.val ⁻¹' (f j '' D j))) ∩
    chartMap sign i '' (Subtype.val ⁻¹' K)`.

No supplied localization, cover, numerical margin, successful move, image-equality or regularity conclusion. Empty pieces and E=ℝ are included. Target and expanded Raw consumer must compile and be committed before proof. Use a clearly named namespace; theorem full name and signature in REPORT.

## Direct route / suppliers / validation

Reuse your cf1c23d39 proof: compact chart image is closed in actual T2 quotient; define D' by original source-point preimage of that image; canonical affine transition gives b and exact equality. A continuous map on D-subtype avoids needing an unjustified globally defined chart map. Only generalize the original same-point restriction argument. Direct source references: cf1c23d39 `transition_contDiff`, `isCompact_chartImage`, `block_local`; canonical `chartMap_overlap_transition`. Root CP2 is consumer context, not an additional required transitive rebuild.

Copy/reuse your existing source-bound Lean4.35 environment/build wrapper, prepend only the new objects directory. Record exact command and source-bound successful receipt. Compile final Target/Raw/proof/owned gate, standard3 only, no sorry/admit/unsafe/new axioms; preserve failed probes separately. Necessary direct pins only, not a supplier census. Make separate proof and handoff commits with actual SHA, final receipts, unresolved finite iteration and original theorem OPEN. Author verification permits next development; no independent semantic acceptance claimed.

Root owns target-core clearing and finite composition; no overlapping files. If the target is invalid or missing a necessary ordinary hypothesis, give the exact obstruction before changing it. Compile/Git SHA null until actual completion.
