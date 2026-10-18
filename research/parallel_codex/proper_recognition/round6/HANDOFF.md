Round 6 PARTIAL geometric checkpoint: actual ambient smooth barriers and all five controlled-exhaustion conditions are proved. The regular-neighborhood target is NOT proved.

The target remains the exact original topological four-dimensional Poincare theorem. All work in this batch is inside round6/. Earlier sources/evidence are frozen. Compatible smoothing, regular boundary hypersurfaces, the proper-product theorem, Casson/Whitney geometry, DET, handle exchanges/cancellation and the original theorem remain unproved here. full_original_theorem_proved=false; submitted=false.

The two new complete sources are CappedSmoothBarriers.lean and ControlledSmoothBarriers.lean. They introduce six public declarations, all consumed in this actual construction:

- CappedSmoothBarriers.lean:18, ambientInclusion U, is the literal continuous inclusion W → P × ℝ, (x,t) ↦ (x,(t:ℝ)).
- CappedSmoothBarriers.lean:28, ambientInclusion_embedding, proves this is an embedding. It does not claim it is closed or proper.
- CappedSmoothBarriers.lean:93, exists_capped_smooth_barrier, constructs a nonnegative smooth f : P × ℝ → ℝ with compact support and f ≥ 1 on the image of K. For EVERY 0 < r < 1, D = {w : W | r ≤ f(w)} is compact, K ⊆ interior D, D ⊆ O, and frontier D ⊆ {w | f(w)=r}. Every full slice x ↦ f(x,t), including BOTH t=0 and t=1, is smooth and compactly supported. Both actual end preimages of D are identified exactly with the corresponding restricted superlevels. No regularity of r is claimed.
- ControlledSmoothBarriers.lean:15, stepControl_refine, proves all FIVE StepControl clauses survive shrinking the avoided output set and enlarging the excluded input set. This includes the two whole-time maps and all three actual loop-homotopy families.
- ControlledSmoothBarriers.lean:43, exists_capped_smooth_controlled_refinement, constructs a genuine CompactExhaustion D on the SAME capped W from the independently checked controlled exhaustion E. Its stages are the actual superlevels {f_n ≥ 1/2}; E(2n) ⊆ interior D(n) and D(n) ⊆ interior E(2n+1). The ambient smoothness, compact support, both full-face restrictions, exact face-preimage equations, frontier containment, and all five consecutive-stage controls are retained.
- ControlledSmoothBarriers.lean:92, exists_actual_smooth_controlled_barriers, immediately consumes this refinement on the U/W and E supplied by exists_actual_controlled_ends h p. It retains the actual proper maps r,s, the actual W-side composition-inverse homotopies R,S, their whole-cylinder properness, and the proper bottom/top inclusions. The atlas c is quantified explicitly on the SAME puncture topology, and its IsManifold proof is an explicit input. No smoothing existence is asserted. This is an actual geometric precursor, not another Poincare recognition endpoint wrapper.

The compactness repair is fully checked. Because W is open in P × I, the image B of O under W → P × I is open in the full closed cylinder. The closed-cylinder embedding into P × ℝ supplies an ambient open V with cylinderInclusion⁻¹(V)=B. The finite-bump construction has tsupport f ⊆ V. Thus, at every positive r,

  ambientInclusion '' D = {z : P × ℝ | r ≤ f z} ∩ {z | z.2 ∈ [0,1]}.

The right side is compact, and it lies in the actual image of W, including at height one. Compactness of D follows by the genuine embedding. There is no use of a proper projection of W, a fictitious closed embedding of W, or a compact preimage assertion for an arbitrary embedding.

The finite-bump proof is specialized from the PRIVATE helper in reference Topology/Manifold/RegularNeighborhood.lean and compiled afresh as part of CappedSmoothBarriers.lean. It uses a finite compact subcover of neighborhoods on which the chosen SmoothBumpFunctions equal one, then sums those actual bumps. The full slice compact-support proof uses the closed embedding P → P × ℝ at fixed height. These source arguments, not an author's object file for an uncompiled new source, are the evidence for the new results.

The index/control inclusions are explicit:

  D(n) ⊆ E(2n+1),
  E((2n+1)+1) = E(2(n+1)) ⊆ D(n+1).

Apply the original StepControl at 2n+1 with these inclusions. An input outside D(n+1) is outside E(2n+2); outputs and contracting homotopies outside E(2n+1) are outside D(n). The proof keeps the full closed time interval and the exact end-image loop clauses. Cofinality and D(n) ⊆ interior D(n+1) are proved as native CompactExhaustion fields. The chosen R/S are still proper inverse-composition homotopies, not proved end-fixed strong deformation retractions.

Exact unresolved regularity step:

For the CONSTRUCTED f, choose a common r in (0,1) satisfying all three conclusions:

  ∀ z, f z = r → mfderiv I5 Iℝ f z ≠ 0,
  ∀ x, f(x,0) = r → mfderiv I4 Iℝ (fun y ↦ f(y,0)) x ≠ 0,
  ∀ x, f(x,1) = r → mfderiv I4 Iℝ (fun y ↦ f(y,1)) x ≠ 0,

where I5=(𝓘(ℝ,Euclidean4)).prod(𝓘(ℝ,ℝ)) and I4=𝓘(ℝ,Euclidean4). No such choice is assumed as a new field or function argument, and it is not proved by this batch. The fixed threshold 1/2 is used only for the smooth-barrier precursor and is not declared regular.

The available reference route is to apply compact-support Sard to the ambient f and both full-face restrictions, take the finite union of their null critical-value sets, and choose one r in the positive-volume interval (0,1). The constructed full-face smoothness and compact support are precisely the hypotheses needed for that next step. The reference Manifold/Sard.lean and its Euclidean Analysis/Calculus/Sard.lean dependency are present as source but have NO compiled objects in the allowed cache prefixes. Manifold/RegularNeighborhood.lean and Manifold/LocalExtrema.lean are also uncached. The failed initial import and the targeted source/cache hashes are recorded in attempts/uncached-reference-import.log and evidence/uncached-regularity-inputs.json. No old/reference module or dependency tree was rebuilt. This is a cache/formalization limitation of this constrained run, NOT a mathematical counterexample or impossibility result.

After the common regular value is proved, further work must establish equality frontier D={f=r}, the strict-superlevel interior/closure formulas on W, and actual smooth regular-level charts compatible with the native faces. At a point on a face, nonzero differential of the face restriction is the intended tangential regularity input for a chart adapted to (f,height). These chart/frontier conclusions have NOT been silently inferred from ambient regularity, ordinary continuity, or frontier containment. The boundaryless RegularExhaustion theorem is not applied to W. In particular this batch does not yet produce regular end neighborhoods meeting both faces regularly, a proper Morse exhaustion, or a handle structure.

The source-contract check in ../PROPER_HC_SOURCE_CONTRACT.md was read. Reference compact hcobordism_strip has dimension ≥6 and a diffeomorphism output; nothing here weakens that dimension or supplies a smooth Whitney cancellation. The read-only source Freedman1982 printed p.440 (text lines 3446–3463) motivates the five simultaneous conditions. This batch proves the actual smooth-superlevel precursor to the regular neighborhoods used there, with the regularity and later geometric gaps retained explicitly.

Verification and reuse (author checkpoint, not an independent review):

- Official Lean 4.35.0 fresh2/all6 PASS: two COMPLETE new source compilations, zero diagnostic bytes, zero warnings, and every public declaration queried. Only propext, Classical.choice, Quot.sound occur. The complete private bump/embedding/slice proofs are kernel-checked with their source.
- 23 independently reviewed research objects and 6020 total old objects were reused; none was rebuilt. In particular ActualWPackage comes from actual_product_consumer_peer_review/evidence/objects, not the round-four author cache. The two reviewed controlled-exhaustion objects come from proper_end_exhaustion_peer_review/evidence/objects. No author research prefix is selected.
- 6022 import headers were traversed for provenance. All selected source/object/config/control hashes remained unchanged. The 183 preceding proof/evidence/output records in frozen-earlier-artifacts.json remained unchanged. The current round-six stderr capture is root-managed live output, excluded from the old freeze as documented in evidence/freeze-exclusions.json; this worker did not write it.
- source-freeze.json records the two frozen source hashes. evidence/new-object-provenance.json records both new object hashes, their source hashes, compile commands and logs. evidence/old-cache-reuse.json and evidence/reviewed-prerequisite-provenance.json record exact selected old objects and successful independent predecessor evidence. evidence/verification.json, source-hashes-before/after.json, and AxiomAudit.log contain the full author gate. Reproduce from the worker directory with python3 round6/verify.py.

  CappedSmoothBarriers.lean: 05d9455aa184102a930b9c5f988622877459a231fc0d2ba10b4aca1297eb7d40

  ControlledSmoothBarriers.lean: daaf3334676579a118dcaf5ceaaa286a7926db0a6d790a8c2a946a505b3c14f1

Run complete for synchronization; no compiler remains live. The regular-neighborhood target is partial, full_original_theorem_proved=false, submitted=false. No child agents, extra terminals, commits, publication or configuration changes were used.
