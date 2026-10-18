Round 7 frozen author PASS: common regular levels, exact actual-W frontier formulas, both adapted ambient smooth face charts, and the cofinal five-condition controlled exhaustion are proved. A native global ChartedSpace/IsManifold instance on the frontier has not been assembled.

The original target is still the exact topological four-dimensional Poincare theorem. This batch works on the SAME literal CappedCylinder U and the SAME actual original-puncture U/W supplied by the reviewed end construction. Smoothness is conditional on an explicitly chosen compatible atlas on the unchanged puncture topology. Smoothing existence, a proper Morse/handle structure, Casson/Whitney geometry, DET, topological handle cancellation and the proper product theorem remain unproved. full_original_theorem_proved=false; submitted=false.

The main geometric consumer is RegularNeighborhoodConsumer.lean:18,
Poincare4D.RegularProperEnds.exists_capped_regular_neighborhood_with_face_charts.
Given compact K ⊆ open O in literal W over smooth P, it CONSTRUCTS f : P × ℝ → ℝ and r ∈ (0,1) with D={w | r≤f(ambientInclusion U w)} compact, K⊆interior D, D⊆O, and the exact relative formulas

  interior D = {w | r < f(w)},
  closure {w | r < f(w)} = D,
  frontier D = {w | f(w)=r}.

It retains ambient smooth compact support and smooth compact support of EVERY full slice x↦f(x,t), hence both complete restrictions at t=0 and t=1. All three derivative nonvanishing conclusions are proved at the same chosen r. For every bottom/top frontier point it returns an actual C∞ PartialDiffeomorph with exact image equality onto a level hyperplane cut by the corresponding half-space. There is no assumed regular-value, regular-neighborhood or chart witness in this consumer's inputs.

The original-input end consumer is ControlledRegularEnds.lean:67,
Poincare4D.RegularProperEnds.exists_actual_regular_controlled_ends (the exact line may be read from the source). It takes original h,p and a chosen ChartedSpace c on the SAME puncture topology with its smoothness proof. It calls exists_actual_controlled_ends h p once and retains its U/W, actual proper inverse maps a,b, actual W-side homotopies R,S, their WHOLE-cylinder properness, and proper bottom/top inclusions. It produces E,D,f,r with a genuine cofinal CompactExhaustion D, common regular levels at every stage, exact frontier/interior/closure formulas, exact face preimage formulas, and ALL FIVE StepControl conditions between consecutive D stages. No regularity hypothesis is added to this theorem.

Every adapted face-chart theorem applies directly to these SAME f_n,r_n: the stage output supplies hf, ambient derivative regularity, and both full-face derivative conditions. Thus the chart inputs are already proved stage conclusions, not missing geometric inputs. The standalone compact-neighborhood consumer also explicitly closes both chart-existence conclusions for its constructed f,r.

New sources and proof chain:

- CommonRegularLevels.lean: exists_common_regular_value applies the freshly compiled compact-support manifold Sard theorem on the boundaryless ambient P×ℝ and both boundaryless full copies of P. The union of the three critical-value sets is proved volume-null. A point is selected from the positive-volume interval (0,1) outside that union. Its positivity ensures any point of its level lies in the relevant support; the exceptional zero level is excluded. This is NOT an inference from three arbitrary dense sets. exists_capped_regular_barrier immediately consumes it on the round-six actual finite-bump construction.
- CappedRegularFrontiers.lean: capped_regular_frontier_formulas proves all three formulas on W. A hypothetical local extremum at height zero or one is pulled back along the FULL face P, where tangential regularity contradicts the local-extremum derivative theorem. At height strictly between zero and one, the local extremum transfers to the boundaryless ambient P×ℝ. This is why ambient regularity alone is not substituted at native boundary points.
- ControlledRegularEnds.lean: exists_capped_regular_controlled_exhaustion inserts D_n between E(2n) and interior E(2n+1). The original StepControl at 2n+1 has input outside E(2n+2). Since E(2n+2)⊆D(n+1) and D(n)⊆E(2n+1), it gives all five conditions from outside D(n+1) to outside D(n). Compactness, nesting by interiors and cofinality are actual CompactExhaustion fields. The thresholds r_n are the genuinely common regular values, not the old fixed 1/2.
- CappedFaceCharts.lean: joint_height_mfderiv_surjective derives surjectivity of d(f,height) from the nonzero horizontal/full-face differential. It chooses a horizontal vector correcting the f-value after a prescribed vertical displacement. exists_level_height_chart consumes the reference interior submersion-coordinate theorem and returns a smooth partial diffeomorphism recording BOTH f and height exactly. The coordinate tail is retained in the reference's exact Fin(finrank ℝ(Euclidean4×ℝ) − finrank ℝ(ℝ×ℝ)) form; no numerical index cast is hidden in this API.
- CappedFaceCharts.lean:124/152, exists_bottom_frontier_chart and exists_top_frontier_chart restrict these charts to y.2<1 at the bottom, and y.1∈U ∧ 0<y.2 at the top. These open restrictions exclude the opposite face and the deleted top cap. On those sources, membership in the actual embedded W is exactly 0≤height, respectively height≤1. The proved EQUALITIES are

  Φ '' (Φ.source ∩ ambientInclusion U '' frontier D)
    = Φ.target ∩ {q | q.1.1=r ∧ 0≤q.1.2},

  Φ '' (Φ.source ∩ ambientInclusion U '' frontier D)
    = Φ.target ∩ {q | q.1.1=r ∧ q.1.2≤1}.

  They are onto the entire indicated local model, not merely containment. Their first two coordinates are exactly (f(y),height(y)), so the native face and frontier are recorded by distinct coordinates. The returned PartialDiffeomorph includes smoothness of both directions.
- RegularNeighborhoodConsumer.lean constructs f,r and consumes all of the preceding conclusions for arbitrary actual K⊆O. It does not assume regularity as a certificate field or introduce another proper-product/Poincare endpoint wrapper.

Fresh reference build, permitted explicitly in round seven:

Ten previously missing complete library sources were compiled from their UNCHANGED read-only upstream files with official Lean 4.35.0, INTO round7/objects at their TRUE module paths. No upstream/package/configuration file and no shared old object was overwritten. All ten whole-source logs have zero diagnostic bytes and zero warnings. NO source compatibility patches were needed; ported/ contains no Lean source and the patch list is empty.

The eight Sard/extremum prerequisites are:

  DifferentialGeometry.External.TauCeti.Analysis.Calculus.Sard.EqualDimension
  DifferentialGeometry.Analysis.Calculus.Rademacher
  DifferentialGeometry.Analysis.Integration.Measure.LipschitzChangeOfVariables
  DifferentialGeometry.Analysis.Calculus.Inverse.LocalSubmersion
  Mathlib.Analysis.Calculus.TaylorIntegral
  DifferentialGeometry.Analysis.Calculus.Sard
  DifferentialGeometry.Topology.Manifold.Sard
  DifferentialGeometry.Topology.Manifold.LocalExtrema

The two adapted-chart dependencies are:

  DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSlice
  DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts

The successful commands, upstream source hashes, output hashes and logs are in evidence/fresh-library-provenance.json. evidence/dependency-builds.json also retains iterative attempts. Early loader-failure records refer to log paths subsequently overwritten by the successful build of that same module; only the explicit successful records in fresh-library-provenance.json are claimed as completed build evidence.

Lean resolves a namespace from the first object prefix containing its directory. Fresh DifferentialGeometry/Mathlib modules therefore require the selected existing modules and loader sidecars in the same overlay. build_deps.py creates READ-ONLY-TARGET symlinks inside round7/objects for the selected cached .olean/.olean.server/.olean.private and IR/signature metadata. The shared files remain unchanged. evidence/namespace-overlay-links.json records every actual link, target and SHA256; the symlink targets are read-only reused objects, not freshly authored proof outputs. Missing sidecars initially caused loader failures; they were repaired solely in the local overlay. No cache shortage is claimed as unavailable mathematics.

Verification and reuse:

Official Lean 4.35.0 author PASS: FIVE complete new proof sources, TEN complete freshly built required library sources, all TEN new author public declarations and all SIXTY-THREE fresh-library public declarations queried individually (73 total). Every query uses only propext, Classical.choice, Quot.sound. This includes ContDiffOn.sard and ContMDiff.sard_of_isCompact, so the selected Sard theorem is checked transitively. No sorry/admit/new axiom/unsafe token occurs in the fresh proof sources after comments are stripped.

The final five-source compile and 73-query commands/results are in evidence/verification.json and evidence/AxiomAudit.log. source-freeze.json freezes all fifteen selected source hashes; fresh-library-provenance.json links the ten library objects to their complete source compiles, and evidence/new-object-hashes.json records all local new output artifacts. evidence/source-hashes-before/after.json and evidence/selected-old-artifacts.json record the source/config/control and reused-cache freezes.

The old research reuse is explicitly separated: 23 independently reviewed research objects, plus TWO round-six frozen author objects (CappedSmoothBarriers and ControlledSmoothBarriers). Round-six independent review was pending at task issuance; no independent PASS is claimed here for that batch. Its source freezes and author fresh2/all6 PASS are checked. Round-four ActualWPackage is selected from actual_product_consumer_peer_review, not the old author cache. Existing old objects are reused without rebuild; only the TEN previously missing reference/library modules were newly built.

Reproduction from the worker directory:

  python3 round7/build_deps.py DifferentialGeometry.Topology.Manifold.Sard DifferentialGeometry.Topology.Manifold.LocalExtrema DifferentialGeometry.Topology.Manifold.RegularLevel.HalfSpaceSliceCharts
  python3 round7/verify.py

The first command builds missing objects in dependency order and creates the local overlay; with the frozen objects already present it reuses them. The second recompiles the five complete author sources and repeats the public axiom audit, checking the recorded source/object hashes for the already completed ten library builds. A reviewer seeking an independent fresh dependency rebuild should use a separate empty review output prefix and the recorded upstream commands, without changing this frozen batch.

Exact remaining geometric scope:

This run produces actual regular-level frontiers and explicit adapted AMBIENT charts at both faces. It has not installed a global ChartedSpace (EuclideanHalfSpace 4)/IsManifold instance on the frontier subtype, restricted the ambient charts into a native assembled frontier atlas with a smooth inclusion, or constructed a manifold-with-corners structure on D. For such an interface, the next steps are to supply the interior scalar-submersion slices, restrict the displayed adapted face charts to the actual frontier subspace, normalize/reindex the coordinate tail as needed, and assemble the compatible native atlas (the checked HalfSpaceSlice library provides a relevant assembly consumer).

Independent stage functions f_n,r_n give the checked regular compact exhaustion. They have NOT been combined into one global proper Morse function compatible with both ends, nor into Morse slabs or the subsequent handle exchanges/cancellations. R/S remain the actual proper inverse-composition homotopies; an end-fixed proper strong deformation retraction is not asserted. The compact dimension≥6 diffeomorphism h-cobordism theorem has not been instantiated at five or supplied a topological Whitney input. Compatible smoothing, Casson/DET, proper-product geometry and the original Poincare conclusion remain open.

All compilation has finished. This is a frozen integration checkpoint for root and its independent reviewer. No child agent, extra worker, commit, publication or configuration change was used.

Final measured gate counts: 6099 imported source headers; 40259 old cached artifacts including loader sidecars; 38390 local read-only-target links. All those cached artifact hashes and all source/config/control hashes were unchanged across the gate. 212 preceding proof/evidence/output files remained unchanged; root-managed current round-seven stdout/stderr captures were excluded from that old freeze. Historical predecessor object hashes were also compared in evidence/predecessor-cache-comparison.json.

Frozen new author source hashes:

  CommonRegularLevels.lean: c2143acea572d5239c24ed66afb7be63a41a6d7f0d5f8552a830bf208844f3e5

  CappedRegularFrontiers.lean: 03796b32a71bd9ab84b2e31f21192548dfdfe21080406d937a5f4b18cc4006aa

  ControlledRegularEnds.lean: 205abda2f2f1cf7e3d3e7a0b96cd93b42988491692b6a8a6e50a67ed3cb2e4d6

  CappedFaceCharts.lean: fb16754542a928f2811d5906b12d74b7363749bfded5ef9a90adda462ac2f798

  RegularNeighborhoodConsumer.lean: 5af19ece1c9b810dc1f1ee0fe04b6d53c991499f44ecb14cf93f4968e5224417

full_original_theorem_proved=false; submitted=false.
