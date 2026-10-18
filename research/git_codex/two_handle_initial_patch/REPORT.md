# Actual p=2 initial collar patch — AUTHOR FINAL

Both new whole sources compile in official Lean4.35.0 with zero diagnostics. The empty-prefix author gate checks all38 compiled declarations (15 public,11 private including generated names,12 other generated/internal), standard `propext`, `Classical.choice`, `Quot.sound` only, with axiom/unsafe/partial/implementedBy guards. This is author verification, awaiting independent review of these two new sources.

## Actual mathematical result

Namespace `LashofTwoHandleInitialPatch`, terminal `exists_initial_collar_patch`. The SAME physical space is `EuclideanSpace ℝ (Fin2) × EuclideanSpace ℝ (Fin2)`. No circle is replaced by a square or one-coordinate Side. `M₁`, `D₂`, `Qband`, `innerAnnulus` use the genuine side-vector norm and free-vector norm. Closure D₂ is compact and remains inside the original p2 collar; the entire attaching `S¹ × closedBall0(1)` lies in D₂ and M₁. The closed band Qband contains the entire free disk through norm5/4, including its rim.

The terminal consumes exactly the original special-case data: W open in the physical collar containing closureD₂; original regular f on M₁ into arbitrary topological Q; collar local homeomorphism τ; continuous fibre-injective collar-valued original h normalized only at the zero parameter/time vertex; whole M₁∩W front factorization; and a compact collar obstacle K. These special geometric hypotheses remain explicit, rather than silently weakened to AgreeNear.

The proof calls the already constructed generic InitialCollarExtension to produce J, its support S, off-T relative stationarity, and whole-Nb front equality. It next calls the actual p2 displacement producer for K∪S. A=J∘q is jointly continuous with jointly continuous inverse. The two source opens are Nb∩M₁ and the complement in M₁ of T∪Qband; their cover and branch equality are proved. Off T the relevant equality is J(p,t)=J(p,0), **not** J(p,t)=identity; whole-Nb front equality and the original factorization then identify the branches. Their actual total maps are local homeomorphisms, which proves total regularity of the constructed F.

The output retains the entire original front F(p,0,x)=f(p,x), a common open attaching neighborhood N with actual εt agreement with the SAME h, the actual parameter-preserving endpoint collar homeomorphism H and its regular inner-annulus restriction hnew, endpoint F=τ∘hnew, and avoidance of K on the WHOLE seam normside=3/4 and normfree≤5/4. The latter is a full S¹×closed transverse disk statement, not a punctured/rim-omitting version. q/J/overlap/cover/F-regularity/escape are all constructed, none is a desired-output hypothesis.

Nonvacuity is the original inclusion data: take W=collar, original h the physical inclusion, τ the collar inclusion, and regular f the M₁ inclusion. Source inclusions are open embeddings, and total maps are their product with the identity parameter map. All explicit front/normalization hypotheses then hold literally. The actual underlying p2 inclusion RegularFamily/common-germ witness is already checked in the frozen geometry prerequisite (`identity_handle_data`); no hypothetical extension witness is used here.

## Sources and provenance

`TwoHandleCollarRegions.lean` (99lines): SHA `0c01694b7a188f0f8ad968b13702e45d7819acae0646ca34e0d55fb0a8679c3b`.

`TwoHandleInitialPatch.lean` (238lines): SHA `26d8855d95a2490203aae102fcfac2c31a8c78e56d21c518152ffed0564f1815`.

This is the p2 first-time collar step analogous to the published Lashof proof pp316–317. The accepted p1 SampleCollarRegions/InitialCollarPatch proof structure is adapted with genuine two-plane physical coordinates; the product-of-closed-balls compactness proof is new for these coordinates. The short private open-cover regularity argument is explicitly credited in source. The old p1 sample module itself is NOT imported.

The actual loader contains6843 modules:2 new fresh targets and6841 readonly prior modules. Every old selected main object matches a preexisting precise bank:6115 accepted J-peer modules,725 frozen p2-geometry-bank modules,1 accepted RegularFamilyOperations peer object; zero unclassified old modules. Selected hashes and direct source/control hashes are fixed before/after. Generic J's39 frozen peer artifacts and RegularFamilyOperations'43 artifacts are checked. Old closure sources or companions are not rebuilt or newly semantically re-audited by this gate; there is no default Lake/promotion claim.

The raw verification conservatively labels geometry2 as author-frozen. Root independently finished geometry2/all82 during this task. `PREREQUISITE_PEER_RECONCILIATION.json` checks that root's freeze and both fresh peer object bytes match the exact geometry objects selected by this gate. The raw verification is preserved unchanged.

The old partial accepted namespace masked the native Lean root during the first formal preflight. Readonly official Lean cache priority fixed it. A second preflight corrected only the original source path for RegularFamilyOperations and added its exact accepted receipt. Both failed preflight evidence folders and the earlier legacy-relative artifact resolver note are preserved. No target rebuild had begun in those failures; no mathematical source was changed after SOURCE_FREEZE.

## Boundary of this result

This supplies the actual special-data initial patch for the next p2 good-position/two-stage consumer. It does not yet supply arbitrary-germ p2 reduction, the remaining-time good-position stage, full p2/B/S2, or Poincare. No Git operation, old-source modification, canonical write or cache modification was performed.
