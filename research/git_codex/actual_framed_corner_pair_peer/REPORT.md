# Bounded semantic peer review — actual framed corner germs and whole-image pair charts

Verdict: **PASS for the exact local claims** of root18 `fc37a5177f67e4edc5edce8deef1ad92b37cf9c1` and mixed DeepSeek/Codex6 `f3af051be6378ad3550c440541e8744c3d695b5e`. No mathematical defect or blocked dependency was found in these stated claims. This is a bounded nonauthor semantic review using frozen successful source-bound receipts, not a new compilation or an audit of every earlier dependency. The full global disk, prescribed canonical Whitney boundary framing, Whitney move, DET/cancellation/product and original topological Poincaré theorem remain **MISSING/OPEN**.

## Independence and performed scope

The reviewer authored none of the six current mathematical modules, their mathematical proofs, or their author audits/evidence. The reviewer earlier authored the imported Codex53 `ActualPairedNormalProjection` / `ActualTransverseCornerChart` dependency and separate actual critical-crossing/moved-belt geometry. The reviewer also prepared earlier dispatch specifications, which is not authorship of these candidates. Independence here is from the current candidate authors, not a claim of having authored no earlier dependency anywhere in the project.

Read the two exact candidate reports, all six mathematical modules, both Audit.lean sources, the selected successful receipts/log summaries, verification records, and only the directly relevant existing actual patch/chart interfaces already needed to assess the claims. Recomputed current source/log/environment hashes and matched them to all eight selected successful receipts. Also checked the whole-image candidate's recorded object hashes. No source or library was compiled. No Git/index/state operation, author-file edit, other worktree change or broad project audit occurred. The only written file is this report in its new disjoint scope.

## Root18: actual thickening and exact germ semantics — PASS

`MixedCornerThickening.thickening` is the actual map

    (y,n) ↦ (beta(y₂),alpha(y₁))
      + (n₁ • quarterTurn(beta′(z₂)), n₂ • quarterTurn(alpha′(z₁))).

The normal coefficients are frozen at the selected center z. The zero-normal slice is the original mixed map for every y. `thickening_hasFDerivAt` proves the real derivative at (z,0) equals the existing mixed frame map by differentiating the original alpha/beta and the actual linear normalPart. Nonzero original coordinate velocities give the genuine continuous-linear equivalence, so the inverse theorem is applied to a produced invertible derivative, not an input chart/inverse/rank certificate. Its smoothness domain is the actual open first-projection preimage of W. `exists_thickening_chart` supplies a real OpenPartialHomeomorph J, both smooth maps on their whole true source/target, and J.source contained in that actual domain.

`ActualCornerThickeningChart.exists_actual_patch_germ_chart` keeps the supplied SAME C/epsilon/H/hH. Actual curve-source conditions give smooth alpha/beta on (-2epsilon,2epsilon); original ambient nonzero velocities and actual sphere membership give their nonzero surviving-coordinate derivatives. The IFT supplies J. The ambient map is literally

    Psi = C.chart.trans J.symm.

Forward smoothness composes C's true source smoothness with J.symm on its true target; inverse smoothness composes J on its true source with C.chart.symm on its true target. Source/target memberships are explicitly used before taking local smoothness. An ambient boundaryless-X assumption is not inserted: the ambient X retains the original halfspace model and the actual C supplied by the prior full-tube producer.

The zero-axis conclusion is **only the local parameter germ**:

    x in Psi.source ⇒
      (Psi x).2=0 ↔ exists y, (y,0) in J.source and x=H y.

This local restriction is present in both `HasActualPatchGermChart` and the producer. The forward implication uses Psi's actual injectivity on its source; the converse uses the proved zero-section identity, with membership from J.source. The proof never substitutes unrestricted range H for this germ. It does not produce one chart covering every parameter or claim recognition of arbitrary distant parameters.

`ActualFramedCornerGerm.exists_actual_framed_corner_germs` invokes the actual two-tube prescribed normal-frame producer exactly once, unpacks C/epsilon/H/hH/F/hF, and returns those same witnesses. All subsequent pointwise charts are proved on that same openSquare epsilon. It does not call another patch or frame producer to select convenient replacements.

## Whole-open embedding: compact interval step — PASS

`prescribed_patch_isEmbedding` proves embedding of H restricted to the **whole original** W=openSquare epsilon=(-2epsilon,2epsilon)^2. The proof does not use the smaller closedSquare embedding in hH or infer a topological embedding from immersion.

The compact step is valid: each original A/B is globally continuous and injective, the actual closed interval K=[-2epsilon,2epsilon] is compact, and X is Hausdorff. Consequently A|K and B|K are closed embeddings. The inclusion of J=(-2epsilon,2epsilon) into K is an embedding, so restricting yields genuine embeddings A|J and B|J. No claim that every global injective real curve is an embedding is made. No chart-source condition at the two endpoints of K is needed; chart-source membership is required only on J, exactly where hH supplies it.

The true partial chart restricted to its source embeds. The curves' codomain restrictions therefore embed in coordinate space. The actual first/second sphere plane equivalences show the vanished coordinates, and the surviving coordinate projections on these planes have explicit continuous inverses. Thus alpha|J and beta|J embed. Their product followed by swap embeds; the subtype/product homeomorphism is converted to exactly the literal z.val.1/z.val.2 map. Finally hH.coordinates_target supplies the true chart-target restriction, where chart.symm is an embedding, and hH.formula identifies the resulting composition with the SAME H|W. The repaired subtype projection step does not alter the mathematical map or domain.

`exists_actual_two_tube_embedded_immersed_corner_patch` invokes immersion0805 once, preserves the same C/epsilon/H/hH and all old derivative injectivity, then appends the embedding proof. Both actual full tubes, original meeting/transversality and original curve hypotheses remain explicit; no second tube is inferred from a generic sphere frame.

## Whole-image pair charts: the local-germ-to-whole-image bridge — PASS

`exists_whole_image_patch_chart` correctly uses an additional **proved embedding of H|W** to bridge the distinction above. From the supplied genuine germ J/Psi0, it forms

    U0 = { y:W | (y.val,0) in J.source }.

This is open in W by continuity. The inducing topology of the actual embedding supplies an ambient open V whose preimage under H|W is exactly U0. The original center is in V because its (z,0) is in J.source. Restricting Psi0 to V therefore preserves the actual center and both smooth maps/inverse domains.

For an x in the new source, the forward zero-axis implication supplies a germ parameter, and J.source containment puts it in W. In the reverse direction, if x=H y for ANY y:W and x lies in the new source, membership in V forces y into U0. The original germ equivalence then proves the zero-axis statement. This is exactly what excludes other portions of the WHOLE embedded open image from entering the local pair-chart neighborhood incorrectly.

The final law is genuinely

    x in Psi.source ⇒
      (Psi x).2=0 ↔ x in range (fun y:W => H y.val).

It is not merely the selected germ image. It is also **not unrestricted global range H** outside W. Only the ambient chart neighborhood is restricted; the original C, epsilon, W and H are unchanged. The proof does not assert global closedness/properness of H|W, nor need it. Genuine embedding/inducing topology suffices.

`exists_prescribed_patch_whole_image_chart` supplies both required inputs from the same original C/epsilon/H/hH/curves. `exists_actual_framed_whole_image_corner_charts` invokes the actual framed-germ producer once, retains C/epsilon/H/hH/F, its exact vector identities and all original pointwise germ results, proves H|W embedding from these same data, and appends a whole-image pair chart at every original parameter point. No chart C, radius, parametrization or F is reselected.

## Exact source and successful receipt pins

Repository root for paths below: `/Users/zeng/Lean4D-worktrees/codex/`.

| Host candidate | Mathematical source under research/git_codex/ | Current SHA256 | Final success receipt under its scope/build/ |
|---|---|---|---|
| fc37a5177f67e4edc5edce8deef1ad92b37cf9c1 | actual_corner_thickening_chart/MixedCornerThickening.lean | 9920f1fae712400bc12bcbb35a7b9208c7a943643b0b438bcfe5dfdc1012232c | MixedCornerThickening-003.json |
| same | actual_corner_thickening_chart/ActualCornerThickeningChart.lean | 6f35df396efa043992d8bbcc362fde93fb39e24cbe5a4f8978fbf2c314fa9ad0 | ActualCornerThickeningChart-003.json |
| same | actual_corner_thickening_chart/ActualFramedCornerGerm.lean | 8604ab1b68a2e1b00c8314ea8489224ffe075ef2f6d2087645b8c025b0616c70 | ActualFramedCornerGerm-001.json |
| f3af051be6378ad3550c440541e8744c3d695b5e | actual_whole_open_corner_embedding/WholeOpenCornerEmbedding.lean | dc20a96e3a3adcb2030b36c6dfe6dab66f063b3b8724f5e7325908278d16fb27 | WholeOpenCornerEmbedding-001.json |
| same | actual_whole_open_corner_embedding/ActualTwoTubeOpenCornerEmbedding.lean | 2c3671b65c4c2b6bad668cc86a35c65b9d5570e3dc2b4b83f7a22d7fd9cbaa1c | ActualTwoTubeOpenCornerEmbedding-001.json |
| same | actual_whole_open_corner_embedding/WholeImageCornerStraightening.lean | 3a8c64dd9ef90a47eb81c71a5a99131db3a6aa8e610478f16351e150b440f71e | WholeImageCornerStraightening-002.json |

All selected receipts have exit0, unchanged before/after source matching these current hashes, correct absolute source/objects argv and cwd, matching actual log hash and matching selected compiler-environment hash. Root18 uses environment SHA256 `0a30246059c17ec4ee8c66625439ce44bbe6f1a855822f4dc7ca32e1d5b94aca`. Whole6 uses base environment `be5d6dc7ce95c31050204f8778924cdb10673fb4edd4df195c6d6fe0bc897944` for the first two modules and pair environment `f1050a54d6a57720b9af56a7c37226561ad5b7917d0209230611704ca0c58733` for whole-image/audit. Those are the original environments actually named by their receipts, not a later replacement environment. Root18's stale descriptive objects field is disclosed by its metadata; actual compiler argv/cwd and first object bank point to the correct root18 scope.

Audit sources enumerate declarations by actual owning module, include generated/private/internal names even under imported namespaces, allow only transitive propext/Classical.choice/Quot.sound, and reject owned axioms/unsafe/partial/implementedBy. Existing official4.35 successful audit logs show root18 counts13+4+1=18 and whole6 counts2+1+3=6. No new audit compile was performed in this review.

| Audit | Current Audit.lean SHA256 | Success receipt SHA256 | Actual success log SHA256 |
|---|---|---|---|
| root18 Audit-001 | a9788fda222f9c16ea1b2d2be1adac0b69f2b84beaa94b7b6edcb89112be9149 | 45b4e5e3233a3df98b32e7b2171ce67a1e2cad555506cbad8f6d253d7da31b51 | 7c2965e8a5918c0c30c1dbd8d93817a819e7314911e10b0c2b9b2951e25577bc |
| whole6 Audit-002 | 90d7167237aa7e0cb99347c34e384196606ff58ed16e84eb2e573487609d6329 | 148e7458886f339f252bac642526ec1bdc2146ef3a238d5356723eb6026b72a7 | 54f6d23b9c3962b83a6a6fd6c6e8f7734e4b255b6f1e9a02414cfb258c2f972c |

Frozen verification record hashes checked: root18 `3ee903d01566a68ad46901568102e8ca8566b4011321c0f3230d5840f8aa3e4d`; whole6 `f7cf962ac4d9d94c275d8aa43afd4cdabd051c728aef19d1d314bea6e1d5efc6`. Corresponding READY hashes: root18 `b6209ce64ca3034869f4cd35c8b61c4267abcdeca217df814526ef3b0f215a99`; whole6 `2676910ba1d30f39bce19fb825eab66ebb0b799ddb2dde43408d1e026f70d54f`.

## Exact acceptance boundary

PASS: actual smooth thickening germs at every point, whole-W topological embedding, and genuine smooth local ambient pair charts recognizing the WHOLE original H|W image, while retaining the same original C/epsilon/H/hH/F and exact F-vector identities.

The word framed in these terminals means the same genuine patch normal frame is retained together with the chart conclusions. These terminal types do not add a separate equality identifying every pair-chart normal coordinate derivative with F along its entire zero axis; in particular the thickening's normal coefficients are frozen at its selected center. No stronger framed-chart compatibility or prescribed boundary framing extension is inferred from the name.

MISSING/OPEN: global Whitney disk filling, canonical/prescribed Whitney boundary framing extension, global coherent tubular neighborhood, Whitney move/DET/cancellation/product, and original theorem. The local pair charts are not one global ambient chart and H|W is not the global Whitney disk. These missing conclusions are not smuggled in as hypotheses or asserted as results.

BLOCKED: none for the exact two frozen candidate claims reviewed here. No direction redesign or additional prerequisite review is proposed by this report.
