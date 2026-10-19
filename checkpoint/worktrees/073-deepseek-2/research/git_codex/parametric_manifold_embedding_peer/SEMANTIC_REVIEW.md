# Independent full-source semantic review

Reviewer: Codex proper_joint_review, not the author of this target. This is an internal nonauthor review, not Claude/opposite-engineer or root acceptance. All 133 lines were read, together with the complete author runner, REPORT, HANDOFF, TARGET and the actual imported canonical parametric-openness statement. No author source or existing evidence was edited.

## Chartwise openness (lines 14–57)

C=id_B×c and D=id_B×d are genuine product open partial homeomorphisms. V=C.target∩C.symm⁻¹(S) is open. Continuity of k=D∘g∘C.symm is used only on V, with both coordinate domain obligations proved there. These partial maps preserve the first coordinate even where their globally supplied functions are evaluated; no global continuity of the partial inverse outside its target is asserted. Injectivity on V follows from chart injectivity and total injectivity of g. The latter is a local-helper input, but the public theorem derives it from the stated fibre injectivity and first-coordinate preservation.

The exact native prerequisite is PunctureSmoothing.Microbundle.isOpen_image_of_fiberwise_injective, ParametricOpenEmbedding.lean:101–110: open U, ContinuousOn, first-coordinate identity on U, and fibre InjOn imply IsOpen(g '' U). Its inputs are all proved, with no total-embedding or inverse-continuity input. The image equality g '' S = D.source ∩ D⁻¹(k '' V) is checked in both directions. The forward direction uses C.left_inv on the original source; the reverse direction uses D.injOn on the two genuine target-chart source points. D.isOpen_inter_preimage then gives actual openness in B×N.

## Global total open embedding (lines 61–102)

Total injectivity uses hfst to equate parameter coordinates before applying fibre injectivity. Every arbitrary open S is covered by pieces constrained simultaneously to a source chart and to a target chart of its image. A point of S belongs to the piece indexed by itself, so the union is genuinely all S. Every piece satisfies the private lemma, and arbitrary unions of their open images give an open map. This proves a total open embedding, not merely slice regularity. The parameter B is arbitrary: no compactness, Hausdorff condition, chart or finite-dimensional structure on B is added. Source and target have the SAME finite-dimensional real normed model E and genuine open charts; no unequal-dimensional or manifold-with-boundary model extension is asserted. No smooth atlas is required.

## Consumers and exact evaluation (lines 106–131)

regularFamily has eval exactly f and obtains the required total IsLocalHomeomorph from the proved total open embedding. The omission bridge takes a given jointly continuous Ψ with slice open embeddings, initial identity and omission of D. It derives the new total-regular field and retains Ψ by literal rfl, as well as the same initial map, all slices and the same D. These input properties are not claimed produced by this source. The real translation example actually consumes the new producer with E=M=N=ℝ and parameter B=ℝ; left cancellation proves fibre injectivity and the supplied formula is retained.

This matches the missing TOTAL regularity output in the earlier DS conditional assembly after specializing to a same-model manifold. It does not upgrade an arbitrary topological ambient space, establish a tube or push family, or itself check DeepSeek's source. No DS module is imported. No B, Lees/S2 or Poincare theorem follows from this gate alone.

## Provenance and review boundaries

The sole target import is the historical flat LashofHandleContract. The selected physical source/object pair, and the canonical Microbundle.ParametricOpenEmbedding pair, are checked against the already frozen spatial-limit peer bank. Every actually loaded old module is paired with its recorded source and physical main object, and hashes are fixed before/after. Old libraries are not recompiled or newly accepted. Broad inherited LEAN_PATH entries are not interpreted as actual imports; the loader is authoritative.

The reviewer previously authored ProperRay and other historical research modules, and reviewed the spatial-limit bank; no ProperRay dependency is imported here. Historical roles and pending acceptance statuses are inherited unchanged. Reusing prior native objects is not an independent reproof of their entire history. This target's mathematical review is nonauthor; no reciprocal Claude acceptance is claimed.

Result: no source-level defect or repair request. Independent kernel/native results are recorded separately after the empty-prefix gate.
