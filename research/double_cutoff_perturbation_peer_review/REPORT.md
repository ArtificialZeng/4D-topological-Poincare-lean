# Independent review: DoubleCutoffPerturbation

**FINAL PASS**. All 171 source lines and all eight public definitions/theorems were read. No hidden final-position input, mathematical defect or repair recommendation was found. Author source and every frozen/canonical/reference file were left unchanged.

- Source: [DoubleCutoffPerturbation.lean](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/core_reembedding/DoubleCutoffPerturbation.lean)
- SHA256: `ad6a77813d074b3810be813e3b4d465286d89a0a7b18e8a60f9fc61ec1fe3715`
- Independent reviewer: `cell_stretching`; author: `supported_avoidance`.
- Reproduce: `python3 research/double_cutoff_perturbation_peer_review/verify.py`
- Evidence: [verification.json](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/double_cutoff_perturbation_peer_review/evidence/verification.json), [all eight queries](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/double_cutoff_perturbation_peer_review/evidence/AxiomAudit.lean), [before](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/double_cutoff_perturbation_peer_review/evidence/scope-hashes-before.json), [after](/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/research/double_cutoff_perturbation_peer_review/evidence/scope-hashes-after.json).

## Mathematical review

The actual map (15–17) is `δz-ρ₀z•v₀-ρ₁z•v₁`; no already generic final map is supplied. Smoothness at a fixed parameter and joint parameter/source smoothness (19–33) use the literal two independent vector variables. The derivative formula (35–43) is the genuine chain/subtraction/smul derivative, with the signs of both cutoff derivative terms correct.

The germ statement (46–55) uses the complement of the **union of both topological supports**, an actual open neighborhood where both functions vanish. It works without cutoff disjointness and gives a whole function germ rather than just pointwise equality. It does not assert a germ at a point on either support boundary.

For `0≤ρᵢ≤1`, the C⁰ estimate is at most `2‖(v₀,v₁)‖` in the product maximum norm (57–76); overlap of the two supports is explicitly covered by summing both errors. Compact support of each smooth scalar cutoff gives compact support and bounded range of its derivative (94–99), hence actual `R₀,R₁>0`. The C¹ bound is the operator norm of the **sum** of the two `smulRight` terms, bounded by `(R₀+R₁)‖v‖` at every source point (112–129). The chosen positive `η=min(ε/4, ε/(R₀+R₁+1))` proves both strict global error bounds; it does not depend on assuming the conclusion for a chosen parameter.

The strengthened theorem (134–169) assumes the original immersion on `S` and inclusion of both compact supports in `S`. Its stability argument takes the actual compact union `T`, not all of `S`. On `T`, continuous original derivative data give a uniform injection threshold; off `T`, exact germ equality gives the old derivative. Thus **both full transition regions** are included, and `S` itself need not be compact or closed. The only condition on the later parameter is its constructed small joint norm. No triple avoidance, coincidence general position, whole-disk clearing, ambient isotopy or preservation of unrelated conditions is claimed.

## Independent compiler and evidence scope

Official Lean **4.35.0** freshly compiled the entire reviewed source to the peer object's directory with exit 0 and empty diagnostics. The subsequent query file imports that fresh object first and queries **all 8** public declarations; all exited 0 with only `propext`, `Classical.choice`, `Quot.sound`. Public names were scanned against the author freeze and independently checked against all eight returned axiom blocks. Frozen SHA agrees.

As explicitly authorized, the large previously checked geometric prerequisites were reused from normal research/canonical/reference caches. The direct `SimultaneousWhitneyPosition` object is the prior independent peer object, not the author's DoubleCutoff object. Before/after hashes cover 12 explicit reviewed-source, manifest, environment, checker, immediate prerequisite source and artifact paths; all are unchanged. The complete commands are in `verification.json`.

**This is not a fresh rebuild or a new recursive source-hash audit of the entire historical geometric closure.** The independent new semantic/kernel scope is one source/eight declarations on 4.35. No 4.36 or upstream-readiness claim is made for this geometric module.
