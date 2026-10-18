# Actual endpoint localization — author report

The frozen source is `CutSeamLocalization.lean`, SHA-256 `ecc179126bc05f8c9ca37d00ee138d58f479ec2a6638930b6c545ad987d025eb`. It contains 13 public declarations in `Poincare4D.CutSeamLocalization`. Only canonical `Poincare4D.DumbbellBall` is imported; no research dependency or new axiom/structure premise is added.

## Construction and exact geometric content

Let `e` be the actual `CutTubeBoundary.sphereTube negative`, let `C_other` be the entire closed image of `CutParentCocore.sphereCocore negative (!b)`, and let `U` be any open subset of the real parameter cylinder `I × NormalDisk negative` containing the actual endpoint parameter. Define

`V = (e '' Uᶜ)ᶜ ∩ C_otherᶜ`.

The closed-embedding theorem for the actual tube makes `e '' Uᶜ` closed; closedness is not inferred merely from injectivity. The complete other foot is also a closed image. Thus `V` is ambient-open in the same actual S3. The selected endpoint lies in `V`: tube injectivity excludes a second parameter outside `U`, and the proved disjointness of the two complete actual co-cores excludes the other foot. Every tube point in `V` has parameter in `U`, by the explicit definition of `V`.

The whole-image decomposition is proved from surjectivity of the genuine joining quotient. Each quotient representative is either a tube point or a point in one of the two feet; conversely every such representative yields a point of the actual image. This is `mem_range_sphereInclusion_iff`; `mem_range_sphereBall_iff` transfers it through the proved real range equality of the existing sphere-ball parameterization.

For every `x∈V`, these facts give

`x ∈ range (sphereBall negative) ↔
 x ∈ range (sphereCocore negative b) ∨ x ∈ sphereTube negative '' U`.

The third branch is excluded by `C_otherᶜ`, and an arbitrary tube representative is localized through the proved preimage condition. Both directions are established. `neighborhood_inter_sphereBall` gives the full set equality. `exists_endpoint_neighborhood` packages an actual ambient-open set, endpoint membership, complete parameter exclusion, disjointness from the entire other foot, and this pointwise membership equivalence.

No positivity or chart-location condition is required here: both endpoint values, arbitrary signs, and all original complex parameters in the **closed** normal disk are included. Relative openness of `U` in the closed cylinder is sufficient, including at its endpoint and normal-disk edges.

## Reproduction and verification

Run `python3 research/cut_seam_localization/verify.py` from the workspace root. It deletes stale own objects, recompiles the full source with official Lean 4.35.0 into `objects/`, independently scans all 13 public declarations, and runs every `#print axioms` query. All actual recursive import-header sources and project/package configuration files are hashed before and after. Exact commands, logs, declarations, object hashes, toolchain, and final pass state are in `evidence/verification.json` and adjacent evidence files. `source-freeze.json` and `read-source-hashes.json` record the fixed proof body and reviewed actual APIs.

Final author gate: **PASS**, one fresh complete source with exit 0 and empty diagnostics; all **13** public queries use only `Classical.choice`, `Quot.sound`, and `propext`; **5,212** actual import-header source files and **5,249** tracked records are hash-stable; forbidden tokens and unresolved imports are both empty. The source matches its frozen SHA.

This is an author gate, separate from the required independent review. No frozen canonical/reference/configuration source was modified.

## Limits

The construction removes distant tube parameters and the other foot; it supplies no spatial coordinate chart or flattening predicate. In particular, the result does not assert local flatness, an ambient isotopy, a global collar/bicollar, a Kirby framing comparison, or completion of the four-dimensional recognition theorem.
