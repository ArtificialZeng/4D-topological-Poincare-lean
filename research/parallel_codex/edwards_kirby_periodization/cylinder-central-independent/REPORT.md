# CylinderCentralAgreement independent review: FINAL PASS

Target: `CylinderCentralAgreement.lean`, SHA256 `92ff8dfff594eb6a44afad8e1cb33f7c3e8cf1a69784dabbb2a64b1fd35a064e`. The complete target and the exact actual-paste, quotient evaluation, identity and torus-homeomorphism interfaces it consumes were read. No mathematical blocker or source correction was found. Author, reference and canonical sources were not changed.

The reviewer is not the target author, but authored two frozen prerequisites, `CylinderStretch` and `CylinderStretchControl`. This is an independent mathematical review of the new target and a complete fresh build of the twelve-source research closure; it is not a new nonauthor review of those two prerequisites or a rebuild of the underlying library.

## Actual proof and scope

There are three actual theorems plus one file-local `Fact (0 < (8:ℝ))` instance. All four compiled/public constants were included in the audit.

### 1. The whole physical pasted value is unchanged

`cylinderPasted_central` takes the original continuous family `h`, its actual fibre injectivity, the uniform height bound by `δ≤1/12`, an original parameter `p`, and an original source point `q` with height at least `-2`. It concludes the literal equality

`cylinderPasted h hh (p,q) = h(p,q)`.

It does not assume that the stretched point avoids the shifted image, that the pasted branch is identity, or that any resulting map agrees with `h`.

The two numerical arguments are valid on the entire original source:

- Original input height is at least `-2-δ≥-25/12`, which is above the actual `barOmega` identity threshold `-10/3`. The already proved explicit high-region formula therefore fixes this entire physical point, including its arbitrary `X` coordinate.
- For every original source representative `r`, its shifted image height is at most `5+δ-8=-3+δ`. Thus the original input height exceeds every possible shifted image height by at least `1-2δ≥5/6`. The proof handles membership in the **total** parameter-dependent image: it first recovers the same parameter from the first product coordinate and then uses the bound for every representative `r`.

This excludes the conjugated branch by a proved strict gap. The actual outside-branch evaluation of `pastedConjugation` then gives `barOmega(h(p,q))`, and the proved identity gives `h(p,q)`. There is no substitution of an inverse outside its genuine image. No connectedness or source-interior image-openness premise is needed for this first equality, and positivity of `δ` is not required by this numerical argument. Nonvacuous intended data, such as the original inclusion with `δ=1/100`, satisfy the hypotheses.

The statement is slightly stronger than the named central slab: its source lower bound is `-2`, and the upper bound is the original interval endpoint `5`. It preserves all normal/circle parameters; there is no restriction to an axis or one fibre.

### 2. Native quotient evaluation preserves the same h

`cylinderDescended_central` has the positive `δ≤1/72`, connected `X` and original interior-image openness required to construct the full descended family. It uses the already proved evaluation formula on the native original closed `[-4,4]` cylinder, followed by the first theorem. The conclusion is exactly

`cylinderDescended ... (p,shortProjection u) = circleProjection(h(p,toLong u))`

for every `u` of height at least `-2`. Both projections are the original period-eight projections, and `toLong` preserves the physical height and entire `X` coordinate. No new family or inverse is selected. The proof does not claim that original `h` is already period-eight compatible on its entire source.

### 3. The actual whole-torus homeomorphism preserves the same h

`cylinderTorusHomeomorph_central` applies the actual whole-cylinder evaluation formula for the constructed homeomorphism and the first equality. It retains the same original `h`, `hh`, parameter and `δ`. The target is the actual `PeriodCircle × TorusBase m`, for arbitrary `m`, and every original normal torus point is allowed.

The original input does not contain an openness certificate for this theorem: the accepted constructor supplies its actual manifold openness through its circle charts and invariance of domain. The theorem does not input a target torus homeomorphism or a desired central-agreement certificate. It concludes the literal projected value of the original `h`, rather than only a height estimate.

This proves the cylinder/torus central-agreement consumer. Original Euclidean `h` still has to be converted by the actual adjusted alpha and its image inverse; that is a separate producer. No compact support, isotopy, Euclidean deformation, or full Edwards–Kirby theorem is claimed here.

## Complete independent fresh verification

Session **53870 exited 0**. `verification.json` records `pass=true`. All twelve modules were freshly compiled from an empty independent object directory, with their exact final source hashes checked:

`CompactEmbeddingFamily`, `ParametricConjugation`, `CylinderImageStrip`, `CylinderStretch`, `CylinderStretchControl`, `CylinderOrbitFibers`, `CylinderPasting`, `CylinderQuotient`, `CylinderInteriorOpen`, `CylinderIdentity`, `CylinderTorusHomeomorph`, `CylinderCentralAgreement`.

- Every full source had a zero-byte diagnostic log.
- All **219 compiled constants**, including private/generated constants, passed native `Lean.collectAxioms`; **134 are public**. The target contributes all **4 compiled/public** constants (three theorems plus the local instance), not just three named theorem queries.
- Every transitive axiom belongs to `propext`, `Classical.choice`, `Quot.sound`.
- Actual recursive loader census: **5554 modules including Init**, of which **5542 old library modules** were reused read-only.
- Every one of the twelve new module paths was the nonsymlink independent object path. All twelve were absent from all allowed old base paths. Author/development/other-review target object fallback was excluded.
- **57583 tracked hashes** were equal before and after. These cover actual resolved source headers, old objects and loader sidecars, official toolchain and available project/package controls, the exact freeze and both environment controls, independent verifier, and generated loader/axiom-query sources.
- Official toolchain: Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Darwin Release.

The all-declarations log contains structured successful loader/census stdout; it is not a nonempty source diagnostic log. Old native Mathlib/package/toolchain and stable reference cache objects were not rebuilt. Complete paths, provenance and hashes are in `cache-reuse.json`, `prior-loader.json`, `actual-loader.json`, and `hashes-{before,after}.json`. The reusable independent prefix is `cylinder-central-independent/objects`.

## Metadata observation, retained transparently

The frozen manifest's `module` and its `sources["CylinderCentralAgreement"]` row correctly identify the new source and hash above. All twelve per-module source rows are correct. However, its copied top-level `source`/`source_sha256` and prose `scope` still refer to the earlier `CylinderTorusHomeomorph` target. This is stale label metadata, not a source or theorem mismatch. The author verifier and this independent verifier select the actual target by `MOD` and verify every authoritative per-module row, and both actual verification results identify the correct central source/hash.

The issue was reported to root. The frozen manifest was deliberately not edited during or after the gate. Independent `verification.json` explicitly records `freeze_top_level_source_metadata_mismatch=true` and the correct `authoritative_frozen_target`; all historical hash records remain valid. Consumers should use that actual source row, not the stale top-level label.

The initial independent runner preparation attempt stopped before any Lean run because an expected copied scope-string did not match the actual author runner. `PREFLIGHT_NOTE.md` records this. Only independent metadata and generated-query hash coverage were then adjusted. No mathematical source, author verifier or author evidence was changed.
