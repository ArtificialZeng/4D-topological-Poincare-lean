# Circle homology action and native winding

This frozen author batch proves the actual based circle self-map homology action and its comparison with the reference Euclidean sphere degree. It uses no assumed positive Hurewicz normalization. No canonical source, frozen reference file, or project configuration was modified.

## Main interface

Namespace: `Poincare4D.CircleHomologyWinding`.

For an actual continuous `ρ : C(loopCircle, loopCircle)` with `hρ : ρ 0 = 0`, let `basedWinding ρ hρ` be native `AddCircle.windingNumber` of its action on the actual positive standard circle loop. `basedWinding_eq_native` proves equality with the native winding of the literal image path `standardCircleLoop.map ρ.continuous`, whose target basepoint is correctly `ρ 0` before casting.

The proved interfaces include:

```lean
mapOfEq_action ρ hρ a :
  FundamentalGroup.mapOfEq ρ hρ a = a ^ basedWinding ρ hρ

integralHomologyOne_action ρ hρ c :
  integralSingularHomologyMap 1 ρ c = basedWinding ρ hρ • c

reducedHomologyOne_action ρ hρ c :
  reducedSingularHomologyMap (ModuleCat.of ℤ ℤ) (TopCat.ofHom ρ) 1 c
    = basedWinding ρ hρ • c
```

The scalar statements hold for **every** actual first-homology class, not just a chosen generator. With any actual homeomorphism

```lean
e : loopCircle ≃ₜ DifferentialGeometry.LocalDegree.EuclideanSphere 1
```

`conjugateMap e ρ` is literally `x ↦ e (ρ (e.symm x))`. The terminal theorem is:

```lean
euclideanSphereDegree_conjugate_native e ρ hρ :
  euclideanSphereDegree (conjugateMap e ρ) =
    AddCircle.windingNumber
      (FundamentalGroup.fromPath
        ⟦TwoKinkFundamentalGroup.standardCircleLoop.map ρ.continuous⟧)
```

The homeomorphism may in particular be the actual complex phase followed by `Complex.orthonormalBasisOneI.repr` restricted to the unit sphere. The theorem does not require choosing a sign for it. Because the whole reduced-H1 action is scalar, transporting domain and range through the same homeomorphism cancels any common generator sign.

## Proof content and source order

1. `HurewiczOneCompat.lean` (9 public declarations) reproduces the actual integral singular-cycle Hurewicz construction and its surjectivity for path-connected spaces, with only the official-4.35 fundamental-group `End` wrappers adapted in a distinct namespace. The original reference `HurewiczOne.lean` was actually target-built and failed at its old raw-quotient API uses; `candidate-build.log` records this discovery. The reference source was not edited.
2. `HurewiczNaturality.lean` (3 public declarations) proves the actual chain/cycle naturality, including the exact `FundamentalGroup.mapOfEq` endpoint cast. It reuses only the short chain-level proof, avoiding the unrelated piecewise-linear closure of the source file.
3. `CircleReducedComparison.lean` (11 public declarations) proves actual natural coefficient transport from `ULift ℤ` integral singular homology to coefficients `ℤ`, followed by the actual reduced/ordinary positive-degree comparison. The reference `Reduced.Comparison` was genuinely target-built successfully; it was not merely assumed available.
4. `CirclePiOneAction.lean` (8 public declarations) identifies the entire actual path `t ↦ (t : ℝ/ℤ)` with the actual positive `AddCircle.zsmulLoop 1 0 1`, proves native winding `+1`, and uses the native winding isomorphism to express every fundamental-group element as a power of that actual class. The based map's entire group action is then its actual native winding scalar.
5. `CircleHomologyAction.lean` (7 public declarations) uses actual Hurewicz surjectivity and naturality to transfer the group action to every integral H1 class. The coefficient and reduced comparisons transport the same scalar to reduced H1. Actual homeomorphism functoriality gives the scalar on the Euclidean circle; applying the reference sphere homology equivalence to its actual generator proves the terminal degree identity.

In particular, no step assumes that the Hurewicz image of the positive loop is the reference homology generator, or that two independently chosen circle/group/homology generators have the same sign.

## Reference reuse and license provenance

The adapted proof material remains under the reference repository's Apache 2.0 license. The copyright notices are retained in the new source headers. Exact frozen source snapshot hashes are recorded in `source-freeze.json` under `provenance_sources`:

- `DifferentialGeometry/Topology/Homology/HurewiczOne.lean`: actual singular cycles, Hurewicz map and surjectivity; the old raw path-quotient group representation is explicitly adapted to `End.asHom` / `FundamentalGroup.fromPath`.
- `DifferentialGeometry/Topology/PiecewiseLinear/FirstHomologyCarrying.lean`: only the actual singular-chain/cycle naturality proof is reused, without importing its PL vocabulary.
- `DifferentialGeometry/Topology/Homology/IntegralReducedCoefficientBridge.lean`: only the actual coefficient/reduced-homology naturality bridge is reused, without its later square-boundary or sphere-generator criteria.

The new native calibration formally reproves the first normalization fact investigated in `research/normal_degree_winding_probe/NormalizationProbe.lean`; that probe is not imported or taken as an independently verified premise. The canonical `CircleGeneratorIndex` provides the actual standard path, and the native proof calibrates that path directly. The old cyclic-group equivalence sign is not used in the homology action proof.

## Verification

`source-freeze.json` fixes all five proof bodies, their 9+3+11+8+7 = **38** public declarations, and the three reference provenance files. The author final gate freshly compiles all five sources into this directory's `objects`, with that fresh path followed only by the canonical official environment. There are no new raw dependency objects supplied by another author.

Reproduce from the workspace root:

```sh
python3 research/circle_homology_winding/verify.py
```

Official Lean 4.35.0 is used. The gate checks full-source zero diagnostics, every named public declaration's axioms, forbidden proof tokens, unresolved imports, actual recursive import-header source hashes, all installed package/project configuration hashes, provenance source hashes and before/after equality. Results and full logs are in `evidence/verification.json` and adjacent files. Independent review is recorded separately when completed.

`ApiProbe.lean`, `api-probe.log` and `candidate-build.log` are investigation artifacts, not part of the frozen five-source theorem batch. The candidate build's failure is the untouched old reference Hurewicz API failure; all five adapted/new theorem sources are separately compiled by the final gate.

## Exact scope

The circle map is explicitly based at zero. No theorem silently changes an arbitrary target phase to zero; arbitrary-basepoint translation is a separate development. The terminal theorem compares the actual self-conjugated Euclidean sphere map with native winding, not the ball degree of a general disk map. The ball-to-boundary comparison is a separate module. No preferred longitude, relative immersed-disk framing, required zero framing, Casson-handle standardness or full four-dimensional Poincare theorem is asserted here.
