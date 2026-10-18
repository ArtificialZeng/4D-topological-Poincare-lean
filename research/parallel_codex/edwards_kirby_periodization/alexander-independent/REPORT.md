# Parametric Alexander and actual original-extension consumer

**Independent FINAL PASS.** Both complete frozen target sources, all their proof bodies, the reference `Homeomorph.rescale` construction, and the actual original-extension interface were read. No mathematical blocker or requested source correction was found. The reviewer is an author of neither target. No author, reference, canonical, old evidence, or frozen proof file was changed.

Official Lean 4.35.0 independent session **3068 DONE0** rebuilt both complete sources in a new empty object directory. Both source logs are empty. Native defining-module enumeration checked **all 33 compiled declarations**, including generated/internal declarations; all transitive axioms are among `Classical.choice`, `Quot.sound`, and `propext`, and no own axiom or unsafe declaration was accepted.

| Target | Frozen SHA256 | All compiled | Public census |
| --- | --- | ---: | ---: |
| `ParametricAlexander.lean` | `cd485f16bbe5bf5763e0cbd95dd5f1d8a4a5013c382af51cc0d884edd6484e03` | 20 | 13 |
| `OriginalLocalExtensionAlexander.lean` | `32255affa09925c6ac6769491ad752cab4b1b74e5b99d74e972ba232faa786b7` | 13 | 13 |

The first count includes seven internal simp declarations. The second includes the actual family definition as well as its theorems. The census is based on compiled ownership, not text parsing, namespace prefixes, or a handpicked terminal list.

## 1. Actual operation and genuinely joint time-zero continuity

The reference `DifferentialGeometry.Topology.Homeomorph.Alexander` defines the actual global homeomorphism

```text
f.rescale t x = t • f(t⁻¹ • x)     (t ≠ 0),
f.rescale 0 = identity.
```

The new source consumes this exact operation and its already-proved displacement estimate. It does not select a different isotopy with a similar name. `continuous_parametric_rescale` has arbitrary topological parameter `P`, a real normed vector space `E`, joint continuity of `(p,x)↦f_p(x)`, and one bound `∀p x, ‖f_p(x)−x‖≤C`. There are no compactness or separation assumptions on `P`, or finite-dimensionality/completeness assumptions on `E`.

At a point with time zero, the norm of the actual difference from the spatial projection is bounded by `|t|C`, whose joint limit is zero independently of the parameter. Adding back the continuous spatial projection proves continuity in **all three variables simultaneously**, including moving parameters and points as time tends to zero. Away from zero, the proof uses the actual inverse-scalar formula and the supplied joint evaluation continuity. This is not separate continuity or a pointwise-in-parameter application of the old single-map theorem.

The inverse estimate is derived by evaluating the forward estimate at `f_p⁻¹(x)` and using the inverse identity. The existing equality `(f.rescale t).symm = f.symm.rescale t` then gives joint inverse continuity from the original joint inverse continuity and the **same** forward bound. An inverse-continuity hypothesis has not been silently inferred from forward continuity for arbitrary parameters.

`rescale_refl` and `parametric_rescale_identity_parameter` prove identity normalization at every real time. Endpoints are precisely time zero identity and time one the original family. The estimate assumptions are valid also in zero-dimensional spaces; the family may have an empty parameter space. No unnecessary nonnegative-`C` premise is added to the continuity theorem.

## 2. Support really supplies the bound

`norm_sub_le_of_fixed_outside_ball` proves the uniform estimate `2R` from `R≥0` and pointwise identity outside the **open** norm ball of radius `R`. If an interior point mapped to an exterior point, that exterior point would already be fixed, contradicting injectivity. Thus both endpoints of an interior displacement lie in the ball; the triangle bound gives `2R`. The inverse bound and exterior fixation follow from the actual homeomorphism identities. This also covers `R=0`, where the exterior is the entire space and the original map is identity.

For `t∈[0,1]`, the actual rescaling has support inside radius `|t|R≤R`. Both forward and inverse directions therefore fix the original exterior. The theorem deliberately does **not** assert this fixed-radius support for all real times: raw rescaling at larger absolute times can enlarge support. Joint continuity, endpoint identities, identity-parameter preservation, and the `|t|C` displacement bounds do hold at every real time.

On `Fin 4→ℝ`, the native norm is the sup norm. `ball_three_eq_open_cube_four` proves that the norm ball of radius 3 is exactly the strict coordinate cube `{x | ∀i, |x i|<3}`. The resulting displacement estimate is genuinely **6**, obtained from the already proved support; no new smallness hypothesis on the original embedding or a Euclidean L² ball is substituted.

## 3. Same original parameter, map and inclusion

The concrete definition is literally

```text
originalLocalExtensionAlexander h t = (originalLocalExtension h).rescale t.
```

It uses the unchanged actual `originalExtensionNeighborhood` in the original embedding space and exhibits its original inclusion parameter. The original accepted local extension supplies both joint continuities and exterior fixation. The new consumer derives its own bound 6 and therefore constructs the required three-variable forward/inverse continuity without an input isotopy, a displacement certificate, or a new parameter neighbourhood witness.

At time one the family is **the same** `originalLocalExtension h`. Hence for every original parameter `h` and every `x` in the entire closed unit cube, its original-coordinate formula follows directly from

```text
originalLocalExtensionAlexander_one h
originalLocalExtension_central h x.
```

The resulting endpoint is the very input embedding `h` on that cube, not a homotopic map or a separately chosen equivalent parameter. The endpoint theorem does not say the extension equals `h` on the whole original four-cube, nor that all intermediate times equal `h` on the central cube. The original inclusion remains identity for all real times. Restriction to the unit interval is an actual ambient isotopy; jointly continuous inverse evaluation gives the true inverse for the parameter-preserving total-space map as well.

The actual output has the same cube3 support in both directions throughout `[0,1]`. It is not spatially relative to an additional closed set on which the input happens to be identity. No attaching-side preservation, arbitrary-compact fragmentation, general Edwards–Kirby deformation theorem, Lees realization, S2, or completed Poincaré statement is asserted by this batch.

## 4. Exact independent build and prior-cache reuse

The two target objects were absent from every nonfresh search prefix and were compiled directly from the exact frozen original sources into this directory's initially empty `objects/`. The actual loader confirms nonsymlink independent target paths. The author `resume-003/objects` and author `original-local-evidence/objects` prefixes are absent from the independent `LEAN_PATH`.

The **21 research prerequisites** were reused from the accepted **`original-local-independent/objects`** gate, which independently rebuilt that entire closure and passed its all-compiled audit. Before this gate, every one of their source hashes was matched to `REVIEW_SOURCE_FREEZE.json` and every object hash to that review's actual loader. The new prior loader was then required to choose precisely those independent paths and hashes. `PREREQUISITE_PROVENANCE.json` binds the accepted verification, final freeze, source/object records and the new author's frozen verification. Some earlier prerequisites were authored by this reviewer, as disclosed in those accepted reviews; this is nonauthor semantic review of the **two new targets**, not a fresh nonauthor rereview of all 21 prerequisites.

There are **5,569 actual loaded modules including Init**, comprising the two fresh targets and **5,567 read-only reused objects**. Among the latter are the accepted 21 research objects and the native package/reference/toolchain libraries. The exact recursive source headers agree with the loader module set. Reused native modules already recorded in the accepted review must keep their prior selected path and object hash; research cache selection outside the accepted 21 is rejected.

All resolved source bytes, actual reused objects and their loader sidecars, relevant package/toolchain controls, compiler, runner, source freeze, accepted-review evidence and author evidence are recorded. **57,644 tracked hashes** are identical before and after the build/census. Library and prerequisite objects were not rebuilt or silently credited as fresh targets in this scoped gate.

`prior-loader.log` and `all-declarations.log` contain structured successful inventory output; their byte counts are not compiler warnings. Both actual whole-source logs have zero bytes, and all four invocations have zero warnings/errors. The all-declarations command uses native `Lean.collectAxioms`, rejects own axioms and unsafe constants, and includes all defining-module constants, whether public, private or generated.

Reproduction is `python3 alexander-independent/verify.py` from this parent directory **into a new empty evidence directory**; the runner intentionally refuses an existing `objects/` directory. `verification.json`, `runs.json`, `actual-loader.json`, `cache-reuse.json`, `hashes-before.json`, `hashes-after.json` and `FINAL_REVIEW_FREEZE.json` retain the complete scoped evidence. No further source changes or broader mathematical claims are required for this acceptance.
