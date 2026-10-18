# Two terminal producers: independent FINAL PASS

Both complete frozen sources were read independently, including their helper definitions, inverse identities and all displayed proof bodies. The reviewer is not an author of either target. No mathematical blocker or requested proof correction was found. No author/source/reference/canonical file was changed.

| Target | Frozen source SHA256 | Fresh compiled constants | Public census |
| --- | --- | ---: | ---: |
| `SmallTorusLift.lean` | `4dcdf835050cf0ebc974dfafd7e39f369f3473a2998acf4fa42543432772d1d0` | 77 | 51 |
| `ParametricRadialCompactification.lean` | `445f801df75dccf925b1bd33bcf995925873d548abc463efe60ba28d7afdacda` | 16 | 10 |

## 1. SmallTorusLift: genuine small representatives and actual inverse

The source works with the actual `E4=Fin 4→ℝ`, native `T4=Fin 4→AddCircle 8`, and the original coordinatewise quotient `cover`. It has no Euclidean lift or displacement input. Its original data are a torus homeomorphism family, joint continuity of it and its inverse, and one identity parameter.

- The real chart is the native `AddCircle.openPartialHomeomorphCoe 8 (-4)`, whose original source is `(-4,4)`, restricted to `(-1,1)`. It is a genuine open partial homeomorphism with a real image-domain inverse. Zero lies in the actual source and target. The bound on the inverse representative follows from membership in the restricted source, not from selecting an arbitrary quotient representative.
- `parameterSet H` requires every actual torus displacement in every coordinate to lie in this chart target. Its **openness is proved** from the joint original displacement map, finite coordinate intersection, and compactness of the whole native torus. The actual identity parameter belongs to it by the proved zero-chart value. Thus the open neighbourhood and all its small representatives are produced; neither is assumed. No separation or compactness of the parameter space is used.
- The displacement `d_p(z)` is the chart inverse of `H_p(z)-z`. Every invocation of chart inverse continuity/identity is guarded by the actual parameter-set image membership. The result is jointly continuous. Native finite-product sup norm turns the four strict coordinate bounds into the uniform norm bound `<1`.
- The actual global maps are `F_p(x)=x+d_p(cover x)` and `B_p(y)=y-d_p(H_p^{-1}(cover y))`. Native quotient algebra proves `cover(F_p x)=H_p(cover x)` and `cover(B_p y)=H_p^{-1}(cover y)`. Substitution then proves **both whole-space inverse identities**, without an injectivity certificate, a covering-lift choice, a small-isotopy input or a differentiability argument. Joint continuity of the original torus inverse supplies joint continuity of `B`.
- These verified maps are assembled into the actual Euclidean `Homeomorph`. Both displacement bounds hold uniformly over every parameter in the constructed open set and every Euclidean point. The same explicit formulas prove both period-eight lattice equivariances for every integer vector. Identity of the torus map at the given parameter gives literal identity of the Euclidean lift there.
- `forward_eq_of_small_representative` correctly retains its independent hypothesis `|y_i-x_i|<1` for the comparison real value `y`. The covered-value equation alone would permit an integer-period error. The theorem uses the true chart left inverse to rule this out. It does **not** infer smallness of a separate original Euclidean embedding from the lift's own displacement bound.
- `torusSplit` is the actual first-coordinate/tail reindexing, with its explicit inverse `Fin.cases`. The forward and inverse reindexed families have the same coordinate order and period eight as the existing `PeriodCircle×T3` consumer. The continuity and identity-transfer proofs use the given same family, not an assumed adapter equivalence.

The main producer is nonvacuous: the identity torus family supplies a real parameter in the produced open set and yields literal identity lifts. No desired Euclidean lift is hidden in its input data.

## 2. ParametricRadialCompactification: the same compactification and uniform seam control

The existing reference `RadialCompactification.lean`, its explicit radial compression/inverse, the norm estimate used at the seam, and `Conjugate.lean` were checked as the actual APIs used. These reference library objects were reused read-only, not freshly rebuilt in this review.

- The first theorem is for a jointly continuous raw family `f:P→E→E` with **one global displacement bound C** for all parameters. Inside the norm-two ball it composes the actual expansion, the actual family and the globally defined compression. Inverses of the open chart are used only on its genuine ball domain.
- At a point on or outside the norm-two seam, the actual extended map is identity. On a joint neighbourhood where `‖x‖>1`, its displacement is bounded by `2*C*max(0,2-‖x‖)`, using the existing actual radial estimate. This upper bound is independent of the parameter and tends to zero at the seam. Squeezing that displacement and adding the continuous spatial projection proves **joint** continuity, including varying parameter and seam point. Separate per-parameter continuity is not substituted for joint continuity, and compactness of `P` is not assumed.
- The Homeomorph consumers refer to the **same existing** `f_p.radialCompactification (hbound p)`. The inverse bound follows from the forward bound at `f_p^{-1}(y)` and the homeomorphism identity, so no extra inverse-bound certificate is input. Forward/inverse continuity, identity, support and agreement all concern this same construction, not separately chosen extensions.
- The generic support conclusion is identity outside the norm-two ball. Agreement explicitly requires **both** source and image norms to be at most one. The statements do not drop the image-norm hypothesis. For arbitrary infinite-dimensional `E`, this conclusion alone does not assert compact support; actual compactness is available in the finite-dimensional E4 consumer.
- The scale-`3/2` theorem first forms `g=f.rescale(2/3)`, then compactifies `g`, then rescales the result by `3/2`. Its proof really uses `g((2/3)•x)=(2/3)•f(x)`. Consequently it preserves the **original f** when both `‖x‖` and `‖f(x)‖` are at most `3/2`. Omitting the inner rescaling would instead preserve a rescaled copy; it was not omitted here.
- The resulting forward and inverse maps fix the complement of the norm-three ball. The inverse support claim is derived from actual homeomorphism injectivity and the forward fixing property. Identity of `f` is preserved by both actual rescalings and compactification. Fixed rescaling continuity also handles the zero scale as literal identity.
- In `Fin 4→ℝ`, the norm is the native sup norm. `ball_three_eq_openCube_four` correctly identifies that ball with the four simultaneous strict coordinate bounds. This is the paper's open cube, not a Euclidean L2 ball. The final E4 consumer preserves the exact two norm hypotheses and the same actual `G`.

For the intended original-embedding integration, two real remaining comparisons must still be proved by the parent consumer: the separate original real value must satisfy the small-representative hypothesis, and the actual source/image pair must satisfy the `3/2` agreement bounds. Neither producer claims that these follow merely from a height-only error or from a `<1` lift displacement. The parent is implementing those actual comparisons; this review introduces no new input certificate for them.

## Independent verification and provenance

Independent session **64833 exited 0**. `verification.json` records `pass=true`. The two actual source files were freshly compiled into an empty independent object directory. There were **no research prerequisites**: recursive source resolution explicitly rejected any other research source. No author target object or author object directory was present in the allowed base paths.

The actual compiled module census checked **all 93 declarations**, including private/generated constants and declarations outside a target namespace, using native `Lean.collectAxioms`. All transitive axioms are among `propext`, `Classical.choice`, `Quot.sound`. Public census counts include generated public declarations; for example the compactification module includes the generated `Homeomorph.radialCompactification.congr_simp`. The count is not a claim of ten handwritten mathematical theorems.

Whole-source results:

- `SmallTorusLift`: exit 0, **zero diagnostics and warnings**.
- `ParametricRadialCompactification`: exit 0, **one explicitly allowed deprecation warning**, at the unchanged source line 215:40: `` `Set.mem_setOf_eq` has been deprecated: Use `Set.mem_ofPred_eq` instead ``. The exact warning was checked and retained; no source token was repaired or suppressed. There was no other warning or error.
- Both native census/loader checks exited 0 without warnings. Their nonempty stdout is structured successful loader/declaration output.

Actual loader census: **4814 modules including Init**, comprising the two independent nonsymlink target objects and **4812 old library modules** reused read-only. Selected and resolved paths, native/reference source hashes, all loaded object/loader sidecars and available package/project controls are recorded. All new target loader paths were checked against the actual fresh independent outputs, and old target fallback was excluded.

**49467 tracked hashes were unchanged before/after.** The official toolchain was Lean 4.35.0, commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, arm64 Darwin Release. Neither the whole native Mathlib/package library nor the stable reference library was rebuilt. Author environments and verification/query records were included as read-only provenance; author source/evidence was not edited.

Reusable objects: `terminal-producers-independent/objects`, with the native/reference base paths recorded in the functional fields of `environment.json`. `SOURCE_FREEZE.json`, complete census, run records, actual loaders, cache reuse and before/after hashes are retained.

One copied prose label in the independent `environment.json` mentions the earlier AlphaPlane task. Its actual tool, cwd, LEAN_PATH and source-search fields correctly describe this run, and final `verification.json` explicitly names these two targets and their exact hashes. The originally hashed environment was preserved; `ENVIRONMENT_METADATA_ERRATUM.json` records the corrected prose scope without changing any functional path or historical hash record. There was no mathematical or loader mismatch.

Accepted scope is precisely the small actual torus lift and the jointly continuous same radial compactification/scaled-support consumers. This is not yet the combined original-Euclidean-embedding extension, an isotopy/deformation of its full neighbourhood, or the full Edwards–Kirby/Poincare theorem.
