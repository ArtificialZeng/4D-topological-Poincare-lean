# Independent review: all-indices actual protected handle step

**Bounded verdict: PASS, pending root acceptance.** I found no defect in the frozen fifteen-source proof chain or its exact terminal `EdwardsKirbyUniformHandle.exists_protected_uniform_handle_step`. The construction supplies an original-topology open parameter neighborhood, the same-original-map continuous deformation, and a continuous endpoint in an actual new open fixed-region space. It retains the stated geometric inputs. It is not a theorem producing the finite geometric handle sequence, global Edwards–Kirby, Lees, S2, or the original Poincare theorem.

I independently read all fifteen complete mathematical sources (1,944 source lines), the full final author handoff, body and final manifests, author verification/gate, the relevant five native terminal interfaces, and the actual native image-constancy, source-reparametrization, and closed-extension bodies. I authored none of the fifteen review targets. The author's verification is a provenance source and census comparison, not my mathematical review. This reviewer did author earlier raw Alexander, cube, index-three, and multi-coordinate prerequisites; their accepted canonical versions are read-only prerequisites, outside this nonauthor target scope. Model: `gpt-6.1-sol`; reasoning effort: `max`.

## Frozen sources and complete inventory

The reviewed directory is `research/parallel_codex/edwards_kirby_uniform_handle_step/`. Its final author manifest was present before the fresh gate and every listed hash matched. Its status is `AUTHOR_FINAL_FREEZE` and SHA256 is `51669ef0d171cec2c0255bb055f20ab58f19cf12e6e2af255e130737ae6d5df6`. The fixed body manifest SHA256 is `b05d5be2e8f8a0d4b80cd517d581386c4bfe4bf452ed30f39ca66306746347a2`. Final handoff SHA256: `8c33c5c90c787c230df90c5af7e31304105a8cb28b11adce67c0e517c2a503da`. Author verification SHA256: `87fcdc7fb5169df06f1f9d5ef20392eb1ba76750fe73093718b849f5cb112208`.

| Complete source, in build order | Lines | Native owned declarations |
|---|---:|---:|
| RectangularHandleGeometry | 274 | 64 |
| EmbeddingCoordinates | 91 | 5 |
| LocalHandleContract | 101 | 24 |
| ZeroHandleAdapter | 68 | 23 |
| OneHandleAdapter | 168 | 35 |
| TwoHandleAdapter | 149 | 30 |
| ThreeHandleAdapter | 125 | 33 |
| TopHandleAdapter | 90 | 14 |
| AllLocalHandles | 38 | 3 |
| UniformRawEntry | 349 | 67 |
| ProtectedHandleNeighborhood | 96 | 10 |
| UniformSourceReparametrization | 100 | 15 |
| UniformHandleAddition | 107 | 1 |
| ActualUniformHandleStep | 104 | 2 |
| ProtectedUniformHandleStep | 84 | 2 |
| **Total** | **1944** | **328** |

Every complete source hash is in `SOURCE_FREEZE.json` and `source-sha256.json`. Every fresh target object hash and author-object comparison is in `fresh-object-identities.json`. The mathematical target is exactly these fifteen files; no author development object or future geometry is credited.

## Exact terminal and geometric assumptions

`ProtectedUniformHandleStep.lean:25` takes `k : Fin 5`, a Hausdorff locally compact `X`, an actual `OpenPartialHomeomorph E4 X`, and an open original domain `U`. The chart source contains the complete sup-norm closed ball of radius 5, and its radius-5 image lies in `U`. The old set `V` is open and contains every complete attaching-wall point with free size at most 5. The inputs `D A : Set U` further satisfy:

- the actual preimage of `D` in this handle is on the complete source boundary;
- `D` lies in `V` and its image in `X` avoids the actual closed free annulus;
- every point of `A` is literally a chart handle point with free size strictly below 1.

These are real geometric premises. No raw embedding, raw range, proper attaching-boundary relation, frontier certificate, onto certificate, source homeomorphism, extension, or desired deformation is an input at this terminal. Neither `D` nor `A` has an extra hidden compactness/closedness premise. An actual closed handle used for `A` later must satisfy the stated strict placement; that placement is not constructed here.

For every open `Q` in the original ambient compact-open `C(U,X)` containing inclusion, the terminal produces `Vplus : Opens X`, an actual open `P` in `OriginalEmbeddings U V` containing inclusion, `Ψ : C(P × I,C(U,X))`, and `endpoint : C(P,OriginalEmbeddings U Vplus)`. The displayed output laws are literal: time zero is the same original input, the endpoint equals time one, the complete closed core is inclusion at time one, all times are injective, the complete source boundary and values outside the carrier interior are unchanged, `D` retains original values and is pointwise identity, inclusion is stationary, the endpoint of inclusion is exactly the next inclusion, and all times lie in `Q`. The new region contains the images of `D ∪ A`.

## Independent mathematical checks

### One physical four-space, including both end indices

`RectangularHandleGeometry.lean:14` fixes `E4 = Fin 4 → ℝ` with its native sup norm. Coordinates `i < k` have source radius 1; all remaining coordinates have radius 4. The target constrains only the former coordinates. The central `core` retains every side coordinate and bounds every free coordinate by 1. Attaching means *some* selected coordinate has modulus 1; it does not mean all selected coordinates lie on faces and is not a fiberwise restriction.

The diagonal `normalize` divides each actual coordinate by its positive radius and has the explicit multiplying inverse. `sourceDiskHomeomorph` identifies this same four-dimensional rectangle with the native closed unit sup-norm disk. `normalize_source_boundary` proves that the complete coordinate boundary, `∃ i, |v i| = radius k i`, corresponds exactly to the norm-one sphere. The projections and `sourceBoundary_iff_sizes` also identify the full boundary as side size 1 **or** free size 4. Thus the relative law includes the free end faces, not just attaching walls.

For `k=0` the side projection is zero and the attaching set is empty; the source remains the full four-cube of radius 4. For `k=4` the free projection is zero, source and target are the radius-1 four-cube, and the core is the entire source. The free annulus is empty in this last case. None of these arguments replaces the ambient four-space by a zero-dimensional space. The explicit source zero vector, inclusion embedding, and their neighborhood-membership proofs give actual nonempty witnesses.

### Genuine compact-open transport and actual local producers

`EmbeddingCoordinates.lean:57` uses the native homeomorphism `s.arrowCongr t` of continuous mapping spaces and its subtype restriction. The proof transports injectivity, the attaching-union preimage equivalence, fixation of that union, and literal inclusion. This is a homeomorphism for the actual compact-open topologies, with both directions continuous, rather than a set bijection or a pointwise-continuity surrogate.

The five adapter files give explicit source/target coordinate homeomorphisms. Their formulas retain the three-, two-, or one-dimensional free coordinates with their exact radius-4 sup bounds. Each checks the complete source-boundary implication and the complete central set, including all side coordinates. The top adapter derives the attaching preimage law from the accepted boundary-fixed injective cube theorem; it does not add an onto assumption. The zero adapter correctly uses vacuous attaching predicates.

Each `exists_*_localDeformation` calls its actual accepted native theorem with the top neighborhood, rather than accepting a local deformation witness from the caller. `AllLocalHandles.lean:15` exhausts all five values of `Fin 5`, and `actualLocalData` selects from this proved nonemptiness. The local control theorem `LocalDeformation.within` genuinely shrinks by the continuous whole-time family and compactness of `I`; it does not assume a requested whole-time containment certificate.

### Raw entry from the same original global map

`UniformRawEntry.lean:13` defines `OriginalEmbeddings U V` as actual continuous injective maps `U → X` fixed on `V`. The physical and domain handle maps are actual continuous closed embeddings, using compactness of the source and Hausdorffness of `X`/`U`.

`rangeNeighborhood` is an actual compact-open neighborhood: restrictions of the original `h` send the entire compact source into the chart's open target. Inside it, `rawCoordinates` is exactly `c.symm (h (domainHandle x))`, jointly continuous. The further `smallNeighborhood` bounds the sup error from `x` by `1/4` on the **whole source**. Both inclusion witnesses are proved using the chart's inverse law. The free-size estimate then gives a strict bound below 5, which is sufficient for the input attaching collar.

The wall argument (`raw_wall`, lines 121–136) is substantive. If a raw image hits side size 1, it is a complete attaching-wall point with free size below 5; its chart image is in `V` and in `U`, so the same original map `h` fixes it. Equality with `h` of the original handle point and global injectivity force those two source points to coincide. Chart injectivity then makes the original handle point attaching. This excludes every wall crossing for a nonattaching source point without assuming the desired range or proper-boundary conclusion.

For the remaining source points, `raw_inside` uses the convex, hence preconnected, side-interior rectangle, including its closed free faces. The center has raw side size below 1 by the actual error estimate. The continuous image avoids side size 1, so it cannot also reach the disjoint open side-size-greater-than-1 region. This proves target membership and the exact attaching preimage law for arbitrary coordinate mixing. `rawMap_injective` again uses the same original `h`, and `raw_fixed_sides` uses its old fixed collar. Together they produce `rawEntry : C(smallNeighborhood,Emb k)`.

Finally `exists_original_raw_entry` takes the preimage of the *actual* local neighborhood and transports it through the open subtype inclusions into an open neighborhood in the original global parameter space. Its `e : C(P,Q)` satisfies literal chart agreement with the unchanged original `p`, as well as exact inclusion normalization. No desired raw input is supplied by the final caller.

### Frontier, source homeomorphisms, and global injectivity

`physicalHandle_frontier` (lines 310–320) derives the required frontier implication from the actual ambient chart. A source point off the complete coordinate boundary is in the strict physical interior; its chart image belongs to an open subset of the handle image and therefore cannot lie on that image's frontier. `domainHandle_frontier` transfers this through the open inclusion `U → X`. This is the exact condition needed for closed-carrier extension, not an assumption that corners are boundaryless.

`UniformSourceReparametrization.lean` converts the produced actual local family into an `E4`-valued family on the normalized full disk. Its injectivity and entire-sphere fixation are proved from the local contract. It invokes only the accepted native image-constancy/joint-inverse construction, whose body I read: image equality is first derived from the boundary-fixed disk family; inverses are then constructed on the actual compact-family images. No image equality or onto field is input here. The resulting source homeomorphism has exact formula `p(sourceReparametrization x) = localMap(t,x)`, both joint continuities, zero-time identity, whole-boundary fixation, and identity at the inclusion parameter.

`UniformHandleAddition.lean:59` extends those source homeomorphisms by the exact accepted `ClosedExtensionFamily` operator across the actual closed carrier. Its frontier premise is discharged above. The global corrected map is **defined** as `G((p,t),x) = h(p,R(p,t)x)`. Its injectivity proof is the composition of original `h`'s injectivity with the actual homeomorphism's injectivity (line 82). Matching seam values alone are never used as a global injectivity proof. Both directions of the extended homeomorphism family are jointly continuous. Points of the protected set inside the carrier are boundary points and fixed; points outside are fixed by identity extension.

The intermediate adapter accepts a function `μ` without a global chart-range continuity premise. This is legitimate: continuity of `G` comes from `h ∘ R`, and the local formula follows from exact source reparametrization. In the terminal application, every modified local value is an actual value of the original raw image by that formula. There is no hidden assumption that the original chart is continuous on all of the unbounded target block.

### Original topology, control, and the new fixed space

`ActualUniformHandleStep.lean:39` manufactures its raw input from the original map in the proved local neighborhood. Its curried global family is continuous into the original compact-open `C(U,X)`. Time zero, complete source-boundary equality, protected original values, outside-carrier values, the whole closed core, and stationary inclusion are all proved for that same map. Compactness of time and inclusion stationarity make the entire-time `Q` condition open in the original parameter space, yielding a smaller actual neighborhood containing inclusion. It is not an input certificate or merely a pointwise-in-`x` continuity statement.

`ProtectedHandleNeighborhood.lean:15` uses the **closed** annulus `physicalHandle '' {x | 1 ≤ freeSize k x}`. It is compact and therefore closed in `X`. The actual new open region is

```
(V \ handleAnnulus) ∪ c '' {v | sideSize k v < 1 ∧ freeSize k v < 1}.
```

The strict inequalities give an open inner chart image. Protected `D` is covered by the old open part and the supplied annulus separation. Every point of the placed `A` off a side wall lies in the inner part; a point on a side wall lies in the old collar and avoids the annulus by physical-handle injectivity. This proves coverage including all attaching faces. Removing only `freeSize > 1` would not justify the same openness; the actual source correctly removes `≥ 1`.

At time one every point of this region is either an old fixed point outside the carrier or a literal closed-core point. This proves endpoint fixation. Evaluation of `Ψ` at time one is continuous into `C(U,X)`, and subtype lifting proves continuity into `OriginalEmbeddings U Vplus`. Exact next-inclusion equality is proved in that subtype. `Vplus` is a new open fixed region containing `D ∪ A`; the theorem does **not** assert `V ⊆ Vplus` or preserve all of `V` at intermediate times.

### Scope of “embedding” and the concrete next consumer

The original global model records **continuous + injective**, not a general `IsEmbedding` predicate. Compact local sources do give the closed embeddings used in the proof. For arbitrary Hausdorff locally compact `X` and noncompact `U`, this report makes no equivalence between global injectivity and `IsEmbedding`. The construction's precomposition by domain homeomorphisms explains preservation of an actual embedding when such a property is available, but the exact terminal asserts the displayed injectivity laws and does not expose a separate `IsEmbedding` output theorem.

The concrete next assembly interface is the already accepted `EdwardsKirbyFiniteComposition.LocalDeformation` and `exists_finite_controlled_composition` in `edwards_kirby_finite_composition/LocalDeformationComposition.lean`. Take common ambient space `C(U,X)`, literal forgetful maps from the old/new fixed-map subtypes, and the product swap from `I × P` to `P × I`. The produced open domain, continuous endpoint, endpoint inclusion equality, time endpoints and stationary inclusion provide exactly that local-operator interface. Whole-time `Q` and injectivity fit its common predicate; common protected original-value equations fit its transitive relation. A formal packager and a compatible finite sequence of geometric inputs are not produced in these fifteen files. The accepted assembly theorem does not supply the expanded charts, collars, traces, separation, or strict placements required here.

## Independent fresh build and native census

The executable was the official Lean 4.35.0 binary, version `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`, SHA256 `d1d9c26a539f54fe839d2aa7760bf1ac1dd76a30b26e2c9684bebf2900038fcf`. The new `resume-012/objects` prefix was initially absent, created empty, and selected first. Every complete unchanged target source was compiled with explicit `-o` there and `-DautoImplicit=false`. **All fifteen produced zero diagnostics. All fifteen fresh target objects equal the certified author objects byte for byte.** They were compiled, not copied.

The exact accepted canonical baseline is **779 sources / 18,901 owned names**, with receipt `edwards_kirby_finite_gluing/integration-image-reparam/root-acceptance.json`. I validated the receipt and its frozen native source/loader/cache/artifact metadata. The two recently installed native image/reparametrization modules are matched to the accepted default-native object hashes, rather than to a preview. The sole selected research prerequisite is the exact accepted `closed-extension-independent/objects/ClosedExtensionFamily.olean`, source SHA256 `528a6d160f30192631cd62e84a575ba6521a81691ee891515c3d1ba2c20adb54`, object SHA256 `a7d6b6a0d1a14a1098cb10d550250a7ffadb9fe302142b9e00b8cb3530d94c1b`, with its independent receipt and freeze verified.

The actual native loader agrees exactly with recursively resolved real source import headers: **5620 modules = 15 fresh targets + 5605 reused prerequisites**. The selected prerequisites are 56 canonical modules, 91 DifferentialGeometry reference modules, one accepted research module, and 5457 package/toolchain modules. No additional dependency was introduced. This is exact reuse of the selected accepted source/object/artifact identities; it is not a fresh build of all 779 canonical sources or a recensus of all 18,901 old names. No preview, author/development target, or old15 target object prefix can load. The final loader proves all fifteen targets resolve to this review's new objects.

The independent compiled native auditor uses `env.setExporting false` and actual module ownership, not a namespace or source-text list. It directly checks **all 328 owned declarations**, collecting transitive axioms with native `collectAxioms` and rejecting every own axiom, unsafe/partial declaration, and `implemented_by` entry. The actual axiom union is exactly `propext`, `Classical.choice`, `Quot.sound`. There are **191 internal names and 78 private names; all 78 private names are also internal**, so those categories are not additive. The remaining 137 are noninternal. `compiled-declarations.json` contains every full name and native flags/axioms. This includes cross-namespace generated `EdwardsKirbyFiniteGluing.diskSourceReparametrization.congr_simp` owned by `UniformSourceReparametrization`, and equation lemmas emitted by adapters for definitions from other target files.

The exact census matches the frozen author inventory after my independent query. The compiled reviewer audit module is separately loaded and proved to own **zero compiled declarations**; other helper commands run without creating objects. All 18 Lean stages exited zero. Raw whole-source logs, auditor output, loader output, complete census and commands are preserved in this directory.

The gate mechanically adapts the accepted resume-011 gate and the target author's fresh gate; their exact hashes are recorded in verification, and `gate-adaptation.diff` shows the changes. The independent ownership/safety query is this review's compiled helper. No author query is portrayed as my independent audit, and my source-level mathematical inspection is separate from the mechanical reuse.

## Preservation, freeze and limitations

All **58,343 tracked fixed hashes** agree before and after: selected sources, complete native object/artifact families and headers, exact compiler/configuration inputs, accepted receipts/manifests, author proof evidence, and earlier frozen worker evidence. All **53 captured author static files** and **454 previous worker artifacts** are unchanged. The count differs from the author's 57,839 because this review adds 505 fixed preservation/provenance/helper inputs and omits the author's external parser script, which is not executed here. Its parser logic is carried in the frozen review gate instead. No unrelated live top-level status or mutable orchestration/event stream is an immutable gate input.

The final author manifest was required, arrived before the fresh gate, and was checked again at handoff. Earlier planning/status text about promotion in progress does not replace the actual accepted native loader evidence. `STEERING.md` was reread at handoff and confirms resume-012 as the current review assignment. All this review's new writes are confined to resume-012; no author, prior worker, native cache, canonical, dependency, toolchain or configuration file was edited.

The final `verification.json`, `source-sha256.json`, `artifact-sha256.json`, and `FINAL_REVIEW_FREEZE.json` bind this independent report to the actual sources, fresh objects, complete native census, exact dependency provenance, whole-source logs and preservation evidence. Mutable process/event/response files and self-referential manifest hashes are explicitly excluded, not represented as frozen proof evidence.

No requested source defect or circular wanted-output premise was found. The substantive bounded result is an actual protected one-handle producer for every index, conditional on the listed expanded-chart and protected finite geometry. Producing that geometry and assembling it globally remain separate work. No root acceptance or completion of the original Poincare formalization is claimed.
