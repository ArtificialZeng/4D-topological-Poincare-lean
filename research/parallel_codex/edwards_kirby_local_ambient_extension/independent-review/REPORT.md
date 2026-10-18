# Independent review: local ambient extension

Status: **INDEPENDENT REVIEW PASS; root acceptance pending.** The reviewer authored none of these three target bodies. All 389 lines were read. No mathematical defect or target change was found. Official Lean 4.35.0 freshly compiled all three mathematical sources from an initially empty target object directory, with zero source diagnostics, then audited every one of the 22 actually owned declarations, including private and generated declarations.

This result is the local, near-inclusion ambient extension stated by `EdwardsKirbyLocalAmbientExtension.exists_local_ambient_extension`. Its hypotheses concern an arbitrary compact `C` in the original open `U`, a closed ambient `D` in the original open `V`, and a finite-dimensional real normed space of dimension four. The output has a genuine open neighborhood in the original compact-open embedding space and an actual parameter-preserving total homeomorphism. This review does not establish a general parameter isotopy theorem, Lashof Theorem C/B, S2, or completion of the original Poincare formalization.

## Frozen mathematical targets

| Module | Whole lines read | SHA-256 |
| --- | ---: | --- |
| `FiniteSourceChange` | 83 | `60cfbe59993968760f70796e7ee5769e806523f8708b2bbcaa41ac78b136d9c1` |
| `LocalAmbientExtension` | 107 | `dbac637991aaeb7f26a0e9e7ae1bb953f7f40e44c453fd9067be2909cb565a59` |
| `OpenSubsetIdentityExtension` | 199 | `6e661824aec5216e05e4a9f19fbd306037f9905c669bbd386e28c684939ce4fa` |

The full source paths are recorded in `SOURCE_FREEZE.json`. The first two sources belong to root; the third belongs to the terminal resume-014 author. Root's two-source author evidence was a whole-source, zero-diagnostic development compilation plus source freeze. It did not include an author final all-owned census. No such census is asserted here: this independent gate actually measures one owned declaration in each of those modules. The third source's author freeze covers 61 artifacts and reports fresh1/all20; its source and freeze were independently matched before this fresh3 gate.

## Mathematical review

### Actual original embedding space and common support

`OriginalEmbeddings U V` is the subtype of continuous maps `U → E` that are injective and equal the subtype inclusion at every point of `U ∩ V`. It carries the compact-open subtype topology. The base element is the literal inclusion. The target does not replace the original embeddings by an abstract family carrying a desired extension certificate. Accepted invariance-of-domain infrastructure supplies the relevant genuine open embeddings.

`FiniteSourceChange.lean:19` invokes the accepted finite compact deformation on precisely these original data. It receives one compact ambient set `T ⊆ U`, one actual larger fixed open set `Vplus`, and the actual controlled local deformation `F`. The same `T` is chosen before all parameters. It is not enlarged during the later identity extension. `C ⊆ Vplus`, and the needed part `D ∩ U` lies in `Vplus`.

The source compact set is the actual preimage `K = Subtype.val ⁻¹' T`. Compactness is obtained using the inducing open embedding together with the proved containment `T ⊆ range Subtype.val`. The proof does not use the invalid general assertion that a continuous preimage of a compact set is compact.

For each original parameter `p`, the target restricts the actual controlled deformation to `unitInterval × U`. Its slices are injective, its time zero map is the original `p`, its time one map is the actual `F.endpoint p`, and it equals that time zero map outside `K`. The accepted compactly supported injective-homotopy image lemma therefore proves the required equality of these two actual ranges. Range equality or onto-ness is not an input of this target. No connectedness of the local parameter domain is assumed; the connected parameter used for this step is the actual time interval separately for each `p`.

The accepted source reparametrization bridge now supplies actual `R p : U ≃ₜ U` with jointly continuous forward and inverse evaluation and

`p (R p x) = F.endpoint p x`.

Injectivity of the original `p`, together with endpoint control, gives `R p x = x` at every `x` lying in original `D` or outside the same `T`. At the inclusion parameter, `R` is the identity on all of `U`. Neither the desired source change nor the desired ambient extension is assumed.

### Actual total embeddings and the inverse direction

The accepted 156-line `SourceReparametrization.lean` was read as the precise consumer dependency. It uses actual parameter-preserving total open embeddings for the original and endpoint families, equality of their ranges, and actual homeomorphisms of those ranges. Their composition and inverse give the jointly continuous source change and its inverse. That earlier result has its own independent root receipt; this review does not rename it a new nonauthor result.

The local agreement required by the ambient consumer has the inverse direction: `R_p⁻¹ x = p(x)`. The common compact-time tube in the accepted bridge shrinks to one open parameter neighborhood and one open source neighborhood containing the whole compact `C`. On their product, the actual original map has values in `U ∩ Vplus`. Consequently the endpoint fixes `p(x)`, so `p(R_p(p(x))) = p(x)` and injectivity gives `R_p(p(x)) = x`. This yields the required inverse identity. In particular the proof does not assume the global containment `p(U) ⊆ U`, and it does not choose a separate neighborhood for each point of `C`.

### Identity extension across the actual open subset

`OpenSubsetIdentityExtension.lean` is independent of the special Euclidean dimension. For arbitrary topological parameter and ambient spaces it constructs the literal function which applies `R_p` on the whole original `U` and is the identity outside `U`. It does not choose a point of `U`; the construction also applies when `U` or the parameter space is empty.

The seam proof uses the actual open cover `U ∪ Kᶜ = univ`, with `K` closed and contained in `U`. On the overlap the function is the projection, because `R_p` is fixed outside `K`. This proves joint forward continuity. Fixedness of `R_p⁻¹` outside `K` follows from injectivity and the forward fixedness, so the same open-cover argument proves joint inverse continuity. Literal inside/outside computations prove the two inverse laws and give actual ambient homeomorphisms. Both directions agree with the supplied source homeomorphisms on all of `U`, both fix the complement of `K`, and identity parameters extend to the identity ambient homeomorphism. No ambient extension, joint inverse, compactness, Hausdorffness, or seam-continuity certificate is supplied as an input beyond the explicit hypotheses in the signature.

### Final open parameter neighborhood and total homeomorphism

`LocalAmbientExtension.lean:17` applies the actual identity-extension construction with `K = T`; compactness in the normed ambient space gives its closedness. It restricts to the single common parameter neighborhood furnished by the preceding inverse-agreement tube. Its image under the open subtype embedding of `F.domain` is a genuine open `P` in the ORIGINAL embedding space. It contains the literal inclusion parameter.

For each `p : P`, the ambient map used is the **inverse** of the identity extension of `R_p`. The proof establishes joint continuity in both directions before constructing `G : (P × E) ≃ₜ (P × E)`. Thus this is an actual total homeomorphism preserving the parameter coordinate, not just a family of individually continuous homeomorphisms. Its inclusion fiber is the identity on all of `E`.

The common source neighborhood is an actual ambient open `N`, with `C ⊆ N ⊆ U`. For every original `p : P` and every `x : N`, the second coordinate of `G(p,x)` equals the original `p(x)`. The declared output fixes every point of the original ambient `D` and every point outside the SAME compact `T`. Points of `D` outside `U` are covered because `T ⊆ U`; the proof does not add an assumption `D ⊆ U`. The main signature explicitly states forward fixedness of `G`; inverse fixedness also follows from the constructed homeomorphism, but is not presented here as an additional explicit output conjunct.

## Accepted prerequisite provenance and prior roles

The following exact root-accepted nonauthor packs provide the recent prerequisites. Their root receipts, source bodies, actual mathematical loader evidence and object families were matched read-only.

| Pack | Root receipt | Independent verification SHA-256 | Frozen regular artifacts checked |
| --- | --- | --- | ---: |
| finite2 | `research/parallel_codex/edwards_kirby_finite_deformation/independent-review/root-acceptance.json` | `2a0d34f4118c65bf5e81e2885ff4b1340a8962e7402d38a63d4547823758ea81` | 35 |
| image5 | `research/parallel_codex/compact_isotopy_image/independent-review/root-acceptance.json` | `3bf954474516b6b722e11b4de2d73ebcff9187698920c7b2bd473ecc34fd7071` | 24 |
| source9 | `research/terminal_codex_wave_20261018/proper_flow_review/resume-005/root-acceptance.json` | `750c34beef8eac67722003ff35113569c029336e59fbaebf14fb7e5c38766917` | 43 |

The accepted native canonical750 integration freeze contributes another 63 frozen artifacts. The current third target's AUTHOR freeze contributes 61. Thus 226 upstream frozen regular artifacts were checked. The accepted finite2 closure binds the previously accepted uniform15, physical44, selection4 and finite-composition prerequisites. Their old proofs were not rebuilt or independently rediscovered in this review.

For SourceReparametrization, the inherited mathematical loader has 5,175 modules. Its old audit reader imported extra infrastructure and produced 5,898 modules; this gate deliberately matches the mathematical loader and does not treat the reader's 723 extra modules as mathematical prerequisites. This gate's own loader readers add no mathematical imports.

Prior authorship is explicitly disclosed: this reviewer wrote the older `CompactIsotopyImage` producer and the older expanded-derived-chart producer. They are OLD PREREQUISITES, not current targets. The image producer is reused through the root-accepted nonauthor independent-review objects. The expanded chart is reused through the independently root-accepted physical44 closure. No claim is made that this reviewer independently authored neither those old proofs nor their original development artifacts.

## Independent compiler and declaration gate

The compiler is the official workspace binary with actual version:

`Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`.

`evidence/environment.json` records the exact executable, working directory and path ordering. `evidence/objects/` was initially empty. The only target objects available while compiling were those emitted by this fresh3 run. `evidence/accepted-objects/` contains exactly 1,276 explicitly enumerated file symlinks to matched old accepted families; it contains no author or development object for any of the three current targets. The current target prefixes are excluded from fallback paths.

Actual whole-source compilation, in order: `FiniteSourceChange`, `OpenSubsetIdentityExtension`, `LocalAmbientExtension`. All returned exit code zero with zero diagnostic bytes. No generated stub or partial re-elaboration substitutes for a mathematical source. Seven compiler artifacts were actually emitted across the three modules, including OpenSubsetIdentityExtension's private/server/IR family; all seven are frozen by `evidence/fresh-object-artifacts.json` and the final manifest.

| Actually loaded owner | All owned | Public | Private | Other generated |
| --- | ---: | ---: | ---: | ---: |
| FiniteSourceChange | 1 | 1 | 0 | 0 |
| OpenSubsetIdentityExtension | 20 | 9 | 6 | 5 |
| LocalAmbientExtension | 1 | 1 | 0 | 0 |
| Total | 22 | 11 | 6 | 5 |

The native reader sets `setExporting false`, enumerates actual environment constants, and selects owners using `getModuleIdxFor?`. It therefore covers private and generated constants as well as public declarations. Each selected declaration is checked with `collectAxioms`. Only `propext`, `Classical.choice`, and `Quot.sound` are allowed. Own axiom declarations, unsafe or partial declarations and `implemented_by` substitutions are rejected. All 22 passed. The internal-name count is 11 and includes the six private names; it is not a fourth disjoint owner category.

The actual loader contains 6,097 modules: three fresh targets and 6,094 exactly matched accepted prerequisite modules, of which 67 are physical research objects and 6,027 are native modules. Recursive source import headers and the actual native loader sets agree. The recorded match checks actual sources, selected objects, and their available cache families. It does not infer provenance merely from a module name or search path.

The gate checked 60,760 tracked source/cache-family/compiler/config/control hashes before and after all Lean invocations; every hash was unchanged. A final read-only pass checked all those hashes again, all three source bodies, all seven fresh artifacts, all 1,276 symlinks and all 226 upstream frozen regular artifacts. No source drift was found.

The prior-loader probe, all three source compilations, the all-declaration probe and the signature probe all exited zero. The evidence includes their exact commands, real logs and timings. One earlier reviewer Python preparation attempt tried to JSON-decode a hash-verified Markdown report; it failed BEFORE any Lean invocation. Only the document-lock helper was corrected. `preflight-history.json` and `attempts/prepare-001/` preserve this plumbing failure. There was no independent Lean compile failure, and no target fix or fresh-gate retry concealed by it.

Zero diagnostics here refers to these three freshly compiled sources and these reader invocations. This is not a full default Lake build; inherited canonical/reference warnings are neither rerun nor claimed absent. Old native or research prerequisite closures were reused read-only, not freshly rebuilt. There was no canonical promotion, root acceptance, publication, or top-level project status write.

## Evidence and acceptance boundary

- Whole semantic checklist: `semantic-review.json`, SHA-256 `2584af26e3368de48b8b5191e83d540a026ad82e748c8799f57bd3f7740bdcb2`.
- Combined independent verification: `verification.json`, SHA-256 `6e3167330db9603e8eab606ddc8e21e9da26ee83791241fef4f7d97deab6548a`.
- Actual fresh3 gate: `evidence/verification.json`, SHA-256 `b905bfa28e86dbabdc32397022e3329b5d5901b16f5f6eb338e355703ee75bee`.
- Source lock: `SOURCE_FREEZE.json`, SHA-256 `ef82c9bff5b14663d4882c25805b0a8ad942fd69e99792731e9ad5bf1dac147d`.
- Accepted input lock: `INPUT_LOCK.json`, SHA-256 `9dde20304253852d97698d38b48a7aed8acde203f07e5534b9db59a93ce5f766`.
- Native declaration data: `evidence/all-compiled-declarations.json` and `evidence/all-declarations.log`.
- Actual loader/provenance: `evidence/actual-loader.json`, `evidence/accepted-prerequisite-match.json`, `evidence/real-headers.json`.
- Final read-only recheck: `final-recheck.json`, SHA-256 `f875222b3e66bcb5ed4f49b4cb66a3e4b7f53346434f1e38dd95e16c47750877`.
- `FINAL_FREEZE.json` binds this report, the handoff, all current regular evidence files, all seven fresh compiler artifacts and all 1,276 accepted symlink targets. Its own digest is supplied in the final handoff message, avoiding a self-hash cycle.

The final status is independent local-ambient-extension PASS, pending the separate root decision. The explicit remaining global theorem gaps are outside the claimed scope and remain open.
