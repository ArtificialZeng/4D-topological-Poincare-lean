# Independent review: ambient restriction and recentering

**INDEPENDENT REVIEW PASS; root acceptance pending.** None of the three target bodies was authored by this reviewer. All 312 lines were read. No mathematical defect or source change was found. Complete sources were independently compiled from an empty object prefix, with zero source diagnostics. The native all-owned scan measures 23 declarations and passes every public, private-if-present and generated declaration under the standard-three-axiom and safety rules.

| Target | Whole lines read | Exact source SHA-256 |
| --- | ---: | --- |
| AmbientHomeomorphRestriction | 92 | `9c7fc151a4a4140345e4d81d2ab1c045060a4820d3a048ad9d90825f0209e8f6` |
| LocalAmbientExtensionInOpen | 59 | `de259a80951b17a97171a2072ed5508bd6e95c08876b7de12c29efbc758d2e4c` |
| RecenteredLocalAmbientExtension | 161 | `50a21f6409cd42eeda9b5f37d1ad1df39f76305c20e3c698d1f59a0869268c99` |

`SOURCE_FREEZE.json` locks the exact original paths and bytes. The restriction author's FINAL_ARTIFACT_FREEZE has SHA `c8c2e2cca8c6094867bc7bb4c26f2d475c4dfad25820a58e4380c99e771f0155` and 51 artifacts. Terminal015 FINAL_FREEZE has SHA `afa319d0913398636599140d940c08e4cb687157c8e3618e808ac2cd45610777` and 48 artifacts. All 99 match. These are author records, distinct from this independent fresh3/math review.

## Source-level mathematical findings

`AmbientHomeomorphRestriction.lean:16` proves actual set preservation from the pointwise condition that a homeomorphism fixes the complement of T and T is contained in Omega. If x is outside Omega, it is outside T and fixed. If x is inside Omega while h(x) is outside, h(x) is fixed, and injectivity forces h(x)=x, a contradiction. Applying this equivalence at h inverse proves inverse preservation. Neither direction of preservation is an input. The core works for ANY topological spaces and ANY subset Omega containing T; openness, compactness and dimension are unnecessary for this algebraic restriction.

The actual restriction is `Homeomorph.subtype`. `productSubtype` supplies the literal product/subtype homeomorphism, and `restrictFamily` conjugates the restricted original total homeomorphism by it. The original parameter-preservation and support conditions imply that the total map is fixed off P times T. The resulting total homeomorphism acts on the SAME P times Omega, and both forward and inverse physical-coordinate formulas are proved by reflexivity. Thus the joint continuity of both directions is inherited from an actual total homeomorphism, not supplied as a conclusion-shaped certificate or inferred from merely slice continuity.

`LocalAmbientExtensionInOpen.lean:17` calls the accepted actual near-inclusion theorem with precisely the original U,V,C,D. Its only added geometry is an open ambient Omega with U contained in Omega. It keeps the SAME T, original open embedding-space neighborhood P, inclusion parameter and common ambient-open N containing C. T contained in U gives T contained in Omega. Compactness of its literal subtype preimage is proved with the inducing embedding plus that explicit range containment; no false general continuous-preimage-of-compact assertion is used. Restriction is the preceding actual construction. Every point of D intersect Omega and every point of Omega outside the SAME T is fixed by BOTH directions; inverse fixedness follows from the actual total inverse laws and parameter equality. Original D need not lie in U or Omega, and the original global D contained in V hypothesis is preserved. The exact original embedding agreement holds on the SAME N contained in U. No preservation, new support witness or wanted extension is a caller premise.

`RecenteredLocalAmbientExtension.lean:31` starts with an arbitrary topological parameter P, actual jointly continuous f on P times the fixed original open U, injectivity of each slice, a compact C contained in U and an arbitrary p0. It does not assume an ambient extension of the base embedding, equality of images, or even a base-image homeomorphism certificate.

At lines47–69, f0 is the literal base slice. The accepted parametric Euclidean open-embedding theorem is applied to the actual total map `(p,x) -> (p,f(p,x))`. For every open S in U, f0(S) is exactly the continuous p0-fiber preimage of the total open image of P times S; equality of first coordinates justifies this identity without a separation hypothesis on P. Consequently f0 is an actual open embedding, W is its actual open range and e is its actual homeomorphism onto W. This is not a global ambient extension of f0.

The proof constructs compact Cs as the literal subtype preimage of C and C0=f0(Cs), then forms the actual recentered family g(p,y)=f(p,e inverse y). Openness of W gives its locally compact instance; genuine compact-open curry is therefore continuous into the ORIGINAL embedding subtype on W with empty fixed region. Injectivity is derived from the supplied hinj and e inverse injectivity. At p0 this map is the literal inclusion, by the actual inverse law of e. The accepted near-inclusion theorem applies to C0 in W with D empty and V bottom.

At lines96–127, the output parameter neighborhood is the genuine open preimage of that original embedding-space neighborhood under the continuous recentering map. It contains p0. The pullback H is explicitly built from the actual total G and G inverse second components. First-coordinate preservation is used in both inverse-law proofs, so no injectivity of the parameter pullback is needed. Its displayed forward and inverse maps are jointly continuous on P0 times E, and BOTH preserve the original parameter. The p0 fiber is the identity on the whole ambient E.

The one compact K is contained in the ACTUAL base image W and both directions fix every point outside it for ALL parameters in P0. The same K is used throughout. The common original-source neighborhood N is the ambient-open subtype image of f0 inverse M. It contains the WHOLE original C and lies in the SAME original U. On every p in P0 and x in this N, the actual equality is `H(p,f(p0,x)).2=f(p,x)`, by e inverse(e x)=x. Neither N nor K varies with p. The proof never assumes all varying slice images are contained in W. Empty C and U are allowed by the actual construction.

The recentered statement does not itself restrict H to a specified Omega. If the actual base range is contained in Omega, K contained in Omega follows immediately and can be used with the generic restriction construction; this is a direct consequence/interface observation, not an extra compiled terminal asserted here.

## Independent fresh3 and provenance gate

Compiler: `Lean (version 4.35.0, arm64-apple-darwin24.6.0, commit eb6cafb7290e8bd5f2937522d8d804f58f02bafc, Release)`. Exact configuration is `evidence/environment.json`. Each COMPLETE original source was compiled with an explicit output in an initially empty `evidence/objects/`. The current targets' author, development and historical objects are absent from all fallback paths. The accepted local-ambient peer object prefix and its exact accepted union overlay supply only old prerequisites.

| Actual owned module | All | Public | Private | Other generated |
| --- | ---: | ---: | ---: | ---: |
| AmbientHomeomorphRestriction | 21 | 8 | 0 | 13 |
| LocalAmbientExtensionInOpen | 1 | 1 | 0 | 0 |
| RecenteredLocalAmbientExtension | 1 | 1 | 0 | 0 |

The observed total is 23 = 10 public + 0 private + 13 other generated. Private absence is a measured zero, not a filter. The native reader sets exporting false, selects actual owners with getModuleIdxFor?, enumerates all constants, and calls collectAxioms on each. Only propext, Classical.choice and Quot.sound are allowed. Own axioms, unsafe/partial declarations and implemented_by are rejected. No generated name is skipped. All pass. The comment-stripped source scan also rejects sorry/admit/sorryAx and forbidden declaration forms. All 3 actually emitted compiler family files are locked immediately and rechecked after the audit.

The ACTUAL loader has **6100 modules = 3 fresh + 6097 reused accepted modules**, including 70 physical research objects. Recursive original source headers agree exactly with that actual loader. Each reused source, selected physical object and available recorded compiler/cache companion matches the exact ROOT_ACCEPTED local-ambient peer closure. Actual-loader paths, source hashes and every family hash are recorded in `evidence/accepted-prerequisite-match.json`; this is more than a module-name or path-order check.

The prerequisite receipt is `research/parallel_codex/edwards_kirby_local_ambient_extension/independent-review/root-acceptance.json`, SHA `28ae0deb0c181180cc61bd902638215866c6d0120a00ad9962da325e9442e0e3`. Its combined verification is `6e3167330db9603e8eab606ddc8e21e9da26ee83791241fef4f7d97deab6548a`, gate verification `b905bfa28e86dbabdc32397022e3329b5d5901b16f5f6eb338e355703ee75bee`, final freeze `8392c0353bc0746ac5e65742179956577b577dc6397ebf4c33f404f98b91e87d`. All 47 peer frozen regular files, its three mathematical bodies/full fresh families and all 1,276 exact accepted file links were checked. The 99 current author artifacts were checked separately.

Prior roles are explicit: this reviewer previously independently reviewed that accepted local-ambient3 batch and authored the older CompactIsotopyImage/expanded-chart prerequisites. They are old accepted dependencies, not mathematical targets of this nonauthor review. Their mathematics and old library closures were not rebuilt or re-reviewed here. Their exact accepted physical sources/cache are reused read-only.

**60,681 tracked source/cache-family/compiler/config/control hashes** agree before and after all actual Lean runs. A final read-only check again verifies every tracked hash, all target bodies, all fresh families, all 47 accepted peer artifacts/1,276 links, and all 99 author artifacts. No drift occurred. All actual Lean invocations passed: prior-loader, three whole-source compiles, all-owned scan and exact-signature reader. Full commands and real logs are retained. Reader probes run on stdin and emit no audit object. There was no independent Lean failure or target fix.

Zero diagnostics refers to these freshly compiled sources and readers. No default Lake full build, old native closure rebuild, canonical promotion, root-acceptance write, publication or global theorem status change occurred.

## Evidence and limits

Combined independent verification: `verification.json`, SHA `545e0eab9c587b4f6e9f974b2b07165622904cfbde8b5f3046b08bb801804e7c`. Actual fresh3 gate: `evidence/verification.json`, SHA `70bdc602dfee46e970bf8de74372e16fe1d5216867fa67958bbbdc17193d8a11`. Source lock SHA `c16463bea5855811146afab6d55560599150311be327373d609728d0defc654e`. Final source-level checklist is `semantic-review.json`; final read-only recheck is `final-recheck.json`. Native all-owned declarations, actual loaders, complete family matching and exact terminal signatures are retained in `evidence/`.

`FINAL_REVIEW_FREEZE.json` binds every regular local review artifact except itself. Its digest is delivered with the handoff. The accepted scope is the genuine restriction and arbitrary-base LOCAL germ just described. It does not construct a whole parameter path/cube, finite-cover assembly, LashofC/B, S2, smoothing or completion of the original Poincare formalization. Root acceptance remains separate.
