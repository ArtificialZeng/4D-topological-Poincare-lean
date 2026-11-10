# LEAD-CX-REVIEW-H10 — independent pre-proof review, 2026-11-11

Final status: **pre-proof review complete; no refreeze required for these three intermediate statements.** No target proof was written. The original theorem remains incomplete.

| Frozen target | Verdict | Verification boundary |
|---|---|---|
| (a) `idealCompactAssemblyTarget` | **PASS** | Requested implication COMPILED; exact quantifier/conclusion comparison ARGUED from source |
| (c1) `idealAmbientRelationTarget` | **PASS_WITH_SCOPE** | Correct for the specified ideal α-minus model; full fibre equality/support ARGUED, small checks COMPILED |
| (c2) `idealAmbientLocalizationTarget` | **PASS_WITH_SCOPE** | Conditional localization statement is mathematically sound by the argument below; full result ARGUED, necessary checks COMPILED |
| Whole standard-handle endpoint, not frozen | **PASS_WITH_SCOPE** for the DESIGN-OPEN decision | Missing geometric definitions are a **BLOCKER** to calling any of these Theorem 8.1 |

`COMPILED` below means only a named lemma in this review's scratch passed the supplied runner. `ARGUED` means source inspection or a mathematical argument, without a scratch proof of that claim. **Scratch is not accepted project evidence.** No claim below promotes a proposition definition or an imported author receipt into a proof of a frozen target.

## Independence and integrity

The initial `shasum -a 256 -c TARGET_FREEZE.sha256` returned exit 0, all three entries OK. The source hashes are:

| Reviewed source | SHA-256 |
|---|---|
| `IdealCompactAssemblyTarget.lean` | `8f68c4b8d786a326d55cd506e570cec04d81f0e73ad46e849ffa0486a8b4696c` |
| `IdealAmbientRelationTarget.lean` | `7360ee19bdeedc5905e1989cfd527779db5ace8a8ced54afaeb9a6a642f358a6` |
| `IdealAmbientLocalizationTarget.lean` | `033fb046700312d8aaa61904306236a8554f22d4f7c0f6aedfee1310e23d0f41` |

The reviewed scope is `../lead_ideal_whole_model/`; file/line references to its sources below use that root. Background paths abbreviated `L/` mean `/Users/zeng/Lean4D-worktrees/claude/research/git_claude/`. Freedman line numbers refer to the exact supplied `freedman1982.txt`, not a reconstructed edition.

Preliminary independent view, recorded in this file **before reading the reviewed `PROOF_DAG.md`**:

- (a) PASS: the requested implication compiled; both original conclusions and their quantifiers survive.
- (c1) PASS_WITH_SCOPE: the generated relation is the correct ideal type-I/II relation. The finite-chain algebra matches the three quotient laws. Generator support, closed end faces, hair/disk/hole joining and the canonical quotient specification compiled as small sanity checks. The complete target is not proved in scratch.
- (c2) PASS_WITH_SCOPE: no counterexample to the stated conditional localization endpoint. A compact-core fibre comparison gives a closed relation supported on the core. One-point compactification supplies a safe route to a metric quotient; closedness with compact fibres gives properness. Compact relative approximation and gluing then handle arbitrary source majorants by their positive minimum on the core. These are arguments, not a compiled proof of the target.
- The DESIGN-OPEN whole-handle fallback is justified: the central cell, actual attaching collar and marked four-dimensional comparison have not been specified. Ambient has a circle factor and cannot itself be the standard open handle.

After that record I read the reviewed DAG and handoff. Its dependency separation agrees with the independent view. In particular, `PROOF_DAG.md:80–86` explicitly recognizes that the noncompact quotient needs new topology work. The following review does not endorse its line-count estimates.

## Findings by severity and concrete disposition

**BLOCKER to the full-handle theorem, intentional and correctly disclosed.** `SPEC.md:97–108`, especially 101–106; `source/IdealAmbientRelationTarget.lean:5–7`; `source/IdealAmbientLocalizationTarget.lean:23–25`. **ARGUED:** none of the frozen data defines the central product cell, a marked attaching collar, or the actual annular placement and completion inside a standard handle. Fix before freezing a whole-handle target: supply the literal pair, cell, annular map, overlaps, indexed design correspondence, and the completed quotient map as detailed below. Do not add their shrinkability or a desired quotient homeomorphism as success assumptions. This blocker does **not** invalidate the three stated intermediates.

**BLOCKER to actual adapter/§10 consumption, also disclosed.** `SPEC.md:69–80,93–95`; `source/IdealAmbientLocalizationTarget.lean:28–40`. **ARGUED:** the conclusion is about a path design on `Ambient`; it provides no comparison with the actual four-dimensional `CH/{gaps⁺}`, no β-side theorem, and no flat framed reembedding along the original gradient tracks. Concrete fix: prove the marked four-dimensional comparison after defining it, then complete the collar/cell and α/β argument, and finally supply the actual `flat_framed_return` contract. A root end-quotient comparison cannot replace these steps.

**MAJOR defects in the three frozen statements: none found.** **ARGUED:** no missing generator, hidden properness hypothesis, inappropriate global constant-error quantifier, or identification of Ambient with the handle was found. No statement change is requested.

**MINOR / proof-interface improvement, optional.** `source/IdealAmbientLocalizationTarget.lean:27,32,35–36`; `PROOF_DAG.md:80–84`. **ARGUED:** metric quotient existence and properness follow already from the supported closed relation and the existing quotient-existence suppliers; they do not require Step 3. The current implication is valid but weaker in those clauses. Concrete improvement during implementation: expose a separate topological quotient/properness lemma without Step 3, before the approximation lemma. Keep closedness, compact fibres, topology and metrizability as proved outputs; do not add them to the final target's premises. No refreeze is necessary.

## (a) Exact compact assembly comparison

**COMPILED:** `CompactImplication.lean`, theorem `assembly_implies_compact`, proves exactly

```lean
idealAssemblyTarget → idealCompactAssemblyTarget
```

Its proof specializes the supplied `idealStepThreeTarget` to the same `P, ρ, ε, κ, W, θ, π, α₂`, then passes the resulting chart family as the old `hstar`. It uses no theorem asserting either target holds.

**ARGUED, source comparison:** `source/IdealCompactAssemblyTarget.lean:21–32` matches `L/ideal_step_three/source/IdealAssemblyTarget.lean:45–57` after deleting only its line-52 local chart hypothesis, and adding the explicit Step 3 prefix. No quotient type/map, metric instance, disk-family/separation condition, closed relative set, stage index, avoidance condition, or conclusion was added/dropped. Both approximation of `α₃` and approximation of the composite remain. This is the requested corollary shape; it is not a discharge of Step 3 itself or a claim of equivalence with the old statement without that prefix.

## (c1) Generators, hairs, endpoint amalgamation and exact fibres

**ARGUED:** lines 19–28 choose the right relation for the *specified ideal model*. The first generator is precisely the non-diagonal part of the Step 1 fibre law (`L/ideal_step_one/source/IdealStepOneTarget.lean:49–51`): the points lie in one stage piece at every depth. It is not merely membership in the intersection of the unions of pieces. Finite disjoint nested stage pieces identify the intended Wh component; the existing Step 1 target explicitly states the component characterization. Reflexive closure supplies all singleton elements, including exterior points.

**ARGUED:** the next two generators crush each raw placed disk and each **closed** hole. They reproduce the two subsequent fibre laws (`L/ideal_step_two/source/IdealStepTwoTarget.lean:62–67`, `L/ideal_step_three/source/IdealHolesTarget.lean:48–52`). The closed interval in `closedHole` is essential: Wh classes at both gap endpoints are included. A hair meeting a disk joins that disk's class; its boundary longitude meets its own hole, so these and the hole join one class. A Wh class meeting an end face joins by the same closure. There must not be separate final elements for disk, hole and hair. No additional ad hoc hair generator is necessary.

**COMPILED:** `RelationSanity.lean` checks (i) the canonical `Quot` projection is an `IsAmbientMinusQuotient`, including the quotient topology and exactly `EqvGen` fibres; (ii) a Wh-hair → disk → hole chain is in the relation; (iii) both endpoint faces are in the closed hole; (iv) every individual generator has both endpoints in `coreU` under the frozen geometric hypotheses. `ConsumerChecks.lean` checks that two raw disk points and two raw hole points have equal composite images. These are symbolic necessary-condition checks, not a full proof of c1 or a numerical model search.

**ARGUED, no identifications missing:** let `f₁ = restrictPiece π coreK`, `F = α₃ ∘ α₂ ∘ f₁`. If two `F` values agree, the α₃ law gives either equal α₂ values or membership in one hole image. In the former case the α₂ law gives equality of π values or representatives in one disk; the π law resolves any remaining equality into equality or a Wh generator. In the latter case choose representatives of each hole-image membership in that same raw hole, then use the preceding α₂/π argument to connect each original point to its hole representative. The supporting disks and holes lie in `coreK`, so every representative is legitimate. This produces a finite prescribed chain.

**ARGUED, no extra identifications:** each Wh, disk and hole generator is constant under `F` by those same three laws; hence any finite equivalence chain stays in one fibre. A chain connecting core points cannot leave the core through a nontrivial edge: every generator endpoint is in `coreU ⊆ coreK`; an exterior reflexivity step stays put. For the full support conclusion, a chain beginning outside `coreU` has no generator edge at all and remains a singleton. Thus EqvGen introduces neither exterior collisions nor a new identification absent from `F`.

**ARGUED:** no intended answer is hidden in the target's inputs. The exact quotient laws are appropriate specifications of the three supplied stages, not assumptions of the *composite* relation comparison. The latter and support are conclusions at lines 59,64–65. Closedness/properness/shrinkability of the raw generated relation are not assumed. Disk separation and Step 3 are unnecessary for this algebra. The existential availability of the three maps is a separate established supplier issue, not proved by c1's universal clause. The existing disk/hole disjointness and saturation results explain geometrically why distinct type-II indices do not accidentally coalesce; the finite-chain argument establishes the exact comparison once the three maps are supplied.

## (c2) Noncompact topology, fixed exterior, properness and majorants

**ARGUED — truth of the conditional statement:** the following construction supplies a sound route from the existing compact results. It is a review argument only; none of c2 is proved in scratch.

1. Choose a metric Step 1 quotient and the metric disk and hole quotients using the existing suppliers. The continuous core composite `F : coreK → Y₀` is onto a compact metric space: the domain is compact and all three maps on the core are continuous surjections. By c1 its kernel is `R` restricted to the core. That kernel is closed, and is compact as a subset of `coreK × coreK`.
2. In `Ambient × Ambient`, the full relation is `Δ ∪ R_K`, where `R_K` is this compact embedded core relation. This is closed. More strongly, for any closed `C ⊆ Ambient`, its saturation is
   `C ∪ pr₂ (R_K ∩ ((C ∩ coreK) × coreK))`,
   a union of a closed set and a compact set. With the **quotient topology**, this proves the canonical projection is closed. Every fibre is compact: either it is a singleton outside the core or a closed subset of the compact core. This is the extra information that a closed relation alone would not give on an arbitrary noncompact space.
3. For an explicit metrization route, take the one-point compactification of `Ambient`. It is compact metrizable because `Ambient = S¹ × ℝ³` is locally compact and second countable. Extend `R` by making infinity a singleton. Its graph is again the diagonal union the same compact `R_K`, hence closed. Apply the compact metric quotient theorem there, and remove the image of infinity. The remaining open subspace is a metric realization of the original quotient: its preimage is the original open saturated `Ambient`. The quotient universal property also identifies it homeomorphically with the canonical topological `Quot`. This avoids applying a compact-source theorem directly to Ambient. This route has not been implemented here; the DAG's alternative supported-neighborhood metrization route is also reasonable.
4. For **every** metric realization in line 35, its genuine quotient topology and exact fibres give the canonical quotient homeomorphism. Alternatively the saturation argument proves its map closed directly. A continuous closed map with compact fibres is proper. Thus properness is a conclusion, with no circular use of `IsProperMap` to justify the closedness needed for localization. Local compactness and a compatible metric on the canonical quotient also follow from the construction; no target metric is silently inherited from an arbitrary set quotient.
5. Compare `F` with `q|coreK` by the compact quotient universal property. They have exactly the same fibres and compact Hausdorff ranges, so their ranges are canonically homeomorphic. Transfer the compact assembly approximation through this homeomorphism. For a given closed `A`, use the closed relative subset
   `(A ∩ coreK) ∪ (coreK \ coreU)`
   of the core. It misses the same stage `m`, all disks and all holes, since these sets lie inside `coreU`. The compact conclusion fixes this entire relative set, including the frontier needed for gluing.
6. Extend each core approximant by `q` off `coreK`, using the closed supported quotient and `glue_homeomorph`. It agrees with `q` both on `A` and on **all** of `coreUᶜ`, including points of `coreK \ coreU`. The equation in lines 33–34 is correctly typed: agreement with the projection, not equality of points in different spaces. It asserts a fixed identification in quotient coordinates, not an unprovided common ambient identity.
7. Given any positive continuous source majorant `η`, choose `δ > 0` with `δ ≤ η` on `coreK`; a compact uniform approximation with strict error `< δ` suffices there, and the error is zero elsewhere. When transporting between the two compact quotient metrics, first choose an input tolerance by uniform continuity of the comparison homeomorphism. No uniform lower bound on η on all of Ambient is needed. Taking `A = ∅` and a constant majorant gives a homeomorphism for any metric realization; compose with the canonical quotient identification for the separate canonical clause.

**COMPILED:** `ConsumerChecks.majorant_has_core_bound` verifies exactly the positive compact-core bound used in step 7. `RelationSanity.majorant_implies_uniform` verifies the majorant definition includes every constant-error relative test. `fixed_exterior_injective` verifies the elementary necessary injectivity condition on the proposed fixed exterior. These checks do not establish the gluing or quotient-metrization construction.

**ARGUED — no escaping elements:** no nontrivial element can involve heights outside `[-1,2]` or complex norm beyond `3`, nor even points of `coreK \ coreU`. The Wh generator is already in stage 0, the holes in their padded pieces, and the disks satisfy the existing strict core bound. EqvGen cannot create a new nontrivial edge out of singleton exterior points. This does not assert that *all* elements lie in the core: exterior singleton elements remain part of the decomposition. The padding must remain in this support argument; replacing the model by heights `(0,1)` without an additional comparison would be unjustified.

## The whole-handle fallback and the paper's cell/collar

**ARGUED from the supplied primary text:** in the §5 setup, lines 1873–1877, both factor disks are given boundary collars with radial coordinate in `[0,1]`; `D'` denotes the smaller disk left after deleting that collar. In §6, lines 2022–2072, the source is the standard open **pair** `H = (D² × int D², ∂D² × int D²)`. The holes include the central product `D' × D'`; the other holes are thickened diagonal torus blocks. The disks are added to those other holes to kill their circle fundamental groups, and α is a map of pairs into `CH/{gaps⁺}`, already a homeomorphism near the attaching region.

**ARGUED:** §8, lines 2859–2872, describes type I as the Wh continua not absorbed into the type-II pieces; type II combines a diagonal `S¹ × D² × I` block, its flat spanning disk, and Wh hairs. The preceding endpoint sentence explicitly amalgamates Wh continua at the two end faces. Lines 2884–2896 identify the exceptional **smooth 4-cell with corners `D' × D'` in the source handle**, not a torus-shaped core and not a new disk/hole in the three annular stages. The OCR's apparent `CH` at line 2885 must not relocate a point inverse into the target.

**ARGUED:** the collar added in the preliminary reduction is `(D² \ D') × int D²`, the collar of the *attaching region in the first disk factor*. It is distinct from the annular radial coordinate of the second factor used to study α-minus, and distinct from the technical collar `coreK \ coreU`. On the complement of the central product cell, annular approximation is combined with this pre-existing attaching collar. Extending by sending that cell to its quotient point leaves a map with one cellular nondegenerate fibre; shrinking that fibre completes the reduction. This is not a direct homeomorphic extension of a collapsed 4-cell. Theorem 8.1 at lines 3080–3091 concerns the resulting specified map α, with relative control discussed immediately afterward. The garbled primes/bars do not specify numerical chart radii.

**ARGUED — definitions still needed to state the ideal full theorem faithfully:**

- A literal standard open handle **pair**, a marked attaching-region chart and a specified neighborhood/collar to be fixed by agreement with α.
- A literal compact product cell, its flat/cornered neighborhood, its disjointness from the annular nontrivial fibres, and its actual position in that handle.
- An annular placement of the indexed ideal stages, disks and closed holes, with explicit first-disk spatial frame and second-factor radial reparametrization, padding/endpoint conventions, and agreement on the collar overlap. It must specify where all remaining fibres are singletons.
- The full equivalence relation and its quotient map, including exactly the central cell, and the matching/gluing data for completing α-minus across it and the collar. Only then can the existing single-flat-cell/localization tools be applied.
- For the actual paper's codomain rather than a new abstract ideal quotient: the embedded design and disks in the same Casson handle, its `gaps⁺`, and the marked identification of this quotient with `CH/{gaps⁺}`. The β argument remains separate.

**ARGUED:** leaving this DESIGN-OPEN is correct. Ambient has a circle retract, whereas the standard open handle is contractible and retains an attaching boundary. Neither Ambient nor its artificial compact core can simply be renamed the handle or the exceptional cell. An abstract theorem can be stated after choosing the missing literal geometry, but existence of the desired quotient homeomorphism must remain a conclusion.

## Vacuity, strength and consumers

**COMPILED:** `ConsumerChecks.common_geometric_inputs_inhabited` supplies `uniformDesign 1 false 1`, proves the design and no-empty-path conditions and nonemptiness at every index, chooses tolerance half the gap width, and supplies one separated disk family from the existing producer. Thus the common geometric premises have nontrivial instances; the universal quantifiers are not testing only an empty design. This check does not produce Step 3.

**ARGUED:** (a) and (c2) are still implications from the global, currently unproved Step 3 proposition. They cannot yield unconditional near-homeomorphisms until that hypothesis is supplied. They may logically hold vacuously if Step 3 is false; the prefix is explicit and is not hidden behind a record field. c1 has no such prefix. Its universal map comparison alone could be vacuous without maps, but the existing Step 1, disk-quotient and hole-quotient existence results supply those maps for admissible data. c1 also has the independent support conclusion. c2 additionally asserts metric realization existence, preventing its final universal metric-realization clause from being the only endpoint. An empty path design is allowed and gives the singleton decomposition; allowance of that benign special case does not weaken the assertions for inhabited designs.

**ARGUED:** (a) gives two compact **specified-map** relative approximation results, but neither Ambient localization nor handle completion. c1 identifies the exact raw decomposition and support, but supplies no shrinkability. c2 gives the strong source-majorant approximation for each genuine metric quotient, with properness and a canonical exterior-fixed homeomorphism, still only for α-minus. Properness plus local compactness makes the source/target majorant formulations agree as in Freedman's §7, lines 2354–2379. A bare homeomorphism of quotient spaces would lose this specified-map content.

**ARGUED, direct consumer inspection:** the adapter's `IdealTreeAdapterTarget.lean:26–36,41–64,71–78` uses outermost-first `vertexPath`, `treeDesign T e = range (vertexPath T (e.length+1))`, three-dimensional parameters and root boundary tubes. Its `IdealDecompositionAdapterTarget.lean:21–39` compares **end relations**, not the four-dimensional α fibres. These results need heightwise same-piece correspondence, cofinal padded endpoint indexing, disks/holes and actual attaching markings before they can transport c1/c2. Repeating one LevelTree at every Cantor cell is not yet an arbitrary branch-dependent `S(Q)` identification. None of the frozen targets supplies this missing bridge or derives end-map shrinkability from an abstract end-quotient homeomorphism.

**ARGUED, direct consumer inspection:** `/Users/zeng/Lean4D-worktrees/codex-4/research/git_codex/lead_section10_skeleton/source/Section10SkeletonTarget.lean:34–38` requires `Threaded T` and `D.flat_framed_return E B T h`. `Section10Geometry.lean:211–217,283–287` requires handles through the actual chosen towers and flat framed root coordinates with relative collars, returned to the original levels along the **same** nonsingular gradient tracks, plus the raw/corrected Casson comparison and the actual uses of Theorems 5.1/1.1. An Ambient quotient homeomorphism gives none of those embeddings, framings, track identifications or returns. Even completed ideal α shrinkability is only an input to the larger actual standardness/reembedding argument; it does not close §10 or the original theorem.

## Scratch ledger and reproducibility

All three commands ran from `/Users/zeng/Lean4D-worktrees/codex-2/research/git_codex/lead_review_whole_model`:

```text
python3 dev/probe/run.py dev/probe/CompactImplication.lean CompactImplication.olean
python3 dev/probe/run.py dev/probe/RelationSanity.lean RelationSanity.olean
python3 dev/probe/run.py dev/probe/ConsumerChecks.lean ConsumerChecks.olean
```

Runner: supplied `dev/probe/run.py`, unchanged, SHA-256 `2fdf4e6e9dfb2c70b53b3617fc23a5fff80ab1acaaeb85ef308786d706a488c5`. Pinned compiler from the supplied environment: `toolchains/lean-4.35.0-darwin_aarch64/bin/lean`; flags `-DautoImplicit=false -DmaxHeartbeats=8000000`. All output objects went to `dev/probe/objs/`; the runner archived the exact input and log under `dev/probe/runs/`. No dependency rebuild, install or environment edit occurred.

| Scratch source | SHA-256 | Run | Exit | Seconds / peak RSS KiB |
|---|---|---|---:|---|
| `dev/probe/CompactImplication.lean` | `60d0df89ed9b5d91960cc7e8cb51f0bedb22d45c0919f8841ba0eee6b3a23c06` | `001-CompactImplication` | 0 | 47 / 3797712 |
| `dev/probe/RelationSanity.lean` | `ba0788824fd06fe0f736d2a104ed89d804c32be03f467a232092003ce2563dbc` | `002-RelationSanity` | 0 | 38 / 3836544 |
| `dev/probe/ConsumerChecks.lean` | `f507c0fd21a0b271e2576ce8956b25d1c10a6b4c0ae002e3aeec201d46c67be8` | `003-ConsumerChecks` | 0 | 39 / 3845456 |

All eleven named scratch lemmas printed only `propext`, `Classical.choice`, `Quot.sound` as transitive axioms. There were **zero failed Lean runs**, zero watchdog kills, and no admitted statements. The implication requested in (a) is the only target-to-target theorem; no `*_holds` producer for a frozen target was written.

Log SHA-256:

- `001-CompactImplication/log.txt`: `fa7c98067e2c886490a63852b7baf3a5c1b1a8c939f07c57af7a395403d64d98`
- `002-RelationSanity/log.txt`: `70ad3116ab0926ccf5e0a2785ea174fb66f3dc056ad3fdb6b14d88dfb7109e05`
- `003-ConsumerChecks/log.txt`: `b5cc0610a917ef59bed2f264bcd90a7d0d95efd5bea2600862af8f5fc1e4e1fe`

Only this report and new scratch inputs/runner outputs inside the authorized review directory were written. Reviewed sources, reference sources and other scopes remained read-only. No Git mutation, sub-agent, session control or message to another person occurred.

End-of-review `shasum -a 256 -c TARGET_FREEZE.sha256`: **exit 0; all three sources OK**, matching the initial check and the hashes above. Each scratch source also matches its runner-archived input byte for byte. The reviewed `SPEC.md` hash is `17fa578f02ce89e829a04a2864ca29dc5df7866374c8eac0a50c2872e8c1ef11`; `PROOF_DAG.md` is `e0ef064a8e3fc0b04cbffca0beb57ddf8ad3c8d529b766d4dd09f36d8a8ae662`; the freeze manifest is `a2ae890aa1b4074d526bd01182e50a206730daa9bcf8a8a68f4ac3b038b31521`.
