# Independent bounded semantic audit: actual global critical open-union gluing

Review date: 2026-10-20. Reviewer: Codex nonauthor of the four milestone mathematical modules. This is an independent semantic review of those modules and their exact direct suppliers; it is not a fresh independent reconstruction of the entire dependency chain. The reviewer authored some earlier local-complement/protected-inverse dependencies, which are treated here as pinned compiled inputs and inspected only as necessary. No mathematical source, author evidence, Git/index, task state, or reference object was edited; no Lean compilation was run. Only this new report was written.

**PASS** for the stated actual open-union Homeomorph, all four branch evaluations, actual inverse/continuity and exact exterior/local/overlap correspondence, both physical-end-set equivalences, and the original `M/h/p` selected-realization consumer.

**MISSING, correctly unclaimed:** identification of the whole source/target unions with the literal levels minus the corresponding original closed tube images. Whole-union canonical smoothness is also unproved here. These missing statements do not invalidate the proved open-union result.

**BLOCKED:** none for this bounded audit. No semantic defect found in the reviewed claim. **The original Poincare theorem remains incomplete.**

## Frozen provenance and independent integrity checks

Root-bound full forty-character milestone commits:

* Mathematical source: `8b67ea93cddbbda22b455c455b341f227a45220c`.
* Exact final logs/evidence: `b7e5a32c04210771389c28df54bc03d3ee86a1f9`.

The commits were supplied by root; the reviewer performed no Git operation. Current source SHA256, receipt SHA256, actual log SHA256, recorded source-before/source-after equality, environment hash and recorded own-object SHA256 were independently read and checked against `READY_FOR_COMMIT.json`. Every checked equality matched. The frozen manifest SHA256 is `66ac60c828e32bc50f3e92aaad795e03c0b3e5d2f85b6f37f0ef97a3e8fa6e2d`; author REPORT SHA256 is `d6a3e3e4723626f78a168c55272bd8abae0368f5e00ccb24a4f517e7207341c2`.

| Current frozen source | SHA256 | Final successful receipt |
| --- | --- | --- |
| `SurgeryOpenRegions.lean` | `51f6342ff4d3fd94b7d03fd5870e4185b7065c85b1b2a8e97f776c25ac11c9a5` | `build/SurgeryOpenRegions-007.json` |
| `SurgeryUnionHomeomorph.lean` | `715b6e23ed3a5f0c3418c1043ab2c44053c47fd9831b762a7b822a9df53d6227` | `build/SurgeryUnionHomeomorph-005.json` |
| `JointSurgeryUnionHomeomorph.lean` | `e0296e63a33d9970b5161049d920f19c57500e229f0744c3693f6c053f508d9e` | `build/JointSurgeryUnionHomeomorph-009.json` |
| `OriginalSelectedSurgeryUnion.lean` | `d869fa6c0753cc67cea9561bbf4d3358bee24ebff58ff71d58a60fa13ed9a2c9` | `build/OriginalSelectedSurgeryUnion-003.json` |
| `Audit.lean` | `7c3cb726565c7b3e1e974030828a8277227c12bcdd3aa01a0915c0532d97b6ac` | `build/Audit-002.json` |

All five final receipts have exit0 and source_stable=true. The four math logs are actually empty; Audit-002.log is 44,030 bytes and hashes to `d4113ade16bfee1746389439d1de974d9c75fcb760de17b961091c122610927b`. The environment hashes to `04bdbab746af90facbc6befa13febbf01cd04e5f18839a0783447cc966424463`. The recorded executable is official Lean4.35.0, release commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`.

The audit source enumerates constants by ALL four owning module IDs, memoizes moduleNames, includes private/generated declarations, checks transitive axioms against exactly `propext`, `Classical.choice`, `Quot.sound`, and rejects owned axioms, unsafe/partial and implementedBy. Its actual log reports 44+47+25+1=**117** and standard-three closures of both headline declarations. This review accepts that existing source-bound kernel/audit evidence; it does not describe a new compile as having occurred.

Direct root-bound prerequisite full SHAs retained in the author manifest: outer collar `79e72852e1e498dbe5d5ef25e8a98a1ff13ea335`; selected canonical producer `e2225da72c370f4e23dc57af8d4fa1f51a583d47`; canonical smooth exterior `eef31876c8204c39204d396caccd78f85bd39253`; actual protected inverse `5c25a7650665dcf9d8843dd4e5e979a74ca405d4`; SAME-chart local complement `90dd70f66a796989c05ac6e8ce291b9befe79d04`. All eight selected direct-source hashes in the manifest were checked and matched current files.

## 1. PASS: exact literal domains and asymmetric energies

For the SAME actual index-two `Dq`, let `h=handleHeight Dq`, `ell=c-h`, `upper=c+h/2`, `rb=barrierRadius Dq rho`, `outer=outerShellRadius Dq rho`, `L=chartComplementRadius Dq`, and `r(x)=morseNorm 5 (Dq.chi.symm x)`.

The reviewed definitions are in [SurgeryOpenRegions.lean](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/SurgeryOpenRegions.lean:28). They are actual subsets of the ORIGINAL attaching/belt levels:

| Region | Literal condition |
| --- | --- |
| incoming exterior | ambient original point is outside SAME **closed** chart ball of radius rb |
| outgoing exterior | the SAME closed-ball complement in the original belt level |
| incoming local | actual chart target; `(rho/2)^2 < ||posPart||^2`; `r(x)^2<L^2`; `r(x)<outer` |
| outgoing local | actual chart target; `(rho/2)^2+h/2 < ||negPart||^2`; `r(x)^2<L^2`; `r(x)<outer` |
| incoming/outgoing union | the literal corresponding exterior OR local condition |

The strict cutoff is `rho/2`, not `rho/sqrt(2)` or rho. The outgoing normal threshold is genuinely transformed by `+h/2`; there is no false equal incoming/outgoing normal cutoff. `incomingLocal_eq`/`outgoingLocal_eq` use the preexisting actual normal-form region identities. Those imported identities and `actualMorseComplement_normal_cutoff` were read directly and preserve the original asymmetric levels. The `handleHeight=handleRadius^2` rewrite identifies the upper subtype without changing its ambient point or topology.

All four component sets and both unions are proved relatively open. `incoming_overlap_eq` and `outgoing_overlap_eq` identify the intersections with the SAME actual open collar `rb<r(x)<outer`. The outgoing overlap proof derives its negative cutoff from the upper normal form, total norm identity and rb²=2h+rho². It does not simply copy an incoming threshold. Direct `OuterCollarGeometry` constructs an incoming collar point (total norm²=2h+5rho²/4) and the existing local map supplies an outgoing collar point. Thus overlap existence is not an added nonempty premise or a deliberately empty cover.

## 2. PASS: actual branch maps and ALL inverse cases

`localComplementHomeomorph` restricts the actual SAME-chart `actualMorseComplementHomeomorph Dq (rho/2)` by the strict outer radius. Its inverse is that map's actual inverse; norm preservation in both directions proves range containment. Its continuity is inherited through literal subtype maps. The exact `localComplement_exterior_iff` is deduced from norm preservation and the actual inverse-chart closed-ball criterion.

[exteriorComplementHomeomorph](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/SurgeryUnionHomeomorph.lean:34) reassociates only literal subtype conditions around the already-proved protected endpoint Homeomorph. It evaluates exactly `Phi.flow x (upper-ell)` and its inverse exactly `Phi.flow y (-(upper-ell))`. `exteriorComplementHomeomorph_eq_canonical_val` is reflexive equality of ambient values with the existing canonical exterior map, not an arbitrary replacement transport or a changed smooth structure.

The piecewise test is exterior membership in the original source/target. For forward then backward:

* Exterior source: its actual exterior image is exterior, so both tests select the exterior maps and their existing inverse law proves equality.
* Nonexterior source: union membership forces local membership; `localComplement_exterior_iff` forces its local image nonexterior; both tests select local maps and their existing inverse law proves equality.

Backward then forward has BOTH symmetric cases, including the nonexterior target case where the same iff is applied to the actual local inverse. [surgeryBackward_forward and surgeryForward_backward](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/SurgeryUnionHomeomorph.lean:104) prove these laws; they are not constructor inputs or assumed transport identities. This gives a genuine bijection independently of the later continuity proof.

## 3. PASS: true overlap compatibility and both global continuities

[joint_branches_agree](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/JointSurgeryUnionHomeomorph.lean:34) first identifies the WHOLE actual source intersection with the existing open collar, then invokes `joint_endpoint_eq_local_complement_on_outer_collar` on the SAME `J,q,Dq,rho,F,Phi`. The direct supplier was read: its `JointFamily` provides native chart-shell interior, its controlled local model track lies in the actual matching annulus/safe slab, and native closed-interval ODE uniqueness identifies it with the actual complete flow for the literal duration 3h/2. The branch-equality conclusion is not a final input.

Inverse overlap compatibility is separately DERIVED. The actual local inverse of a target overlap point is exterior by norm/exterior iff; forward compatibility maps it to the given target point; the actual exterior inverse law then proves inverse compatibility. No target overlap agreement or two-sided radial-neighborhood equality is assumed.

Both continuity proofs use the TWO actual relatively open preimages on the union subtype, with their union equal to univ by the subtype's original union membership. Forward restrictions are actual exterior/local continuous maps; the local branch equality holds on EVERY local point, including overlap points selected by the exterior test. `ContinuousOn.union_of_isOpen` gives whole-source continuity. The inverse proof repeats this on genuine outgoing opens using the derived inverse agreement, then factors through the original level and union subtypes. This is valid open-cover gluing, not a claim that a discontinuous piecewise formula is automatically continuous, nor an unstated frontier condition.

The boundary rb itself is in the local cover when present, and its nearby exterior collar is in both covers. The proof needs compatibility on that open overlap, not equality of the original field below rb or an unproved two-sided matching neighborhood.

[jointSurgeryUnionHomeomorph](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/JointSurgeryUnionHomeomorph.lean:163) has the two actual maps, the two proved inverse laws, and these two proved continuity laws. All four evaluation theorems cover the entire respective exterior/local regions, not only their exclusive pieces. Exact exterior and local iff results hold; the reverse local direction uses the actual inverse/local equality and inverse identity. Their conjunction gives exact overlap iff, preventing extra unmatched pieces of the global branch from entering the opposite local overlap.

## 4. PASS: BOTH original physical end sets, with correct strength

[jointSurgeryUnionHomeomorph_ends](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/JointSurgeryUnionHomeomorph.lean:228) proves bottom-set iff AND top-set iff for EVERY source union point. On an exterior point this is exactly `Phi.ends` for the actual flow/time. On a local-only point, source and target both lie in the SAME closed rb ball by exterior iff. The original-J theorem `joint_closedChartBall_disjoint_ends` is reused; its proof derives native interior from actual chart target containment and the literal physical-boundary/end identity. Both sides of each end-membership equivalence are then false.

The inverse end theorem follows from the forward iff and the actual Homeomorph inverse law, giving BOTH original end-set equivalences for every target union point. It does not assert pointwise end fixation, a map on the entire physical ends outside these domains, or relative boundary data stronger than the proven set iff.

## 5. PASS: original M/h/p supplier, SAME explicit selected realization

[exists_original_selected_surgery_union_homeomorph](/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_critical_surgery_complement/OriginalSelectedSurgeryUnion.lean:30) has only the original topological charted T2 four-manifold `M`, its homotopy equivalence `h : M ≃ₕ Sphere4`, and `p:M` as mathematical input. It obtains punctured smooth charts/Morse data from the existing original decomposition, then obtains a named actual boundary-separated `Rsep`. Its critical-value injectivity and critical-value physical-end separation are OUTPUTS, not extra final premises.

The conclusion explicitly sets `R := refinedOriginalRealization Rsep`, and all stage charts/families thereafter belong to that SAME R. I read `ActualRefinedOriginalRealization`: it retains the original function, data, physical ends, levels/buffers and exhaustion of Rsep, rebuilds actual inputs with `refinedJointFamily`, and reconstructs the dependent source realization. It does not identify an opaque existential realization with a convenient representation. The proof makes only this one selected refinement.

At a stage q, `selected_indexTwo_endpoint_regularities Rsep.data (Rsep.inputs.family n)` outputs the literal lower/upper RegularAt statements for the selected refined chart. `exists_refined_joint_safe_slab_field_and_flow` is called on those SAME pre-refinement Rsep data/family and outputs the field/flow for EXACTLY the refined chart in R. Its direct source derives the native singleton from the selected gap plus actual critical-value injectivity and derives whole physical windows from actual boundary separation. No hOnly/window/field/flow/endpoint-regularity/seam certificate is a new M/h/p input.

The gluing then consumes `R.data` and `R.inputs.family n`, not another refinement. It outputs F, Phi and the actual union H with four branch formulas and both forward/inverse end-set iff conclusions. Smooth stage frames/collars and original smooth buffer transports are retained. Original here means this explicitly generated Rsep and its one refinement; no old R0 chart is silently transferred to a perturbed function. There is no asserted regular band through q, shifted endpoint height, or arbitrary pullback atlas. Canonical exterior equality is inherited on the SAME physical points; the entire union is only claimed topologically homeomorphic.

Additional direct-source SHA256 readings pin this supplier review: `OuterCollarTrackAgreement.lean` = `f73e8af96337d069a5dd316af37631a5b886b587bda84958b8997f043cc59593`; `SelectedCriticalSlabFields.lean` = `799899b9f3c02ea8f026ff692c9bdfc2b85be0a050a22437c264f94743df5766`; `ActualJointFamilyRefinement.lean` = `3198377d0e27ed25eee692540d005f8a685c8c24ad0e0fb3af996408041ea0e6`; `ActualRefinedOriginalRealization.lean` = `bd7ce73dfdec2eafbe2a04b4aeb073a3886b28bdd71ff32521fddfe404719263`.

## Missing strengthened claims and exact scope of acceptance

The accepted milestone is the Homeomorph of the literal two OPEN UNIONS defined above, including original-data production and end-set compatibility. I found no desired Homeomorph/gluing/branch-compatibility/inverse conclusion smuggled into the final input telescope.

The following remain MISSING and must not be reported as proved:

1. The whole incoming union equals the literal original incoming level minus the original CLOSED attaching-tube image at normal cutoff rho/2.
2. The whole outgoing union equals the literal outgoing level minus the correct original CLOSED belt-tube image with squared normal cutoff `(rho/2)^2+h/2`. Equal normal source/target cutoffs would be false; the needed exact image/radius supplier has not been proved here.
3. Canonical smoothness of the WHOLE glued union, full handle-attachment compatibility and corner-rounding/cancellation data.
4. A global embedded/framed Whitney disk/move, Casson/DET, a proper product, or the original Poincare theorem.

The author REPORT and READY manifest explicitly retain these limitations. Their use of “critical-surgery complement” must continue to be qualified by these EXACT open-union domains until the literal closed-tube image identities are proved. No unsupported literal closed-tube-complement claim occurs in the reviewed Lean terminal. **PASS applies only to that precise milestone; original_theorem_complete=false.**
