# SUB25_PARTIAL_THEOREMS_PROVED — GPT33 SAME-D / WHITNEY-COLLISION SPRINT

**Final sprint checkpoint:** the original A4 intersection is between `F'` discs, not between Whitney cores. It cannot instantiate `cdxUltra25_positiveJoint_stage1_collision_forces_parallel`. The current checkpoint constructs native framed-kink geometry and exact band preparation on the actual prepared input; full Sub2.5, exact positive-parallel separator, same-D positive Stage-2 witness, and a global obstruction are not asserted. The native Whitney replacement itself is now compiled and has an actual equal-core pair. No gate count is changed.

## New compiled targets (GPT33)

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69A_WhitneyBandCap4D`

Exit 0; zero target warnings. Source SHA-256 `7fd7083416d06bd90afbc371fc7037b018493f4c497f61679d1f7c2dadc9cfb6`.

```text
'Poincare4DModern.Core.cdxUltra25_whitney_band_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

For every actual prepared Whitney disc and arbitrary prescribed `bandStart k < a < 1/2`, the construction thins only in the central band to a literal SmoothCap4D, leaving the whole core map unchanged and keeping the framing within its original image. The entire new framing is identical above `a`. This is not yet an inserted kink.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70A_NativeSingleKink4D`

Exit 0; zero admission warnings; source SHA-256 `512fe80ca8cc3a30c6c311061c691c2ac5bb9c2574d842920874a960863e8486`. Pure Euclidean extraction of the local vendored A8 signed kink model, avoiding the unregistered OAI/OAIBridge tower dependencies. The exact double-point classification, smooth full framing, regular derivative on the core, outer normal twist, and derivative formulas all compile. This is a native model, not a new actual upstream collision until transported into the prepared Whitney data.

```text
'CdxUltra25NativeKink.kinkCore_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.kinkFramed_fderiv_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.kinkFramed_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.contDiff_kinkFramed' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.fderiv_kinkCore_I_neg_I' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69C_WhitneyKinkStage3Repack4D`

Exit 0; zero target warnings; source SHA-256 `79bd074fc0d8b32d1ba84926458e2612182d20b18593efa2139a0936d0d54d65`.

```text
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.stage3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.piece' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.prepared' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25WhitneyReplacement.core_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The new replacement certificate repacks Stage3CleanDualOutput, the prepared piece, and the FULL v5 prepared witness, with old F'/G', transverse tori, caps and Clifford geometry retained. It transports the lift and ExtraFull proofs and exposes the genuine replacement Whitney collision as a literal collision in the new prepared witness. The certificate must still be inhabited by geometric construction.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70B_NativeMultiKink4D`

Exit 0 (52s); zero admission warnings; source SHA-256 `8bf4bd4b7e20419b22f2c3d2cfbb2376f8733f2056f8be132de2f639c052afe9`. Native multi-kink model with exact distinct-double-point classification and smooth full-frame regularity. Its balanced signs `![true,false]` give the literal identity framing for radius at least 7/8, not merely the same zero-section. This removes the former package-registration blocker for the model.

```text
'CdxUltra25NativeKink.multiKinkFramed_fderiv_bijective' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.multiKinkCore_eq_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.fderiv_multiKinkCore_DP' depends on axioms: [propext, Classical.choice, Quot.sound]
'CdxUltra25NativeKink.balancedMultiKinkFramed_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Target warnings are the benign Mathlib module-import notices for `Mathlib.Analysis.Complex.Circle` and `Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv`.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_70C_NativeCapKink4D`

Exit 0 (306s); zero admission or target warning entries; source SHA-256 `a0165adb8e6cf881975b0381eab9300990239352689fb7fb2274cf55f4d13be1`.

```text
'Poincare4DModern.Core.cdxUltra25_exists_cap_insert_balanced_2kink_4d' depends on axioms: [propext, Classical.choice, Quot.sound]
```

This is the complete native relative framed balanced-kink insertion engine. It preserves the literal cap boundary and the entire framing outside the localized support, stays inside the old full/open framing, avoids the supplied closed obstacle on new core points, preserves old self-intersection sign sum and transversality/finiteness/no triple, and supplies a pair of distinct equal-core parameters. The former unavailable OAI package dependency is no longer needed. A benign Lean info message about an internal linarith normalization attempt did not prevent the proof from checking.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69B_WhitneyKinkLocalization4D`

Exit 0 (9.1s as a dependency of the slot-limited single-target 71A build); no target admission warnings; source SHA-256 `c68f87ef23861152079d32a11e7fb645713db4f7f551dd03821f7c32c76fed12`.

```text
'Poincare4DModern.Core.cdxUltra25_whitneyKinkProtected_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_whitney_kink_protected_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Actual source point above the old band, below 1/2, with a regular positive-width closed 4-ball in the Whitney framing. Its full image avoids all foreign Whitney cores, all full outer collars, all transverse carriers and puncture frames, the old high-band framing, and a far-core source-distance guard. The quantitative guard confines any relative kink below the new band and above the original protected inner band.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_71A_ActualWhitneyKinkRepack4D`

Exit 0 (12s), zero target warnings; source SHA-256 `725532643e6b8e9ba164b6ab07dfc3eee7658de75b7875802b2d62b81d818ba5`.

```text
'Poincare4DModern.Core.cdxUltra25_exists_actual_whitney_kink_replacement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

The actual Whitney edit is now constructed, rather than assumed: given any actual prepared Qv, ExtraFull and label k, it produces a complete protected replacement R and distinct u,v in ClosedD2 with `(R.W k).core u = (R.W k).core v`. The support lies strictly between the old band and a new high-band cutoff below 1/2. It preserves all foreign core-pair hits and their germs, all protected collar and transverse-core contacts, and the private dual pole, and retains all necessary finite/generic/regularity and clearance proofs. Applying 69C converts this exact equation to a **Whitney-core self-intersection of the full legal prepared witness**. This resolves the input-type gap identified in GPT33, not the exact Sub2.4 separator or same-D Stage-2 child-cap joint witness.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_69D_AActualKinkPuncture4D`

Exit 0 (13s), zero target warnings; source SHA-256 `28195b7344e443e657c848ccdeb9ddc8f05c0441757b44d6bfcbc52e802459d6`.

```text
'Poincare4DModern.Core.cdxUltra25_insert_actual_A_self_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_insert_select_actual_caseA_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_actual_parallel_nonempty_selected_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

On an **actual exact sep and actual parallel index**, the construction inserts a genuine self-hit in the selected generic cap, while preserving all other caps literally, all cross-cap hit pairs exactly (and their derivative germs), all full prescribed open/core obstacles, genericity, no triple, local finiteness and an exact outer collar. This is possible even if the input generic cores have no hits. It derives a real `p : S2BPuncIdx Sel` from the constructed self-intersection. On an A branch and a chosen B-embedded G, the operation preserves all B cores and derives all-Case-A selection using the compiled preference equivalence. The latter B-embedded premise is not asserted for the concrete A4 separator. This insertion is for a genuine positive-genus test instance, NOT an attempt to perturb away B–B intersections.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_71B_ActualParallelUpstream4D`

Exit 0 (15s), zero target warnings; source SHA-256 `43d8d56a606abe4539c6b9eb05634756197df57c5642cdabc591a91e12642b45`.

```text
'Poincare4DModern.Core.cdxUltra25_actual_parallel_exact_sep_or_guard_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**Unconditional actual legal A4 upstream with a genuine parallel-torus branch.** Reuses the existing actual prepared A4 witness, applies 71A + 69C (without rebuilding its transverse and cap geometry), and reselects outCaps/probe and the actual closed-local-fill S1 on this modified prepared witness. The proof explicitly constructs the distinct `Whitney.core` preimages, then invokes `cdxUltra25_positiveJoint_stage1_collision_forces_parallel` with BOTH ends of the correct Whitney-core type. It exports `∃ k j, S1.isParTorus k j`, positive Stage-1 genus, ExtraFull, the exact epsilon bounds and literal closed-local-fill clearances. The same S1 is passed to the real E1 separator selection. The remaining exact-sep-or-guard-hit disjunction is now on an **inhabited actual parallel branch**, in contrast with the previous 67C theorem. Neither success nor guard branch is decided by the proof.

## GPT33 final assessment for this sprint

- **Closed as a constructive prerequisite:** actual Whitney collision on a fully legal prepared A4 input and a genuine inhabited Stage-1 parallel-torus branch on the selected S1. The original F' hit is not reused as a Whitney hit. The new S1 is reselected because changing the Whitney core changes the dependent Stage-1 handoff; all downstream fields refer to that same new S1.
- **Closed as a constructive local operation:** given a literal exact sep on such a handoff and real parallel index, an actual nonempty Stage-2 puncture selection now exists via 69D; with B-embedded selected generic family and A index, the actual p and all-Case-A condition are derived rather than postulated. The existing Cdx25P1_52 consumes this p to give its same-D joint ChildA + meridian endpoints.
- **Still open:** selecting a literal exact sep on the concrete positive-parallel A4 S1 (71B's left alternative); 71B's right alternative gives a localized actual B-hit and compact guard contact, not a global obstruction. Existing Cdx24_101 exact separation from empty raw pairs / base-vs-parallel core disjointness is insufficient without an actual proof that those pairs are empty. The A4 dual-sphere embedding/disjointness only controls earlier U-cap geometry; it does not automatically control final M3 UU/SU/US/SS cap hits. Even with exact sep, obtaining the chosen B-embedded G/all-Case-A data or performing Prop. 16.2 transfer for B–B is a separate problem. The initial A4 dual sphere disjointness is not substituted for this missing proof. Therefore the complete positive-genus same-D Cdx25P1_52 concrete instance, middle ChildB tube, all-legal-input root closure and full Sub2.5 remain open.
- **Prop. 16.2 classification remains literal:** original main-cap vs parallel-cap intersections must be separated; inter-parallel cap–cap and self hits (including B–B) are transferable by push-down and tubes into fresh embedded transverse copies, with top child-cap intersections permitted. No false requirement that all new top cap intersections disappear. Existing companion ChildALead_02A tags this role; CdxUltra25B_79/82 now transfer distinct/self selected hits to actual donor poles but do not yet glue the new regular tube or child caps. We do not treat the local kink insertion as a solution to B–B separation.
- **Gate status:** nine fresh new modules and 24 printed endpoints; all standard three axioms, no admission warnings and no prohibited proof constructs. (The only token-scan match is a mathematical comment in 70A saying “partial derivative”; not a declaration modifier.) No `GLOBAL_4D_OBSTRUCTION16_PROVED`, no `k` decrement and no claim of full closure. Frozen definitions and root hashes below match prior checkpoints.

All builds used the prescribed slot-limited single-target Lake command. Frozen definitions untouched.

---

## Prior checkpoint (preserved)

# SUB25_PARTIAL_THEOREMS_PROVED — GPT32-JOINT: ACTUAL NOPAR HANDOFF AND REGULAR TRANSVERSE RECEIVING ANNULUS

**Gate status (2026-12-08 local, GPT Lead Msg 32):** the literal `V0Sub2_5_Stage2GropeResolution_V3`, the selected positive-genus joint ChildA+ChildB witness, and a universal global 4D obstruction remain unproved. Six new compiled targets, seven printed endpoints, zero target admission warnings and standard three dependencies. Do not change the named-hypothesis or gated closure counts, and do not set `GLOBAL_4D_OBSTRUCTION16_PROVED`. The frozen statements, Pillar B, and root were not edited. This checkpoint extends the actual A4 input from `CdxUltra25_PositiveJointUpstream4D`, not a new standalone Euclidean cap fixture.

## Actual witness-chain progress

1. **Real Sub2.4 NoPar handoff (67C).** Extract the actual prepared Qv/hLift/hFull/outCaps/probe from the existing hypothesis-free A4 instance. Reserve `Z_sub24` before selecting the closed-local Stage-1 handoff, apply the native slab-fill builder to the actual combined cap family, and obtain an actual `Extra05Round1SeparatedCapsV2_NoPar` on the resulting positive-genus S1. This is a genuine concrete separator with all its fields, but **not** the frozen literal `Extra05Round1SeparatedCapsV2`: the missing field is `validMB1.hCoreDisjPar` (clearance of the main B core against every admissible full parallel torus). The name NoPar does not assert absence of actual parallel branches. The original Qv witness is reused; S1 is reselected precisely to reserve the new obstacle.

2. **Actual Stage-1 central kink room (67B).** On every actual prepared Whitney label, there is a collision-free parameter strictly between the existing `bandStart` and radius 1/2, clear of all full transverse carriers (including caps), every full outer collar and every torus puncture framing. The central collar clearance uses literal `inner_match` and local finiteness. This is nonempty geometric room for a relative balanced kink; it is not a new Whitney disc, positive parallel branch, or a Stage-2 puncture. The compiled Stage-1 collision-forces-parallel theorem from the previous checkpoint applies once there is a genuine W-W/self hit. The A4 F-F hit only established nonempty κ, and a canonical Stage-1 puncture may be local-fill. The frozen generic/prepared interface must be recertified if a Whitney disc is changed.

3. **Actual fully framed receiving end (67A).** For a reserved true transverse donor T with its literal half-normal map F, the compact collar margin supplies 0 < d < 1/16. Use c = 3/16+d and the positive affine radial reparametrization c + 2(1/4-c)(r-1). The output is a regular `Cdx25B2RegularAnnulus` on the complete standard annulus 1 ≤ r ≤ 3/2, whole normal disk ‖v‖≤1. Its inner attaching face maps to the actual H chord radius c, outer attaching face to radius 1/4. The intersection with the actual literal donor body is exactly the **full framed** standard rim, and the annulus with the outer face removed (including its incoming inner face) is disjoint from the donor. All points of the union avoid every actual Stage-1 thickening and both complete prepared cap walls; the union lies in T's full carrier, inheriting the strict native `stage4PieceRadius_A3 η` control-diameter budget (for `η = stage4TwoRoundEta_v4 η_fill`, this implies the frozen branch budget by `SwarmV5.swarmGuide_twoRound_piece_le_pieceRadius` and `hasControlDiameter_mono_radius`). Chart regularity is certified on an open neighborhood, not just at core points. This is not yet the incoming tube.

4. **One same handoff with actual separator and donor annulus (68A).** On the existing A4 prepared witness, reserve both `Z_sub24` and the physical donor before the Stage-1 selection. On that *same* selected S1, build the actual NoPar separator, an actual regular positive-width receiving annulus, and the transverse deleted-pole hit on the actual retained receiving base. The full framed annulus and donor union clear all actual Stage-1 thickenings and full A/B wall maps with native budget. For every later **exact** separator on that same S1, the union also clears its exact B dual core (via the full-carrier containment and the exact sep's `hCoreDisjPar`). This last assertion does not establish existence of an exact separator, nor clearance of all actual NoPar main caps. Independent read-only review confirmed the same S1, exact fully framed seam, and budget scope. The prior positive Stage-1 genus remains distinct from a genuine parallel index and from a selected Stage-2 puncture.


5. **Concrete exact-sep-or-localized-guard-hit alternative (67C second module).** On the same existing A4 prepared witness, select actual ε/S1 with the reserve `s24cAngZoneUnion`. Construct actual paired-fill data, C0/B and E.1 Whitney family D at `K_par = ∅`. The resulting unconditional proposition is that either a literal exact separator exists on this selected S1, **or** some actual raw-pair index i exhibits `S1.isParTorus`, a nonempty `cdx24WhitneyBHitParams D i`, and nonempty `cdx24WhitneyGuardContacts D i`. The B-hit and guard-contact parameters may differ. Thus the failure-side geometry is no longer merely an abstract repair assumption: the alternative specifies actual parallel-branch/data witnesses if the exact separator is unavailable. It does not decide the disjunction or equate a raw-pair index with a Stage-2 selected puncture. Existing Cdx24_56 identifies the guard as closure of the admissible full-parallel models, and Cdx24_67 places the contact strictly in the interior, away from prescribed hit/boundary parameters. Cdx24_99–102 require guard-clear vertical routes in the actual residual-body repair. The A4 theorem does not supply those routes or a proof that the raw index is empty.

6. **Actual Stage-2 generic insertion room (67D).** For each given legal parallel index x and exact sep, invoke `s2b_step1_generic_and_selection` with the actual obstacles. Remove the finite self/other-core collision preimages from the open half-disk of the resulting G.C x, choose a genuine regular simple point, and obtain an open 4D neighborhood U on which the cap extension is injective and every chart Jacobian bijective. Its image stays within the original framing and avoids the entire real `s2bZopen`, `s2bZcore`, every other parallel generic core and the old outer collar core. This supplies the exact local geometric room to create balanced A self-hits **once actual parallel input exists**; the compiled statement does not itself produce a new hit or nonempty `Sel.P`. The 2-kink engine's vendored prebuilt artifacts are real, but the active main Lake package does not register the OAI/OAIBridge libraries. The hard package boundary was respected; no changes to the lakefile or frozen files. An attempted single-target build of the balanced insertion successor, including a read-only inherited vendor `LEAN_PATH`, exited 1 in the existing dependencies (Lake replaces the inherited path with its workspace path): `OAITowerWhitneyBridge4D.lean:1:0: unknown module prefix 'OAIBridge'`, `OAI_A8_KinkyLayerChart4D.lean:1:0: unknown module prefix 'OAIBridge'`, and `OAIControlledInessential4D` dependency failure. The uncompiled successor was removed; no claim relies on its draft. The vendor itself has Lean 4.35-compatible prebuilt OAI artifacts; the issue is package registration, not a mathematical refutation of balanced kinks.
 
## Gate ledger

All target builds used the required single-target `zsh ../tmp/lean_slot_exec.sh env PATH=... lake build Poincare4DModern.Core.<Mod>` command. The entries below are post-build successful source artifacts; printed output is verbatim. No admission warnings or prohibited code tokens in these modules.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67A_ActualDonorRegularAnnulus4D`

Exit 0; zero target warnings; source SHA-256 `23d1163acd208e2ad95dc60d0a36cf0b8632e0df69572b9094c887a9f3016931`.

```text
'Poincare4DModern.Core.cdxUltra25_actual_donor_regular_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67B_Stage1CentralKinkRoom4D`

Exit 0; zero target warnings; source SHA-256 `9e485c23a88046ab229f048e2a61403698a5c31999f171c50aae251d8dc84a61`.

```text
'Poincare4DModern.Core.cdxUltra25_central_whitney_clear_full_collars' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_central_kink_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67C_PositiveJointNoParHandoff4D`

Exit 0; zero target warnings; source SHA-256 `e1a3b68e1a616b5f8231237b68d656b8d05f515dd1d89fb4a790f41a3cfda72c`.

```text
'Poincare4DModern.Core.cdxUltra25_positiveJoint_actual_noPar_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_68A_JointNoParReceivingAnnulus4D`

Exit 0; zero target warnings in final rebuild; source SHA-256 `2ea0838ba28ed09471f73242c385a36ad93ae1ffff27827d5eddfb529b9b0069`.

```text
'Poincare4DModern.Core.cdxUltra25_actual_joint_noPar_with_receiving_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67C_ConcreteExactSepOrGuardHit4D`

Exit 0; zero target warnings; source SHA-256 `f1ec837098ec150549fa7bb790b1e5959173fa55a695fc02870b171ba6db5f43`.

```text
'Poincare4DModern.Core.cdxUltra25_positiveJoint_exact_sep_or_guard_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_67D_ActualPositivePuncture4D`

Exit 0; zero target warnings; source SHA-256 `32f6a5de17d63a694e1af1db27ddd66b15960daf061b26c811b582b60095f730`.

```text
'Poincare4DModern.Core.cdxUltra25_actual_parallel_kink_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Frozen integrity and remaining work

- `V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`.
- `V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`.
- `Final/Poincare4DTopological.lean`: `cc2d50a6e69551b002c8cd09a0a47b04012f310d03e3f06d74c9ac035b059d1c` (GPT32 root unchanged).

BKKPR 16.2 classification is kept: exact main-cap vs parallel-cap intersections must be separated; inter-parallel cap hits, including B–B and self hits, are transferable by pushing down and tubing into embedded transverse copies, and newly created top cap intersections need not vanish. The compiled sibling `CdxUltra25B_70/74/75` endpoints move physical distinct and self hit data to Stage-1 interior/retained-pole guides and preserve third-cap hit sets, but do not themselves supply a legal final body: Stage-1 interior is forbidden to the final open body. The new 67A/68A receiving endpoint is outside the Stage-1 body, away from both full walls, with exact positive framing. Connecting the departing selected cap seam to this rim still requires an actual controlled regular embedded tube in the obstacle complement, with new child caps on the same body. Neither guide interior contact nor the forbidden unthinned donor seam is a global obstruction to arbitrary punctured detours.

The actual separator obstruction is the remaining **specific** all-parallel B-core guard clearance, not a universal 4D impossibility. The actual shared upstream witness has not yet been certified to carry a parallel branch. A compiled relative framed two-kink insertion would be one constructive method, but the active build lacks the ordinary package registration for OAIBridge/OAI even though vendor artifacts exist. A core-only regular immersion with arbitrary normal framing is insufficient for the fixed-collar requirement; retain this distinction. Do not identify Stage-1 Fin punctures with `Sel.P`.

---

## Prior checkpoints (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — RELATIVE MERIDIAN FRAME, ORIGINAL-SEP NULLHOMOTOPY, AND TRANSVERSE DONOR WIDTH

<!-- New Ultra25 checkpoint following GPT lead Msg 29; 2026-12-08 local. -->
**Verified this sprint:** 12 fresh compiled modules, 28 printed theorem endpoints, zero target warnings or prohibited code tokens; all exact axiom lists below are the permitted three.

**Gate status:** neither a complete positive-genus joint Round-1 witness, the frozen Sub2.5 statement, nor a universal global obstruction has been proved. No decrement of the named hypotheses; do not set GLOBAL_4D_OBSTRUCTION16_PROVED. Both frozen source hashes still match the previous checkpoint. The unrestricted target quantifies over the already selected legal sep, not only all-Case-A selections.

## New geometry and exact scope

1. **Actual relative meridian departure (64A).** The smooth annular normal reparametrization uses the factor `s+(1-s)*smoothTransition(2*(‖u‖²-5/4))`, with smooth inverse obtained by dividing by that positive factor. Its image is contained in the original full/open annulus; near the prescribed outer attaching radius the factor is identically 1, and near the inner radius it is identically s. Any strictly positive s≤1 is permitted, preserving the original full source boundary, full regularity, and all existing avoidance/control by containment. It does not assert the entire subsequent joining corridor.
2. **Original sep (GlobalAuditSepNullhomotopy).** For every original legal sep and every parallel attaching core, the actual initial cap core gives a controlled relative contraction in `extra05E_sub25_Zopen Qv S1 ∪ extra05E_sub25_Zcore sep x` complement, except for the allowed final attaching seam. This is independent of G, Sel, injectivity or angular/window restrictions, and includes the full prepared B wall and exact core. Consequently an obstruction based solely on non-nullhomotopy of that attaching core in the indicated relative complement is impossible under the legal input. Embedding, prescribed normal framing, and simultaneous resolution are not implied.
3. **Prop. 16.2 retained donor bank (TransferFullWidthObstruction).** Actual fresh Stage-0 parallel copies at the selected partner bases have pairwise disjoint locally finite full carriers, and a pole on the receiving retained base. Their original complete B attaching seam is disjoint from every actual Stage-1 thickening, including necks. For every frozen V3 witness, the seam is disjoint from every actual A/B branch body (including local-fill cases); retaining the unmodified entire donor model body is therefore impossible. This is an obstruction to unchanged full-width donors only, not Case B itself or any arbitrary V3 candidate.
4. **Width escape (TransferThinLiteral).** The above seam lives at normal norm 1, so the obstruction does *not* establish failure of thinner donors. The literal standard-domain map T.torusMap∘torusNormalScale d for 0<d≤1/2 has an open regular injective smooth chart, keeps the punctured zero-section, avoids both complete prepared walls and all Whitney cores, and preserves the donor budget. For any closed obstacle Z, a sufficiently thin positive donor avoids Z iff its unchanged punctured zero-section avoids Z. The remaining real issue is actual retained Stage-1/full framing and glued neck clearance, and the cut/tube join into the receiving base. No transfer claim assumes the new cap cores must be pairwise disjoint. In particular the frozen V3 obstruction to the original full-width seam is compatible with the book allowing new cap–cap hits.

5. **Zero-assumption actual Stage-1 positive-genus fixture (PositiveJointUpstream).** From the concrete Euclidean A4 DET/Casson witness and its opposite-sign crossing, the upstream preparation and Stage-1 constructors supply an actual nonempty Whitney label type κ and at least one genuinely positive genus literal Stage-1 thickened body. This uses no assumed Qv, S1, G, Sel, sep, or p. It includes full hFull, outward caps, probe, epsilon inequalities and the actual closed-local Stage-1 clearance. The obligatory canonical puncture at 0 may be local-fill; a genuine Stage-1 parallel branch and the selected positive Stage-2 puncture have not been obtained. The remaining Sub2.4 sep is not furnished by this theorem. The independently compiled PositiveJointStage1Collision result proves that any actual Whitney-core collision supplies literal canonical puncture indices for both preimages and forces at least one genuine parallel branch by exclusion of simultaneous local-fill. This gives a geometric sufficient condition for a parallel branch, not existence of such a collision in the A4 fixture. The A4 and atk input builders preserve only their F/G cores, not a prescribed W collision; their concrete F-F or W-G linkage is not a certified W-W hit.

6. **Exact actual receiving-pole obstruction (TransferReceivingPole).** Every actual selected donor pole lies in the interior of its receiving retained Stage-1 thickening. A positive full chord-coordinate ball of radius at most 1/8 maps into this actual retained body, hence avoids every Stage-2 branch body and open cap in the sense that they cannot meet this ball. Every sufficiently small nonzero angular rim at zero normal width still collides with the receiving base, for *every* normal scaling. This is a precise requirement to excise the pole neighborhood and perform relative surgery, not an obstruction to the standard radius-1/4 puncture. It distinguishes permitted push-down guide contact from forbidden final carrier contact.

7. **Constructive joint pre-Stage1 donor selection (TransferReserveBeforeStage1).** This strengthens the transfer result: on actual prepared data Qv and a specified receiving label, choose a small α before Stage-1 using maximal excision disks; choose a fresh donor of width α/16, scale its literal normal disk by 1/2, and include its closed punctured body in the extra-obstacle set. Choose Stage-1 cap-offset cutoff E=min(ε,2α). Actual retained bases, local-filled tori and near necks then clear the donor by the Stage-1 contract, and the far parallel models clear by strict disjoint offset bands. The removed pole is still a transverse hit on the actual receiving retained base. The resulting Stage-1 is a real closed-local handoff, the donor has chart regularity and control, and future separated inputs on this exact S1 automatically preserve its clearance from every exact B dual. This is joint selection before choosing sep; not a claim for arbitrary given S1 or arbitrary selected hits, and not the finger-to-donor rim surgery.

8. **Concrete zero-assumption A4 donor fixture (TransferActualUpstreamDonor).** The joint selection theorem is instantiated on the actual Euclidean A4 DET/Casson witness. This exports the actual prepared Qv/full input, outward caps and probe, legal epsilon cutoffs including the A-bound, a newly selected closed-local Stage-1 handoff with positive genus on the actual receiving label, and a strictly positive-width regular literal half-normal donor. The donor clears both full walls and every actual Stage-1 thickening with the native budget; the removed pole has an actual transverse retained-core hit. Every future sep on the same S1/outCaps has donor clearance from its exact B duals. This is a genuine nonempty upstream **donor** instance, not yet the requested positive-genus Stage-2 Body or ChildA+ChildB witness.

9. **Exact model framing entry (65A).** For every admissible old Case-A shell and every 0<d≤1/16, the radial center of the actual positive exit lies strictly between the upper transition threshold and the lower shell face. Uniform continuity permits a positive normal shrink σ≤1, with the complete full-width scaled attaching disk, for every meridian angle, mapped by the actual wide-pinched chart into the narrow tapered descent band of arbitrary prescribed positive angular width. This is an exact endpoint placement and fixes the previous |w0|/8 vs τ_m/64 width mismatch. It is not a construction of the entire incoming annulus.

10. **Actual same-body complete framed startup into reserved descent band (66A).** For every actual selected wide B and every actual puncture (x,j), construct an actual regular full-dimensional annulus A′ with the original full prescribed bB j attaching framing unchanged pointwise. Its new inner full framed boundary, with strictly positive σ-normal width, lies in the exact ambient `cdxUltra25_selectedDescentReserve W p τ_m`, not merely in a model. The entire annulus inherits literal direct-child open-carrier avoidance, full v6StepDKbB/Stage-1/fixed-shell obstacle clearances, and stage4TwoRoundEta_v4 diameter by containment in the original regular departure. Thus the previously missing shell-side startup enters the actual reserved carrier; the full descent leg and rounded common-gap slide to native dual-sphere seam still require a regular glued annulus, and avoidance of actual ChildA/sphere along that whole join has not been supplied.

11. **Actual transverse donor receiving rim (TransferReservedRim).** On the joint preselected donor, the bad set of full torus parameters whose images meet the closed union of all actual Stage-1 thickenings or either full cap wall is compact. Maximizing its angular score selects 0<d<1/16. The literal chord collar d≤‖q‖², ‖q‖≤1/4 with its entire normal D², under H=T∘torusNormalScale(1/2)∘torusChordMap, is injective, and its intersection with the literal donor body is exactly the full framed standard rim. Their union avoids every actual Stage-1 thickening and both full walls and has the native budget. This result concerns the actual transverse T (not the earlier free low sweep) and applies to the concrete A4 fixture. It exports injectivity, exact seam and clearance, not a new full differentiability output or finger-to-rim attaching map.

## New module gate ledger (single-target slot builds)

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_64A_RelativeMeridianThinning4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `78f4ba89d71697839df1ad91a0648aee609f3f39899c6c0bba9f5948ce70c93f`; 6 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_meridianWidth_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianWidth_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianWidth_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_relativeMeridianThin_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_relativeMeridianThin_mapsTo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_relative_regularMeridianThin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalAuditSepNullhomotopy4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `470d6d135fb602562df46fbda5db463ade06a544a36c93894b8df54931b9b641`; 2 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_originalSep_core_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_originalSep_controlled_nullhomotopy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferFullWidthObstruction4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `0babaec41cf69b924c730bd6350e12ae5cad97fd3ff9de471ef16dd9eed6af83`; 3 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_exists_transferCopyBank_excluding_fullBSeams' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_BSeam_clear_all_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_BSeam_clear_all_V3_bodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferThinLiteral4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `3c6d3734bbc60326735e31b47433aceaa331c79a83fcc04ecb81f597a9dce713`; 6 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_transfer_exists_thin_clear_iff_core_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_BSeam_normV' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_thin_in_halfNormal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_thin_disj_BSeam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_puncture_clear_all_WhitneyCores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_thinLiteral_regular_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointUpstream4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `639e0376412c723aeb77b09272e36cf43f8f0b97b49eb3734574fc0373ed5007`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_positiveJoint_actual_nonempty_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_PositiveJointStage1Collision4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `32c60de77c5467f391c7dadbcfbeae7d04d2941320f6230f4ed6cc364a84340a`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_positiveJoint_stage1_collision_forces_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReceivingPole4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `bf0c3d583c1d7210869931685fc0868c3a05368d0a28e20c27d74dd43a56f828`; 3 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_transfer_receiving_pole_forbidden_neighborhood' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_transfer_receiving_pole_no_small_unchanged_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_selected_transfer_pole_rooms' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReserveBeforeStage14D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `dbfa0f48d133c6b0531d02ea3b6a352eddbf51e058abc435c05a84bd6ca59274`; 2 printed endpoints; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_donor_hits_avoid_maxExcision_before_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_joint_select_stage1_with_transverse_donor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferActualUpstreamDonor4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `f6eb4ad965f1256827cd319037b454cae73c7f93fc3987f2ceb7b20ac489da2e`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_actual_upstream_with_reserved_transverse_donor' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_65A_DescentFramedEntry4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `66e723671bf6909da172753311543eaab8481c562e19246d189c402c9c96f143`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_exists_exitFrame_in_descentBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_66A_ActualDescentFramedEntry4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `e787de89a5961012ac96d29028758033c416494a71d10aed08dac44438472322`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_actual_meridianExit_into_descentReserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_TransferReservedRim4D`

Build: **exit 0**; fresh non-synthetic artifacts; source SHA256 `4082da9980bd575d1a6ca0e401066598a76bbf72cc5a723ce1c729e1823c3844`; 1 printed endpoint; zero target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_transfer_reserved_actual_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

## Final current-sprint critical path

- **ChildB:** 66A removes the shell-side full-frame width mismatch, but a single smooth regular framed incoming corridor must still join that actual startup to the native vertical-base exit and punctured dual sphere, with exact parametrized seams and clearance from the complete same Body and actual ChildA as required. There is no certified full ChildB annulus.
- **B–B / Prop. 16.2:** actual fresh transverse donors and their clear regular body charts plus exact receiving rim now exist on a concrete actual upstream fixture. The protected pole cannot survive as a final Stage-2 collar. The required remaining relative operation is to link the selected actual cap hit, via the push-down guide into the receiving base, to the clear rim by a genuinely embedded thickened tube, export it with the fixed initial attaching seam and handle data, and carry the permitted new cap-cap intersections into a V3 witness. The current joint donor selection is prior to sep, and does not prove existence of the required sep or construction for every already-given legal input.
- **Positive-genus final instance:** A4 has positive Stage-1 genus and the actual free transverse donor. It still lacks a certified prepared W-W/self-hit forcing a genuine Stage-1 parallel branch, an actual Sub2.4 separated family, a nonempty selected Stage-2 puncture, and complete ChildA/ChildB on that same actual Body. No conditional V15 adapter was added.
- **Global obstruction:** no universal IsEmpty theorem. The initial relative nullhomotopy and removal of the full-width seam obstruction both prevent promoting the known slice/special-shape obstructions to all 4D candidates.

Frozen SHA256 (unchanged):
- V0_03B_Stage1ExtAndInv2V3Interface4D: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`.
- V0_03C_Sub1ExtAndSub2V3Reduction4D: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`.

**Current final disposition: SUB25_PARTIAL_THEOREMS_PROVED.** No frozen target modification, no root or other lane edit, no closure-count claim.

## Prior checkpoints (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — BKKPR 16.2 CLASSIFICATION, FREE DONOR CLEARANCE AND EXACT FRAMED COLLAR

<!-- CdxUltra25 60+ checkpoint, 2026-12-08 local -->
**Current sprint disposition:** The complete `V0Sub2_5_Stage2GropeResolution_V3` and the positive-genus joint witness `CdxUltra25JointWideCoreEntry` have NOT been established. Neither has a global 4D obstruction. Do not set `GLOBAL_4D_OBSTRUCTION16_PROVED` or change the Claude-gated counts. **Verified: 14 new modules, 54 exact printed theorem endpoints, 3 benign linter warnings, zero admission warnings or prohibited source tokens.** All new files are in the exclusive `CdxUltra25_*` lane. No conditional target-reduction layers were added in this checkpoint.

## 1. Source-grounded B–B classification

BKKPR Ch. 16 Prop. 16.2, Figs. 16.10–16.13 (PDF pp. 254–256; printed pp. 235–237): the old caps `C_ℓ` are separated from the next-stage caps `C'_n`. Intersections and self-intersections within `C'_n` are pushed down into `W'_k` and tubed into parallel copies of embedded `Σ_k`; a fresh contracted copy is used for subsequent dual-sphere separation. The source does not assert a perturbative elimination of every B–B hit, nor disjointness of all new cap cores.

In the current interfaces, the original round-1 caps are `sep.M_A1 / sep.M_B1`, the initial parallel caps are `sep.C_parA/B` (generic replacements `G.C`), and the new caps are the tops of `S2_r1` (e.g. the direct `CA/CB`). `G.core_disj` relates the initial core to the old MA1 and exact-dual MB1 core obstacles; it does not assert pairwise-disjoint G cores. The V3 handoff requires body-body and open-top-framing/body avoidance, but contains no pairwise top-cap/core intersection exclusion. Its signed pairings concern top versus old `M_B`, not top versus top. Thus G-stage B–B hits must be handled in the embedded-body construction; they cannot simply be ignored. Stage-2 child caps may intersect one another. The book's push-down retains the base-surface boundary but does not itself provide the exact relative fixed-framed seam to the already chosen Lean `S1.T`. A stage-aware relative implementation is still necessary.

## 2. New geometric progress

- **60A:** a positive-width radial descent band at the own separated angular parameter avoids all wide shells, even of unequal radial heights. This supplies the extra model leg below the own shell before the common-gap angular slide. It is not yet a full ambient obstacle-clear corridor.
- **60B:** the full low sweep avoids the actual round-1 outer-frame obstacle: full B outer-half normal frames (not just the zero slab), outward A frames, and original torus punctures.
- **61B:** one regular full-thickness free puncture avoids every actual separated MA1/MB1 core and every current parallel generic cap core G.C, as well as the 60B outer-frame and earlier fixed-model envelopes. It satisfies the tight body-radius budget in addition to both branch/stage4 budgets. This is a possible donor component for the push-down/tubing route without requiring removal of all B–B hits.
- **60D:** a single actual core-clear free donor carries a smooth injective full-framed annular collar. Enlarge its free stereographic puncture radius from R to R+1 and keep the band R ≤ ‖u‖ ≤ R+1 times the entire normal disk. The collar intersects the larger retained body **exactly** on the common framed rim at R+1. The union inherits the two control budgets, the common fixed envelopes, all actual separated MA1/MB1 core avoidance, and any separately certified closed obstacle Z. Both essential pole-circle slices remain. This is a genuine geometric local seam, not identification with the prescribed initial finger.


- **60C/61C:** the free-vs-literal-model gap is resolved: explicit rational circle pinching has an actual smooth inverse on the angular circles, extends to a regular normal-fibre-preserving 4D reparametrization, and maps the **literal modelPuncturedTorus4D** inside the selected free donor. cdxUltra25_exists_literalModel_clear_parallelAndRound1Cores selects it on the actual sep and G even with B–B hits, satisfying all three control budgets, all sep and G.C core clearances, actual outer frame clearances, and the full fixed model envelopes. This is not yet the prescribed attached branch.
- **61D:** the free stereographic framed collar itself has explicit smooth local inverse and bijective 4D coordinate derivative on a neighborhood of the full normal disk, and the composition with the actual regular sweep remains full rank.
- **62D (strongest donor endpoint):** cdxUltra25_exists_literalDonorWithRimCollar selects a single actual literal donor and a positive inward collar of its **canonical standard puncture**. The compactness margin selects 0 < d < 1/16 so the entire larger donor angular region (chord score ≥ d) has clearance and same three budgets. In literal chord coordinates the annular collar is d ≤ ‖u‖², ‖u‖ ≤ 1/4, with the full normal disk. The actual smooth full-rank injective annulus intersects the literal standard body's carrier exactly at ‖u‖ = 1/4 times that disk. All earlier sep/G core, actual outer frames, fixed envelope clearances hold on their union. This removes both arbitrary-puncture and no-local-rim-collar obstacles; it does not identify the new standard rim with the existing finger puncture. Independent read-only audit confirms width 1/4−√d>0, full D² fibres, same literal donor map and exact intersection at its standard rim. Applying the previously compiled cdxUltra25_liftedEnvelope_clearances to E yields actual full prepared b_B and b_A attaching-wall avoidance (not a thinned wall), original transverse thickening, canonical parallel-torus models, exact neck/slab and crescent avoidance. The new geometry is not a Stage-2 branch with a prescribed seam.
- **61A:** a genuinely moved portion of the positive-width descent band lies in the actual pre-reserved high-band carrier W.Z, hence is clear of the real glued neck family and generic cores/seams. An independent pre-W epsilon margin gives actual ambient clearance of the entire small exposed band from all Stage-1 thickenings and the fixed shell-obstacle bundle with its native torus budget. Subsequent 61A_DescentCoreMargin proves a compact projected footprint excluding both central attaching curves, then chooses a uniform pre-W margin in the complement of all actual generic cores. 61A_DescentReserve gives the entire compact actual descent band clear of generic cores AND full seams, fixed-shell obstacles, every Stage-1 thickening, with its torus control budget. **61A_ActualDescentReserve** (cdxUltra25_exists_selected_descent_reserved_plan) constructs an actual enlarged W′.Z = W.Z ∪ L with W′.old = W.old, reserving a compact full band before the later actual meridian-exit width is chosen; any subsequent glued-neck family clears L. The closed reserve upper bound is b₀=1+ε_s−ε_t0, including the own shell first-contact level, while actual strict descent uses b(d)=1+ε_s−(1+d/2)ε_t0<b₀. This avoids circular dependence on d. The exact full-frame startup sleeve is not yet connected to this narrow strip: the outgoing Φ offset can reach |w₀|/8, whereas the reserved strip width is τ_m/64; the radial coordinate also depends on w₁. Existing Cdx25B_60/61 base-turn lemmas operate at the retained-base arrival chart, not this shell-side startup. A relative smoothing/narrowing followed by the common-gap slide is needed; no complete ChildB annulus is asserted.

- **63D (sharp linked-cap scope):** cdxUltra25_lowSweep_hits_offsetB_filling and cdxUltra25_parallelB_core_hits_fullLowSweep prove that the *complete unpunctured* low sweep links every actual B-side parallel initial cap attached on its associated Stage-1 corner. The actual parallel boundary formula is reparametrized by the inverse norm-preserving disk diffeomorphism, and the offset central B rim is homotopic to the original B rim entirely within the frozen full prepared B wall. The whole sweep avoids the wall, so every filling, even one leaving the chart, intersects the sweep. The exact actual generic cap hit is in its open core. This is a direct book-stage C′_n result in addition to the old M_B linking obstruction. In particular a donor cannot simply keep the whole closed low torus; the missing patch is essential. It is not a general obstruction to punctured tori or to a neck connected using a compatible geometric-duality construction.

## 3. Positive-genus status and next gap

A positive-genus actual selected wide body requires the same candidate with a present puncture and both child core entries. The latest ChildA construction on selected all-Case-A inputs and ChildB dual-sphere/turn/exit endpoints must be distinguished from the complete joint cap. The sharp missing geometry is the incoming framed meridian join to the dual-sphere arrival; the descent band helps resolve unequal shell radii but is not a complete join. For freely punctured B–B donor geometry the unresolved operation is the prescribed relative neck/tube into the initial finger, with all actual Stage-1 and foreign carrier obstacles and exact normal framing. The free puncture does not prove an unrestricted factory or the requested standalone legal upstream positive-genus fixture. A whole low-sweep obstruction remains scope-specific and does not quantify over arbitrary Stage-2 bodies.

Specific Stage-1 limitation (independent file audit): V0Stage1NeckSplit516 only separates near-seam compact carriers from its declared extra/exact/cap obstacles; the far part is the canonical torus already handled by the fixed envelope. Actual retained bases are mapped by Whitney extMap of a thinned punctured handle, with no proven radial model bound throughout the corner. Qv.body_own_whitney_model restricts a core only inside original body/puncture, not the entire retained framing. Pointwise own/foreign probes provide no whole donor clearance. Actual local-fill carriers and full outer collars are likewise not subsumed by the fixed envelope. Extra reservation before choosing Stage 1 could help a joint upstream proof, but the frozen individual Sub2.5 target quantifies over the specified already selected S1 and cannot simply receive a new guard. The free donor is not established to be geometrically transverse to the selected push-down site as required for the book tubing operation.

## 4. Verified new module ledger

The following successful targets have fresh .olean and non-synthetic Lake traces. All printed dependencies are the permitted three; all source files were scanned for forbidden whole-word tokens. Benign linter diagnostics are recorded separately. Private implementation helpers are verified through the public endpoints that use them; they have no separate printed endpoint. Every target build in this ledger completed successfully via the specified slot wrapper.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D`

Build: **exit 0**; source SHA256 `f3656bb6a93d408c074e3f8bfde39f7ee0f2a6ae3b18c3510722c55f7fd9dafc`; 6 printed endpoints; 1 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_radialDescentBand_coordinates' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialDescentBand_circle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialDescentBand_clear_foreign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialDescentBand_clear_own' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_taperedDescentBand_clear_shell_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_taperedDescentBand' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Benign diagnostics (verbatim):

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60A_RadialDescentCorridor4D.lean:90:23: Variable name `hδ` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hδ

Note: This linter can be disabled with `set_option linter.unusedVariables false`
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60B_LowSweepOuterFrames4D`

Build: **exit 0**; source SHA256 `22b770dbf627f14d905104af03729471d66ee82657ca9953517b920e6c02c745`; 6 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_radialBox' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_BOuterFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_envelope_contains_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_outA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1OuterFrameObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_round1OuterFrames' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60D_FreePunctureFramedCollar4D`

Build: **exit 0**; source SHA256 `003553d075636985e07d430e7711b2ec459a1e6f5cbbd85bfb549b9865b40082`; 6 printed endpoints; 2 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_freeCollarParam_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollarParam_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollarParam_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollar_exact_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollar_smoothOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_allCoreClear_freeBody_and_framedCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign diagnostics (verbatim):

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60D_FreePunctureFramedCollar4D.lean:87:0: automatically included section variable(s) unused in theorem `Poincare4DModern.Core.cdxUltra25_freeCollar_exact_seam`:
  [MetricSpace M]
  [ChartedSpace Euc4 M]
  [IsManifold 𝓘(ℝ, Euc4) ∞ M]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [MetricSpace M] [ChartedSpace Euc4 M] [IsManifold 𝓘(ℝ, Euc4) ∞ M] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60D_FreePunctureFramedCollar4D.lean:125:0: automatically included section variable(s) unused in theorem `Poincare4DModern.Core.cdxUltra25_freeCollar_smoothOn`:
  [IsManifold 𝓘(ℝ, Euc4) ∞ M]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [IsManifold 𝓘(ℝ, Euc4) ∞ M] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61B_ParallelCapClearFreeSweep4D`

Build: **exit 0**; source SHA256 `2e2b90b6ba24c41c58b13022d60c59920616fe1a340aa897941616fe54402784`; 1 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_exists_regular_freeSweep_clear_parallelAndRound1Cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_60C_StandardSweepPinch4D`

Build: **exit 0**; source SHA256 `3ebc74c5e4a574543380610e9c07e1d1c94cad21faf7e44c9c5bfae74c54f5aa`; 7 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_pinchDen_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchCircle_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchCircle_inverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchCircle_smoothAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchCircle_far_close' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchTo_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchPair_standard_into_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentFixedAmbientClear4D`

Build: **exit 0**; source SHA256 `b8a2493b4be580a4ff25c53ea02c6cfb91ed19248f3c15643680c609f1dcffbf`; 2 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_taperedDescentBand_exposed_repr' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_descent_ambient_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentHighBandReserve4D`

Build: **exit 0**; source SHA256 `67515f8e30eafec22c0a293ebf9a6fabaea72e7aa529c57056d623ce74f47ef3`; 2 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_descent_changed_mem_highBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_descent_moved_clear_actual_necks' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61C_LiteralModelFreeSweep4D`

Build: **exit 0**; source SHA256 `7ebaa2f9679640e464779f13dccae8b9175881ca4be6da33e9a5965a1762f5de`; 4 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_pinchThick_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchThick_into_freeModel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_literalModel_clear_allRound1Cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_literalModel_clear_parallelAndRound1Cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61D_FreePunctureRegularCollar4D`

Build: **exit 0**; source SHA256 `8d44896757e8625018ff684ae237527b2e08fe2d64e8c95d5b72b269e76d0359`; 6 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_freeStereoCoord_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeStereoCoord_smoothAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollarParam4_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollarInv4_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeCollarParam4_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_freeSweepCollar_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_62D_LiteralDonorRimCollar4D`

Build: **exit 0**; source SHA256 `38c7289114a476d5b27ad65be252afa0ed2899beb320b1938775c59754ba35dd`; 6 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_pinchPair_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_donorLevel_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchThick_into_freeModel_with_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_chordMap_mem_donorLevel' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_literalDonor_exactRim' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_literalDonorWithRimCollar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_ActualDescentReserve4D`

Build: **exit 0**; source SHA256 `c5a46514574570817817dfe9e655c94ff5b603035baf947c8068a3d87e7da105`; 1 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_exists_selected_descent_reserved_plan' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentCoreMargin4D`

Build: **exit 0**; source SHA256 `2b4071f7c154d36752369ce304fae6d44a6c3a171c9ed526200bf2407ad0ad62`; 3 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_lowDescentFoot_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowDescentFoot_clear_generic_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowDescent_core_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_61A_DescentReserve4D`

Build: **exit 0**; source SHA256 `0cffcb8fb79b96d4d894ae476ea6d18ababeaabeb799a05eece4628677c43d17`; 2 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_radialDescentBand_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_descent_reserve_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_63D_ParallelBFullSweepLinking4D`

Build: **exit 0**; source SHA256 `4d3ca20cfddcd8a85db4f3c8370f11ea4cdb12211fb397465702274146d56ef1`; 2 printed endpoints; 0 benign target warnings.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_offsetB_filling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallelB_core_hits_fullLowSweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## Frozen integrity

- `V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185` (matches earlier frozen checkpoint).
- `V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136` (matches earlier frozen checkpoint).

---

# Earlier Ultra25 checkpoint (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — ALL ACTUAL ROUND-1 CORE CLEARANCE FOR REGULAR FREE-PUNCTURE LOW SWEEP

<!-- CdxUltra25 52-59 checkpoint -->
**MSG 27 continuation, 2026-12-08 local:** 17 new exclusive-prefix targets certified, 69 exact printed theorem endpoints. **The complete literal V0Sub2_5_Stage2GropeResolution_V3 is NOT proved, and neither is a global obstruction to it.** Keep Sub2.5 k = 3; no change to the Claude-gated frontier count. Do not set GLOBAL_4D_OBSTRUCTION16_PROVED. Pillar B and both frozen definitions remain untouched.

## 1. Decisive new affirmative geometric result: freely punctured, full-thickness low sweep clears ALL actual separated A/B cores

**Strongest endpoint:** CdxUltra25_59C_AllRound1CoresFreeSweep4D.cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores. Exit 0, zero target warnings, standard three printed dependencies.

For actual sep : Extra05Round1SeparatedCapsV2 and hFull : SwarmP1AStage3ExtraFull, at any corner m, choose one arbitrarily small chart-coordinate Sard translation and one open round stereographic disk in the torus so that the complete retained free-punctured torus, with positive 4D normal thickness, has an injective smooth ambient parametrization and bijective chart-coordinate derivative. Its entire carrier:
- stays inside the actual corner open ball;
- satisfies both strict stage4TwoRoundEta_v4 and swarmGuidePieceRadius control budgets;
- is disjoint from EVERY actual sep.M_A1 n and EVERY actual sep.M_B1 n core, including cores leaving the chart;
- avoids the compact common fixed-model envelope at EVERY corner, unpacked by cdxUltra25_liftedEnvelope_clearances into the original Tm thickening, full prepared A/B attaching walls (in particular full b_B m, not a thinned wall), all permissible canonical full parallel tori, fixed exact neck/slab, crescent, and lifted raw A framing;
- avoids any additional closed Z already disjoint from the original full low sweep. Taking Z = empty makes this last hypothesis vacuous.

Both essential coordinate circle slices of the punctured torus survive. This is a genuine positive-thickness geometric escape for the freely located puncture, not just an exterior curve or an ambient point.

### Proof chain

* **52A/53A/55A:** the raw model has a unique B-core collision; rotating the standard round puncture onto it produces a literal modelPuncturedTorus4D image with positive normal thickness. The raw body map is injective, smooth on torusThickOpenDom, with bijective derivative for positive thickness < 1/8. It avoids full raw attaching wall, original/model parallel tori, exact model neck/slab, crescent, raw A framing and raw B core. The raw B disk alone is not an admissible separated cap.
* **54A:** any finite collision set in the parameter torus lies inside ONE round open disk in a product stereographic chart: choose poles outside the finite projections, bound the finite inverse images, choose a larger round disk. The closed disk is compact and avoids both essential pole slices; the open disk is open in the torus and its retained complement is compact. The ambient-intersection theorem needs only an injective parameter map and finitely many hits.
* **54C:** arbitrarily small Sard translation in actual corner coordinates makes the full sweep meet any smooth compact two-dimensional carrier finitely; compact restriction to the portion meeting the chart ball handles carriers outside the chart. All previously disjoint closed obstacles stay avoided.
* **55C:** combining 54C and 54A makes the free punctured sweep disjoint from an arbitrary actual smooth prepared B core. A positive-radius neighborhood satisfies both control budgets and stays in the open corner chart, clear of that core and any previously avoided closed set.
* **56C:** construct a compact common radial envelope covering ALL allowed canonical parallel-torus parameters, both full prepared walls, original torus, exact model neck/slab, crescent and raw A framing; the complete original low sweep avoids it. Transfer to all actual corner labels via pairwise disjoint corner charts.
* **57C:** the positive clearance room supports a true regular full four-dimensional normal thickening of the freely punctured torus. The core is no longer the only thing cleared. The actual ambient map is smooth locally at every retained parameter; its explicit affine chart-coordinate derivative is bijective.
* **58B/58C:** the union of critical values of a countable family is null, so ONE small translation is transverse to every member. A locally finite smooth compact 2D family meets the compact chart ball in finitely many members, hence the combined hit set is finite. A single puncture removes all hits and one regular full-thickness map avoids the entire family. This is not a separately chosen puncture for each cap.
* **59C:** apply 58C to the actual paired MA1 and MB1 core families from sep, using their proven locally finite framing carriers and countability of the corner labels, plus the 56C common fixed envelope and the chart control lemma. No graph hypothesis, raw-only restriction, or all-Case-A condition.

**Scope warning:** This is free-puncture/normal-thickening geometry, NOT a construction of the exact Extra05ESub25PuncturedBody attached to a selected initial finger. The freely deleted disk and its normal framing have no proved relative smooth framed annulus to the prescribed attaching seam. The free source is the complement of a stereographic round disk times D², not yet identified with the exact literal standard-puncture domain by a seam-preserving diffeomorphism. Complete canonical model parallel tori are avoided, but arbitrary actual glued Stage-1 necks, retained bases, local-fill carriers, collars and foreign Stage-2 shells/necks are additional carriers. They can be included in Z only with a separate proof the entire unshifted sweep clears Z. No global family of attached finger/neck shells is asserted.

## 2. Obstruction and independent negative referee results

- **52C:** full-sweep linking survives rim homotopy in the complement and sufficiently small inverse rim motion under arbitrary ambient homeomorphism (no displacement restriction elsewhere). Pointwise fixing of the prepared wall is not needed in this extension.
- **53C:** each actual V3 witness's strict inner B core clears every Stage-1 thickening, full prepared A/B wall, crescent, fixed neck/slab, and every Stage-2 body. If the retained part of a complete low sweep is in the global body union, the forced inner B hit must be in its missing patch outside the protected bundle. This proves witness emptiness when the entire omitted patch is protected, not for a patch expressly enclosing all hits.
- **52B:** the literal OutCor body-factory conclusion is independent of Sel. Crossing slabs force at least one positive-genus branch; every positive genus target entails an opposite-frame clearance/control eligibility condition. A realized crossing whose endpoints lack every eligible target would refute the universal factory, independent of torus parametrization.
- **53B counter-audit:** the targetless test is insufficient for B-B: under actual hFull, sep and G, every B vertex is its OWN eligible target (self-target allowed by literal metadata). The proof uses an open outer MA1 collar, explicit fixed obstacle clearance, Stage-1/exterior clearance at the core reference point, countable Sard avoidance of all MA1/MB1 cores, and the actual control chart. Thus 52B targetlessness hypotheses are impossible on B-B crossings, not merely unconstructed. Neither fixed-partner obstruction nor the earlier small-repair obstruction refutes the unrestricted body factory.

## 3. Direct child route (separate from the new free puncture)

- **52D:** regular smooth injective meridian exit annulus on a selected existing wide Case-A body. Every framed radial slice is identified; positive-time annulus avoids the full direct-child carrier obstacle (all bodies, Stage 1, local-fill carriers and collars), and the entire annulus avoids fixed Clifford/B-wall obstacles. Both control bounds; no closed local-fill guard.
- **53D:** compatible actual punctured dual sphere + exact full incoming annulus on the selected wide body produces direct ChildB SmoothCap4D with finite double points, TopCapGood, full direct-child clearance, and transported signed filled pairings. cdxUltra25_round1_of_wide_sphereAnnuli gives the untouched V3 witness from a selected wide body, pointwise ChildA core-entry pieces, and actual ChildB sphere/annulus data, without the old universal Body conversion. The far-side sphere, full seam connection and ChildA filling remain needs. These children are for the existing selected wide body, not automatically for the new free Case-B shape.

## 4. Exact remaining critical path / disposition

1. The fixed-obstacle and all actual cap-core collision portions of a **free** low-sweep torus are resolved as above. The critical missing geometric datum is the exact attaching-neck seam to the selected initial finger and the full simultaneous family with literal body metadata. A freely deleted disk can enclose all linking hits, but its boundary may have a different meridional/winding class in the required complement from the original finger puncture; its normal framing must match. Neither Sard nor deletion of a patch establishes this relative compatibility. Additional actual Stage-1 and Stage-2 carrier clearances are not automatic.
2. SmoothDiffeo4D.pasteLocallyFinite can paste already constructed local diffeomorphisms on appropriately controlled pairwise disjoint supports; it does not produce the missing seam maps or prove the supports disjoint.
3. The clean wide-carrier route through 45, 46D, 52D, 53D still requires actual compatible ChildA/ChildB fillings when genus is positive. No named universal hypothesis is discharged.
4. The full-sweep or protected-patch containment assumptions cannot be inferred for arbitrary Stage-2 bodies. The global obstruction flag is NOT justified. Independent review confirmed the free-puncture/attached-shell distinction and rejected fixed-partner/targetless extrapolation.

## 5. Verification: exact target builds and printed dependency ledger

All targets below compiled via the required single-target slot-wrapper invocation; final exit 0 and fresh .olean checked against source mtime. Each printed endpoint's standard three dependencies were checked directly against its successful Lake target trace. No target source contains any prohibited whole-word token and no admission warning was accepted. Any benign target trace diagnostic is included verbatim. The 54A build also had a benign Mathlib module-system import advisory; no additional assumption resulted.


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52A_LowSweepStandardPuncture4D`

Build: **exit 0**; SHA256 `fc66234fc652edf1acc4a2926009f3a9bf130aac85ad7c2acf06e5cc4fa5ea8c`; 3 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_rotatedLowSweep_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_rotatedLowSweep_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_roundPuncturedLowSweep_clear_rawB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52B_OutCorTargetNecessity4D`

Build: **exit 0**; SHA256 `573bd325f6d65e55ad88ddcce8745b1af42362ea76c4d178bc42cc43aba8581d`; 7 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_crossingSlab_arbitrary_caps_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outCor_target_eligible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outCor_targetless_genus_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_crossingSlab_forces_genus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_outCor_body_of_targetless_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outCor_body_selection_independent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_universal_outCor_factory_of_targetless_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52C_LowSweepRimHomotopy4D`

Build: **exit 0**; SHA256 `b7a45e21643ec3091f8e6e29bbf02917abcc3f7ac9ceac1c5b3dcbde473a4f04`; 5 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweepLift_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_Brim_avoids_lowSweep' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_B_filling_of_rim_homotopy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_B_filling_of_close_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_movedLowSweep_hits_B_filling_of_close_inverse_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_52D_SelectedWideRegularExit4D`

Build: **exit 0**; SHA256 `3ea5185b68461687a407f2c825c683e8d7e498bf3f009f2f3e9c49e11c7fd435`; 2 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_regularExit_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_selected_regular_meridianExit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53A_LowSweepThickPuncture4D`

Build: **exit 0**; SHA256 `cc8610ce775c1d4a3bb6d09a2d83d5ccbcecc19ef2c9f731cc5c322a77e14b84`; 11 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweepRawObstacles_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_lowSweepBody_clear_fixedRaw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_roundPunctureDomain_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_lowSweepBodyMap_clear_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_rawB_clear_lowSweepBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepNormal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepNormal_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepNormal_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyMap_at' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyMap_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyMap_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53B_OutCorSelfTarget4D`

Build: **exit 0**; SHA256 `3a60a8a63df3336eacdc6c5439915844a2bbe3241f223dc2a019911bb7accfb0`; 2 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_open_region_avoids_countable_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_B_self_target_eligible' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53C_LowSweepProtectedPatch4D`

Build: **exit 0**; SHA256 `319d676ea564ac085583b281f6e6db3f9b093f2c0f087117d1e4d523b5cc901e`; 4 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_v3_innerB_clear_protected' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_Bcore_clear_allStage2Bodies' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_lowSweep_forced_unprotected_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_of_lowSweep_protected_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_53D_DirectSphereCap4D`

Build: **exit 0**; SHA256 `df8dd3e5a16e15dd9ccf81a9a0ce32ea11d9d01996526db8b242b68f0309aa43`; 5 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_sphere_clear_directCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_bB_sub_directCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_direct_childB_of_sphere_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_direct_childB_coreEntry_of_sphere_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1_of_wide_sphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_54A_FiniteHitRoundPuncture4D`

Build: **exit 0**; SHA256 `a42dc468eee7c56aa9b0b6b749276aef212b78a2b676c262742023f61f32c172`; 9 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_productStereo_openDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_productStereo_retained_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_productStereo_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_finite_ambient_hits_puncturable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_productStereo_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_productStereo_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_productStereo_avoids_poles' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_finite_hits_in_one_round_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_finite_lowSweep_hits_puncturable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign target diagnostic(s), verbatim from log:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_54A_FiniteHitRoundPuncture4D.lean:148:2: Try this: 
  letI̵

The goal is a proposition, so `let` is preferred over `letI`.
The difference between `let` and `letI` is that `letI` inlines the value.
But this is not relevant for proofs because of proof irrelevance.

Note: This linter can be disabled with `set_option linter.style.haveILetI false`
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_54C_LowSweepGenericTranslation4D`

Build: **exit 0**; SHA256 `9324c17730627b4c8bea60c6500543118c09444037e31cebcbc59b72b0bd4ca1`; 1 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_translated_lowSweep_finite_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_55A_LowSweepRegularity4D`

Build: **exit 0**; SHA256 `9d72b689348a9bf4785c65cd5c1e28449ea7ad1b47ab4b95b21aa435824f2d4a`; 4 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyInv_left' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyInv_smoothAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyMap_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepBodyMap_regular_model' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_55C_ActualBPuncturedSweep4D`

Build: **exit 0**; SHA256 `87ca212fb2c292ef80b9a15519aedd93c8aed5ed37f8f89e12341fb251d1a367`; 2 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_puncturedLowSweep_clear_smoothCarrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_puncturedLowSweep_clear_actualB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_56C_ActualBFixedEnvelope4D`

Build: **exit 0**; SHA256 `c730351537e584e04bfaace16bfbf451160cdd4a19d7f86a22722e033d724208`; 8 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_lowSweepFixedEnvelope_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweepFixedEnvelope_sub_ball4' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_envelope_contains_original' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_envelope_contains_par' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_envelope_contains_crescent' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_liftedEnvelope_clearances' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_actualB_puncturedSweep_fixed_envelopes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_57C_ActualBFreeThickSweep4D`

Build: **exit 0**; SHA256 `9cd717471ca5e770d129d797a63ff236735810eede3573f1bd12452990a9fe86`; 2 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_freeSweepBody_in_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_actualB_regular_freeSweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_58B_CountableTranslationTransverse4D`

Build: **exit 0**; SHA256 `d4d601c182380c8aac8ab49dd615c4392b5b66cc73e9a894359c72152f605e89`; 1 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_small_translation_transverse_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_58C_LowSweepGenericFamily4D`

Build: **exit 0**; SHA256 `65a2ac9c8b45f05f823ef20ab8a2d4041df58e0ee8e15e3e105f4899bbd8e9af`; 2 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_translated_lowSweep_finite_family_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_regular_freeSweep_clear_smoothFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_59C_AllRound1CoresFreeSweep4D`

Build: **exit 0**; SHA256 `62f038c66bd6342cda72c4c784e30c662659026e34d591e8511c0cb8fa5fcf09`; 1 exact printed endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_regular_freeSweep_clear_allRound1Cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Frozen integrity

- `BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185` (matches previous checkpoint).
- `BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136` (matches previous checkpoint).

No forbidden Git or Lake operations were used. All own source writes are inside CdxUltra25_* and this report only. No frozen definition, Pillar B file, or other lane was edited.

**Status:** SUB25_PARTIAL_THEOREMS_PROVED. Unrestricted frozen V3 remains open; k = 3. No global obstruction flag.

## Prior checkpoint (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — LOW-RADIUS CASE-B SWEEP, GLOBAL-IN-FILLING LINKING, STAGE-1.5 STABILITY, AND JOINT CHILD ENTRY

**MSG 27 continuation sprint disposition (2026-12-08 local):** 14 new exclusive-prefix modules, 55 printed theorem endpoints. **Neither unrestricted `V0Sub2_5_Stage2GropeResolution_V3` nor a universal 4D obstruction is proved. Do not set `GLOBAL_4D_OBSTRUCTION16_PROVED`.** Frozen `V0CanonicalInv2V3` and `V0Sub2_5_Stage2GropeResolution_V3` unchanged. Original Sub2.5 k = 3; do not decrement the project-wide named hypothesis count or claim F3-Sub2/Pillar-A closure. Pillar B untouched.

## Decisive Case-B finding

**The low-radius loophole is real for fixed obstacles, but not for the complete explicit torus after attaching the actual B filling.** In `46A_LowCoreEscapeSweep4D`, `cdxUltra25_lowSweep` is the smooth injective product-of-circles sweep with radial profile
`outCorT1Center α + (3/4) q`, first longitude variable, second unit direction `torusAntiE0`. It stays in the radius-four chart, avoids the complete original and model parallel tori and full B wall, fixed neck/slab and crescent, raw A framing, both model planes and Whitney quarter. It has exactly nonzero radial meridian winding (`cdxUltra25_lowSweep_caseB_winding`). Its raw B-core hits are below 63/128. Thus one cannot simply extend the fixed-obstacle part of OutCor_03 to remove the second-radius lower bound.

`49C_LowSweepLiftClear4D` lifts this **embedded full torus** to an actual corner with both strict control-diameter budgets and simultaneous clearance of all original thickenings, all full prepared A/B walls, all canonical lifted parallel tori at all corner labels, all fixed neck/slabs and crescents, and all lifted raw A framings, assuming the ordinary corner-chart disjointness. This is not clearance of arbitrary Stage-1 glued necks, actual pushed MA1/MB1 or foreign Stage-2 shells.

**New global-in-filling obstruction:** `47A_LowCoreSweepLinking4D` constructs a continuous global map into Euc 2, using the signed-radius equation of the explicit sweep and a cutoff to a nonzero constant beyond chart radius four. Every zero lies on the actual full sweep. The normalized B-rim image is an affine ellipse containing zero in its interior; the exact norm-preserving disk reparametrization and Brouwer theorem in `48A_LowCoreSweepCapObstruction4D` force every continuous B filling with the prescribed rim to meet that full sweep, **even if the filling leaves the chart altogether**. Its actual valid pushed B-core collision lies at a strict inner-half parameter. `cdxUltra25_no_v3_of_full_lowSweep` proves `IsEmpty (V0Round1WitnessV3Gen ...)` when the complete explicit sweep is contained in the specified branch body union. This uses literal inherited exact-dual-core disjointness, not a new Inv2 condition. `50A_RelativeLowSweepIsotopy4D` extends the same result to every ambient homeomorphism fixing the full prepared B wall pointwise, with no chart, displacement, or smoothness assumption on that homeomorphism or location of the arbitrary valid B filling.

**Puncture loophole remains:** `51A_RawLowSweepPuncture4D` proves that the entire model sweep and raw B core intersect in exactly one point with second radius < 63/128. Deleting that point's unique parameter preimage (or a larger patch containing it) avoids the entire raw B core. This is a precise demonstration why full-sweep linking is not a universal punctured-shell obstruction. The raw B core is not an admissible separated cap, and the puncture must still admit the exact prescribed framed finger/neck seam and avoid the actual pushed B cap. Arbitrary pushed caps need not have the unique raw-model intersection. Independent read-only mathematical audit of 46A/47A/48A confirmed the global cutoff, normalization, prescribed boundary hypothesis, and scope; it specifically rejected extrapolation to a deleted-patch shell.

## Other new Case-B / Stage-1.5 results

- `46B_MovingCoreBarrier4D`: simultaneous winding intersection with a continuously moving angular/radial barrier, with bounded angular targets and terminal radius beyond sweep bound.
- `46B_LowGraphCore4D` and `46B_LowGraphV3Scope4D`: if the actual pushed B core contains a continuous inner graph over second factor, with positive first radius and continuous bounded angle shift, fixed outside the low disk, then even a winding sweep reaching second radius zero has a T1/full B/slab/actual pushed-core hit. With the explicit retained-domain hypotheses this contradicts the literal punctured body, and proves emptiness of the graph-carrying V3 witness subtype. No inference that every pushed B core is such a graph or every body contains such a sweep.
- `46B_GraphPolarLift4D`: the graph's angular lift and bounded radial/angle data are derived, using the Circle covering on contractible Euc 2, rather than assumed. `cdxUltra25_caseB_actual_nonzero_graph_hit` needs only a continuous nonzero graph fixed to the raw first vector on the outer band and the actual graph containment, plus the winding sweep hypotheses. This covers genuine moved cores, not arbitrary nongraph fillings.
- `46C_RobustBBRepairObstruction4D`: `cdxUltra25_no_caseA_small_BB_repair` proves that an actual generic transverse B-B pair hit or B self-hit implies a positive metric displacement threshold. For **every** replacement legal sep' and generic family G', pointwise B-core motion below that threshold prevents all-Case-A selection. This does not require confinement in the old framing carriers or the specific crossing-slab model. It is not a global obstruction to large Stage-1.5 maneuvers and is not a statement comparing the threshold to the control-radius function.

## Direct wide joint route (literal frozen target, conditional)

- `46D_DirectChildMeridianCollar4D`: `cdxUltra25_direct_wide_meridian_collar` constructs the actual selected B-child framed radial entry collar, injective and positive-time disjoint from all selected Stage-2 bodies; avoids full b_B, all S1, actual local-fill grope carriers, source own/foreign collars, separated MA/exact dual and crescent; both budgets. No closed-local-fill or whole-open-chart external guard. It is local entry, not the far-side cap.
- `46D_DirectChildThin4D`: open-core clearance and a positive-thickness compatible outer framed entry against a closed obstacle suffice for normal thinning to full open framing clearance. Extended core, double points and all TopCapGood pairings/sign facts preserved.
- `46D_JointCoreEntryClosure4D`: the actual closed obstacle union and per-cap core-and-entry certificates give the selected `CdxUltra25WideDirectCaps`; the previously compiled 45 route gives the literal V3 witness. The global endpoint `cdxUltra25_sub25V3_of_initial_or_joint_coreEntry` outputs the untouched `V0Sub2_5_Stage2GropeResolution_V3` from a single disjunctive hypothesis on each original input: initial joint-core injectivity OR an existential joint G/Sel/ρ/V/W/GN/B and independent pointwise selected ChildA/B core-entry caps. It avoids the old universal body/child factory quantifier, and requires no extra all-Case-A assertion once actual wide geometry is supplied. **The new hypothesis is not discharged.** It is a sharper clean interface, not closure of a named universal hypothesis.

## Exact remaining critical path and handoff

1. A legal Case-B shell with a prescribed puncture and exact seam (or a genuinely non-T1-linking reroute) must clear the **actual** pushed M_B1 and all other actual carriers; the complete low sweep cannot be rescued merely by pushing B, nor by ambient moves relative to b_B. A deleted patch containing the linking hit is a concrete candidate loophole only if its framed seam can be connected to the prescribed finger in the actual complement. The graph and sweep assumptions above do not follow from frozen V3.
2. A Stage-1.5 all-Case-A repair cannot be arbitrarily metric-small at a genuine transverse B-B/self crossing; a large controlled repair or a different choice of caps would require genuinely new geometry.
3. The new joint wide-core-entry interface reduces the child problem to actual compatible distant fillings and Whitney/TopCapGood data. Neither the selected positive-genus ChildA nor ChildB filling is established for every unresolved input.
4. No theorem negating `Sub25SealConcreteBodyFactory sub25SealOutCorSpec` for its unrestricted `∀ sep G Sel` quantification is obtained. Its cert does not require the full low sweep or the graph-and-retained-domain conditions. Do not use these obstructions to falsify the universal factory or the frozen V3 statement without further evidence.

## Verification and exact build/axiom record

All 14 target builds exit 0, only the prescribed slot wrapper and single target used; 55 exact printed axiom lists, each strictly `[propext, Classical.choice, Quot.sound]`. Zero prohibited whole-word source tokens (including comments), zero admission warnings; 4 benign import warnings (GraphPolarLift only). 13 targets independently revalidated; 51A verified on its final successful fresh single-target build. No forbidden Git/lake operations, edits to frozen files, or edits to other lanes. Frozen hash check matches prior checkpoint:

- V0_03B: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
- V0_03C: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D`

Exit **0**. Build completed successfully (4157 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:246:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_norms' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:247:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_contDiff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:248:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:249:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_ball4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:250:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_radialExterior' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:251:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_slab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:252:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_rawCore_hit_low' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:253:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_clear_fixedModel' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46A_LowCoreEscapeSweep4D.lean:254:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_caseB_winding' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D`

Exit **0**. Build completed successfully (4203 jobs). Target warnings: 4.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean:221:0: 'Poincare4DModern.Core.cdxUltra25_exists_graph_polar_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean:222:0: 'Poincare4DModern.Core.cdxUltra25_caseB_actual_nonzero_graph_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign target warning lines:

```text
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean: imports `Mathlib.Analysis.SpecialFunctions.Complex.Circle` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean: imports `Mathlib.Topology.Homotopy.Lifting` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean: imports `Mathlib.Analysis.Convex.Contractible` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_GraphPolarLift4D.lean: imports `Mathlib.Analysis.Normed.Module.Connected` from package `mathlib`, which is designed for use with the module system; consider adding `module` to the start of this file
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphCore4D`

Exit **0**. Build completed successfully (4177 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphCore4D.lean:295:0: 'Poincare4DModern.Core.cdxUltra25_low_profile_angle_transport' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphCore4D.lean:296:0: 'Poincare4DModern.Core.cdxUltra25_caseB_hits_low_graph' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphV3Scope4D`

Exit **0**. Build completed successfully (4178 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphV3Scope4D.lean:223:0: 'Poincare4DModern.Core.cdxUltra25_no_punctured_body_of_low_graph_sweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphV3Scope4D.lean:224:0: 'Poincare4DModern.Core.cdxUltra25_caseB_actual_low_graph_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_LowGraphV3Scope4D.lean:225:0: 'Poincare4DModern.Core.cdxUltra25_no_v3_of_low_graph_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_MovingCoreBarrier4D`

Exit **0**. Build completed successfully (4176 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46B_MovingCoreBarrier4D.lean:121:0: 'Poincare4DModern.Core.cdxUltra25_moving_core_sweep_hits_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D`

Exit **0**. Build completed successfully (4200 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D.lean:416:0: 'Poincare4DModern.Core.cdxUltra25_robust_crossing_disks_intersect' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D.lean:417:0: 'Poincare4DModern.Core.cdxUltra25_metric_crossing_stability' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D.lean:418:0: 'Poincare4DModern.Core.cdxUltra25_transverse_caps_local_repair_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D.lean:419:0: 'Poincare4DModern.Core.cdxUltra25_transverse_self_small_repair_hits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46C_RobustBBRepairObstruction4D.lean:420:0: 'Poincare4DModern.Core.cdxUltra25_no_caseA_small_BB_repair' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildMeridianCollar4D`

Exit **0**. Build completed successfully (4245 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildMeridianCollar4D.lean:143:0: 'Poincare4DModern.Core.cdxUltra25_direct_exit_rescale' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildMeridianCollar4D.lean:144:0: 'Poincare4DModern.Core.cdxUltra25_direct_wide_meridian_collar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D`

Exit **0**. Build completed successfully (4246 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D.lean:137:0: 'Poincare4DModern.Core.cdxUltra25_thinNormal_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D.lean:138:0: 'Poincare4DModern.Core.cdxUltra25_thin_open_child_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D.lean:139:0: 'Poincare4DModern.Core.cdxUltra25_topCapGood_of_core_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_DirectChildThin4D.lean:140:0: 'Poincare4DModern.Core.cdxUltra25_good_child_of_core_and_framed_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D`

Exit **0**. Build completed successfully (4250 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D.lean:198:0: 'Poincare4DModern.Core.cdxUltra25_directChildCarrierObs_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D.lean:199:0: 'Poincare4DModern.Core.cdxUltra25_directChildCap_of_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D.lean:200:0: 'Poincare4DModern.Core.cdxUltra25_directCaps_of_coreEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D.lean:201:0: 'Poincare4DModern.Core.cdxUltra25_round1_of_wide_coreEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_46D_JointCoreEntryClosure4D.lean:202:0: 'Poincare4DModern.Core.cdxUltra25_sub25V3_of_initial_or_joint_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D`

Exit **0**. Build completed successfully (4174 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:263:0: 'Poincare4DModern.Core.cdxUltra25_disk_extension_hits_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:264:0: 'Poincare4DModern.Core.cdxUltra25_lowLinkFun_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:265:0: 'Poincare4DModern.Core.cdxUltra25_lowLinkFun_zero_on_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:266:0: 'Poincare4DModern.Core.cdxUltra25_lowLinkFun_positive_far' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:267:0: 'Poincare4DModern.Core.cdxUltra25_lowGlobalLink_on_ball3' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:268:0: 'Poincare4DModern.Core.cdxUltra25_lowGlobalLink_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_47A_LowCoreSweepLinking4D.lean:269:0: 'Poincare4DModern.Core.cdxUltra25_lowGlobalLink_zero_on_sweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D`

Exit **0**. Build completed successfully (4177 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D.lean:243:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_every_B_filling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D.lean:244:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_validB' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D.lean:245:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_hits_validB_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_48A_LowCoreSweepCapObstruction4D.lean:246:0: 'Poincare4DModern.Core.cdxUltra25_no_v3_of_full_lowSweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D`

Exit **0**. Build completed successfully (4158 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D.lean:181:0: 'Poincare4DModern.Core.cdxUltra25_lowSweepSet_sub_ball4' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D.lean:182:0: 'Poincare4DModern.Core.cdxUltra25_corner_lift4_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_lift_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D.lean:184:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_lift_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_49C_LowSweepLiftClear4D.lean:185:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_lift_clear_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_50A_RelativeLowSweepIsotopy4D`

Exit **0**. Build completed successfully (4178 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_50A_RelativeLowSweepIsotopy4D.lean:86:0: 'Poincare4DModern.Core.cdxUltra25_relativeLowSweep_hits_every_B_filling' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_50A_RelativeLowSweepIsotopy4D.lean:87:0: 'Poincare4DModern.Core.cdxUltra25_no_v3_of_relativeLowSweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D`

Exit **0**. Build completed successfully (4158 jobs). Target warnings: 0.

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D.lean:138:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_rawB_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D.lean:139:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_rawB_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D.lean:140:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_rawB_singleton' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_51A_RawLowSweepPuncture4D.lean:141:0: 'Poincare4DModern.Core.cdxUltra25_lowSweep_rawB_delete_one' depends on axioms: [propext, Classical.choice, Quot.sound]
```

## Prior checkpoint (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — CASE-A DIRECT CARRIER ASSEMBLY; BROAD CASE-B SWEEP OBSTRUCTION; FULL V3 OPEN

**Continuation sprint disposition (2026-12-08):** Added 30 exclusive-prefix compiled modules and 82 independently printed endpoints. The most important new result is an actual bridge from internal wide Case-A geometry to the untouched frozen `V0Round1WitnessV3` **without requiring the old full closed-local-fill ball guard**. The old universal three-factory decomposition is unsuitable for nonempty parallel inputs; the selected concrete route is the proper interface. Actual positive-genus ChildA/ChildB completion remains open. No theorem here establishes a shape-free universal obstruction, so **do not set `GLOBAL_4D_OBSTRUCTION16_PROVED`**. No unrestricted original assembly piece is CLOSED; the original k = 3 is unchanged. Do not decrement the project-wide six-hypothesis count on the basis of this sprint.

**Verification:** All 30 new targets revalidated individually through the specified slot wrapper, exit 0; 82 exact printed axiom lists, all strictly `[propext, Classical.choice, Quot.sound]`. Zero prohibited whole-word source tokens in these modules, zero proof-admission warnings; 2 benign target warning entry/entries. Including the previous audited checkpoint: 90 exclusive-prefix modules and 315 printed endpoints (prior audit retained verbatim below). No global build, forbidden Git commands, frozen/interface edits, or other lane file edits.

## Decisive new mathematical and formal results

### A. Direct freeze-preserving assembly: the closed local-fill guard is not required by V3 itself

- **`35_WideBoundaryLimitGuard4D`**, `36_SelectedLimitGlobalPlan4D`, `37_LiteralBodySelectedLimit4D`: Localized the old extra hypothesis `V0Stage1ClosedLocalFillClear S1` to a compact unit-normal limit locus of the bumped outside-T1 chart *only at selected partner tori*. `cdxUltra25_fingerShellBodies_of_caseA_limitClear` constructs the actual literal `Extra05ESub25BodyData G` in this regime. The limit criterion is a sufficient clearance condition, not a consequence of arbitrary V3 input.
- **`38_LocalFillVerticalContact4D`**: `cdxUltra25_selectedLimitClear_iff_vertical` identifies exactly the residual contact set for that guard. The local-fill open puncture ball and entire puncture rim are already excluded by the literal Stage-1 handoff; any contact of an exposed parallel torus with a closed local-fill ball must lie over the strict puncture interior with normal norm exactly 1.
- **`40_CarrierOnlyStage2Assembler4D`**: `cdxUltra25_stage2_of_carrier_branches_with_children` constructs the actual `SwarmTorusStage2BranchHandoff` preserving exact children. It replaces the *intermediate* resolution's full local-fill open-ball avoidance by avoidance of the actual union of local-fill grope carriers. This is a new admissible assembler; no old definition changed.
- **`41_CarrierOnlyV3Assembly4D`**: `cdxUltra25_round1_of_carrier_resolution` constructs the actual frozen V3 witness from this carrier-only resolution, exact body budget/clearance and selected top-cap properties. All local-fill branch witness fields, closed pairing union and inherited original fields are discharged.
- **`42_WidePushedBranch4D`**, `43_WideDirectCaps4D`, `44_WideCarrierResolution4D`: Direct pushed branch constructor and exact body/open-cap/child identities; embedded (zero-genus) top-cap properties follow from actual internal body, while positive-genus cap properties transport by exact framing and extMap equality. `cdxUltra25_directWideCarrierResolution` builds the carrier-only resolution from actual wide bodies and the selected `CdxUltra25WideDirectCaps` package. No full closed or open local-fill ball avoidance is imposed on the outer shell.
- **`45_WideDirectRound1Closure4D`**: The two strongest positive endpoints are `cdxUltra25_round1_of_wide_direct_caps` and `cdxUltra25_round1_caseA_of_direct_child_provider`. The latter actually chooses the wide body using `cdxUltra25_exists_wideBody_from_caseA` under literal V0 Stage-1 clearance plus all-Case-A selection, then builds the exact frozen V3 witness given *actual* child caps for the chosen geometry. No `V0Stage1ClosedLocalFillClear`, `cdxUltra25_selectedLimitClear`, arbitrary literal-body child factory or extra frozen output guard. **This is conditional only on the explicit selected positive-genus cap geometry and all-Case-A selection.** It is not an unconditional proof of the target.

The direct constructive chain is:

`28_WideBodyFromCaseA4D` → `42_WidePushedBranch4D` + `43_WideDirectCaps4D` → `44_WideCarrierResolution4D` → `40_CarrierOnlyStage2Assembler4D` + `41_CarrierOnlyV3Assembly4D` → `45_WideDirectRound1Closure4D`.

### B. Child cap progress and exact scope of the old factory obstruction

- `35Child_GuardedFactoryScope4D`: literal guarded body construction + genuine parallel branch proves **negation of the unrestricted universal ChildA factory** (`cdxUltra25_guarded_childAFactory_false_of_par`). This is an interface-level contradiction in the old over-quantified piece, corroborating sibling Cdx25P1 factory incompatibility, **not** a contradiction to the existence of a selected-body V3 witness. The older conditional bridge using universal ChildA cannot be interpreted as a viable positive-genus construction on that input.
- `35Child_LiteralWideMetadata4D`, `35Child_SelectedLongitude4D`, `35Child_TightGlobalPlan4D`, `35Child_TightWidePlan4D`, `35Child_TightLimitPlan4D`, `35Child_SelectedBodyLimit4D`: actual selected literal body retains exact genus equivalences, both basis maps, target labels, tight τ/φ/s parameters and closed carrier union. Longitude attaching region is contained in the correct actual `sep.M_B1` framing for the selected Case-A partner. Full longitude cap taper/pairing is not proved.
- `35Child_DirectSelectedCapPieces4D`: exact V3 conditional assembly from selected body and local taper / actual punctured dual sphere / exterior annulus pieces; no universal ChildA/B quantification over unrelated bodies.
- `35Child_SelectedMeridian4D`, `35Child_MeridianShrink4D`, `35Child_MeridianForeignClear4D`, `35Child_MeridianOwnBody4D`, `35Child_MeridianAllBodyClear4D`: actual full framed meridian exit with a uniform positive shrinking radius, avoiding **all actual selected Stage-2 bodies**, including own retained base and glued neck/other tori. No closed-local-fill-ball guard is needed for the all-body exit clearance statement.
- `39_MeridianExitAnnulus4D`, `39_MeridianExitLift4D`: a smooth, injective regular ambient model annulus on an open neighborhood, lifted to actual glued wide meridian **with exact full framed endpoint**. Both budgets, full B and fixed obstacle clearance, and open-annulus avoidance of raw closed shell are proved. The full nonlocal continuation through the tapered Stage-1 corridor to the punctured dual sphere is not compiled; matching core endpoints alone is insufficient for framed annulus gluing.

### C. Case-B obstruction extends well beyond the original 2D sealed meridian, but remains conditional

- `35B_ArbitraryWindingSweep4D`: arbitrary mixing of two lifted angles, any nonsingular winding matrix; periodic equivariance gives bounded error and forces retained full-B collision.
- `36B_WideChartWinding4D`: extends normal radius from 5/4 to <4 with root-specific chart agreement and an exact conditional `IsEmpty (V0Round1WitnessV3Gen ...)` for actual retained open bodies containing this sweep.
- `37B_PositiveRadialBranchObstruction4D`: removes numerical upper norm bound: the lower antipodal root has both coordinates negative, and the ordinary positive radial coordinate branch automatically forces both > -4, yielding full-B collision. Only ordinary positive radial branch and analytic chart agreement at the lower antipodal retained points are used. Thus merely enlarging a full-rank-winding shell in the same agreeing lifted-chart geometry cannot supply the desired detour.
- `35_GlobalSweepBarrier4D`, `35_GlobalSweepV3Scope4D`: general 3D simultaneous-zero argument for a two-angle/radial-profile sweep, arbitrary angular mixing and continuous radial profile, no graph/extension-collar restriction. Fixed-obstacle collision requires a strict second-radius bound; retained-domain inclusion and lifted winding deviations are explicit. The wrapper `cdxUltra25_global35_no_v3_of_generalSweep` rules out V3 witnesses containing these sweeps. None proves that arbitrary V3 punctured surfaces must possess that winding/lift or remain in the chart / radial range. Therefore universal obstruction remains unproved.

## Exact remaining obligations

1. **Unrestricted selection/body geometry:** B-B and B-self intersections cannot be eliminated by preferred selection alone (previous exact iff). The widened Case-A construction handles every all-Case-A selected family; unrestricted V3 still needs a genuinely different Case-B construction, or a shape-free obstruction / proof of a suitable B-core-separation theorem. The new winding results exclude a broad *specified class*, not arbitrary relative surface topology.
2. **Actual selected positive-genus ChildA:** construct longitude cap taper, actual clearance and Whitney pairings in the selected target framing. The attaching-region containment is verified, not a cap existence proof.
3. **Actual selected positive-genus ChildB:** local full framed exit and all-body clearance verified; build the remaining nonlocal framed corridor with matching intermediate turn/endpoint, exact dual sphere and full controlled cap pairing. The exact V3 assembler now needs only actual grope carrier avoidance, not an artificial full closed-local-fill obstacle.

No change to `V0CanonicalInv2V3` or `V0Sub2_5_Stage2GropeResolution_V3`; do not conflate conditional constructions/obstructions with unconditional closure.

## New sprint exact build / axiom audit

Each new module below was revalidated **individually** using the prescribed wrapper and exact single-target `lake build` command. Axiom outputs are the literal text printed by Lean (including line wrapping). Dependencies were read-only. Source hashes bind the final checked files. Prior audit follows this new block.

### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35B_ArbitraryWindingSweep4D`

Build: **exit 0**; Build completed successfully (4156 jobs).; target warnings: 0; expected/actual printed endpoints: 3/3; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `0be4e2f10efdd42acb94814ed5d3672dcffedc43fdc8befb2c7fb453a22514dc`

```text
'Poincare4DModern.Core.cdxUltra25_windingLift_bounded_error' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_windingLift_simultaneous_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_windingLift_hits_full_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_DirectSelectedCapPieces4D`

Build: **exit 0**; Build completed successfully (4273 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `8a8a4c14f3fad08876073c96293f5e8f010f33392366495bc47a49d341012b02`

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_selectedLimit_tapers_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1_of_selectedLimit_tapers_dual_annuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_GuardedFactoryScope4D`

Build: **exit 0**; Build completed successfully (4250 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `fc691046093cce64f7a9bdaa0fc3b80898abb91e048b97831255a00930bfc65e`

```text
'Poincare4DModern.Core.cdxUltra25_guarded_childAFactory_forces_noPar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_guarded_childAFactory_false_of_par' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_LiteralWideMetadata4D`

Build: **exit 0**; Build completed successfully (4215 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `70f1eb80d24a84f14268642688fd8c002b97fb437b4a7905b8e0a882f57de66b`

```text
'Poincare4DModern.Core.cdxUltra25_literal_branch_of_wide_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_literal_body_of_wide_metadata' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianAllBodyClear4D`

Build: **exit 0**; Build completed successfully (4227 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `d1f217fde503f85cf7d9704d8a2e8c341df4a77f1ef49908f9f6c1a6ff953f30`

```text
'Poincare4DModern.Core.cdxUltra25_selected_wide_meridian_exit_clear_allBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianForeignClear4D`

Build: **exit 0**; Build completed successfully (4225 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `c9a5d1151697164e8e6a7b34ccc4fe217cb2462c45ff8c1b783fbcf272167564`

```text
'Poincare4DModern.Core.cdxUltra25_basisB_model_far' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_selected_wide_meridian_exit_clear_foreign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianOwnBody4D`

Build: **exit 0**; Build completed successfully (4226 jobs).; target warnings: 0; expected/actual printed endpoints: 3/3; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `221223806a9d46b8d84d9dba1d7034d51feb4857e328dd2d11cd3d907029c8a8`

```text
'Poincare4DModern.Core.cdxUltra25_nearPuncture_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_glued_torus_sub_near_or_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_meridian_boundary_disj_retained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_MeridianShrink4D`

Build: **exit 0**; Build completed successfully (4224 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `995f888dd0f4f10d1454bcbb54e2c079aaca6808012a2bbd3bbfa9a45aa18c64`

```text
'Poincare4DModern.Core.cdxUltra25_wide_framed_exit_shrink_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedBodyLimit4D`

Build: **exit 0**; Build completed successfully (4271 jobs).; target warnings: 0; expected/actual printed endpoints: 3/3; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `da8b236b3dc2cd56fddee74bb50301ff912696ef67d7151a3192bcb090ce662c`

```text
'Poincare4DModern.Core.cdxUltra25_exists_selectedWideBodyData_limitClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_selectedWideBody_union_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1_of_selectedLimit_and_selectedChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedLongitude4D`

Build: **exit 0**; Build completed successfully (4241 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `5f9931f59eb7f85ce63e75185e173a12dae1c22e664c78b32b567f805aa587dd`

```text
'Poincare4DModern.Core.cdxUltra25_selected_wide_longitude_sub_MB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_literal_wide_body_with_longitude_contained' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_SelectedMeridian4D`

Build: **exit 0**; Build completed successfully (4223 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `346af4606f0b90a10170dfe5247f646ca70df8a7d6e108c5e02b25426c95a147`

```text
'Poincare4DModern.Core.cdxUltra25_selected_wide_meridian_exit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightGlobalPlan4D`

Build: **exit 0**; Build completed successfully (4158 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `e8b96efe17fb7b4a54622235379cd7aa7a2034f77f0f73083907716341adf08c`

```text
'Poincare4DModern.Core.cdxUltra25_exists_globalShellPlan_small_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightLimitPlan4D`

Build: **exit 0**; Build completed successfully (4248 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `41c3f07bcc4017784c7620ebdfdb861f95f550cc292ba9ccda149b47fa0d3ae4`

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan_limitClear_tight' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35Child_TightWidePlan4D`

Build: **exit 0**; Build completed successfully (4211 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `8ac68fa8e33045b9d2e7c4df743c7a8534278e418b3414828347f8ce989a9009`

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan_with_tight_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_GlobalSweepBarrier4D`

Build: **exit 0**; Build completed successfully (4157 jobs).; target warnings: 1; expected/actual printed endpoints: 4/4; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `89fa90fe879dabc2ec0122a9c7d170ef66b71b7e61c88e8586400cd676a4050c`

```text
'Poincare4DModern.Core.cdxUltra25_global35_box_simultaneous_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_global35_sweep_hits_barrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_global35_general_caseB_profile_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_global35_general_caseB_hits_fixedObstacles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign target warnings, verbatim:

```text
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_GlobalSweepBarrier4D.lean:41:6: Variable name `i` is not explicitly referenced.
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_GlobalSweepV3Scope4D`

Build: **exit 0**; Build completed successfully (4176 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `2e147d7118f8bf68a17b8ce8a954b1a7b6a0eadaa12fb799b01b83b5e322ac60`

```text
'Poincare4DModern.Core.cdxUltra25_global35_no_v3_of_generalSweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_35_WideBoundaryLimitGuard4D`

Build: **exit 0**; Build completed successfully (4244 jobs).; target warnings: 0; expected/actual printed endpoints: 5/5; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `ec5868a366dfa54c58fefdc89ba925751a18406d58cea70b903bba6b2377720d`

```text
'Poincare4DModern.Core.cdxUltra25_wideLimitMap_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideLimitParams_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBoundaryLimit_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBoundaryLimit_subset_exposed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideCaseA_clear_limit_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36B_WideChartWinding4D`

Build: **exit 0**; Build completed successfully (4157 jobs).; target warnings: 0; expected/actual printed endpoints: 5/5; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `3d0fa0ce299bff56c3a1f9c26728c330bb4b318c2331d905a7eabdc0f4dda804`

```text
'Poincare4DModern.Core.cdxUltra25_torusInv_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_par_map_wide_negative_chord' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_antipode_hits_full_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_windingSweep_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_of_wide_windingSweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_36_SelectedLimitGlobalPlan4D`

Build: **exit 0**; Build completed successfully (4245 jobs).; target warnings: 0; expected/actual printed endpoints: 3/3; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `ba78fefd04f05406f6e0a0bd682b3224d01c02a64acb276df474cc2449d4c0bb`

```text
'Poincare4DModern.Core.cdxUltra25_selectedLimitClear_of_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_selectedLimit_clear_ext' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan_limitClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_37B_PositiveRadialBranchObstruction4D`

Build: **exit 0**; Build completed successfully (4158 jobs).; target warnings: 0; expected/actual printed endpoints: 5/5; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `fe76ef785cdff35d9e08558dd44c03bdcebe2d0b197b9e13d6eccd791393317c`

```text
'Poincare4DModern.Core.cdxUltra25_bounded_lift_lower_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_windingLift_lower_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_par_map_negative_chord_box' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_box_antipode_hits_full_bB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_positive_radial_winding_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_37_LiteralBodySelectedLimit4D`

Build: **exit 0**; Build completed successfully (4246 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `eeebd44ef7c9c1470707001397ce38b90e2a9df24e07e1dcc2156c3421c26661`

```text
'Poincare4DModern.Core.cdxUltra25_fingerShellBodies_of_caseA_limitClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_38_LocalFillVerticalContact4D`

Build: **exit 0**; Build completed successfully (4247 jobs).; target warnings: 0; expected/actual printed endpoints: 3/3; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `8e8c87532d2b85205f2585174eb875bd8796c1d2c73ee701fd16947de433704a`

```text
'Poincare4DModern.Core.cdxUltra25_puncture_rim_mem_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exposed_localFill_contact_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_selectedLimitClear_iff_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D`

Build: **exit 0**; Build completed successfully (4221 jobs).; target warnings: 1; expected/actual printed endpoints: 6/6; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `9d5853352fb829ede3bf179d2f3398faf40637e2bdac47917f9089d83aa1a6b0`

```text
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulusDom_open' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_annulus_sub_exitDom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulus_regular' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulus_outer' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulus_inner' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulus_open_disj_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign target warnings, verbatim:

```text
warning: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitAnnulus4D.lean:193:54: Variable name `hd` is not explicitly referenced.
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_39_MeridianExitLift4D`

Build: **exit 0**; Build completed successfully (4229 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `378e43ff2bcb4630e237aa64b7539201778a1d46f04b5eaeff909db63e57879e`

```text
'Poincare4DModern.Core.cdxUltra25_meridianExitAnnulus_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_actual_wide_meridianExitAnnulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_40_CarrierOnlyStage2Assembler4D`

Build: **exit 0**; Build completed successfully (4224 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `3eb0b3fbd72dfe10b5bd163ecbe121f81f743ed835beb55d1ff4312e887523fb`

```text
'Poincare4DModern.Core.cdxUltra25_stage2_of_carrier_branches_with_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_41_CarrierOnlyV3Assembly4D`

Build: **exit 0**; Build completed successfully (4227 jobs).; target warnings: 0; expected/actual printed endpoints: 1/1; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `b8945f77cd66e0ada2294e2b3314ee5ff51527f09ab47a2bac6d29567ba8ccd4`

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_carrier_resolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_42_WidePushedBranch4D`

Build: **exit 0**; Build completed successfully (4211 jobs).; target warnings: 0; expected/actual printed endpoints: 9/9; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `d9c2f29e54f3694437b72f9ae386b0b61ace88793b5c6fc176ca2554815153a7`

```text
'Poincare4DModern.Core.cdxUltra25_wide_bodyEnv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_openBody_clear_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wide_zero_openCaps_disj_lower' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush_bodyEnv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush_openCapsEnv_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush_openCapsEnv_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush_children_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePush_children_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_43_WideDirectCaps4D`

Build: **exit 0**; Build completed successfully (4228 jobs).; target warnings: 0; expected/actual printed endpoints: 5/5; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `a7d9d5f7a47c1ab5b2e2a5a68b911ad9e3bde434a5ff969041c3b77a92964c88`

```text
'Poincare4DModern.Core.cdxUltra25_topCapGood_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBody_open_clear_fullB' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBody_range_of_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBody_basis_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBody_embedded_topGood' depends on axioms: [propext, Classical.choice, Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_44_WideCarrierResolution4D`

Build: **exit 0**; Build completed successfully (4230 jobs).; target warnings: 0; expected/actual printed endpoints: 4/4; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `b85d4cb0558920d34ee5fbc1cc126d88629ae5d67658c93bcec84414c86b2aa9`

```text
'Poincare4DModern.Core.cdxUltra25_directWidePush_bodyEnv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_directWidePush_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_directWideCarrierResolution' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_directWideCarrierResolution_push' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_45_WideDirectRound1Closure4D`

Build: **exit 0**; Build completed successfully (4231 jobs).; target warnings: 0; expected/actual printed endpoints: 2/2; whole-word forbidden source tokens: 0; audit: **PASS**.

SHA-256: `0b403c0548ca353c192c80a27ee7f6c77a9052cf38ca3540a7e9528cff27a95e`

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_wide_direct_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1_caseA_of_direct_child_provider' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```


## Frozen integrity

- `BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
- `BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`

Both match the previous checkpoint exactly.

---

## Previous sprint audit (preserved verbatim)

# SUB25_PARTIAL_THEOREMS_PROVED — LITERAL CASE-A BODY WITH EXPLICIT GUARDS; FULL V3 OPEN

**Final sprint disposition:** A genuine wide, seam-compatible Case-A Stage-2 body family has been constructed, including matched finger necks, global pairwise disjointness, and full (not thinned) B-wall clearance. The literal frozen assembly body type `Extra05ESub25BodyData G` is now inhabited for all-Case-A selection under the explicit extra `V0Stage1ExtClear S1` and `V0Stage1ClosedLocalFillClear S1` hypotheses. The frozen round-1 V3 witness is constructed without any shell/child factory in the jointly injective initial-core regime, and conditionally for the selected positive-genus Case-A regime when both child-cap factories are supplied.

**Neither universal Case A nor universal Case B was proved.** Do not mark `Extra05ESub25_FingerShellBodies`, `V0Sub2_5_Stage2GropeResolution_V3`, or either child factory CLOSED for arbitrary frozen inputs. Original three-piece reduction remains **k = 3**. Do **not** set `GLOBAL_4D_OBSTRUCTION16_PROVED`. No frozen statement was changed.

**Verification:** 60 exclusive-prefix modules (including 3 structure/interface-only modules), 233 independently printed public theorem/lemma endpoints, all successful single-target builds or dependencies built under the required single-target wrapper. Every printed axiom list is exactly `[propext, Classical.choice, Quot.sound]`; zero forbidden code tokens, zero proof-admission warnings, 4 benign linter entries. Both frozen file SHA-256 hashes match the earlier checkpoint. See the full current audit following the historical checkpoints.

## Executive handoff — strongest results

| Module suffix (all `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_`) | Exact principal theorem(s), namespace `Poincare4DModern.Core` | Scope |
|---|---|---|
| `21_InitialNoHitClosure4D` | `cdxUltra25_round1_of_initial_joint_inj` | Actual frozen V3 witness from joint initial-core injectivity; no child factories required, genus zero. |
| `ShellPreferredSelection4D` | `cdxUltra25_sub25_caseA_targets_iff` | For a fixed generic family, all-Case-A partner selection exists iff the B-only collective core map is injective. A-B hits can keep A; B self-hits and B-B pair hits cannot be avoided by selection alone. |
| `27_CaseAGenericFromBCores4D` | `cdxUltra25_exists_generic_caseA_of_initial_B_cores` | Actual generic cap perturbation preserving initial B collective injectivity; does not require initial A-core injectivity. This is a sufficient hypothesis, not a consequence of frozen input. |
| `26_WideGlobalPlan4D` | `cdxUltra25_exists_wideGlobalPlan_with_margin`, `cdxUltra25_exists_wideGlobalPlan` | Joint seam-compatible external shell charts, full B union and Stage-1 clearance, fixed obstacles and foreign shell separation, both control budgets. The additional positive normal margin can be specified before selection. |
| `ShellWideGlobalGN4D`, `ShellWideGluedClear4D` | `cdxUltra25_exists_wideGluedNeckAndOuterData`, `cdxUltra25_wideGlued_shell_clear_fullB_stage1`, `cdxUltra25_wideGlued_shell_clear_round1`, `cdxUltra25_wideGlued_shell_pairwise` | Actual thick punctured tori with original-relative seams, matched necks, full B clearance including neck, MA1/exact dual/crescent/local-fill carrier clearance and mutual disjointness. |
| `28_WideBodyFromCaseA4D` | `cdxUltra25_exists_wideBody_from_caseA` | Actual globally disjoint compact internal body family on literal V0 Stage-1 clearance, with only all-Case-A selection as added assumption; outer clearance of full closed local-fill balls is not a field of this internal type. |
| `30_LiteralWideBody4D`, `31_ClosedLocalShellGuard4D`, `32_GuardedWideGlobalPlan4D` | `cdxUltra25_literal_body_of_wide`, `cdxUltra25_wideCaseA_clear_target_ext_of_closedLoc`, `cdxUltra25_exists_wideGlobalPlan_closedLoc` | Converts actual family to the literal original body type. Full external-obstacle guard includes closed local-fill balls; choose normal radii uniformly with additional margin, transfer guard from target to source using Stage-1 and collar clearances. |
| **`33_CaseABodyClosedLoc4D`** | **`cdxUltra25_fingerShellBodies_of_caseA_closedLoc`**, **`cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc`** | **Literal `Nonempty (Extra05ESub25BodyData G)`**, with all body geometry, full B-wall avoidance outside the seam, arm/shell intersection and envelope fields. Second theorem actually chooses G and Sel from initial B-core injectivity. No positive-genus child assumption used in the body construction. |
| `34_CaseAConditionalRound1Closure4D` | `cdxUltra25_round1_of_initial_B_cores_closedLoc_children` | Actual body + supplied original ChildA and ChildB factory proofs -> actual `V0Round1WitnessV3`; this is not a proof of either factory. |
| `GlobalInitialBoundaryLinkingAudit4D`, `GlobalShapeFreeProjection4D` | `cdxUltra25_initialCore_fills_full_relative_complement` (and printed separator results below) | Actual generic cap core fills the attaching core in the complement of fixed open/core obstacles relative to that attaching core; no nonzero fixed-obstacle winding certificate of the tested form can exist. A relative immersion is not an embedded thick grope. |
| `ShellGluedLongitude4D`, `WideMeridianExit4D`, `RadialTaperMeridian4D` | `cdxUltra25_wideGlued_basisA_old_eq`, `cdxUltra25_radialTaper_transport_caseA`, `cdxUltra25_radialTaper_changed_merTube_mem_highBand` | Exact old analytic longitude boundary; full framed local B collar at actual wide glued meridian; smooth invertible taper transports same-chart old corridor-shell disjointness; changed meridian locus lies in compact high band under stated bounds. No complete child caps or Whitney pairing. |

### Distinction from Obstruction 16B/16C and the next geometric lemmas

- The old below-T1 meridian bottleneck does not establish a shape-free obstruction. Neither do the narrow-window and sweep no-go theorems proved here, nor relative isotopy invariance of an existing collision. The wide Case-A chart is an actual alternative with exact seams, not a planar loop claimed to solve arbitrary B-target geometry.
- The exact selection obstruction is **B-only collective injectivity**: both self-intersections and pair intersections of B-side initial/generic cores matter. Mixed intersections alone do not force Case-B partners. The generic perturbation theorem preserves separation when present; it does not manufacture separation from arbitrary initially intersecting B caps. To close the unrestricted body factory, establish a new general construction handling B-B and B-self hits (or prove the needed injectivity from the actual input, or provide another relative construction not restricted to these partners).
- `V0Stage1ClearV3` does not itself contain `V0Stage1ClosedLocalFillClear`. Existing read-only `V0_03D_02B` gives `v0d_sub1_stage1NeckHandoffV3_closedLoc_uncond` for a suitably chosen Stage-1 witness, but this is not a justification for adding that assumption to every S1 in the frozen universal target. A target-local construction or a proof of the remaining closed-ball clearance for arbitrary inputs is necessary.
- For **ChildA**, exact boundary/longitude transport is proved. What remains is the actual caps supported in the target framing with all clearance and Whitney pairing fields.
- For **ChildB**, the actual wide meridian exit and smooth radial taper are proved. What remains is a global controlled meridian corridor to the required exact dual envelopes avoiding every foreign shell/body, the full caps and Whitney pairing fields. The old corridor-clearance lemma is not automatically sufficient for all widened shells.
- A universal `IsEmpty (V0Round1WitnessV3 ...)` would have to quantify over arbitrary admissible bodies, including the certified no-hit regime where a witness exists. A no-go valid only under another configuration hypothesis cannot be promoted to that universal claim. The tested initial-core degree argument fails on literal generic inputs; stronger topology is still open.

### Composition to reuse immediately

`27_CaseAGenericFromBCores4D` -> `26_WideGlobalPlan4D` + `31_ClosedLocalShellGuard4D` -> `32_GuardedWideGlobalPlan4D` -> `ShellWideGlobalGN4D` -> `27_WideBodyData4D` -> `30_LiteralWideBody4D` -> `33_CaseABodyClosedLoc4D` -> `34_CaseAConditionalRound1Closure4D`.

The strongest literal body build ended `Build completed successfully (4235 jobs).`; the exact conditional witness bridge ended `Build completed successfully (4240 jobs).`, both exit 0. These were **single-target** builds, not global builds.

---

## Historical checkpoints (preserved below)

# SUB25_PARTIAL_THEOREMS_PROVED — SEAM-SAFE CASE-A SHELL CHARTS; POSITIVE-GENUS CLOSURE OPEN

**Current disposition (continuation sprint):** The literal frozen V3 witness has now been constructed in the empty-puncture-selection regime, and actual regular, injective Case-A shell-chart constructions clear the full B attaching-wall union with both control budgets. A separate certified longitude/normal sweep obstruction excludes a much larger class of Case-B detours. These are substantial partial results, **not** `Extra05ESub25_FingerShellBodies`, `V0Sub2_5_Stage2GropeResolution_V3`, or a universal `IsEmpty` theorem. No named cell can be marked CLOSED from these results; `k = 3` for the original three-piece reduction. In particular do not use `GLOBAL_4D_OBSTRUCTION16_PROVED`. Both frozen definitions are unchanged.

The original eight-module checkpoint and its complete audit are preserved below, followed by the continuation results and exact Lean axiom audit.

## Prior checkpoint (eight-module baseline)


**Disposition:** Neither full Case A (an attachment-compatible 4D shell family with all clearances and child caps) nor full Case B (an obstruction for *every* admissible Stage-2 handoff) is established. Do not promote this sprint to `GLOBAL_4D_OBSTRUCTION16_PROVED`, and do not decrement the three remaining Sub2.5 assembly hypotheses. `V0CanonicalInv2V3` and `V0Sub2_5_Stage2GropeResolution_V3` were left untouched.

## 1. Decisive geometric audit

- **Obstruction 16B is not a theorem about arbitrary 4D bodies.** Its planar-meridian statement requires a start in `extra05E_04C1_sealedRegion` plus its coordinate restrictions. The outside path certifies a corridor in the real model/lift, not a punctured torus. A path beginning outside the sealed region is not a counterexample to 16B.
- The sibling lane `Cdx25P1_01_DetourBudgetAndClear4D` supplies full-corner-chart budget, an actual existential-collar Case-A hit, and an order obstruction on a fixed B fiber. It also finds the universal collar-margin hypothesis in the older obstruction statement is inconsistent with shrinking an agreeing collar. All new shell hits here use the **existential margin** `∃ ε_ext, ε_s < ε_ext ∧ agreement`, rather than that universal premise.
- **New Case-B result:** the old `s2bShellPinched true` has an actual collision on `modelPuncturedTorusCore` strictly outside the deleted puncture. At a strip root `v₀ * stripDeriv v₁ = -1` with `‖v‖ > 1`, necessarily `|v₁| > 1/2`; the small angle shift and pinch cannot place its preimage in the deleted chord disk. This result is about the given shell family. It does not assert that an arbitrary replacement of the near-seam geometry preserves that core point.
- **Angular variability alone is insufficient if confined to the narrow angular window.** A crossing of the negative strip-wall function forces a full-bB hit even if both torus angles vary, provided the first antipodal angle stays within ±1/16 and the normal vectors remain inside the extension collar and the 5/4 bound.
- **Relative ambient isotopies cannot repair an existing off-seam hit while preserving the obstacle itself.** Theorems quantify over arbitrary injective ambient maps fixing the relevant Stage-1 body and sending full bB into itself. This includes diffeomorphisms pasted with supports disjoint from bB, but not general non-relative deformations of the shell alone. This is a conditional `IsEmpty` criterion, not global `IsEmpty`.
- **Open-base rather than shell geometry:** the exact parallel Stage-1 B-basis seam lies in full bB (allowed attaching region). The new common thinning thresholds make the entire *open* base framing avoid both full bB and its own Stage-1 torus; they do not move the attaching seam. There is no immediate forced collision from the seam alone.
- The `Extra05ESub25_FingerShellBodies` interface in frozen 05E_04B accepts `P1AStage4Stage1Clear`, whereas the literal V0 target in V0_03C supplies the stronger `V0Stage1ClearV3` (including `V0Stage1ExtClear`). A proof using the extension hypothesis cannot simply be passed as a proof of the universal P1 factory. A direct target-local construction could use the extra hypothesis without changing the target.
- Existing S2B_04B2B/C2 data bind the exact unmodified `s2bShellPinched` in their shell hit, separation, support, and gluing fields; their clearance is for thinned bB. Replacing those shells requires a new relative gluing and global separation argument, not a coercion or an application of OAI paste to the already-colliding shells.
- A concurrently appearing other-lane source `S2B_04C_Obstruction16C_GlobalHomology4D.lean` was read, not edited or built in this lane. Its stated winding theorem is still about a fixed meridian plane; its bridge disk theorem constructs a disk with boundary on Stage 1. The latter does **not** by itself state or certify an intersection pairing for arbitrary V3 body candidates. No universal obstruction is inferred from its comments.

## 2. Remaining exact obligations

The frozen `extra05E_sub25_v3_of_pieces` reduction still requires:

1. `Extra05ESub25_FingerShellBodies`: full relative smooth thickened punctured shell(s), seam gluing, injectivity, avoidance of full bB outside the attaching region, actual Stage-1 material, exact dual cores, MA1, crescent and foreign branches, and common budget.
2. `Extra05ESub25_ChildACapFactory`: the prescribed longitude caps, including target-cap framing containment and pairing.
3. `Extra05ESub25_ChildBCapFactory`: the prescribed meridian caps and controlled dual-core envelopes/pairings.

The exterior corridor and angularly detoured loop are not a closed genus-bearing shell with seam and child-basis identities. Conversely, a global no-go would require a topological invariant or other unavoidable collision for **all** replacement bodies, not merely a normal circle crossing or a relative isotopy of a fixed colliding shell. Avoiding the entire original T_m thickening (stronger than literal V3) is not a permissible extra premise for claiming that V3 itself is obstructed.

## 3. Compiled results and axiom audit

All source writes use the exclusive `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_*.lean` prefix, plus this report. All compilation uses `zsh ../tmp/lean_slot_exec.sh env PATH=".../lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>` with a single target. The following outputs are the actual target `#print axioms` lines (line wrapping preserved).

### 3.1. Relative B-boundary obstruction

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_RelativeBBoundaryObstruction4D`

Build: exit 0, no target warnings, `Build completed successfully (4149 jobs).`

```text
'Poincare4DModern.Core.cdxUltra25_parallel_basisB_subset_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_Body_inter_fullB_eq_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_B_after_relative_ambient_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_A_after_relative_ambient_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_A_relative_move_of_caseA_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 3.2. Open-base clearance

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_02_OpenBaseClear4D`

Build: exit 0, no target warnings. The branchwise threshold theorem uses the actual collar providers, not a supplied new shell plan. The argument is adapted from S2B_04B2C2 and an incomplete read-only Sub32Asm open-cap source; no dependency on that incomplete source.

```text
'Poincare4DModern.Core.cdxUltra25_generic_open_base_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_off_v6KbB_of_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_open_cap_disj_v6KbB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.3. Angular window

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_04_AngularWindowObstruction4D`

Final revalidation after sibling update: exit 0, no target warnings, `Build completed successfully (4152 jobs).`

```text
'Poincare4DModern.Core.cdxUltra25_angular_window_crossing_hits_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 3.4. Outside-T1 exterior corridor and genuine seam departure

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_OutsideT1DetourBudget4D`

Final build: exit 0, no target warnings, `Build completed successfully (4149 jobs).` The strongest path is
`γα(t) = (−((1−t) cos α + t), (1−t) sin α + t/4)` for `0 ≤ t ≤ 1`.
Its actual lifted starting point is in `T1 ∩ bB` under kind/extension hypotheses. At every positive time it avoids all original torus thickenings and all full bB, the own full parallel T1 model, and own fixed exact neck/slab; its entire image meets both strict budget bounds. The model-level statement also gives raw model MA framing clearance. This does not certify the pushed MA1/MB1, arbitrary glued neck pieces, or foreign shells. The departure immediately leaves the sealed region and is permitted at the attaching point; it cannot yet be extended to an attaching solid torus or used to assemble full GA/GB.

```text
'Poincare4DModern.Core.cdxUltra25_outside_meridian_model_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_seamPath_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_seamPath_start_common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_seam_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_originalTorus_radialSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_radialSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_meridian_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exteriorPath_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_meridian_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.5. Angular-detoured normal loop

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_05_AngularLoop4D`

Build: exit 0, no target warnings. There exists a continuous closed loop over `[0,3]`, starting in the expanded antipodal normal fiber, moving the angular coordinate to the safe lower quadrant at fixed off-wall normal vector, going once around the entire expanded normal circle, and returning. Its actual Stage-1 chart image avoids *all* full bB and the actual own punctured Stage-1 torus. It lies in the strict `stage4TwoRoundEta_v4 η_fill` budget. This is stronger than an open path and demonstrates an angular workaround to a fixed-fiber winding argument at the level of loops. It may retrace its angular segment; it neither asserts embeddedness nor proves full original-torus, pushed-core, or foreign-body clearance.

```text
'Poincare4DModern.Core.cdxUltra25_exists_angular_detoured_normal_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 3.6. Case-B punctured-core collision and relative obstruction

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_03_CaseBPuncturedHit4D`

Final build: exit 0, no target warnings, `Build completed successfully (4153 jobs).` Rebuilt after the live sibling Cdx25P1 dependency added its fixing-detour theorem. The core collision is certified strictly outside the model puncture (chord-distance squared > 1/16), not necessarily outside every larger seam replacement region. The relative obstruction applies to either GA or GB provided the transported core region is included in that branch body and remains relative to the obstacle as stated in the theorem.

```text
'Poincare4DModern.Core.cdxUltra25_strip_root_abs_one_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_caseB_punctured_shell_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_relative_move_of_caseB_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 3.7. Literal frozen V0 assembly bridge

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_07_FrozenTargetBridge4D`

Build: exit 0, no target warnings, `Build completed successfully (4153 jobs).` Exact theorem:
```lean
theorem cdxUltra25_frozen_sub25_v3_of_pieces
    (hBody : Extra05ESub25_FingerShellBodies)
    (hChildA : Extra05ESub25_ChildACapFactory)
    (hChildB : Extra05ESub25_ChildBCapFactory) :
    V0Sub2_5_Stage2GropeResolution_V3
```
This is a direct compiled bridge to the literal frozen target, with exactly `k = 3` explicit hypotheses, none hidden. It does not close those hypotheses.

```text
'Poincare4DModern.Core.cdxUltra25_frozen_sub25_v3_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 3.8. Smooth angular bump for the entire local exterior sweep

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_06_AngularBump4D`

Final build: exit 0, no target warnings, `Build completed successfully (4166 jobs).`

A concrete local replacement coordinate prescription is now certified:
```text
χ(y) = Real.smoothTransition ((16/3) * (y² - 1/16))
t(δ,v) = -π + (π/2 + 1/8) χ(v₁) + δ
F(δ,Φ,v) = torusThickMap (rotAngle2D t(δ,v) e₀) Φ v.
```
The cutoff and scalar angle are smooth; χ=0 for |v₁|≤1/4 and χ=1 for |v₁|≥1/2. Thus F is exactly the original antipodal local coordinate map on the near-axis band. Uniformly for every Φ on the circle, |δ|≤1/16, and 1<‖v‖<min(5/4,1+ε_ext), the theorem gives actual Stage-1 chart domain membership, avoidance of the entire full bB union, and membership in the correct corner chart. Corner membership supplies its strict radius bounds by the existing chart-budget lemma. The proof does not require sampling or assuming the crossing points are finite. It supplies a promising local Case-A shell deformation geometry, **not** the smooth glued shell construction, and does not independently certify full Stage-1 body, MA1/MB1, original T_m or foreign-shell clearance for the whole sweep. Those additional certificates are necessary before P1 can close.

```text
'Poincare4DModern.Core.cdxUltra25_angleBump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angleBump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angleBump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedShellCoord_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedAngle_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedAngle_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedShellCoord_clear_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 4. Final gate / next precise problem

All eight lane modules passed the prescribed single-target build, with no target warnings in their final successful builds. The audit above gives 31 public theorem/lemma endpoints, each with exactly the three permitted axioms. The lane source token scan below excludes comments; no forbidden code token was found. Existing dependency log warnings may be replayed by Lake and are not edits in this lane.

The positive results rule out the inference “the 2D sealed-region/fixed-fiber obstruction automatically extends to all angularly varying 4D detours.” They do **not** disprove the possibility of a separate global obstruction to *embedded punctured surfaces satisfying the full handoff*. In particular, the angular bump exploits the clamped-Θ geometry of Case A; in Case B the longitude sweeps Θ and a single such angular choice does not provide a globally injective, seam-compatible replacement of that sweep. The next precise construction is to extend the local angular bump and exterior corridor to actual thickened shell charts (including relative gluing, genuine basis attachments, and global pairwise/obstacle clearances), or prove an independently formulated intersection/degree obstruction for such charts. Until then all three named hypotheses in the literal frozen bridge above remain open.

**Status: Sub2.5 not closed; k = 3. No universal global obstruction proved. No changes to the frozen targets.**

### Final source manifest

Module suffix | public audited declarations | SHA256
---|---:|---
01_OutsideT1DetourBudget4D | 9 | b8b66d6595201506337ed7eb25162d1d053b34928cdfd27e95e7430609153108
01_RelativeBBoundaryObstruction4D | 5 | 3d9f67c994832602f58cb975d6b5a565c0cda9102b9e16a35c6ccc34436edbe2
02_OpenBaseClear4D | 4 | 9adcc5a5627234135d6962e57f0f1b3d5a3314d65d005c1e9d131a8726375b3b
03_CaseBPuncturedHit4D | 3 | b3813351c0f4e7951be69c3d987bdd580c4f30a544ef39ca42f361491ec23502
04_AngularWindowObstruction4D | 1 | e16ed1fd9e6b5b3bb9b8fe9441326de576fc75e58712b3507ac7680aea4b5ce6
05_AngularLoop4D | 1 | d0f7f8fbf8ead1ccf669d377e68fb21b2fe7309191912db2c19451a1cab73635
06_AngularBump4D | 7 | 9065eb93c7e63862533155e9d97e808cad2547ce60374377e4ad85371efca80a
07_FrozenTargetBridge4D | 1 | 98f9436a64bbe47a9c02645d9098b18888c725d9fe02183c5f3663dd00e96bc4

Every listed source has a current corresponding .olean (mtime not older than source), every public theorem/lemma has its own #print axioms command, and every source passed the comment-stripped forbidden-token scan.

## 5. Continuation: exact progress beyond the eight-module checkpoint

### 5.1. Actual angular detour, not just a curve

The narrow bump is upgraded to an invertible, smooth triangular twist in actual torus coordinates:
$$
A_a(z_1,z_2)=(\operatorname{rot}_{a\chi(v_1)}z_1,z_2),
qquad v=\mathrm{torusThickInvV}(z_1,z_2).
$$
The normal vector is invariant under the twist, so the inverse uses (-a). It is nonsingular on the torus open domain. Composing with the Case-A pinched shell gives an actual regular, injective 4D chart, not merely a curve or a retraced angular loop. The lifted shell construction uses a genuine positive branchwise extension margin and an existing injective chart neighborhood. It avoids the literal full `v6StepDKbB Qv` union, avoids its own Stage-1 punctured torus, and has strict `HasControlDiameter` bounds at both `stage4TwoRoundEta_v4 η_fill` and `SwarmV5.swarmGuidePieceRadius η_fill`.

For Case A, the clamped first angular coordinate makes the angular escape possible uniformly over all of the other angular coordinate and the normal annulus. This is a genuinely 4D angular detour. It does not assert that all points are on the exterior radially beyond `β = 1/8`, nor does it contradict the hypotheses or conclusion of the earlier fixed-meridian obstruction.

The widened cutoff is specifically designed to be zero for `|v₁| ≤ 15/32` and one for `|v₁| ≥ 1/2`. In the retained seam band, the elementary exact estimate is `|v₁| ≤ 119/256 < 15/32`. This is necessary because the first narrow bump is not known to be fixed on the entire model puncture seam. The widened construction preserves the actual **model** product puncture seam (and is smooth and equal near it); that is not the same as certifying the attachment to an actual source cap or the extension of the glued neck. The inverse twist and radial separation are global in the relevant coordinate domain, so the new shell charts can be separated on distinct target tori using a common Voronoi family, and on a common target torus using the explicit separated radial band inequality.

### 5.2. Fixed obstacles and retained bases

The compact exposed subset of the actual Stage-1 torus with squared angular chord distance at least `(7/16)^2` avoids the retained Stage-1 base. Its uniform normal neighborhood can be chosen to avoid the closed fixed obstacle family in `cdxUltra25_fixedShellObs`: the stage-3 Whitney obstacle, all indicated collars, foreign Stage-1 thickenings and other own tori, own retained Stage-1 base, the actual local-fill grope carriers, all MA1 cores and exact dual cores (hence the model exact neck/slab), and the crescent union. The positive margins are chosen by compactness, not numerical sampling. These proofs combine with the angular twist to avoid *all* Stage-1 thickenings and the full B wall, and to give pairwise disjoint Case-A shell images under same-target radial separation. They do not clear the full original T_m thickening or every closed local-fill 4-ball (only the actual local-fill grope carriers); those are distinct claims.

The entire open **base** framing is now certified simultaneously for both full cap attaching walls, not only bB, independent of the shell placement. In the near-axis collar `|v₁| ≤ 1/2` both strip-wall signs have radial norm exactly one at the wall, hence exterior norm strictly greater than one misses either wall. The two-wall result uses the actual collar agreement and both exact wall characterizations. Compact normal thinning handles the remaining interior.

For the entire attaching seam, including closed local-fill avoidance, no stronger Stage-1 hypothesis is necessary: parallel basis seams belong to the original prepared cap framings, and literal `SwarmOblig2BStage1KindClear` makes each closed local-fill ball disjoint from those framings. The seam also lies in the actual own Stage-1 torus. This resolves the seam clearance required in the kept-base proof independently of the stronger optional `V0Stage1ClosedLocalFillClear`. It does not imply the same closed-ball avoidance for a whole shell away from that seam.

The resulting retained-base theorem `cdxUltra25_thin_kept_base_family` works for arbitrary closed branchwise kept domains `Kdom x ⊆ ClosedD2` disjoint from the finite selected points `Sel.P x`. It produces pairwise disjoint open rooms and *monotone* per-branch thinning thresholds, with injectivity, range containment, all required open-base obstacle clearances (including complete bA/bB), and all closed exact/MA1/crescent/Stage1Ext clearances on the kept portions. In particular this is genuinely a punctured-base result, not an assumption that all intersections disappear.

### 5.3. Exact restricted target closure

`cdxUltra25_round1_of_no_punctures` takes the actual frozen-context inputs `hFull`, `probe`, `P1AStage4Stage1Clear`, `V0Stage1ExtClear`, the generic family and selection. Its **sole extra case hypothesis** is `∀ x, Sel.P x = ∅`. The proof chooses embedded bodies on all parallel branches, proves all pairwise and relative obstacle fields, supplies the vacuous child A/B data, then invokes the existing pointwise round-1 assembler. Conclusion is the literal
```lean
∃ S2_r1 : SwarmV5.SwarmTorusStage2BranchHandoff S1 (SwarmV5.swarmGuidePieceRadius η_fill),
  Nonempty (V0Round1WitnessV3 η_fill Qv hLift S1 S2_r1)
```
without changing Inv2. It is not a theorem that the extra case hypothesis always holds. In particular the generic selection theorem gives finite punctures, not empty ones. If all selected sets are empty this regime is now closed, including the child data; the unrestricted cell remains open.

### 5.4. Strengthened Case-B obstruction and its exact scope

A signed two-parameter longitude/normal sweep forces a simultaneous antipodal angular coordinate and strip-wall crossing by a Poincaré–Miranda theorem derived from the repository Brouwer fixed-point theorem. Thus angular excursions in the interior of the parameter box are allowed without the prior narrow-window restriction. A second theorem uses two bounded-deviation degree-one angular lifts on the full parameter plane and arbitrarily varying continuous radius > 1 to force a crossing; it localizes that crossing to an explicitly retained region if the filled deleted region has `|v₁| ≤ 1/2`. The Case-B deleted-puncture safety bound is quantitative, including a normal-component perturbation ≤ 1/32. The geometric collision theorem uses an actual agreeing extension collar and the 5/4 normal bound.

`cdxUltra25_no_v3_of_longitude_sweep` is an exact conditional `IsEmpty (V0Round1WitnessV3Gen ...)`: a candidate GA or GB whose literal open body contains the signed-sweep patch cannot satisfy the frozen invariant. The inclusion, signed boundary inequalities and the collar/lift or retained-domain assumptions are **not** derived for arbitrary embedded 4D Stage-2 bodies. The bounded-lift formulation constrains winding in two coordinate directions and the availability of a filling over the removed disk. An unrestricted shell may leave that collar, alter the winding/extension setup, or exploit additional 4D geometry. Therefore no unconditional global obstruction is claimed.

### 5.5. Remaining decisive positive-genus obligations

- The widened, regular Case-A chart and retained-base family constitute significant components of the body construction, but no theorem here supplies `Extra05ESub25_FingerShellBodies` for all input selections. The original full thin-B shell plan binds a particular unmodified map; it is not an adapter for arbitrary bumped charts.
- For a literal positive-genus Body, prove relative gluing to actual source punctures (including `hseam_glue`, `hbase_inter_torus`, `hseam_open`), and actual shell/neck/arm/base mutual disjointness with the intended thin choices and full closed external obstacle bundle. Equality of the model seam alone does not construct a glued neck.
- The remaining Case-B branch has its Θ-longitude sweep. A uniform angular clamping does not preserve this torus chart. The new conditional obstruction shows precisely why a winding-preserving, collar-confined detour of that class is insufficient, but it is neither a global intersection theorem nor a contradiction for all V3 candidates.
- There is no proof that generic puncture selection can choose only Case-A partners (B-B hits, including self hits, are not excluded by the supplied hypotheses). No universal child A/B cap construction has been established. The read-only joint assembly bridge `cdx25B_sub25V3_of_joint_factory` is a more precise destination for constructing bodies and their children together than assuming children on arbitrary Body inputs.

**Final target gate remains open:** no decrement of the literal three named hypotheses and no `GLOBAL_4D_OBSTRUCTION16_PROVED` flag. A genuine global obstruction must derive the relevant collision for all admissible V3 candidates, not add an unproved sweep-containment or homology hypothesis. No frozen declaration or other lane has been changed.

### 5.6. Additional relative-clearance margin for changed shell regions

The exposed high-normal band defined by `cdxUltra25_highBandTorus` (squared angular chord distance at least `(7/16)^2`, unit normal disk, and `|v₁| ≥ 1/4`) is compact. All original parallel attaching seams have `|v₁| ≤ 1/8` in their own Stage-1 coordinates. Foreign seams lie in disjoint Stage-1 thickenings; the open generic-cap cores avoid the Stage-1 thickening by the generic-family contract. Together with local finiteness, this yields a strictly positive open uniform margin in the actual torus domain avoiding the entire closed union of generic cores and actual attaching seams. This is useful specifically on the region where the widened twist changes the old shell. It does not by itself ensure clearance of arbitrary full generic cap framings, the actual warm arms, or glued necks, and cannot stand in for the relative gluing hypotheses.

The direct corollary `cdxUltra25_highBand_expansion_clear` passes this margin to a normal expansion with `0 ≤ e ≤ 1/64`, `e < a`, `‖v‖ ≤ 1 + 2e`, exposed angular chord condition and `15/32 < |v₁|`. It gives actual chart domain membership and avoidance of the whole generic core/seam union. The widened twist is unchanged below the cutoff; on its changed band this is therefore a new concrete clearance ingredient. The remaining step is to turn core/seam clearance into a simultaneous relative neck-and-kept-framing assembly; the theorem does not assert it.

## 6. Continuation module builds and verbatim axiom audit

**Final verified continuation:** 12 newly compiled single-target modules, 74 public audited theorem/lemma endpoints. Combined with the original checkpoint: **20 modules and 105 audited endpoints.** All current .olean files are at least as new as their sources; each public theorem/lemma has a matching explicit print command and matching successful trace output. The comment-stripped source scan is empty for every forbidden code token. All final successful target traces contain no error or sorry warning and every printed dependency list is exactly the allowed three axioms. The only non-proof target warning is an unused binder linter in 08 (retained to avoid rebuilding dependents); other existing dependency warnings may be replayed by Lake.

Every compilation followed the mandated single-target command:
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>
```

### 6.1. 08_BumpedShellEmbedding4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D`

Final single-target build: exit 0. Source SHA256: `9265f4d18c2c78204a2591c4686d38403af841e48016507bdf4f58cfafc9f888`. 16 audited endpoints.

Non-proof target warning: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D.lean:370:9: Variable name `hp` is not explicitly referenced.`.

```text
'Poincare4DModern.Core.cdxUltra25_angularTwist_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_eq_near_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_on_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_basisA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_near_puncture_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_disj_of_eps_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_bumpedPinchedA_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.2. 09_LongitudeSweepObstruction4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_09_LongitudeSweepObstruction4D`

Final single-target build: exit 0. Source SHA256: `7a153dd740f598028fe0d7e2b8c57b140f540fdd0b831643a86ca93cc13bb4b3`. 6 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_sweep_box_simultaneous_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_longitude_sweep_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bounded_lift_sweep_simultaneous_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bounded_lift_sweep_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_caseB_puncture_normal_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_of_longitude_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.3. 10_EmbeddedCaseClosure4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_10_EmbeddedCaseClosure4D`

Final single-target build: exit 0. Source SHA256: `70968d7986c9302c686f39e6620a7167642a83d3b156157c46539990f5dc99d5`. 1 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_no_punctures' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.4. 11_TwoWallOpenBase4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D`

Final single-target build: exit 0. Source SHA256: `24e34bf5a0b7ab3b4e17f002cbda0cab073a03cc363e7eeeb6dd26b6657cad5d`. 4 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_v_off_both_walls_of_norm_gt_one_and_y_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_off_fullCapBdy_of_both_walls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_open_cap_disj_fullCapBdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_generic_open_base_twoWall_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.5. 12_ParallelSeamClosedClear4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D`

Final single-target build: exit 0. Source SHA256: `21e8ce83d42f256a1d3a55e2c1b6e6d3e9fd42a5665e773e685a25ddf3160ce1`. 4 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_parallel_seam_subset_own_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_subset_original_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_disj_stage1Ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_disj_noCapBdy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.6. 13_ExteriorFixedClear4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D`

Final single-target build: exit 0. Source SHA256: `f1112634b794d325e4e278dd510ee9e78cb34d3be6260464cc4aae7c6c059e76`. 5 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exposedTorus_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_thickMap_mem_exposedTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_uniform_exterior_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exposedTorus_clear_retainedBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_exterior_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.7. 14_KeptBaseFamily4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_14_KeptBaseFamily4D`

Final single-target build: exit 0. Source SHA256: `f8956325fe5171ae5116407010f419ec2580fbf78600efc2ff1e180fbbfb4d96`. 1 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_thin_kept_base_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.8. 15_BumpedCaseAFixedClear4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_15_BumpedCaseAFixedClear4D`

Final single-target build: exit 0. Source SHA256: `020e93a0a06020f32012edaecd36cb1324f4b4f26db0b563d42d6cf798066dd2`. 1 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_bumpedCaseA_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.9. 16_SeamSafeBump4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_16_SeamSafeBump4D`

Final single-target build: exit 0. Source SHA256: `43ced098e88786c3fa2e83b31413b4235e774f3ac7187331b355ee96d1f3901f`. 25 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedShellCoord_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedAngle_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedAngle_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedShellCoord_clear_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_eq_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_on_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_disj_of_eps_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_widePinchedA_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchedA_puncture_band_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_fixes_puncture_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_fixes_full_puncture_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_agrees_on_seam_nhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.10. 17_BumpedCaseAFamily4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_17_BumpedCaseAFamily4D`

Final single-target build: exit 0. Source SHA256: `dd812c63eae1a6c4129c36015f3004607eee2b0db330e660c5952150b0cbc1ea`. 1 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_bumpedCaseA_family_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6.11. 18_SeamSafeCaseAFamily4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D`

Final single-target build: exit 0. Source SHA256: `ef38c28926a1b90bf8f8464887e27c0146e77bf0b506458a7ef28b6df6933609`. 2 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideCaseA_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_wideCaseA_family_pw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### 6.12. 19_HighBandCoreClear4D

Module: `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_19_HighBandCoreClear4D`

Final single-target build: exit 0. Source SHA256: `0503b2d4874244edd46743a73d51f10a3c1d799e3c870387ad628cfd60f9aa3f`. 8 audited endpoints.

```text
'Poincare4DModern.Core.cdxUltra25_highBandTorus_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_basisA_normal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_basisB_normal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_disj_all_seams' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_genericCoreSeamUnion_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_disj_genericCoreSeamUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_uniform_core_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_expansion_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Final continuation source manifest

| Module suffix | Public audited endpoints | SHA256 |
|---|---:|---|
| 08_BumpedShellEmbedding4D | 16 | 9265f4d18c2c78204a2591c4686d38403af841e48016507bdf4f58cfafc9f888 |
| 09_LongitudeSweepObstruction4D | 6 | 7a153dd740f598028fe0d7e2b8c57b140f540fdd0b831643a86ca93cc13bb4b3 |
| 10_EmbeddedCaseClosure4D | 1 | 70968d7986c9302c686f39e6620a7167642a83d3b156157c46539990f5dc99d5 |
| 11_TwoWallOpenBase4D | 4 | 24e34bf5a0b7ab3b4e17f002cbda0cab073a03cc363e7eeeb6dd26b6657cad5d |
| 12_ParallelSeamClosedClear4D | 4 | 21e8ce83d42f256a1d3a55e2c1b6e6d3e9fd42a5665e773e685a25ddf3160ce1 |
| 13_ExteriorFixedClear4D | 5 | f1112634b794d325e4e278dd510ee9e78cb34d3be6260464cc4aae7c6c059e76 |
| 14_KeptBaseFamily4D | 1 | f8956325fe5171ae5116407010f419ec2580fbf78600efc2ff1e180fbbfb4d96 |
| 15_BumpedCaseAFixedClear4D | 1 | 020e93a0a06020f32012edaecd36cb1324f4b4f26db0b563d42d6cf798066dd2 |
| 16_SeamSafeBump4D | 25 | 43ced098e88786c3fa2e83b31413b4235e774f3ac7187331b355ee96d1f3901f |
| 17_BumpedCaseAFamily4D | 1 | dd812c63eae1a6c4129c36015f3004607eee2b0db330e660c5952150b0cbc1ea |
| 18_SeamSafeCaseAFamily4D | 2 | ef38c28926a1b90bf8f8464887e27c0146e77bf0b506458a7ef28b6df6933609 |
| 19_HighBandCoreClear4D | 8 | 0503b2d4874244edd46743a73d51f10a3c1d799e3c870387ad628cfd60f9aa3f |

Read-only frozen source checksums at this checkpoint (neither source was edited by this lane):

- `V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185`
- `V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136`

**Terminal status: PARTIAL THEOREMS PROVED; unrestricted Sub2.5 still open, original k = 3. No global obstruction flag, no frozen changes.**


---

## Final complete source/build/axiom audit
Current inventory: 60 modules; 233 printed public endpoints; 38 additional private helper lemmas (listed with their modules; not individually printed). Every public lemma/theorem declaration has a corresponding actual `#print axioms` output. The transitive dependencies of any helper used by an endpoint are included in that endpoint's axiom audit. There are 3 interface-only modules, with no theorem/lemma declarations.
All listed modules have fresh `.olean` and `.trace` artifacts at least as recent as their sources, no final trace error, and no forbidden token in comment-stripped code. Output lines below are read from each actual final Lake trace; only the source-location prefix is omitted, line wrapping preserved. No dependency on a proof admission appears. The module build and source hash are independently identified.
| Module suffix | Printed endpoints | Private helpers | SHA-256 |
|---|---:|---:|---|
| 01_OutsideT1DetourBudget4D | 9 | 2 | `b8b66d6595201506337ed7eb25162d1d053b34928cdfd27e95e7430609153108` |
| 01_RelativeBBoundaryObstruction4D | 5 | 0 | `3d9f67c994832602f58cb975d6b5a565c0cda9102b9e16a35c6ccc34436edbe2` |
| 02_OpenBaseClear4D | 4 | 1 | `9adcc5a5627234135d6962e57f0f1b3d5a3314d65d005c1e9d131a8726375b3b` |
| 03_CaseBPuncturedHit4D | 3 | 2 | `b3813351c0f4e7951be69c3d987bdd580c4f30a544ef39ca42f361491ec23502` |
| 04_AngularWindowObstruction4D | 1 | 0 | `e16ed1fd9e6b5b3bb9b8fe9441326de576fc75e58712b3507ac7680aea4b5ce6` |
| 05_AngularLoop4D | 1 | 4 | `d0f7f8fbf8ead1ccf669d377e68fb21b2fe7309191912db2c19451a1cab73635` |
| 06_AngularBump4D | 7 | 0 | `9065eb93c7e63862533155e9d97e808cad2547ce60374377e4ad85371efca80a` |
| 07_FrozenTargetBridge4D | 1 | 0 | `98f9436a64bbe47a9c02645d9098b18888c725d9fe02183c5f3663dd00e96bc4` |
| 08_BumpedShellEmbedding4D | 16 | 3 | `9265f4d18c2c78204a2591c4686d38403af841e48016507bdf4f58cfafc9f888` |
| 09_LongitudeSweepObstruction4D | 6 | 16 | `7a153dd740f598028fe0d7e2b8c57b140f540fdd0b831643a86ca93cc13bb4b3` |
| 10_EmbeddedCaseClosure4D | 1 | 0 | `70968d7986c9302c686f39e6620a7167642a83d3b156157c46539990f5dc99d5` |
| 11_TwoWallOpenBase4D | 4 | 1 | `24e34bf5a0b7ab3b4e17f002cbda0cab073a03cc363e7eeeb6dd26b6657cad5d` |
| 12_ParallelSeamClosedClear4D | 4 | 0 | `21e8ce83d42f256a1d3a55e2c1b6e6d3e9fd42a5665e773e685a25ddf3160ce1` |
| 13_ExteriorFixedClear4D | 5 | 0 | `f1112634b794d325e4e278dd510ee9e78cb34d3be6260464cc4aae7c6c059e76` |
| 14_KeptBaseFamily4D | 1 | 0 | `f8956325fe5171ae5116407010f419ec2580fbf78600efc2ff1e180fbbfb4d96` |
| 15_BumpedCaseAFixedClear4D | 1 | 0 | `020e93a0a06020f32012edaecd36cb1324f4b4f26db0b563d42d6cf798066dd2` |
| 16_SeamSafeBump4D | 25 | 3 | `43ced098e88786c3fa2e83b31413b4235e774f3ac7187331b355ee96d1f3901f` |
| 17_BumpedCaseAFamily4D | 1 | 0 | `dd812c63eae1a6c4129c36015f3004607eee2b0db330e660c5952150b0cbc1ea` |
| 18_SeamSafeCaseAFamily4D | 2 | 0 | `ef38c28926a1b90bf8f8464887e27c0146e77bf0b506458a7ef28b6df6933609` |
| 19_HighBandCoreClear4D | 8 | 1 | `0503b2d4874244edd46743a73d51f10a3c1d799e3c870387ad628cfd60f9aa3f` |
| 20_HighBandFramingClear4D | 3 | 0 | `ee30e830613554f05cf7057220ed305322405f824efb01fb750216a6431f0704` |
| 21_ChangedRegionFramingClear4D | 2 | 0 | `3e71e42b4b6bc471ad28baf536fc24319acb8cc946665d7221fb2e358b4208eb` |
| 21_InitialNoHitClosure4D | 2 | 0 | `0670b34689b8a14b7c0392e584ec64b7bc5a8419b1da62965f7c5a24017ac150` |
| 22_RelativeSeamTransport4D | 3 | 0 | `d60780c3f34c8ca2339e0432fd9ac298162d6e80fa58ecb2b11d7386980cea85` |
| 22_WideCaseAGlueAdapter4D | 4 | 0 | `c32b311ff85d4afe453bfb5b89318440f79bf733ca0847715f29c647900f5e39` |
| 23_SelectedCaseAClosure4D | 2 | 0 | `cfd1c1f73dee21316c676868b56ecaa9f60e7ae6e4c0ecfcf5663211b75324dd` |
| 24_CaseAGenericFromBFrames4D | 1 | 0 | `a1d285b9c11f90d3542998720946ae13002d651dfc3def5d864c2d34b7c16f27` |
| 25_GuideBoxHighBandClear4D | 3 | 1 | `2cc61dd974ac6ab7125a8d0e40b627404f96c7c9f838ecd06f85e6cfcdf1efbf` |
| 25_SmallGlobalShellPlan4D | 1 | 0 | `169788313a203930ef63176d5a877f5171e61620acd6fd14fd1d6070594f9981` |
| 26_WideCaseASingleFinger4D | 1 | 0 | `a2c849280341962783bd8c4465db818bd685e4b281ef096db48ceeb5ceebc5d2` |
| 26_WideGlobalPlan4D | 2 | 0 | `48273059a0d8e0f733025783bc4eee01e2ef074d22dc232c6c50adb223bd6855` |
| 26_WideGlobalPlanInterface4D | 0 | 0 | `c775ab47657ba7c62a0f61c8ed7c52972bf7c4bab243c2665ed2c571d248ed00` |
| 27_CaseAGenericFromBCores4D | 1 | 0 | `4a85987704aea681ef6b601fbaffd8481120801f2ece5e3d32e60bb1dad5d4e4` |
| 27_WideBodyData4D | 1 | 0 | `1ad725c09b0793b25dc0cfc085d78cf2d19e57cc07d1a73072ee8646f5a6028a` |
| 27_WideBodyInterface4D | 0 | 0 | `dcf583f0aea0b35b46f15044c3649e15800452d03290d0b68f0ae603a06dd554` |
| 28_ConcreteCaseAPlan4D | 1 | 0 | `50a76e2289fcf5560e396829f65a6c9b7a72d0c330a3af81c407cd56113f7f54` |
| 28_WideBodyFromCaseA4D | 1 | 0 | `4a9fdce113616ebc7373b316333e2be5dc786e80834645e56339e557934b5728` |
| 29_WideShellGuard4D | 1 | 0 | `b4a07cee4c47c31507e1181dd6b46554e021744c01a479a9197c00e4bf77856e` |
| 30_LiteralWideBody4D | 2 | 0 | `8ac91f83cef038b77db42bd4a191ccbf42a6a7150a60e57008ef07e8790ca1b9` |
| 31_ClosedLocalShellGuard4D | 3 | 0 | `6ffdb6268240ffc8722e72f9bfb5111e06d5033f9654c9e393f23c20c898f4d8` |
| 32_GuardedWideGlobalPlan4D | 1 | 0 | `d10d028f47b8f597e82fddc71356aeae7a8ab9d4b18d20c849e649fbc9c96d30` |
| 33_CaseABodyClosedLoc4D | 2 | 0 | `b2bead5dc28dc42a0b805059e97d5d26248f2553ea195e3162ee662f7a6fa426` |
| 34_CaseAConditionalRound1Closure4D | 1 | 0 | `176e4946d2c8eb47037164abeb4fd7288579e75e3248383c94bb53816b4f6d40` |
| GlobalInitialBoundaryLinkingAudit4D | 8 | 0 | `22a0978ef5e1a5ee315bc91f225e5cff9eb6127219a5e90d7ccde00dce535d23` |
| GlobalShapeFreeProjection4D | 7 | 0 | `8b45b05e8d78d8255d53dd629db6f8b3fbacedca8183251554b8eaeb5e289a1f` |
| GluedArmShellEnvelope4D | 7 | 0 | `9195bfa523f252db282de3b8a7f9150b5a0a65e4356a21e1ae09d76cca94bab1` |
| HighBandFingerNeck4D | 6 | 0 | `15d862cba002a9a3ea9364e437076e9da080efb10fbef7c637b20e6bc8223229` |
| RadialTaperMeridian4D | 15 | 0 | `52d81129e60ef6f3f7c7fc2316c780ea74ef99b08e31a50b84566b1118b3fd7b` |
| ShellArcSourceClear4D | 1 | 0 | `b9bcfa538f4db9f2bc259c59293b19db48811ae6c172ddaff8be2da8372f1b2b` |
| ShellCaseALongitudeCollar4D | 4 | 1 | `818fcbbf396ea56eb6df28857f3c18941e2969b9cabec17d30c33e90fc0a9f93` |
| ShellGluedLongitude4D | 1 | 0 | `6fccc36d42a3f86b604813d08798cb7a5b321f6924097ce83cff87cf07d3f4bc` |
| ShellModifiedCaps4D | 5 | 1 | `e574f15adc38311cb9f45021fa892251d987b26cf8244300edfdff45053db0a2` |
| ShellPreferredSelection4D | 6 | 0 | `b29c7682d77a72afba934e4c13532ab35aab3abd1f4a997fedb7226833ce5f30` |
| ShellPreserveEmbeddedGeneric4D | 3 | 0 | `4e9406a681b4146acfa701fac51addd722c0554681e98812a67e0fc020df7d80` |
| ShellPrethinEmbeddedGeneric4D | 2 | 0 | `52647224a3b1510651f49d63726728a7a3578a470fe74cecffafd79d9d3463b0` |
| ShellWideCapsAndArcs4D | 5 | 1 | `3cd8f52aed398b4cbaee0a9ab6a2bc510880ab0d4213483f9c9e1c5832cff084` |
| ShellWideGlobalGN4D | 2 | 0 | `95782db28b6a36a0b51ddd0261e6c24959a2f8fe1063d7f7d08d27b82bf6071d` |
| ShellWideGlobalGNInterface4D | 0 | 0 | `4d011fa14efdbcc3ff0aa3208a8fda7418d8f6ed48224a44df3f5a63eee60579` |
| ShellWideGluedClear4D | 4 | 1 | `fbe8221636e5be8a3560c35ce24f5f7596cbf6fa5b59d2a5a82b845c85d49052` |
| WideMeridianExit4D | 14 | 0 | `e90e33ab97e82bd199400053e96ad7726c3e67730605ba6758f526b97be20b7c` |

### Verbatim final `#print axioms` outputs by module

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_OutsideT1DetourBudget4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_outside_meridian_model_general' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_seamPath_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_seamPath_start_common' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_seam_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_originalTorus_radialSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_radialSq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_meridian_model' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exteriorPath_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_outside_meridian_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_meridian_norms`, `cdxUltra25_radialSq_twisted_thick`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_01_RelativeBBoundaryObstruction4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_parallel_basisB_subset_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_Body_inter_fullB_eq_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_B_after_relative_ambient_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_A_after_relative_ambient_move' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_A_relative_move_of_caseA_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_02_OpenBaseClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_generic_open_base_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v_off_wall_of_norm_gt_one_and_y_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_off_v6KbB_of_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_open_cap_disj_v6KbB' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_norm_sq_euc2`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_03_CaseBPuncturedHit4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_strip_root_abs_one_gt_half' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_caseB_punctured_shell_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_relative_move_of_caseB_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_rot_add`, `cdxUltra25_abs_rot_one_le`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_04_AngularWindowObstruction4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_angular_window_crossing_hits_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_05_AngularLoop4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_angular_detoured_normal_loop' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_loopLift_continuous`, `cdxUltra25_loop_theta_middle`, `cdxUltra25_loop_normal_outer`, `cdxUltra25_loop_lift_endpoints`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_06_AngularBump4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_angleBump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angleBump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angleBump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedShellCoord_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedAngle_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedAngle_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedShellCoord_clear_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_07_FrozenTargetBridge4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_frozen_sub25_v3_of_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D`

Build: **exit 0**; fresh artifacts; target warning entries: 1.

```text
'Poincare4DModern.Core.cdxUltra25_angularTwist_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_leftInverse' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_eq_near_axis' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_angularTwist_on_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_basisA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_near_puncture_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bumpedPinchedA_disj_of_eps_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_bumpedPinchedA_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_twist_rot_add`, `cdxUltra25_twist_rot_smul`, `cdxUltra25_pinchedA_mem`.

Benign linter entries, verbatim:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_08_BumpedShellEmbedding4D.lean:370:9: Variable name `hp` is not explicitly referenced.

Hint: The binding can be removed (if unused) or named `_` (if used implicitly). Alternatively, prefix the name with `_` to silence this warning:
  [apply] _hp

Note: This linter can be disabled with `set_option linter.unusedVariables false`
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_09_LongitudeSweepObstruction4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_sweep_box_simultaneous_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_longitude_sweep_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bounded_lift_sweep_simultaneous_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_bounded_lift_sweep_hits_full_bB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_caseB_puncture_normal_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_of_longitude_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `sweepClamp_lo`, `sweepClamp_hi`, `sweepClamp_eq`, `sweepClamp_cont`, `sweepProj_mem`, `sweepProj_eq`, `sweepProj_cont`, `sweepBox_subset_ball`, `sweepClamp_fixed_zero`, `sweepAngleClip_left`, `sweepAngleClip_right`, `sweepAngleClip_interior`, `sweepAngleClip_cont`, `sweep_normal_wall_bottom`, `sweep_normal_wall_top`, `sweep_abs_rot_one_le`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_10_EmbeddedCaseClosure4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_no_punctures' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_11_TwoWallOpenBase4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_v_off_both_walls_of_norm_gt_one_and_y_le_half' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parTorus_off_fullCapBdy_of_both_walls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_open_cap_disj_fullCapBdy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_generic_open_base_twoWall_thresholds' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_tw_norm_sq_euc2`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_12_ParallelSeamClosedClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_parallel_seam_subset_own_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_subset_original_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_disj_stage1Ext' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_parallel_seam_disj_noCapBdy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_13_ExteriorFixedClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exposedTorus_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_thickMap_mem_exposedTorus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_uniform_exterior_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exposedTorus_clear_retainedBase' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_exterior_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_14_KeptBaseFamily4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_thin_kept_base_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_15_BumpedCaseAFixedClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_bumpedCaseA_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_16_SeamSafeBump4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngleBump_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedShellCoord_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedAngle_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedAngle_exterior' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideBumpedShellCoord_clear_fullB' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_eq_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideAngularTwist_on_thick' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_injOn' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_agrees_near_axis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_repr' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_disj_of_eps_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_widePinchedA_lift' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_pinchedA_puncture_band_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_fixes_puncture_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_fixes_full_puncture_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_agrees_on_seam_nhd' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_wideTwist_rot_add`, `cdxUltra25_wideTwist_rot_smul`, `cdxUltra25_widePinchedA_mem`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_17_BumpedCaseAFamily4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_bumpedCaseA_family_pw' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_18_SeamSafeCaseAFamily4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideCaseA_fixed_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_wideCaseA_family_pw' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_19_HighBandCoreClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_highBandTorus_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_basisA_normal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_basisB_normal_small' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_disj_all_seams' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_genericCoreSeamUnion_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_disj_genericCoreSeamUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_uniform_core_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_expansion_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_highBand_proj`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_20_HighBandFramingClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_highBand_expanded_mem_cthickening' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_closed_neighborhood_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_thin_all_generic_framings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_ChangedRegionFramingClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_widePinchedA_changed_mem_highBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideCaseA_changed_disj_thin_generic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_21_InitialNoHitClosure4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_initial_generic_of_joint_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_round1_of_initial_joint_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_RelativeSeamTransport4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_relative_shell_inter_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_relative_shell_exclude_old_far' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_relative_shell_seam_open' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_22_WideCaseAGlueAdapter4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_widePinchedA_fixes_chord_ball' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideFar_disj_of_old_and_highBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideCaseA_glue_of_old_end' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_23_SelectedCaseAClosure4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_selected_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_sub25V3_of_initial_or_selected_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_24_CaseAGenericFromBFrames4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_generic_caseA_of_initial_B_framings' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_25_GuideBoxHighBandClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_guideBox_mono' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_guideBox_in_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_guideBox_disj_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_cont_guideAxis`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_25_SmallGlobalShellPlan4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_globalShellPlan_small' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideCaseASingleFinger4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideCaseA_glued_shell_finger_4d' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlan4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan_with_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_26_WideGlobalPlanInterface4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

Structure/interface declarations only; no theorem endpoint to print.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_CaseAGenericFromBCores4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_generic_caseA_of_initial_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyData4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideBodyData' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_27_WideBodyInterface4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

Structure/interface declarations only; no theorem endpoint to print.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_28_ConcreteCaseAPlan4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_widePlan_of_initial_B_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_28_WideBodyFromCaseA4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideBody_from_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_29_WideShellGuard4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideCaseA_clear_additional_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_30_LiteralWideBody4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_literal_branch_of_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_literal_body_of_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_31_ClosedLocalShellGuard4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_stage1_par_clear_ext_of_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideCaseA_clear_target_ext_of_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_ext_clear_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_32_GuardedWideGlobalPlan4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideGlobalPlan_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_33_CaseABodyClosedLoc4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_fingerShellBodies_of_caseA_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_literal_body_of_initial_B_cores_closedLoc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_34_CaseAConditionalRound1Closure4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_round1_of_initial_B_cores_closedLoc_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalInitialBoundaryLinkingAudit4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_cap_fills_relativeCoreComplement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_cap_excludes_relative_degree_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_cap_excludes_relative_twoSlit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_initialCore_fills_full_relative_complement' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_initialCore_controlled_relative_disk' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_initialCore_excludes_relative_degree_one' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_initialCore_excludes_relative_twoSlit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_openBodies_clear_bridge' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GlobalShapeFreeProjection4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_surface_core_inter_attachCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_surface_must_hit_openObstacle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_v3_openBodies_clear_fixedBundle' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_B_of_global_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_no_v3_A_of_global_projection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_fixedV3BodyObstacle_subset_Zopen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_input_excludes_fixedBundle_winding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_GluedArmShellEnvelope4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_planPsi_mem_partner_openFraming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_glued_neck_subset_partner_openFraming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_glued_neck_subset_partner_framing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_oldPlanTEnd_center_mem_partnerCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePlanTEnd_center_eq_old' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_source_arm_meet' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_glued_arm_shell_envelope' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_HighBandFingerNeck4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_fingerArc_axis_open' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_fingerArc_subset_partner_core' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_fingerArcs_clear_of_coreClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_avoid_fingerArcs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_highBand_shrink_neck_nhds' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_old_glue_in_highBand_clear_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_RadialTaperMeridian4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_meridianTaper_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianTaper_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_meridianTaper_one' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_leftInverse' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_mapsTo' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_bijective_fderiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_eq_id' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaperTwist_eq_wide' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaper_disj_wide_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_oldShell_radial_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaper_transport_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_taper_angle_exposed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_radialTaper_changed_merTube_mem_highBand' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellArcSourceClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_fingerArc_source_ext_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellCaseALongitudeCollar4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_pinchedA_smallAngularBand_strict' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_smallAngularBand_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_longitudeCollar_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_widePinchedA_basisA_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_longitude_rot_add`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellGluedLongitude4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideGlued_basisA_old_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellModifiedCaps4D`

Build: **exit 0**; fresh artifacts; target warning entries: 2.

```text
'Poincare4DModern.Core.cdxUltra25_modifiedShellCap_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_modifiedShellCap_subset_full' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_modifiedShellCap_locallyFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_modifiedShellCap_union_closed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_modifiedShellCap_disj_foreign_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_modifiedShell_chordDom_sub`.

Benign linter entries, verbatim:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellModifiedCaps4D.lean:114:8: Unused tactic linter: `change ‖(euc4ToEuc2Prod (0 : Euc4)).1‖ ≤ _` does nothing.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellModifiedCaps4D.lean:116:8: Unused tactic linter: `change ‖(euc4ToEuc2Prod (0 : Euc4)).2‖ ≤ _` does nothing.

Note: This linter can be disabled with `set_option linter.unusedTactic false`
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreferredSelection4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_preferredHitLt_asymm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_preferredHitLt_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_preferred_puncture_selection_exists' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_preferred_puncture_selection_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_sub25_puncture_selection_priority' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_sub25_caseA_targets_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPreserveEmbeddedGeneric4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_core_injective_of_framing' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_collarShearDisc_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_generic_capFamily_preserve_embedded' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPrethinEmbeddedGeneric4D`

Build: **exit 0**; fresh artifacts; target warning entries: 1.

```text
'Poincare4DModern.Core.cdxUltra25_prethin_disjoint_embedded_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_generic_preserve_disjoint_cores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Benign linter entries, verbatim:

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellPrethinEmbeddedGeneric4D.lean:26:0: automatically included section variable(s) unused in theorem `Poincare4DModern.Core.cdxUltra25_prethin_disjoint_embedded_cores`:
  [SecondCountableTopology M]
consider restructuring your `variable` declarations so that the variables are not in scope or explicitly omit them:
  omit [SecondCountableTopology M] in theorem ...

Note: This linter can be disabled with `set_option linter.unusedSectionVars false`
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideCapsAndArcs4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideShellCap_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideShellCap_subset_full' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideShellCap_locallyFinite' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideShellCap_union_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideShellCap_disj_foreign_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_widePlan_flip`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGN4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_exists_wideGluedNeckAndOuterDataGen' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_exists_wideGluedNeckAndOuterData' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGlobalGNInterface4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

Structure/interface declarations only; no theorem endpoint to print.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_ShellWideGluedClear4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideGlued_shell_clear_fullB_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideGlued_shell_clear_round1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideGlued_shell_pairwise' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideGlued_outer_small' depends on axioms: [propext, Classical.choice, Quot.sound]
```

Private implementation helpers (not separate printed endpoints): `cdxUltra25_wideGlued_outer_disj`.

#### `Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25_WideMeridianExit4D`

Build: **exit 0**; fresh artifacts; target warning entries: 0.

```text
'Poincare4DModern.Core.cdxUltra25_wideShellExitSet_eq_twist_old' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawSet_props' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExit_disj_own_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawCore_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawCore_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawCore_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitCore_exact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitCore_radial' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawFramed_source' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawFramed_positive_mem' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawFramed_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_wideExitRawFramed_radial_project' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lifted_wide_exit_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25_lifted_wide_framed_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Frozen-file integrity

- `BKKPR15_16Stage4_SwarmP1AF3_V0_03B_Stage1ExtAndInv2V3Interface4D.lean`: `7c86ee856e53320b010871b853b601015c4d6c236b3eac12d8066c47b40dd185` (matches initial checkpoint).
- `BKKPR15_16Stage4_SwarmP1AF3_V0_03C_Sub1ExtAndSub2V3Reduction4D.lean`: `c35a5f0e524112df084ab580ce50104cfb656baeac1e604e1584a5ca09fa0136` (matches initial checkpoint).

**Final status:** SUB25_PARTIAL_THEOREMS_PROVED. Literal guarded all-Case-A body constructed; exact frozen witness in the no-hit regime and conditional positive-genus witness bridge certified. Unrestricted k = 3; no global obstruction flag; both frozen definitions unchanged.
