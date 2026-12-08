# CODEX_ULTRA_3A_STEP1_MASTER_SUB25_DONE
## Retargeted Sub2.5 endgame — certified reductions and geometric obstruction
Date: 2026-12-08 (Asia/Kuala_Lumpur). Lean 4.35.0. Exclusive `CdxUltra25B_*` lane.

### Status (do not promote conditional theorems to closure)

- The requested frozen invariant `V0CanonicalInv2V3` is unchanged. No source under `sources/`, any frozen file, or any sibling-owned module was edited by this lane. All builds used the prescribed `../tmp/lean_slot_exec.sh`.
- The supplied prior milestone `cdxUltra3A_hP1B_v3_uncond` is retained as reported by the user; this sprint did not re-run its root walk.
- **Literal F3-Sub2 and `hP1A_v3` are not unconditionally closed.** The proof pipeline from a *chosen* separated family and the actual two child families to their exact frozen targets is now formalized. The required existential B-family repair and direct child geometry are not established unconditionally. Sub2.4's exact separation/restoration remains a premise where stated.
- A separate, unconditional result rules out the raw-model normal-fibre and even full raw-carrier replacement of B caps. This is a restriction on a proposed construction, not an obstruction to every B-cap rerouting or a disproof of the target.

### 1. What is now proved

**Case-B selection/repair.**

1. `CdxUltra25B_01_RelativeBCoreCriterion4D`: `CdxUltra25BRelativeCores` needs only the B-side caps. Candidate caps may change the inner region up to a collar threshold `1/2 ≤ t < 1`, stay in their original framing ranges, and satisfy the original open/core obstacles with collective core injectivity. No A-side replacement or genericity is asked for. `cdxUltra25B_sub25_relative_cores_iff_caseA` proves an **iff**, for a fixed `sep` with `hFull`, between existence of that replacement and existence of a generic family plus all-Case-A selection. The generic sweep is rebased back to the original cap family with the maximum of the two collar thresholds, so no obstacle, diameter-by-containment, or carrier hypothesis is lost. The converse simply restricts the chosen generic family to B.
2. `CdxUltra25B_03B_InnerHalfSep4D`: `cdxUltra25B_relative_replaceB` retains the full outer-half framing and replaces only B entries of a given literal `sep`. Only the candidate B framing diameter and new strict-inner core avoidance need checking. `cdxUltra25B_relative_replaceB_base_eq` preserves `M_A1`, `M_B1`, and `Z_fill_sep` definitionally; the record also retains the original A entries and all base filled-pairing data. `cdxUltra25B_exists_caseA_relative_B` proves: given the new candidate family and inner-inner injectivity/inner-to-old-outer avoidance (besides collar, diameter and obstacle conditions), some new `sep'` and its generic family/selection have exclusively A targets. Outer-outer injectivity is supplied by `CaseASep_01`. The new inner caps may leave the old framing ranges, unlike module 01. No existence claim for these caps is made.

3. `CdxUltra25B_03C_InnerCandidateFactory4D`: the exact six candidate requirements are packaged as `CdxUltra25BInnerCandidateGeom sep`. `CdxUltra25BInnerCandidateFactory` requires, from *mere nonemptiness* of legal separation, the existence of **some** sep with that geometry. `cdxUltra25B_postSeparation_caseA_of_inner_candidate` proves the chosen-separation Case-A predicate from that factory. The final two corollaries `cdxUltra25B_sub2V3_of_inner_candidate_directChildren` and `cdxUltra25B_hP1A_of_inner_candidate_directChildren` take only the ordinary Sub2.4 lemma, existential inner candidate factory, and selected direct child leaf. No extra closed-local-fill guard; no repair of an arbitrary prescribed sep. B-B hits vanish in the repaired family's generic selection; A-B hits need not vanish.

**Witness-preserving frozen V3 handoff.**

4. `CdxUltra25B_02A_TightSelectedCarrier4D`: `cdxUltra25B_exists_tight_matched_wideBody` retains the exact wide body and corresponding literal body: closed union of body environments, equal per-branch body carrier, genus, literal ChildA attaching longitude and selected puncture partner (not all ChildB maps). The hypotheses include the selected limit guard and all-Case-A selection. `cdxUltra25B_round1_of_tight_selected_children` assembles actual `V0Round1WitnessV3` through the direct carrier-only route on those matching geometries.
5. `CdxUltra25B_02B_SelectedSepV3Handoff4D`: `CdxUltra25BSub24V3WithChoice Ready` replaces the ordinary final `Nonempty sep` with `∃ sep, Ready sep`; `CdxUltra25BSub25V3OnChoice Ready` only handles such output. `cdxUltra25B_sub2V3_of_chosen_sep` derives **the exact literal** `V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3` (= the `hF3_sub2` argument of frozen Frontier V13), reusing closed Sub2.1–2.3. `cdxUltra25B_hP1A_v3_of_chosen_sep` invokes the unconditional Sub3 closure. Joint-direct-cap versions require one chosen `sep,G,Sel,B,D` with actual `CdxUltra25WideDirectCaps B`, not a universal literal-body/child factory.
6. `CdxUltra25B_02C_ClosedLocChoiceRoot4D`: exploits the actual closed-local-fill Stage-1 witness, an unconditional NoPar Sub2.4 result, and chosen restoration. The conditional root `cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children` has exactly premises `CdxUltra25BRestoreWithChoice CdxUltra25BRelativeBCoresPred` and `CdxUltra25BSelectedMatchedChildLeaf`. The restoration still ranges over all NoPar inputs; the child leaf still ranges over selected exact sep satisfying CaseA, but chooses one G/Sel. `cdxUltra25B_hP1A_v3_of_restore_tight_selectedCaps` uses a joint existential instead of a universal provider. This proves the exact frozen hP1A *conditionally*, not a literal universally quantified F3-Sub2 from merely closedLoc inputs.
7. `CdxUltra25B_06_PostSeparationChoice4D`: ordinary Sub2.4 may be used without redoing its slab pairings. `CdxUltra25BPostSeparationChoice Ready` receives only **Nonempty** legal separation and gives `∃ sep, Ready sep`; the witness need not equal the original. `cdxUltra25B_sub24_choice_of_post_separation` and the F3-Sub2/hP1A corollaries formalize the quantifier seam. An ordinary NoPar restoration can similarly be upgraded.
8. `CdxUltra25B_07_DirectChildChoice4D`: **guard-free literal F3-Sub2** route through the already compiled `CdxUltra25_45.cdxUltra25_round1_caseA_of_direct_child_provider` and `CdxUltra25_41`; no old closed local-fill puncture-ball guard or universal arbitrary literal-body factory. The new `CdxUltra25BSelectedDirectChildLeaf` requires a direct-child provider on every wide-body choice over one chosen all-Case-A G/Sel for each selected sep; it does not require providers on other G/Sel. `cdxUltra25B_sub2V3_of_relativeBCores_directChildren` and `cdxUltra25B_hP1A_v3_of_relativeBCores_directChildren` require only the chosen Sub2.4 relative-B output and the child leaf. Alternatively, `cdxUltra25B_sub2V3_of_caseA_repair_directChildren` and `cdxUltra25B_hP1A_v3_of_caseA_repair_directChildren` use the ordinary Sub2.4 result plus an existential post-separation repair and that child leaf.

**New unconditional obstruction to the raw replacement.**

9. `CdxUltra25B_04_ModelCenterObstruction4D`: for *every* normal parameter `w : ClosedD2`, the lifted raw B-meridian at disk center is in PlaneA and the closed unit ball. Its image is in the exact first-disc Stage-3 sheet, hence forbidden by `stage3WhitneyObstacle` for any smooth cap. This improves the single zero-offset center observation to the entire normal fibre.
10. `CdxUltra25B_05_RawCarrierExit4D`: the lifted raw framing is a topological embedding. For an arbitrary continuous filling in the entire raw carrier with degree-one boundary data, project through its continuous inverse to the first disk parameter. The verified Brouwer disk extension lemma forces a zero, hence a sheet hit by 04. Using the actual `C_parB` half-collar formula and the norm-preserving `swarmPuncDiskDiffeo2D` reparametrization, `cdxUltra25B_parallelB_inner_exits_rawCarrier` proves that **every actual B parallel cap has at least one strict-inner-half core point outside the full raw B-meridian carrier**, for every sep. No construction entirely inside that raw carrier can perform the repair. This does not imply anything about reroutings within the tubed cap or a larger complement.

### 2. Endgame / exact residual geometry

For the literal frozen F3-Sub2, the most concrete new route is:

```lean
cdxUltra25B_sub2V3_of_inner_candidate_directChildren
  (h24 : V0Sub2_4_Round1CapSeparation_V3)
  (hFactory : CdxUltra25BInnerCandidateFactory)
  (hChild : CdxUltra25BSelectedDirectChildLeaf)
-- result: V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3
-- hP1A corollary: cdxUltra25B_hP1A_of_inner_candidate_directChildren

cdxUltra25B_sub2V3_of_relativeBCores_directChildren
  (h24 : CdxUltra25BSub24V3WithChoice CdxUltra25BRelativeBCoresPred)
  (hChild : CdxUltra25BSelectedDirectChildLeaf)
-- result: V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3

cdxUltra25B_sub2V3_of_caseA_repair_directChildren
  (h24 : V0Sub2_4_Round1CapSeparation_V3)
  (hRepair : CdxUltra25BPostSeparationChoice CdxUltra25BSelectedCaseAPred)
  (hChild : CdxUltra25BSelectedDirectChildLeaf)
-- same result, no arbitrary prescribed sep
```

The matching hP1A corollaries are compiled. For actual closedLoc Stage-1 use `cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children` or the joint restoration theorem in 02C. These are proof reductions and all stated premises must be discharged before asserting unconditional closure.

The tight body with exact longitude is available under its selected guard; the direct wide-body route bypasses that guard. The remaining direct child certificate is `CdxUltra25WideDirectCaps B`, requiring the actual ChildA and ChildB families on the selected body with the stated open-body/envelope, finite-hit/top-cap and pairing properties. Those families are not manufactured by an assembler. In particular the supplied `Cdx25P1_20` witness determines the attaching longitude and target but is not an exterior filling of that longitude.

For B elimination, 03B reduces the missing geometric construction to a family `C` and precisely six tests on B entries: (i) unchanged framing for `1/2 ≤ ‖u‖`; (ii) control diameter; (iii) strict-inner Zopen avoidance; (iv) strict-inner Zcore avoidance; (v) collective inner-inner injectivity; (vi) strict-inner-to-original-outer separation. 01 gives an exact alternate fixed-carrier criterion with a relaxed outer threshold. These are not consequences of general position alone.

### 3. Mathematical audit of proposed shortcuts

- The all-Case-A selection iff in the original `CdxUltra25_ShellPreferredSelection4D` forbids every B-B coincidence, including B self-hits. Adding or moving an A cap without removing B-B itself cannot fix that iff; a generic family is triple-free. A finger move is not a certified conversion of B-B to A.
- The pre-existing `CaseASep_04` crossing-slab and self-plumbing theorems demonstrate the limits of fixed-carrier generic perturbations. These hypotheses are local certificates, not a counterexample to all possible legal separated families. The new 01 exact criterion does not contradict those obstructions.
- The combined initial selected-parallel family has filled signed pairings, but `Sub24Stage0CleanFamilyGen` carries `hM0_pair_slab` and `hPair_par_base`; the final sep carries `hM1_pair` for base caps, not a framed simultaneous parallel-B/parallel-B cancellation system. Step F moves par caps off pushed base caps/exact neck/slab and retains finite, not necessarily empty, self hits. There is no existing proof that the required smooth Whitney disks have embedded disjoint interiors, framings and room in the actual obstacle complement or that cancellation does not recreate B-B intersections.
- `outCaps.toF3S2.clean.capB` retains the prepared tubed cap in the inner region. The clean outer half is not an embedding certificate for its inner region. The new 04–05 proofs preclude using the raw local model (even arbitrary continuous fillings confined to its range) as a substitute. A genuine controlled detour outside that carrier is necessary. The newer read-only `CaseASep_03` construction from clean globally separated `M_B1` requires actual clean base geometry; it does not prove it.
- The Stage-1 choice is fixed by the upstream puncture construction. Dropping parallel branches or changing the frozen invariant would not be a proof. The exact root reductions preserve all stated inputs; in particular the weaker closedLoc route is not passed off as a proof of the universally quantified F3-Sub2.

### 4. Build and dependency evidence

Every module listed below is a new, successful queued target. Target diagnostic warnings/errors = 0; dependency replay warnings in pre-existing modules do not count as target warnings. Whole-word banned-token scan = 0 for each source. Each source <600 lines. The foundational dependency lists have exactly `propext, Classical.choice, Quot.sound`. These checks certify the encoded theorems, including conditional ones, not the outstanding hypotheses.

Build command form (executed per target):
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>
```

**Successful new target modules: 10. Printed declarations: 57.**

| Module suffix (full prefix `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_`) | Lines | Exit | Source SHA256 |
|---|---:|---:|---|
| `01_RelativeBCoreCriterion4D` | 259 | 0 | `b8f6d854954aad622146d3f44818eaaeae419b63f79cae50600add8e4a4d6a62` |
| `02A_TightSelectedCarrier4D` | 130 | 0 | `d533dbd18c2fd7bb8eb79d3814f826d27b40e7116d88247eb830583b0931e01d` |
| `02B_SelectedSepV3Handoff4D` | 269 | 0 | `97a4535de8ee78876429b4a8750489238f215dc0ffb4ca151668d2779804bb4b` |
| `02C_ClosedLocChoiceRoot4D` | 325 | 0 | `f3f1df30ca2330d7d181719385f42b8e56508a8f58781862b7543aef22ac68fb` |
| `03B_InnerHalfSep4D` | 199 | 0 | `9b830cf4520c543fbd3bf115b6d5148b53dd197beb972cb5ac2cdf602f09574f` |
| `03C_InnerCandidateFactory4D` | 115 | 0 | `ddc8617bd5f773d30337cc09d5e5c52ebf7f46c1452b534f5e4cc86866c95654` |
| `04_ModelCenterObstruction4D` | 93 | 0 | `32666feadab80e157d6b3a27254c7c57fb1d4f4cc60831a924350a38cb9f131d` |
| `05_RawCarrierExit4D` | 187 | 0 | `767f9bce82707458f5705266f369404db4c944b198847b3ffe713b0233420e77` |
| `06_PostSeparationChoice4D` | 95 | 0 | `d7b2f0cf198f69db3d6f3a9f9d1ef665ba39b1492685948c6f3dfe939a84b5cb` |
| `07_DirectChildChoice4D` | 91 | 0 | `d981aea234323ce393567b3c2739e79f881b5be158fe9bf654f574a51bf1f0e0` |

### 5. Per-module exact theorem names, compiled hashes and verbatim #print axioms

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_01_RelativeBCoreCriterion4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_01_RelativeBCoreCriterion4D.lean`
- Compiled .olean SHA256: `cbcdeab4761f8c9c7e8c1ec78d8e8bfe157af8f63229106574cc30729834b7c3`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 259 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_01_RelativeBCoreCriterion4D.lean:257:0: 'Poincare4DModern.Core.cdxUltra25B_relative_cores_iff_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_01_RelativeBCoreCriterion4D.lean:258:0: 'Poincare4DModern.Core.cdxUltra25B_sub25_relative_cores_iff_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean`
- Compiled .olean SHA256: `d832b87bf319b2d8c30d527cafb2188299e1916106a750b581a33a41e2a0d0d9`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 130 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:123:0: 'Poincare4DModern.Core.CdxUltra25BInitialBCores' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:124:0: 'Poincare4DModern.Core.CdxUltra25BSelectedCaseA' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:125:0: 'Poincare4DModern.Core.cdxUltra25B_selectedCaseA_of_initialBCores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:126:0: 'Poincare4DModern.Core.CdxUltra25BTightLiteralMatch' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:127:0: 'Poincare4DModern.Core.cdxUltra25B_exists_tight_matched_wideBody' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:128:0: 'Poincare4DModern.Core.CdxUltra25BMatchedChildProvider' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02A_TightSelectedCarrier4D.lean:129:0: 'Poincare4DModern.Core.cdxUltra25B_round1_of_tight_selected_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean`
- Compiled .olean SHA256: `bf921be4cd299a12125a3063dc00fceb152a9354bd83521fe214b3296e68a803`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 269 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:262:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_chosen_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:263:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_chosen_sep' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:264:0: 'Poincare4DModern.Core.cdxUltra25B_sub24V3_choice_caseA_of_Bcores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:265:0: 'Poincare4DModern.Core.cdxUltra25B_sub24V3_choice_caseA_of_relativeBCores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:266:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_selected_directCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:267:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_joint_selected_directCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02B_SelectedSepV3Handoff4D.lean:268:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_selected_directCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean`
- Compiled .olean SHA256: `8c1d4b1881a653b46d21fed0319ffc952f695ff1818d9264ec8c01ae577ffec5`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 325 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:316:0: 'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_chosen_sep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:317:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_sub2ClosedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:318:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_closedLoc_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:319:0: 'Poincare4DModern.Core.cdxUltra25B_sub24ClosedLoc_of_restore_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:320:0: 'Poincare4DModern.Core.cdxUltra25B_restore_choice_caseA_of_relativeBCores' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:321:0: 'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_tight_selectedCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:322:0: 'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_selected_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:323:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_02C_ClosedLocChoiceRoot4D.lean:324:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_tight_selectedCaps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D.lean`
- Compiled .olean SHA256: `855844c23c858bccb78f0d88e60a42f67a72a4f8de8a099c37499ff797eac40f`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 199 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D.lean:196:0: 'Poincare4DModern.Core.cdxUltra25B_relative_replaceB' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D.lean:197:0: 'Poincare4DModern.Core.cdxUltra25B_relative_replaceB_base_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03B_InnerHalfSep4D.lean:198:0: 'Poincare4DModern.Core.cdxUltra25B_exists_caseA_relative_B' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean`
- Compiled .olean SHA256: `ec7f6b07a8c66e35bfe6eedebb4038ae359d82a158ff46e3204852cb64e50ed0`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 115 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:109:0: 'Poincare4DModern.Core.CdxUltra25BInnerCandidateGeom' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:110:0: 'Poincare4DModern.Core.CdxUltra25BInnerCandidateFactory' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:111:0: 'Poincare4DModern.Core.cdxUltra25B_postSeparation_caseA_of_inner_candidate' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:112:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_of_inner_candidate_factory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:113:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_inner_candidate_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_03C_InnerCandidateFactory4D.lean:114:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_of_inner_candidate_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D.lean`
- Compiled .olean SHA256: `2f1f6873a0784f9a501c02d2b4a779cc3cf1f5b9dfce4b11bdcbbe0c7d2c153f`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 93 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D.lean:89:0: 'Poincare4DModern.Core.cdxUltra25B_diskCenter' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D.lean:90:0: 'Poincare4DModern.Core.cdxUltra25B_model_center_fibre_planeA' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D.lean:91:0: 'Poincare4DModern.Core.cdxUltra25B_model_center_fibre_hits_sheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_04_ModelCenterObstruction4D.lean:92:0: 'Poincare4DModern.Core.cdxUltra25B_cap_core_avoids_raw_center_fibre' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean`
- Compiled .olean SHA256: `3edffcad92bff48ba8c5bae6db4a8a5ad06249ebaa6602b19cdc21c61d663536`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 187 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:181:0: 'Poincare4DModern.Core.cdxUltra25B_rawModel' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:182:0: 'Poincare4DModern.Core.cdxUltra25B_rawModel_embedding' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25B_rawCarrier_filling_hits_sheet' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:184:0: 'Poincare4DModern.Core.cdxUltra25B_cap_must_exit_rawCarrier' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:185:0: 'Poincare4DModern.Core.cdxUltra25B_parallelB_outer_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_05_RawCarrierExit4D.lean:186:0: 'Poincare4DModern.Core.cdxUltra25B_parallelB_inner_exits_rawCarrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean`
- Compiled .olean SHA256: `4fa85d54096513a5989b22f4b3b0097325b565f7e2f7e58a86ebbdf67ef35706`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 95 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:88:0: 'Poincare4DModern.Core.CdxUltra25BPostSeparationChoice' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:89:0: 'Poincare4DModern.Core.cdxUltra25B_sub24_choice_of_post_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:90:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_post_separation_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:91:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_of_post_separation_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:92:0: 'Poincare4DModern.Core.CdxUltra25BOrdinaryRestore' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:93:0: 'Poincare4DModern.Core.cdxUltra25B_restore_choice_of_post_separation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_06_PostSeparationChoice4D.lean:94:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_of_restore_repair_matched_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D`

- Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean`
- Compiled .olean SHA256: `f8f2875ae2db846d05cda3a552895541a013a2dcc9a05b0069bce3315fd7f8ff`
- Build exit 0; 0 target warnings/errors; 0 banned tokens; 91 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:85:0: 'Poincare4DModern.Core.CdxUltra25BSelectedDirectChildLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:86:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_selected_caseA_direct' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:87:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_relativeBCores_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:88:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_relativeBCores_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:89:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_caseA_repair_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_07_DirectChildChoice4D.lean:90:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_caseA_repair_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### 6. Transitive root walks (additional independent kernel-dependency check)

Read-only replay of `coord_lead/tools/walk_root.lean.part` on the new imports, using the same mandatory queue (`lake env lean --stdin`, no scratch files). Exit 0. Verbatim output (the exact arrow hypotheses remain visible):

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_sub2V3_of_inner_candidate_directChildren visited=57906
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_sub2V3_of_inner_candidate_directChildren : Poincare4DModern.Core.V0Sub2_4_Round1CapSeparation_V3 →
  Poincare4DModern.Core.CdxUltra25BInnerCandidateFactory →
    Poincare4DModern.Core.CdxUltra25BSelectedDirectChildLeaf →
      Poincare4DModern.Core.V0Sub2_Round1BranchHandoffV3 Poincare4DModern.Core.SwarmP1AStage3ExtraFullPred
        Poincare4DModern.Core.V0CanonicalInv2V3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_of_inner_candidate_directChildren visited=70842
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_hP1A_of_inner_candidate_directChildren : Poincare4DModern.Core.V0Sub2_4_Round1CapSeparation_V3 →
  Poincare4DModern.Core.CdxUltra25BInnerCandidateFactory →
    Poincare4DModern.Core.CdxUltra25BSelectedDirectChildLeaf → Poincare4DModern.Core.hP1A_v3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children visited=72116
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_relativeBCores_and_matched_children : Poincare4DModern.Core.CdxUltra25BRestoreWithChoice
    Poincare4DModern.Core.CdxUltra25BRelativeBCoresPred →
  Poincare4DModern.Core.CdxUltra25BSelectedMatchedChildLeaf → Poincare4DModern.Core.hP1A_v3
WALK root=Poincare4DModern.Core.cdxUltra25B_parallelB_inner_exits_rawCarrier visited=62382
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.cdxUltra25B_parallelB_inner_exits_rawCarrier : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η : Poincare4DModern.Core.ControlRadius}
  {P : Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r (Poincare4DModern.Core.p1aPieceInputRadius η) K ι}
  {Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 η P} {η_cap η_pre2 η_sep : Poincare4DModern.Core.ControlRadius}
  {hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv}
  {outCaps : Poincare4DModern.Core.Sub24OutwardCapsGen η_cap η_pre2 Qv hLift}
  {S1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {sep : Poincare4DModern.Core.Extra05Round1SeparatedCapsV2Gen η_cap η_pre2 η_sep Qv hLift outCaps S1} (k : Qv.Q.S.κ)
  (j : Fin (S1.T k).stage.toThickened.genus) (h : S1.isParTorus k (Fin.cast ⋯ j)),
  have m := S1.parTorusLabel k (Fin.cast ⋯ j) h;
  ∃ u, ‖↑u‖ < 1 / 2 ∧ (sep.C_parB k j h).disc.core u ∉ Set.range (Poincare4DModern.Core.cdxUltra25B_rawModel m)
```

The two primary roots explicitly contain three geometric arrow premises; the closed-local-fill root has two. Passing these walks establishes their conditional theorems and the raw-carrier obstruction, not inhabitation of those premises.

### 7. Disposition

Retain the compiled result and obstruction modules. Independent read-only mathematical referee verified 01, 02A/B/C, 03B, 04, 05, 06 and 07 scope; the exact theorem statements and dependency traces are the evidence. Do not mark F3-Sub2, hP1A_v3, or the full project theorem closed. The next decisive geometric test is to construct the inner-half repair outside the raw carrier against the actual Zopen/Zcore and prove the six conditions; in parallel complete the two child families on a selected Case-A body. No changes to frozen sources or sibling ownership are necessary for those next steps.


## Continued endgame sprint — 11 additional kernel-checked modules

Time: 2026-12-08, Asia/Kuala_Lumpur. This entry supplements (does not overwrite) the earlier 01–07 certificate. The scope remains frozen `V0CanonicalInv2V3`. All new source writes were to the exclusive `CdxUltra25B_*` namespace. The supplied Pillar B milestone is retained as reported; this continuation does not claim a new Pillar B root walk (the B58 compiled artifact is not present in this local build tree).

### A. Results and exact scope

**No unconditional Case-B elimination or positive-genus child construction was established.** The following are new results, rather than re-statements of the earlier relative-core criterion.

1. **08 — base-meridian crossing escape.** A transverse A/B or B/B base-meridian collision forces a positive metric excursion on either the opposing base meridian or any candidate B-parallel core, for arbitrary continuous changes across admissible separated witnesses. The comparison includes the inverse puncture-parameter change. If the offending B base is fixed, the excursion must occur in the parallel cap (`cdxUltra25B_BB_fixed_base_parallel_escape`). This is a local quantitative obstruction to a uniformly small push-off from the base meridians, not to a large detour.
2. **09 — uniform per-corner raw-carrier escape.** `cdxUltra25B_rawCarrier_positive_escape` proves that for each fixed target corner there exists a strictly positive threshold δ independent of the choice of sep, and every B-parallel cap targeting that corner has a point at norm < 1/2 at distance ≥ δ from every point of the full lifted raw meridian handle. The normalized second-plane projection of the prescribed half-collar circle has degree one; a filling confined to the open RawZone would hit the forbidden first sheet. Compactness of the raw handle then gives the metric threshold. The theorem does not assert one uniform δ over all corners or rule out excursions beyond the neighborhood.
3. **20–21 — fixed-budget crossing criterion and exact allowed regions.** `cdxUltra25B_fixedAllowedCore` uses the fixed attaching boundary, two-sided control-radius band, and the permanent Stage-1 obstacle complement, independent of the movable M1 obstacles and sep carriers. Every admissible generic core lies in it. `cdxUltra25B_fixedAllowed_crossing_no_caseA` forces Case B for *every* legal sep and generic family on that Stage-1 input **if** a fixed-boundary crossing certificate on the allowed sets is supplied. No claim that such a certificate is realized by a particular legal input is made.
4. **21–22 — independent overlap components.** The permitted regions are locally finite with compact containers; every branch has finitely many overlap neighbors. The quotient by the B-side overlap relation separates components; `cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory` proves an exact equivalence of the original geometric factory and solving each component on a chosen legal witness. It is not claimed that all components are finite. This localizes the remaining collective injectivity work while preserving the literal diameter and obstacle conditions; it does not construct the component candidates.
5. **30–31 — recover geometric pair selection from the actual base B pairing.** The finite Hall argument for two-sheet covers selects a perfect matching from edges of the existing involution, rather than assigning unrelated opposite-sign matches. For the actual `sep.hM1_pair k k true`, `cdxUltra25B_base_geometric_whitney_pairs` chooses every unordered pair of distinct parameter preimages of a positive or negative self-hit exactly once, with its corresponding original opposite pair and supplied continuous filling loop in `sep.Z_fill_sep` at the original radius. No assumption that the original ordered pairing commutes with parameter swap is made. This is matching of unoriented *parameter-pair orbits*, not distinct physical locations in the presence of triple points. It is not a framed embedded Whitney-disk theorem, does not remove even one intersection, and does not extend the supplied base pairing to arbitrary parallel B-B intersections.
6. **10–12 — exact same-body, literal ChildA/ChildB handoff.** `cdxUltra25B_round1_tight_literal_of_children` uses the already compiled `Cdx25P1_30` adapter from the literal selected body and its two child families into `CdxUltra25_41` carrier-only V3 assembly. The ChildA and ChildB factories in 11 are independent providers over the actual certified tight selection, but their output is assembled on the *same body*, preserving the literal attaching maps and the selected puncture witness. The 12 stage-aware choice has access to the actual Stage-1 clearance and may select a different admissible sep rather than repairing an adversarial one. It has a no-puncture bypass with no child or limit guard, and an alternative guarded Case-A branch with the two literal child leaves.
7. **32 — integrated componentwise literal root.** The chosen restored witness need only have component candidates, not a universally quantified injectivity hypothesis on an arbitrary original sep. On the actual closed-local-fill Stage-1 path the selected limit guard is supplied automatically; the two concrete literal children are passed through the witness-preserving adapter to the exact frozen `hP1A_v3`.

### B. Verified exact conditional endgame entry points

Literal universally quantified F3-Sub2, with the ordinary Sub2.4 premise, stage-aware choice and the two child leaves:

```lean
cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren
  (h24 : V0Sub2_4_Round1CapSeparation_V3)
  (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrGuardedCaseAPred)
  (hA : CdxUltra25BSelectedLiteralChildAFactory)
  (hB : CdxUltra25BSelectedLiteralChildBFactory)
-- V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3

cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren
  (h24 : V0Sub2_4_Round1CapSeparation_V3)
  (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BNoPuncturesOrLiteralChildrenPred)
-- hP1A_v3
```

For the actual closed-local-fill path, the integrated componentwise root (no extra guard):

```lean
cdxUltra25B_hP1A_v3_of_restore_components_literalChildren
  (hRestore : CdxUltra25BRestoreWithChoice CdxUltra25BComponentReady)
  (hA : CdxUltra25BSelectedLiteralChildAFactory)
  (hB : CdxUltra25BSelectedLiteralChildBFactory)
-- hP1A_v3

cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren
  (hRestore : Cdx24RestoreSeparatedCaps)
  (hComponents : CdxUltra25BOverlapComponentFactory)
  (hA : CdxUltra25BSelectedLiteralChildAFactory)
  (hB : CdxUltra25BSelectedLiteralChildBFactory)
-- hP1A_v3
```

The intermediate theorem `cdxUltra25B_sub2ClosedLoc_of_restore_components_literalChildren` returns **V0Sub2_Round1BranchHandoffV3_ClosedLoc**; it does not return the stronger arbitrary Stage-1 V3 handoff. The hP1A corollary uses the already proved upstream closed-local-fill producer. All arrows remain premises, not newly inhabited geometric certificates.

**Precisely unresolved:** legal Sub2.4 restoration (or ordinary Sub2.4 for the literal V3 route); componentwise controlled inner-half B cap geometry, including collective core injectivity and strict-inner-to-old-outer avoidance; actual selected positive-genus ChildA and ChildB cap constructions. The no-puncture route discharges child construction only where a zero-puncture selection is already available.

**Whitney/finger-move audit:** opposite signed, continuously filled *base* pairings are now sufficient to select one original filled edge per unordered self-hit orbit; they do not provide the embedded, correctly framed, other-cap-disjoint Whitney disks or guaranteed terminating intersection-reducing edits needed for B-B elimination. Neither creating A-B hits nor changing selection can erase a persisting B-B collision, by the established all-Case-A iff. The 08/09 obstructions constrain small relative movements; 20/21 concerns only the stated budget-crossing certificate. No unconditional no-go or unconditional affirmative claim is justified.

Independent read-only audit of 09/30/31/32 confirmed these precise scopes and the 22 component split. No assertions of closure are made for hB_core, F3-Sub2, hP1A_v3, or the full endpoint.

### C. Build attestations and checks

Every target below was built using the mandatory `zsh ../tmp/lean_slot_exec.sh env PATH=".../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>` command, exit 0. Final target-only diagnostics and `#print axioms` were read from the successful Lake .trace files and checked for source declaration count, exact dependency set, word-boundary banned-token scan, and source length. Dependency replay warnings belonging to older modules are not target warnings.

| Module suffix (prefix `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_`) | Lines | Printed declarations | Target warnings/errors | Banned words | Source SHA256 | Compiled .olean SHA256 |
|---|---:|---:|---:|---:|---|---|
| `08_BaseCrossingEscape4D` | 189 | 7 | 0 | 0 | `89cb09afb357ac9ba2b10beb94416813990e7b4641df9fb64c556128ce48c06d` | `0d760149c0eb0ca4adbe685f5bc1de242fdfeb23fed2024fd723cb76ffa7c809` |
| `09_RawNeighborhoodEscape4D` | 248 | 7 | 0 | 0 | `a0c26002a6e71d6dbc859ef3bf6bcbfda33afd609136a21cbbde117b221063e0` | `21da37f022dcfaf2d9d905a95e358f8429c674891f48ac9b967459e5723dc1f7` |
| `10_SelectedLiteralChildrenRoot4D` | 108 | 8 | 0 | 0 | `39ead703b50e1812cfce072663845d9a17b8e2295a626a81116f633ebfe4d933` | `7eba116b2cba15f3d5132d8cd87ca2d6142a24b72328f0ae0bde3c29f66e805c` |
| `11_ConcreteSelectedChildLeaves4D` | 163 | 13 | 0 | 0 | `f632acc0c11f597baa5577c40b7b2118e27d42fb1ab257693a3f514e20c46d12` | `d5218b6ae1e7ce91743bca9123aeabcf92a21c370dc51c6b2b8d6fb627bac43d` |
| `12_StageAwareJointChoice4D` | 171 | 13 | 0 | 0 | `85922a2829325d5a06bc8664583b2a6e564e609ceec8d6718c7574722a9e276f` | `977c2137dcba23470b9297394865b7e6c46205ad32359f0a88c0bb8046add80f` |
| `20_ControlledBBLinking4D` | 179 | 7 | 0 | 0 | `a8875351b749538f5f7c9bf26eb206f827ffebd4c28b06270fd707a5aefa6f0b` | `5c40aa2818ddb84c3819b279a6b29192f1c297c944baebe375451206c1977dc3` |
| `21_AllowedBBComponents4D` | 227 | 7 | 0 | 0 | `1f3a30e6d10bf0f37b243427469c5541f0c3cdba453cdf6ecad4b70d585b3d5b` | `b9df3258a7995146726bba0611dbfab217165e7747fae6717a1d6dab02d93f13` |
| `22_OverlapGraph4D` | 169 | 11 | 0 | 0 | `77a8a252d9b325c6deccafbc58988f5201e8617ac2e20e5e71afe518f803b730` | `af01207cce3339b51c2e24fd284cf20b11d159bc3ac111e94aeb667c03d8f6c6` |
| `30_GeometricPairSelection4D` | 185 | 3 | 0 | 0 | `88529406a657901dc2a402b11abb0fd08f4da2798a9bd796685ff8677c128f26` | `ea58a9cb9ea8fa76ca4ad86111151dcfbdb05eb568e84ab208302a776bc94e4f` |
| `31_BaseGeometricWhitneyPairs4D` | 91 | 2 | 0 | 0 | `fe500bf48c529340a9651aae1fd4108c76d1d82bd7b592c784b4096c5471b3a9` | `58a8474132161f764024ad08624d1f3fdffea7e26e4afc9f304ba01d0cde949a` |
| `32_ComponentLiteralRoot4D` | 80 | 6 | 0 | 0 | `e06075265ba4b8dfe2e0cbd3b3f26f01b10f57698c147e068f280c230e834181` | `230f1bac50f90f66811b64e519204f39a24861bfdde508058b41916525a8d250` |

**Total for this continuation: 11 compiled targets, 84 checked printouts, 0 target warnings/errors, 0 banned tokens.**

### D. Exact theorem names and verbatim print output

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:182:0: 'Poincare4DModern.Core.cdxUltra25B_disjoint_replacements_force_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25B_unpunctureDisk' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:184:0: 'Poincare4DModern.Core.cdxUltra25B_unpunctureDisk_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:185:0: 'Poincare4DModern.Core.cdxUltra25B_parallelB_disj_base_cores' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:186:0: 'Poincare4DModern.Core.cdxUltra25B_AB_base_crossing_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:187:0: 'Poincare4DModern.Core.cdxUltra25B_BB_base_crossing_escape' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_08_BaseCrossingEscape4D.lean:188:0: 'Poincare4DModern.Core.cdxUltra25B_BB_fixed_base_parallel_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:241:0: 'Poincare4DModern.Core.cdxUltra25B_raw_first_norm_lt_one' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:242:0: 'Poincare4DModern.Core.cdxUltra25BRawZone' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:243:0: 'Poincare4DModern.Core.cdxUltra25B_rawZone_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:244:0: 'Poincare4DModern.Core.cdxUltra25B_rawZone_contains_model' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:245:0: 'Poincare4DModern.Core.cdxUltra25B_rawZone_lift_open' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:246:0: 'Poincare4DModern.Core.cdxUltra25B_parallelB_inner_escapes_rawZone' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_09_RawNeighborhoodEscape4D.lean:247:0: 'Poincare4DModern.Core.cdxUltra25B_rawCarrier_positive_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:100:0: 'Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildren' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:101:0: 'Poincare4DModern.Core.cdxUltra25B_round1_tight_literal_of_children' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:102:0: 'Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildrenPred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:103:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_selectedLiteralChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:104:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_joint_selectedLiteralChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:105:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_selectedLiteralChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:106:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_repair_selectedLiteralChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_10_SelectedLiteralChildrenRoot4D.lean:107:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_repair_selectedLiteralChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:150:0: 'Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:151:0: 'Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildAFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:152:0: 'Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildBFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:153:0: 'Poincare4DModern.Core.CdxUltra25BGuardedCaseA' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:154:0: 'Poincare4DModern.Core.cdxUltra25B_guardedCaseA_of_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:155:0: 'Poincare4DModern.Core.cdxUltra25B_literalChildren_of_guardedCaseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:156:0: 'Poincare4DModern.Core.CdxUltra25BGuardedCaseAPred' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:157:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_guardedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:158:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_guardedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:159:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_guardedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:160:0: 'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_selectedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:161:0: 'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_restore_relativeBCores_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_11_ConcreteSelectedChildLeaves4D.lean:162:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_relativeBCores_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:158:0: 'Poincare4DModern.Core.CdxUltra25BStageAwarePostSeparationChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:159:0: 'Poincare4DModern.Core.cdxUltra25B_stageAware_of_postSeparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:160:0: 'Poincare4DModern.Core.cdxUltra25B_sub24_choice_of_stageAware_postSeparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:161:0: 'Poincare4DModern.Core.CdxUltra25BSelectedNoPunctures' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:162:0: 'Poincare4DModern.Core.cdxUltra25B_selectedNoPunctures_of_joint_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:163:0: 'Poincare4DModern.Core.CdxUltra25BNoPuncturesOrLiteralChildrenPred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:164:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_noPunctures_or_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:165:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_noPunctures_or_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:166:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:167:0: 'Poincare4DModern.Core.CdxUltra25BNoPuncturesOrGuardedCaseAPred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:168:0: 'Poincare4DModern.Core.cdxUltra25B_stageAware_literalChildren_of_guardedCaseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:169:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_12_StageAwareJointChoice4D.lean:170:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_guardedCaseA_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:172:0: 'Poincare4DModern.Core.cdxUltra25B_controlBand' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:173:0: 'Poincare4DModern.Core.cdxUltra25B_controlled_core_in_band' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:174:0: 'Poincare4DModern.Core.cdxUltra25B_crossing_inside_allowed_sets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:175:0: 'Poincare4DModern.Core.cdxUltra25B_controlled_boundary_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:176:0: 'Poincare4DModern.Core.cdxUltra25B_generic_controlled' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:177:0: 'Poincare4DModern.Core.cdxUltra25B_budget_crossing_no_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_20_ControlledBBLinking4D.lean:178:0: 'Poincare4DModern.Core.cdxUltra25B_budget_disjoint_no_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:220:0: 'Poincare4DModern.Core.cdxUltra25B_fixedAllowedCore' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:221:0: 'Poincare4DModern.Core.cdxUltra25B_core_in_fixedAllowed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:222:0: 'Poincare4DModern.Core.cdxUltra25B_generic_in_fixedAllowed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:223:0: 'Poincare4DModern.Core.cdxUltra25B_fixedAllowed_crossing_no_caseA' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:224:0: 'Poincare4DModern.Core.CdxUltra25BClusterCandidate' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:225:0: 'Poincare4DModern.Core.cdxUltra25B_init_in_fixedAllowed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_21_AllowedBBComponents4D.lean:226:0: 'Poincare4DModern.Core.cdxUltra25B_cluster_candidates_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:157:0: 'Poincare4DModern.Core.cdxUltra25B_attachCore_mem_stage1' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:158:0: 'Poincare4DModern.Core.cdxUltra25B_fixedAllowed_locallyFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:159:0: 'Poincare4DModern.Core.cdxUltra25B_fixedAllowed_compact_container' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:160:0: 'Poincare4DModern.Core.cdxUltra25B_fixedAllowed_finite_neighbors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:161:0: 'Poincare4DModern.Core.CdxUltra25BBOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:162:0: 'Poincare4DModern.Core.cdxUltra25B_component' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:163:0: 'Poincare4DModern.Core.cdxUltra25B_component_split' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:164:0: 'Poincare4DModern.Core.cdxUltra25B_overlap_components_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:165:0: 'Poincare4DModern.Core.CdxUltra25BOverlapComponentFactory' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:166:0: 'Poincare4DModern.Core.cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_22_OverlapGraph4D.lean:167:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_of_overlap_componentFactory_directChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D.lean:182:0: 'Poincare4DModern.Core.cdxUltra25B_twoSheet_matching' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25B_freeInvolution_twoSheets' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_30_GeometricPairSelection4D.lean:184:0: 'Poincare4DModern.Core.cdxUltra25B_select_orbit_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_31_BaseGeometricWhitneyPairs4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_31_BaseGeometricWhitneyPairs4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_31_BaseGeometricWhitneyPairs4D.lean:89:0: 'Poincare4DModern.Core.cdxUltra25B_swapBaseSelfHit' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_31_BaseGeometricWhitneyPairs4D.lean:90:0: 'Poincare4DModern.Core.cdxUltra25B_base_geometric_whitney_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean`. Exit 0.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:74:0: 'Poincare4DModern.Core.CdxUltra25BComponentReady' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:75:0: 'Poincare4DModern.Core.cdxUltra25B_restoreChoice_caseA_of_components' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:76:0: 'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_restore_components_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:77:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_components_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:78:0: 'Poincare4DModern.Core.cdxUltra25B_restore_components_of_ordinary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_32_ComponentLiteralRoot4D.lean:79:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### E. Transitive dependency walk audit

A queued read-only `lake env lean --stdin` replay of the existing `coord_lead/tools/walk_root.lean.part` on the new 09/31/32 imports completed with exit 0. All seven walked roots passed: no reached placeholder, unknown constant, or unsafe/partial declaration. The exact audit lines are:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren visited=57591
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren visited=70451
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_components_literalChildren visited=72337
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren visited=72342
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_base_geometric_whitney_pairs visited=54584
WALK axioms=[propext, Classical.choice, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_rawCarrier_positive_escape visited=62388
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_innerCandidateFactory_iff_overlap_componentFactory visited=53939
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

Verbatim `#check` types returned at the four frozen-target bridge roots:

```text
Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_guardedCaseA_literalChildren : Poincare4DModern.Core.V0Sub2_4_Round1CapSeparation_V3 →
  Poincare4DModern.Core.CdxUltra25BStageAwarePostSeparationChoice
      Poincare4DModern.Core.CdxUltra25BNoPuncturesOrGuardedCaseAPred →
    Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildAFactory →
      Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildBFactory →
        Poincare4DModern.Core.V0Sub2_Round1BranchHandoffV3 Poincare4DModern.Core.SwarmP1AStage3ExtraFullPred
          Poincare4DModern.Core.V0CanonicalInv2V3
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_noPunctures_or_literalChildren : Poincare4DModern.Core.V0Sub2_4_Round1CapSeparation_V3 →
  Poincare4DModern.Core.CdxUltra25BStageAwarePostSeparationChoice
      Poincare4DModern.Core.CdxUltra25BNoPuncturesOrLiteralChildrenPred →
    Poincare4DModern.Core.hP1A_v3
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_components_literalChildren : Poincare4DModern.Core.CdxUltra25BRestoreWithChoice
    Poincare4DModern.Core.CdxUltra25BComponentReady →
  Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildAFactory →
    Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildBFactory → Poincare4DModern.Core.hP1A_v3
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_componentFactory_literalChildren : Poincare4DModern.Core.Cdx24RestoreSeparatedCaps →
  Poincare4DModern.Core.CdxUltra25BOverlapComponentFactory →
    Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildAFactory →
      Poincare4DModern.Core.CdxUltra25BSelectedLiteralChildBFactory → Poincare4DModern.Core.hP1A_v3
```

The closures verified by these walks are the stated implications. Their visible arrows are not discharged by tracing the proofs. Retain the conditional result modules and quantitative geometry theorems; do not increment the unconditional atomic-cell ledger.


---

## 2026-12-08 follow-on sprint: native B/B pairing, full-seam visibility, and guard-free concrete terminal cap

### A. Scientific status

**Partial theorem / exact conditional frozen-target reduction. Not unconditional closure.** The prior Pillar-B milestone remains unchanged as supplied; no new unconditional atomic item or second-level cell is claimed. In particular, neither collective B-core injectivity for a chosen admissible separated family, full concrete selected ChildA/ChildB, nor literal F3-Sub2 has been constructed for arbitrary required input. The inherited accounting remains 4/5 atomic items, 22/24 second-level cells (not re-audited here). The new proofs use the original frozen `V0CanonicalInv2V3`; no frozen or sibling-owned source files, `lakefile.toml`, or synced reference files were changed. Only new `CdxUltra25B_*` source modules and this lane report were written; build products are generated by the required queue.

### B. What is mathematically new

1. **Actual algebraic/geometric pairing exists BEFORE Sub2.4 separation** (`37_NativeBBPairing4D`, `38_Stage0BBPairTransfer4D`). The native selected Stage-1 parallel B family has an injective label/offset key on B indices, so every real ordered coincidence with distinct branch/parameter pair is included, not just a subcollection. The native input theorem `cdxUltra25B_exists_native_geometric_BB_pairs` extracts an opposite-sign matching of each positive/negative self-hit orbit (modulo swapping the two disk parameters); for distinct caps, each ordered hit has a unique partner under the selected opposite-sign involution. Every hit is strictly inner to radius 1/2 in both parameters. The supplied continuous Whitney-loop fillers live in one closed slab-clear carrier and have the recorded slab-quarter control radius. The matching uses edges of the supplied pairing, not an invented sign-only reassignment. It counts geometric *parameter-pair orbits*; a triple image point is not assumed absent.

   The exact Stage-0 B framing, continuous core, and full `discCoreMap4D` all equal the corresponding native family maps, because B is unchanged by outward preparation and the boundary cast preserves the maps. `cdxUltra25B_exists_stage0_BB_pairing` therefore exports the actual Stage-0 B/B pairing and common controlled filling carrier at the existing offset threshold. This is stronger than a verbal assertion that algebraic pairing might exist. The old Stage-0 cleanup record retains base/base and parallel/base pairing fields but not the parallel/parallel pairing across the sequential modifications. Neither the native pair nor its transport alone proves embedded, framed Whitney disks or cancellation in the separator's obstacle complement. That is the missing operation; no identification of continuous fillings with smooth Whitney disks is made.

2. **Exact B-core repair localization** (`34_SeamConnectedInnerComponents4D`, `35_FullSeamVisibility4D`). The original broad overlap graph (22) is replaced by two successive exact restrictions. For each B branch the allowed strict-inner region excludes the actual `Zopen`, branch-dependent `Zcore`, and every rigid outer B core, and incorporates two-sided control against all fixed outer-framing points. The region must first be seam-connected. More sharply, any continuous admissible inner half lies in a single connected component of the allowed strict-interior region, and the closure of that component contains the **entire** fixed half-seam. `cdxUltra25B_no_candidate_of_invisible_seam` rules out a repair of a given sep if one B branch has no such visible component. No universal bad sep is asserted. `cdxUltra25B_visibleOverlap_components_iff` proves exactly the original six-condition candidate geometry iff simultaneous certificates on each overlap component of these smaller regions. Each component requires fixed collar, full framing control, allowed-inner membership and collective inner-inner injectivity; cross-component and inner-to-rigid-outer clearance follow. This is an exact reduction, not existence of the local embedded disks. Local finiteness is preserved.

3. **Sharp obstruction to a finger-only relabel / small repair shortcut** (`33_FiniteBBCrossingPersistence4D`, `36_ExactCaseBPunctureCount4D`, `50_ExactBBBurden4D`–`53_LocalizedBBPersistence4D`). Each geometric B/B double point forces exactly one double-B source-and-partner puncture under *every* generic puncture selector. The preferred selector realizes a bijection between ALL B-target punctures and the geometric B/B point set; for every compact region it minimizes their count simultaneously, not just globally. Adding or changing A caps while leaving B cores fixed cannot convert any old B/B image point into Case A, since triple-freeness precludes an A sheet at the existing B/B coincidence. A common injective ambient transport and per-B-cap bijective reparametrization preserve the B/B point set exactly. For any finite collection of distinct transverse B/B image points, one positive uniform metric threshold forces persistence of at least that many distinct coincidences under simultaneous continuous B-core replacement (33, without assuming the replacements are generic), and the localized version (53) forces distinct compulsory Case-B punctures in the prescribed disjoint open neighborhoods for every sufficiently nearby new generic family. A caps need not be close. This includes true self-hits. These are local/finite quantitative obstructions to the proposed small repair, not a disproof of the existential large rerouting route.

4. **Guard-free carrier-only root, with exact frozen handoff** (`40_CarrierOnlyRoot4D`, `39_ClosedLocCoreEntryRoot4D`). On an actual selected wide body, the direct child package is equivalent to independent pointwise core-and-framed-entry certificates for both child families. The body is available on a chosen all-Case-A selection without the older compact selected-limit guard; the new leaf does not require literal parent-framing containment or ChildB envelope metadata. No-puncture choice skips both child leaves entirely. The stage-aware repair is existential over legal separators after the actual Stage-1 clearance, not a demanded repair of every separator. The closed-local-fill route starts from the unconditionally constructed **NoPar** output, needs only its nonemptiness, and permits restoration and B repair jointly on the actual Stage-1 input. Exact frozen V3 is retained; no weakening of Round-1 witness fields or downstream Sub3.
   
   The most localized literal F3-Sub2 root now has exact premises:
   
   ```lean
   cdxUltra25B_sub2V3_of_visibleComponents_coreEntry
     (h24 : V0Sub2_4_Round1CapSeparation_V3)
     (hChoice : CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BVisibleComponentPred)
     (hA : CdxUltra25BCaseACoreEntryLeaf false)
     (hB : CdxUltra25BCaseACoreEntryLeaf true)
   -- V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3

   cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry
     (hChoice : CdxUltra25BClosedLocRestoreChoice CdxUltra25BVisibleComponentPred)
     (hA : CdxUltra25BCaseACoreEntryLeaf false)
     (hB : CdxUltra25BCaseACoreEntryLeaf true)
   -- Poincare4DModern.Core.hP1A_v3
   ```
   
   The latter no longer requires a separate arbitrary-Stage-1 Sub2.4 leaf (actual closed-local-fill NoPar separation is used); **its restore-and-visible-component predicate is still an unproved geometric premise**. The genuinely joint route `cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry` instead takes one joint choice of no punctures or actual wide geometry with both core-entry certificates. These implications do not establish their inputs. The literal universally quantified F3-Sub2 and the closedLoc route to hP1A remain clearly distinguished.

5. **Actual constructive terminal geometry for ChildA** (`41_WideTerminalRoom4D`, `42_TerminalOffsetCaps4D`). On the same actual wide body, there is a positive per-corner normal width, at most 1/25, around the full `M_B1` core, avoiding the union of all actual wide body envelopes, Stage-1 thickenings, local-fill grope carriers, and every outer collar. (This is a stronger carrier obstacle than the direct-child branch-specific one.) Inner parameter region up to 5/8 also clears the full initial cap-boundary union; nonzero vertical normal coordinate on the open disk avoids the exact neck/slab. `cdxUltra25B_exists_wide_terminal_offset_caps` then constructs an actual `SmoothCap4D` from the normal affine shift and scaling for every sufficiently small admissible nonzero vertical offset and positive width: finite double points, full closed framing carrier clearance, control at `extra05_r1CapRadius`, strict-inner cap-boundary clearance, open-core neck/slab clearance, and all intersections with base B cores inner and transverse with signed controlled fillings. This is actual smooth cap geometry, not a mere assembly implication.
   
   **Important:** this smooth terminal cap is attached to the OFFSET PARENT boundary, not the selected ChildA longitude supplied by the tight body. A clear smooth framed continuation from the actual selected shell longitude to the appropriately truncated terminal disk, and preservation of the hit/pair/control fields for the complete cap, are still needed. Its open-core exact-neck/slab clearance is not a claim of full CLOSED-core clearance (required by `CdxUltra25TopCapGood`); the offset parent rim is not the final attaching shell. The actual ChildB meridian continuation/filling for its selected attaching map remains separately required.

### C. Exact residual and decision

- **B elimination:** choose a legal restored separator and, in its full-seam-visible overlap components, construct collective smooth embedded B inner disks with fixed full outer framing, control diameter, and separation from the exact obstacle fields and fixed outer cores. The initial signed pairs (37–38) are available, but promoting them to controlled embedded/framed simultaneous cancellation or a different rerouting is not verified. General position is insufficient; the recurrence of finite transverse B/B points is certified.
- **Children:** construct actual pointwise ChildA and ChildB core-and-entry leaves on the SAME selected all-Case-A wide body. The terminal offset cap advances ChildA but is not its complete boundary-matched cap. The frozen carrier assembler is ready as soon as the genuine geometry is provided. The `NoPunctures` bypass is valid only when such a separated/generic selected input is actually constructed, not when punctures are dropped by fiat.
- **Sub2.4:** the literal F3-Sub2 root explicitly requires actual Sub2.4; the closedLoc hP1A root instead consumes the joint NoPar restoration/repair choice. A NoPar output alone is not a literal separated-cap witness.
- No unconditional closure of the remaining atomic cells should be recorded. The mathematical claims above are exactly the compiled statements under their displayed hypotheses.

### D. Build and integrity evidence

All 14 new target builds completed successfully (exit 0) using only the prescribed `zsh ../tmp/lean_slot_exec.sh env PATH=".../toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.<Mod>` queue. Each final target trace was parsed; no target warning/error entries, no whole-word banned-token matches, all source lengths <600, current source modification timestamps no later than final olean. Every printed declaration has exactly the required three-axiom set. Earlier failed intermediate attempts were corrected; these are the FINAL successful target logs, not outputs of failed runs. SHA256s bind the final source and olean, not pre-fix attempts.


| Module suffix (prefix `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_`) | Lines | Exit | Printed declarations | Source SHA256 | Olean SHA256 |
|---|---:|---:|---:|---|---|
| `33_FiniteBBCrossingPersistence4D` | 170 | 0 | 3 | `e524dd588bb8ca2c9392983409eef4bc859927c075cd6f2813defa13bf823914` | `35c14c0f8358122949c7abd63829a4c011c8e98653ccab39f4b9e5e3e81153ad` |
| `34_SeamConnectedInnerComponents4D` | 223 | 0 | 13 | `5ec895ea1592b34a765f9a6a150badec57656797d210b5b5d885a293e2812bba` | `b46fd0409301ba6b3fd6a8db1382cf7391d164f9d27039f9d4520f893e9a6752` |
| `35_FullSeamVisibility4D` | 188 | 0 | 9 | `2bbc07c3613509f391c5dfea20fbdd7c9d6502fc31cb480ab6388256d9a9c34a` | `50ae3d1ae5f081b59720989ee5e3ec15e6316da0def2ef943a1d6f5691c80d7e` |
| `36_ExactCaseBPunctureCount4D` | 155 | 0 | 10 | `31ba98ede758c76fbdd8f557cda39be10057c91ddff5c4feed2587700913dda9` | `3ccdd86783478860f9bb5659a5d55d64a6b1c5427e5a10a47e74a09c9d4c84c0` |
| `37_NativeBBPairing4D` | 213 | 0 | 5 | `7f577d45a4482395ddfa6e7b716e6126809c9e2c560b4406655713e1bbc8dbcb` | `9369bff5ef0365ba2ad1dc9f8432ca6465771b311845da90ac03e1634e72eefb` |
| `38_Stage0BBPairTransfer4D` | 182 | 0 | 4 | `e9e2698f34b227a212d40d327f780727766ee9a24d752de868050a069724a400` | `0f8562b9775e4e4d1399690eaa569b0daff3843c5f5f2e606b6578c3cb120d55` |
| `39_ClosedLocCoreEntryRoot4D` | 231 | 0 | 18 | `6a76740da7288db8b9466549900a09e614853df39403380fe221c91ff402af84` | `099b5c0972a09b6d8a2970ea80ed542caf8322c1872078d7ddb4bc9694234a44` |
| `40_CarrierOnlyRoot4D` | 200 | 0 | 11 | `de4fe5a63333828d89466bbb4478115de1ccc7c5ef5edfe5fff2c61f216b6f9f` | `e880873854082e47d71204dc0b1682e03a8a1816f4de2bd87feb868cf13ace83` |
| `41_WideTerminalRoom4D` | 140 | 0 | 5 | `9d5d4994aebadc781ed969d33ab7d50467646b18cde58ce8edec99a251ebdf20` | `c515a881a59f2079ba00a255575dd898f33fc985cbd966e1ffe4e5d7edebbbec` |
| `42_TerminalOffsetCaps4D` | 247 | 0 | 5 | `e8a0bedd8483e6299d7f94251017ae4800dc71edfbe0270e6b286824e3c92a74` | `646d6e15006b800039b6ecf92d56aa61129bb696f03e66683dc5111a06181add` |
| `50_ExactBBBurden4D` | 144 | 0 | 6 | `cb7b8427c99826d6c5e4d552503a8c0ecf66dc8898e0f14a9a7b255487c13b4d` | `7f69b831b1a069dc55ab34b2bd8874f5bee95cacb51c9f412ac18b1c805f7b47` |
| `51_CompactBBCount4D` | 104 | 0 | 6 | `c705d8cc6ad2b32a199249755abc0aa7411df25d1e28515efb14331c7f71c8ae` | `27f1b8bf07d8cb541ad0335996e1613bbbea9c13667c97ca8d79999b8442e213` |
| `52_BBConversionObstruction4D` | 110 | 0 | 4 | `0e7adfac77c20ccc9255459ddaa3296b5abbb3449a6fcb9f0c518d9879153438` | `6041dfc2c8b3cf6092ba7124950290f1769fa2016eb01f8faae2bf36ed87d268` |
| `53_LocalizedBBPersistence4D` | 162 | 0 | 2 | `fb3fa10e875d738fe6038360aaed53e9bf91e94009e952aa54b2d463ad203428` | `7e0853966ab3eb63190af055f2f7b66c85ed45ec7716c9ec1e4c6b8a74307a86` |

**Total: 14 compiled modules, 101 exact printed declarations.**

### E. Verbatim final target #print axioms messages

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 170 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D.lean:166:0: 'Poincare4DModern.Core.cdxUltra25B_geometricHits' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D.lean:167:0: 'Poincare4DModern.Core.cdxUltra25B_generic_hit_stable_near_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_33_FiniteBBCrossingPersistence4D.lean:168:0: 'Poincare4DModern.Core.cdxUltra25B_finite_geometricHits_persist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 223 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:209:0: 'Poincare4DModern.Core.cdxUltra25B_rigidOuterB' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:210:0: 'Poincare4DModern.Core.cdxUltra25B_innerAllowed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:211:0: 'Poincare4DModern.Core.cdxUltra25B_halfSeam' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:212:0: 'Poincare4DModern.Core.cdxUltra25B_halfAnchor' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:213:0: 'Poincare4DModern.Core.cdxUltra25B_halfAnchor_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:214:0: 'Poincare4DModern.Core.cdxUltra25B_seamInnerRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:215:0: 'Poincare4DModern.Core.cdxUltra25B_candidate_inner_mem_seamRegion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:216:0: 'Poincare4DModern.Core.cdxUltra25B_seamInnerRegion_lf' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:217:0: 'Poincare4DModern.Core.CdxUltra25BSeamCluster' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:218:0: 'Poincare4DModern.Core.cdxUltra25B_seam_clusters_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:219:0: 'Poincare4DModern.Core.CdxUltra25BSeamOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:220:0: 'Poincare4DModern.Core.cdxUltra25B_seamComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_34_SeamConnectedInnerComponents4D.lean:221:0: 'Poincare4DModern.Core.cdxUltra25B_seamOverlap_components_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 188 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:178:0: 'Poincare4DModern.Core.cdxUltra25B_fullSeamVisibleRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:179:0: 'Poincare4DModern.Core.cdxUltra25B_candidate_full_seam_visibility' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:180:0: 'Poincare4DModern.Core.cdxUltra25B_no_candidate_of_invisible_seam' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:181:0: 'Poincare4DModern.Core.cdxUltra25B_fullSeamVisibleRegion_lf' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:182:0: 'Poincare4DModern.Core.CdxUltra25BVisibleCluster' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25B_visible_clusters_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:184:0: 'Poincare4DModern.Core.CdxUltra25BVisibleOverlap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:185:0: 'Poincare4DModern.Core.cdxUltra25B_visibleComponent' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_35_FullSeamVisibility4D.lean:186:0: 'Poincare4DModern.Core.cdxUltra25B_visibleOverlap_components_iff' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 155 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:144:0: 'Poincare4DModern.Core.CdxUltra25BDoubleBadPunctures' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:145:0: 'Poincare4DModern.Core.CdxUltra25BTargetBadPunctures' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:146:0: 'Poincare4DModern.Core.cdxUltra25B_doubleBadPunctureImage' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:147:0: 'Poincare4DModern.Core.cdxUltra25B_doubleBadPunctureImage_inj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:148:0: 'Poincare4DModern.Core.cdxUltra25B_doubleBadPunctureImage_surj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:149:0: 'Poincare4DModern.Core.cdxUltra25B_geometricHitsEquivDoubleBad' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:150:0: 'Poincare4DModern.Core.cdxUltra25B_preferredTargetEquivGeometricHits' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:151:0: 'Poincare4DModern.Core.cdxUltra25B_geometricHits_embed_targets' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:152:0: 'Poincare4DModern.Core.cdxUltra25B_exists_preferred_exact_target_count' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_36_ExactCaseBPunctureCount4D.lean:153:0: 'Poincare4DModern.Core.cdxUltra25B_finite_caseB_targets_persist' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 213 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean:208:0: 'Poincare4DModern.Core.cdxUltra25B_nativeSwap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean:209:0: 'Poincare4DModern.Core.cdxUltra25B_native_B_key_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean:210:0: 'Poincare4DModern.Core.CdxUltra25BNativeOrbitPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean:211:0: 'Poincare4DModern.Core.cdxUltra25B_native_orbit_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_37_NativeBBPairing4D.lean:212:0: 'Poincare4DModern.Core.cdxUltra25B_exists_native_geometric_BB_pairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 182 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.lean:178:0: 'Poincare4DModern.Core.cdxUltra25B_stage0_B_maps_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.lean:179:0: 'Poincare4DModern.Core.CdxUltra25BPairingInSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.lean:180:0: 'Poincare4DModern.Core.cdxUltra25B_stage0_BB_pair_of_native' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_38_Stage0BBPairTransfer4D.lean:181:0: 'Poincare4DModern.Core.cdxUltra25B_exists_stage0_BB_pairing' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 231 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:213:0: 'Poincare4DModern.Core.CdxUltra25BClosedLocRestoreChoice' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:214:0: 'Poincare4DModern.Core.cdxUltra25B_closedLocRestoreChoice_of_stageAware' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:215:0: 'Poincare4DModern.Core.cdxUltra25B_sub24ClosedLoc_choice_of_joint_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:216:0: 'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_of_V3_on' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:217:0: 'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_joint_restore_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:218:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:219:0: 'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_joint_restore_caseA_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:220:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_caseA_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:221:0: 'Poincare4DModern.Core.cdxUltra25B_joint_restore_caseA_of_restore_choice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:222:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_restore_componentFactory_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:223:0: 'Poincare4DModern.Core.CdxUltra25BSeamComponentPred' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:224:0: 'Poincare4DModern.Core.cdxUltra25B_stageAware_caseA_of_seamComponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:225:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_seamComponents_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:226:0: 'Poincare4DModern.Core.cdxUltra25B_joint_restore_caseA_of_seamComponents' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:227:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_seamComponents_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:228:0: 'Poincare4DModern.Core.CdxUltra25BVisibleComponentPred' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:229:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_visibleComponents_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_39_ClosedLocCoreEntryRoot4D.lean:230:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 200 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:188:0: 'Poincare4DModern.Core.cdxUltra25B_wide_direct_iff_coreEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:189:0: 'Poincare4DModern.Core.CdxUltra25BNoPuncturesOrCoreEntry' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:190:0: 'Poincare4DModern.Core.CdxUltra25BNoPuncturesOrCoreEntryPred' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:191:0: 'Poincare4DModern.Core.CdxUltra25BNoPuncturesOrCaseAPred' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:192:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_noPunctures_or_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:193:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:194:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_coreEntry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:195:0: 'Poincare4DModern.Core.CdxUltra25BCaseACoreEntryLeaf' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:196:0: 'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_caseA_coreEntryLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:197:0: 'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_stageAware_caseA_coreEntryLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_40_CarrierOnlyRoot4D.lean:198:0: 'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_stageAware_caseA_coreEntryLeaves' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 140 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean:134:0: 'Poincare4DModern.Core.cdxUltra25B_wideTerminalObs' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean:135:0: 'Poincare4DModern.Core.cdxUltra25B_wideTerminalObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean:136:0: 'Poincare4DModern.Core.cdxUltra25B_childCarrier_sub_terminalObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean:137:0: 'Poincare4DModern.Core.cdxUltra25B_MBcore_clear_wideTerminalObs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_41_WideTerminalRoom4D.lean:138:0: 'Poincare4DModern.Core.cdxUltra25B_exists_wide_terminal_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 247 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean:242:0: 'Poincare4DModern.Core.cdxUltra25B_offsetBdy' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean:243:0: 'Poincare4DModern.Core.cdxUltra25B_offsetCap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean:244:0: 'Poincare4DModern.Core.cdxUltra25B_offsetCap_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean:245:0: 'Poincare4DModern.Core.cdxUltra25B_offsetCap_range_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_42_TerminalOffsetCaps4D.lean:246:0: 'Poincare4DModern.Core.cdxUltra25B_exists_wide_terminal_offset_caps' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 144 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:138:0: 'Poincare4DModern.Core.cdxUltra25B_doublePointSet' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:139:0: 'Poincare4DModern.Core.cdxUltra25B_puncturePoint_injective' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:140:0: 'Poincare4DModern.Core.cdxUltra25B_doublePoint_has_bad_puncture' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:141:0: 'Poincare4DModern.Core.cdxUltra25B_doublePoint_subset_badPunctureImage' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:142:0: 'Poincare4DModern.Core.cdxUltra25B_preferred_badPunctureImage_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_50_ExactBBBurden4D.lean:143:0: 'Poincare4DModern.Core.cdxUltra25B_exists_optimal_badPunctureEquiv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 104 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:98:0: 'Poincare4DModern.Core.cdxUltra25B_caseBImage' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:99:0: 'Poincare4DModern.Core.cdxUltra25B_localized_caseBImage_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:100:0: 'Poincare4DModern.Core.cdxUltra25B_localized_BBPointSet_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:101:0: 'Poincare4DModern.Core.cdxUltra25B_localized_caseBImage_card' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:102:0: 'Poincare4DModern.Core.cdxUltra25B_localized_caseB_minimal' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_51_CompactBBCount4D.lean:103:0: 'Poincare4DModern.Core.cdxUltra25B_exists_simultaneous_compact_optimum' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 110 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.lean:106:0: 'Poincare4DModern.Core.cdxUltra25B_doublePoint_disj_preferredCore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.lean:107:0: 'Poincare4DModern.Core.cdxUltra25B_doublePointSet_transport' depends on axioms: [propext, Classical.choice, Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.lean:108:0: 'Poincare4DModern.Core.cdxUltra25B_doublePointSet_of_bad_core_fixed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_52_BBConversionObstruction4D.lean:109:0: 'Poincare4DModern.Core.cdxUltra25B_no_conversion_to_preferred' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_53_LocalizedBBPersistence4D`

Source: `Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_53_LocalizedBBPersistence4D.lean`. Compiled: `.lake/build/lib/lean/Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_53_LocalizedBBPersistence4D.olean`. Exit 0; zero target warnings/errors; zero banned tokens; 162 lines.

```text
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_53_LocalizedBBPersistence4D.lean:160:0: 'Poincare4DModern.Core.cdxUltra25B_badDoublePoint_localPersistence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_53_LocalizedBBPersistence4D.lean:161:0: 'Poincare4DModern.Core.cdxUltra25B_finite_badPuncture_persistence' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### F. Independent transitive dependency walks

The inner-core agent executed the existing read-only `coord_lead/tools/walk_root.lean.part` through the mandatory queue; exit 0. Exact walk output:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_finite_geometricHits_persist visited=47033
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_seamOverlap_components_iff visited=53930
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_visibleOverlap_components_iff visited=53936
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_no_candidate_of_invisible_seam visited=53928
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

The coordinating lane replayed the roots below via `lake env lean --stdin` **inside the mandatory queue**. The final replay imported all required leaf modules and returned **exit 0**. An earlier replay had omitted module 52 and was corrected; no unknown remains in the final replay. Verbatim final output, including the exact #check types of the three root-facing implications:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_native_geometric_BB_pairs visited=51264
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_stage0_BB_pairing visited=55083
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_visibleOverlap_components_iff visited=53936
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_sub2V3_of_visibleComponents_coreEntry visited=58155
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_sub2V3_of_visibleComponents_coreEntry : Poincare4DModern.Core.V0Sub2_4_Round1CapSeparation_V3 →
  Poincare4DModern.Core.CdxUltra25BStageAwarePostSeparationChoice
      Poincare4DModern.Core.CdxUltra25BVisibleComponentPred →
    Poincare4DModern.Core.CdxUltra25BCaseACoreEntryLeaf false →
      Poincare4DModern.Core.CdxUltra25BCaseACoreEntryLeaf true →
        Poincare4DModern.Core.V0Sub2_Round1BranchHandoffV3 Poincare4DModern.Core.SwarmP1AStage3ExtraFullPred
          Poincare4DModern.Core.V0CanonicalInv2V3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry visited=72364
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_visibleComponents_coreEntry : Poincare4DModern.Core.CdxUltra25BClosedLocRestoreChoice
    Poincare4DModern.Core.CdxUltra25BVisibleComponentPred →
  Poincare4DModern.Core.CdxUltra25BCaseACoreEntryLeaf false →
    Poincare4DModern.Core.CdxUltra25BCaseACoreEntryLeaf true → Poincare4DModern.Core.hP1A_v3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry visited=71697
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_coreEntry : Poincare4DModern.Core.CdxUltra25BClosedLocRestoreChoice
    Poincare4DModern.Core.CdxUltra25BNoPuncturesOrCoreEntryPred →
  Poincare4DModern.Core.hP1A_v3
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_wide_terminal_offset_caps visited=54626
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_simultaneous_compact_optimum visited=34999
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_finite_badPuncture_persistence visited=47039
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_no_conversion_to_preferred visited=34687
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_geometricHitsEquivDoubleBad visited=34688
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

Final audit terminal status: **partial theorem**, 14 new clean modules and 101 printed declarations; 14 distinct root walks passed across the two independent successful replays (one common root). The displayed hypotheses remain visible and undischarged. No unconditional `hB_core`, `F3-Sub2`, or `hP1A_v3` claim is made.

## Claude Lead Msg 28 follow-up — geometric dual piping and single selected witness (2026-12-08)

**Status: verified partial progress, not unconditional closure.** The frozen `V0CanonicalInv2V3`, all Pillar B sources and all sibling-owned sources remain untouched by this sprint. Six new lane-owned modules (60–65) were built via the mandatory `../tmp/lean_slot_exec.sh`; each final build exited 0, each target has zero warnings, all source files have zero banned tokens and fewer than 600 lines. Prior upstream replay warnings are not target warnings.

### A. Primary-source check and the precise B–B gap

Read the project-supplied primary source `../sources/The+Disc+Embedding+Theorem+(Stefan+Behrens,+Boldizsar+Kalmar+etc.).pdf`, book pp. 232–237, Proposition 16.2, Figures 16.9–16.13 and Remark 16.3 (PDF pp. 251–256). The proposition produces embedded height-two capped-grope bodies, with possible cap intersections. The Fig. 16.10 Whitney separation concerns distinct cap families: caps of the original transverse surfaces and caps of the promoted W' surfaces. Remaining intra-W' cap intersections are pushed into the base surface and tubed into new parallel transverse-surface copies in Fig. 16.12. This **changes the body to height two**, rather than establishing that the original disk caps at a fixed Stage-1 are collectively embedded. Remark 16.3 also explains why a fresh geometric-dual sphere is needed after body promotion. The source does not license concluding `hB_core` merely from algebraically opposite pairs or a continuous Whitney filling.

The literal `V0D03StageAwareCaseAChoice_ClosedLoc` is therefore an additional sufficient route, not a direct restatement of Proposition 16.2. The present data do not establish its falsity either. The proof must construct a suitable B-sheet dual or an actual clean Whitney system with all fixed-stage and carrier conditions, or implement the source's body-changing route in a way compatible with the frozen target. No alteration of Inv2 was made.

**New constructive step (60):** `CdxUltra25BLocalDualPipePlan` records an actual smooth framed sphere with a unique transverse intersection with the *fixed cap* F, and a regular embedded strip in F from the original hit to the sphere pole, plus the compact obstacle and relative framing conditions. `cdxUltra25B_localDualPipe_remove_hit` invokes the existing confined piping engine to construct a genuine smooth cap D' with exactly the same attaching boundary and outer-half framing, inherited controlled diameter and strict-inner obstacle clearance. Its ordered intersection set with F is a strict subset of the old ordered intersection set. This is actual large geometric surgery, not small perturbation; it does not assert that all other B-sheet hits or self-hits remain absent.

**Finite iteration (65):** `cdxUltra25B_iteratedDualPipe_clear_fixedCap` iterates the actual 60 move against one fixed F using finite parameter intersections, preserving the original collar, control and prescribed obstacles throughout. A fresh adequate pipe plan must be available at every intermediate state. The conclusion is full core disjointness from F; no claim of simultaneous collective injectivity or absence of new self-hits is made.

**Exact stage-aware assembly (61):** `cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney` converts the selected `CdxUltra25BSelectedCleanWhitneyChoice` clean Whitney data into exactly `V0D03StageAwareCaseAChoice_ClosedLoc`. It allows a fresh legal sep after using the already compiled `Sub25BInj_02B` engine. The paired initial Stage-0 B-B filling data (38) do not imply such a smooth embedded clean system. The two additional obstruction theorems `cdxUltra25B_no_reselectedCaseA_of_wallCrossing` and `cdxUltra25B_no_reselectedCaseA_of_selfPlumbing` work even when the separation witness is changed: a given fixed-stage wall or self-plumbing certificate forces a collision on the final generic B sheets. They do not prove that such a certificate occurs in every or any particular legal Stage-1 input.

**Exact-dual diagnostic (63):** The union of all actual generic core images is closed by local finiteness; no finite-index assumption is imposed. `cdxUltra25B_exactDual_clear_genericCoreUnion` follows from the frozen sep obstacle condition on each generic sheet. The compact-room and main-B normal-tube theorems strengthen this to a positive uniform clearance threshold against the entire locally finite family. Thus sufficiently small parallel copies supported in this exact-dual room cannot furnish the unique B-sheet hit required by 60. This distinguishes exact contraction duality to the original Whitney/base sheet from the different geometric duality required for a B cap. Larger or different sphere placements are not ruled out by this theorem.

**Complete-stage finite reselection (64):** `cdxUltra25B_caseA_of_finite_reselection_descent` treats a state as a dependent pair (legal sep, legal generic family). Its ambient B-B point set is comparable across sep changes, not only within one cap family. A finite initial burden (e.g. confined to one compact subset) and a legal no-new-global-B-B strict-decrease operation on states whose points remain in that burden imply existence of a terminal sep with all-Case-A selection. This is the correct finite termination statement, but neither global finiteness in the noncompact setting nor global no-new-hit surgery is proved by the local two-sheet operation. The initial expensive formulation of 64 was stopped, simplified and successfully rebuilt; only the final compiled version is claimed.

### B. Witness-preserving concrete Case-A child assembly (62)

`CdxUltra25BSelectedTaperMeridians` is an existential choice over one literal selected wide body D, with an all-Case-A selection and either `Cdx25p1ChildAPathSpec D.Body` or `CdxAstra25TaperSpec D.Body`, along with the direct ChildB `CdxUltra25WideCoreEntryCap` on that same D.B. There is a zero-puncture alternative that bypasses both children. No universal Body factory and no V2 ChildA shell spec are inputs.

`CdxUltra25BSelectedTaperSphereAnnuli` allows the ChildB construction to stop at an actual punctured V2 dual sphere and an exact framed seam annulus, feeding `CdxUltra25_53D` rather than asking for a universal literal ChildB envelope. `cdxUltra25B_round1_of_selected_taperMeridians` yields the frozen V3 Round-1 witness. The following bridge theorems are now compiled:

- `cdxUltra25B_sub2V3_of_joint_taperMeridians`: exact ordinary V3 Sub2 interface (requires ordinary Sub2.4 and the stage-aware full selected chain).
- `cdxUltra25B_sub2ClosedLoc_of_joint_taperMeridians` and `cdxUltra25B_hP1A_v3_of_joint_taperMeridians`: exact ClosedLoc interface and original hP1A target; require ClosedLoc Sub2.4 and the selected post-separation chain.
- `cdxUltra25B_sub2ClosedLoc_of_joint_restore_taperSphereAnnuli` and `cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli`: use the unconditional NoPar Sub2.4 step and the single joint restoration/geometry premise `CdxUltra25BClosedLocRestoreChoice CdxUltra25BSelectedTaperSphereAnnuliPred`. This premise selects restoration, all-Case-A body and both children together; it remains unproved.

The positive-genus ChildA taper continuation and exact ChildB sphere-to-shell seam corridor remain geometric inputs. Thus the literal assembly is wired, but the actual stage-aware choice and children are not all constructed. No conclusion of unconditional F3-Sub2, hP1A_v3, or the entire conjecture is warranted.

### C. Final compiled-module ledger (six modules, 44 printed declarations)

All source paths below are relative to `Poincare4DModern/Core/`; the compiled artifact is the identically named `.olean` under `.lake/build/lib/lean/Poincare4DModern/Core/`. Hashes are SHA256 of the actual source / compiled artifact.

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_60_StageAwareLocalPipe4D`

Exit 0; 187 lines; zero target warnings; banned-token count 0.

- Source SHA256: `949cd2a5cefb7dd1612e2d27b7c0e841185bf05f1dc17397ac606b0bc2961f85`
- Olean SHA256: `c12ca6aebc5c5aaede851cb6e31b2f5e7c2847df0aa5051e0c4cb6ec4a4a86ad`

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_61_StageAwareCleanSurgery4D`

Exit 0; 151 lines; zero target warnings; banned-token count 0.

- Source SHA256: `77581dc38781ea2cf1eb59f6f62669879889a9251b5e629a96176276a6f47c77`
- Olean SHA256: `a22e3b3a8415e9cb58d65d375d432f98b08414eb0059accced8dd182a42cebc2`

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_62_SelectedTaperSphereChain4D`

Exit 0; 238 lines; zero target warnings; banned-token count 0.

- Source SHA256: `e74dc7b3b9e9079b8d4aa13d0393c4e564f46809c8211bead01840372506f53e`
- Olean SHA256: `e4888d29dae8043b881dab932781abfe14942c4715eeb89e038acea0fe0b0fe8`

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_63_ExactDualNoBBHit4D`

Exit 0; 125 lines; zero target warnings; banned-token count 0.

- Source SHA256: `f73c02ffee95c96e9af1670093d4938480e61393c96a0d8982691d9a107ffa06`
- Olean SHA256: `7295d90dfa4bef820b434815cdd703601b706ac55e043f875a19212fb4f2e744`

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D`

Exit 0; 98 lines; zero target warnings; banned-token count 0.

- Source SHA256: `23fadb3dfa250ce85e7a29c5ab86263f924dd335ca8d787cb91f30dd02e8ab7a`
- Olean SHA256: `da5bf1e84317a8b6882078c8b380c5c2072a2ecf4e1cc2012cca92db1dbd0a00`

#### `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_65_IteratedDualPipe4D`

Exit 0; 81 lines; zero target warnings; banned-token count 0.

- Source SHA256: `6092801d64ba041dbec73e5714ecc3e89dbdf76dcefdf020692e24cdada2ee0d`
- Olean SHA256: `cddc31d28b42ec86e1f4d507efd35dff749f842353474804cd124dec9d919428`

### D. Verbatim `#print axioms` results

Independent queued import replay (60, 61, 62, 63, 65) exited 0. Outputs below, followed by the final 64 build's five outputs. Every declaration's dependency list is exactly the required three standard axioms.

```text
'Poincare4DModern.Core.CdxUltra25BLocalDualPipePlan' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_localDualPipe_remove_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_selectedCaseA_of_cleanBBWhitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_no_selectedCaseA_of_wallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_no_selectedCaseA_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_no_reselectedCaseA_of_wallCrossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_no_reselectedCaseA_of_selfPlumbing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedCleanWhitneyChoice' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedSphereAnnuli' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_selected_meridian_coreEntry_of_sphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedTaperMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedTaperSphereAnnuli' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_selected_taperMeridians_of_sphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_round1_of_selected_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_selectedCaseA_of_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedTaperMeridiansPred' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25BSelectedTaperSphereAnnuliPred' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25BClosedLocPostSeparationChoice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_stageAwareCaseA_of_joint_taperMeridians' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub24ClosedLoc_choice_of_joint_postSeparation' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_selected_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub25ClosedLoc_on_selected_taperSphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_joint_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub2ClosedLoc_of_joint_restore_taperSphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub25V3_on_selected_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_sub2V3_of_joint_taperMeridians' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_genericCoreUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_genericCoreUnion_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_exactDual_clear_genericCoreUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_exactDual_compact_room' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_mainB_normalTube_clear_genericCoreUnion' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_mainB_smallSlices_no_parallel_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_no_generic_hit_of_exactDual_room' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_pipeHitPairs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.CdxUltra25BPipeAdmissible' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_iteratedDualPipe_clear_fixedCap' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D.lean:93:0: 'Poincare4DModern.Core.cdxUltra25B_finite_state_descent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D.lean:94:0: 'Poincare4DModern.Core.cdxUltra25B_repairHits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D.lean:95:0: 'Poincare4DModern.Core.cdxUltra25B_repairHits_empty_caseA' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D.lean:96:0: 'Poincare4DModern.Core.cdxUltra25B_repairHits_finite_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_64_FiniteReselectionDescent4D.lean:97:0: 'Poincare4DModern.Core.cdxUltra25B_caseA_of_finite_reselection_descent' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### E. Independent transitive root walks

Used existing read-only `coord_lead/tools/walk_root.lean.part` through mandatory queue with `lake env lean --stdin`. First combined replay returned exit 0. Verbatim root-walk lines (the intervening verbose pointwise #check signatures are omitted; three root-facing signatures shown).

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_localDualPipe_remove_hit visited=40014
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_iteratedDualPipe_clear_fixedCap visited=40082
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney visited=55437
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
cdxUltra25B_stageAwareCaseAChoice_of_selectedCleanWhitney : CdxUltra25BSelectedCleanWhitneyChoice →
  V0D03StageAwareCaseAChoice_ClosedLoc
WALK root=Poincare4DModern.Core.cdxUltra25B_no_reselectedCaseA_of_wallCrossing visited=62481
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_no_reselectedCaseA_of_selfPlumbing visited=62489
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_mainB_normalTube_clear_genericCoreUnion visited=53878
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_no_generic_hit_of_exactDual_room visited=53878
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_round1_of_selected_taperMeridians visited=56796
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_sub2V3_of_joint_taperMeridians visited=57287
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
cdxUltra25B_sub2V3_of_joint_taperMeridians : V0Sub2_4_Round1CapSeparation_V3 →
  CdxUltra25BStageAwarePostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred →
    V0Sub2_Round1BranchHandoffV3 SwarmP1AStage3ExtraFullPred V0CanonicalInv2V3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_taperMeridians visited=70931
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
cdxUltra25B_hP1A_v3_of_joint_taperMeridians : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc →
  CdxUltra25BClosedLocPostSeparationChoice CdxUltra25BSelectedTaperMeridiansPred → hP1A_v3
WALK root=Poincare4DModern.Core.cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli visited=72288
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
cdxUltra25B_hP1A_v3_of_joint_restore_taperSphereAnnuli : CdxUltra25BClosedLocRestoreChoice
    CdxUltra25BSelectedTaperSphereAnnuliPred →
  hP1A_v3
```

Separate queued replay for module 64 returned exit 0:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_caseA_of_finite_reselection_descent visited=53951
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
@Poincare4DModern.Core.cdxUltra25B_caseA_of_finite_reselection_descent : ∀ {M : Type} [inst : MetricSpace M]
  [inst_1 : SecondCountableTopology M] [inst_2 : ChartedSpace Poincare4DModern.Core.Euc4 M]
  [inst_3 : IsManifold (modelWithCornersSelf ℝ Poincare4DModern.Core.Euc4) (↑⊤) M]
  {r : M → Poincare4DModern.Core.HalfLine} {K : Set M} {ι : Type} {η_fill : Poincare4DModern.Core.ControlRadius}
  {P :
    Poincare4DModern.Core.TwoScaleGenuineSmoothCInfDETInput r
      (Poincare4DModern.Core.p1aPieceInputRadius (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill)) K ι}
  {Qv : Poincare4DModern.Core.P1APreparedStage3Output_v5 (Poincare4DModern.Core.stage4TwoRoundEta_v4 η_fill) P}
  {hLift : Poincare4DModern.Core.SwarmCliffordModelLiftEq_v5 Qv}
  {S1 : Poincare4DModern.Core.SwarmV5.SwarmTorusStage1NeckHandoff Qv hLift}
  {outCaps : Poincare4DModern.Core.Sub24OutwardCaps Qv hLift}
  (D₀ :
    (sep : Poincare4DModern.Core.Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) ×
      Poincare4DModern.Core.Cdx25p1CorridorGenericFamily sep),
  (Poincare4DModern.Core.cdxUltra25B_repairHits D₀).Finite →
    (∀
        (D :
          (sep : Poincare4DModern.Core.Extra05Round1SeparatedCapsV2 η_fill Qv hLift outCaps S1) ×
            Poincare4DModern.Core.Cdx25p1CorridorGenericFamily sep),
        Poincare4DModern.Core.cdxUltra25B_repairHits D ⊆ Poincare4DModern.Core.cdxUltra25B_repairHits D₀ →
          (Poincare4DModern.Core.cdxUltra25B_repairHits D).Nonempty →
            ∃ D', Poincare4DModern.Core.cdxUltra25B_repairHits D' ⊂ Poincare4DModern.Core.cdxUltra25B_repairHits D) →
      ∃ sep, Poincare4DModern.Core.CdxUltra25BSelectedCaseA sep
```

**Final gate:** six successful target builds, 880 total new source lines across six files (each <600), 44 printed declarations, twelve successful root walks. Both the geometric construction premise and the witness-chain premise are visible in the checked theorem statements. The root with 72,288 visited declarations is conditional on the joint restoration and concrete selected geometry; it is not an unconditional proof of `hP1A_v3`. No closure count is promoted.

## 2026-12-07T21:42Z — Joint endpoint: intrinsic wide-seam / Case-B chart obstruction (66–67)

**Status:** `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` has no constructed inhabitant in this sprint. No new conditional root reduction was introduced, and no closure count is advanced. The new results are geometric tests on actual witnesses in that exact endpoint. They do not change `V0CanonicalInv2V3`, the two frozen V0 interfaces, any frontier module, lake configuration, or any sibling-lane source.

### Decisive classification and witness-chain audit

Three independent read-only audits checked the following points against the literal interfaces and (for the first point) the Prop. 16.2 source.

1. Prop. 16.2, Figs. 16.12–16.13, pushes intersections of the parallel caps into the Stage-1 base **then tubes a surface** into fresh copies of the embedded transverse surfaces. New top caps may still intersect. Complete collective B-core injectivity is not a conclusion of this operation. The existing `cdxUltra25B_localDualPipe_remove_hit` instead requires a sphere geometrically dual to the *target cap*. `sub24Prot_exists_preSphere_one` and `s24c_exists_round1Sphere_one` supply spheres with the marked hit on the original Whitney disk / retained Stage-1 base, not on generic B caps. The existing _63 theorems certify disjointness from generic cap cores for the exact dual room; _65's iterative theorem needs a fresh plan at each step and does not resolve arbitrary self-hits. Native continuous Whitney fillings in _38 are not framed embedded Whitney surgery data.
2. The exact proposition in _39 fixes `S1`, `oc`, and `probe` **before** existentially choosing `sep`. Its input `NoPar` still contains all parallel-cap data; it is not an absence-of-parallel-branches assertion. To restore it requires the full all-parameter `V0ValidCapBV2.hCoreDisjPar` (not merely disjointness from the finitely/locally finitely chosen tori of S1).
3. The definition `CdxUltra25JointWideCoreEntry` does not explicitly say all-Case-A, but its `W` uses `cdxUltra25_widePlanTEnd`, hardcoded to `cdxUltra25_widePinchedA` even at a B target. In contrast its old plan uses the actual target's `isRight`. The key new result below verifies the resulting **genuine common-chart restriction** using the actual `GN`, rather than just an observation about definition names. The abstract interface certifies original-image containment in V.V_inj, but not wide-image containment. Thus an unconditional contradiction for every W cannot be claimed.
4. `cdx25p1_exists_positive_genus_reserved_body_and_meridian_room` (_Cdx25P1_43, compiled artifact inspected) retains an actual supplied puncture, reserves an interior corridor, and gives full framed meridian room on the same chosen body. Its input includes that puncture and all-Case-A selection. The newer source `r2b_09d3_selectedWide_caseA_body_and_childA_of_closedLoc` constructs the same selected body with literal ChildA/core-entry/SpecV3; the independent audit did not find its compiled artifact at review time. `ChildBWire_03.childBWire_dualSpherePieceV2_uncond` was also a source-level candidate at that time. Neither is counted as closed by this lane. The outstanding ChildB geometry is the actual two-framed-seam `Cdx25BWideIncomingCorridor` connecting the donor puncture to the exact selected meridian exit, with the complete body/stage/dual/diameter clearances. The local endpoint/turn margin theorems do not supply it.
5. Positive-genus non-vacuity: no fully instantiated legal frozen closed-local S1/NoPar/selected-body example was found. Existing older Euclidean DET witnesses use a different input interface, and the global wall example in Sub25BInj_03B does not instantiate the full frozen stage. Module 67 below does not evade that issue: it takes a genuine B/B point in the *same actual* generic family and gives its exact positive-genus index on the given body. It is a pointwise necessary condition, not an independently constructed full legal input.

### New mathematical result

Module 66 proves the following, all on the original interfaces:

- `cdxUltra25B_wideA_ne_oldB`: at every point of the full thick torus the wide A model and original B model are distinct. Their normal coordinates are U and -U, with norm U > 1. The angular twist changes only an angular coordinate.
- `cdxUltra25B_wide_end_not_all_changed`: the entire wide end image at a real glued puncture cannot be contained in W.Z. The radial chord t ∈ [1/4,5/16] maps continuously into the glued torus. The initial point lies on the actual generic core by the exact outer-collar identity and the start radius bound; it therefore misses W.Z. The terminal point lies in the actual outer shell. Were the full end image in W.Z, this connected arc would meet both K_neck and W.Z while contained in their disjoint closed union, a contradiction.
- `cdxUltra25B_wide_end_coincides_at_some_parameter`: W.changed now forces a real same-parameter equality of the two ambient end maps at some point of the full thick torus.
- `cdxUltra25B_wide_B_forces_coordinate_escape`: if that puncture targets a B cap, the unequal model coordinates must be mapped to the same ambient point. Because the old coordinate belongs to V.V_inj and its torus map is injective there, the wide coordinate cannot belong to V.V_inj.
- `cdxUltra25B_wide_B_radius_lower_bound`: for each actual target torus there is a fixed positive Voronoi thickening radius d. Every B puncture in GN must satisfy d(target) ≤ old.ε_s(p); the ordinary small-shell construction cannot meet this restriction. The proof uses the actual wide representation and its distance to the closed punctured torus; it does not infer any relationship between the arbitrary V-open radius and the parameter bound 1/64.

Module 67 proves `cdxUltra25B_BB_hit_on_same_positive_genus_wide_body`: for any actual surviving geometric B/B intersection m, **regardless of the selection**, there is a puncture p with both source and partner B, whose core image is exactly m, whose corresponding branch in the **same body B** has genus > 0, and whose genus index j realizes p through the literal puncEquiv. At that very puncture, the wide end must escape the certified injective chart. There is no appeal to arbitrary positive-genus body factories or a newly chosen body.

This is an exact no-go for handling B/B by simply feeding a B-partner selection into the existing small common-chart wide A adapter. It is **not** a no-go for Prop. 16.2, for a genuine different carrier geometry, or for all abstract W/GN objects. The frozen V3 interface allows new top-cap intersections and the carrier-only assembler `cdxUltra25_round1_of_carrier_resolution` accepts branch data without Sel or W; the direct body-level Fig. 16.12 push-down/tubing route remains a live mathematical problem. In particular the concrete low-radius free sweep of the sibling lane avoids all main round-one cores; its exact selected framed neck, mutually clear body-level families and top-cap certificates remain to be supplied. A proof of that direct route would establish the literal frozen V3 conclusion, but would not automatically inhabit the more particular joint W/GN predicate.

### Build and source manifest

Both builds ran singly through `zsh ../tmp/lean_slot_exec.sh env PATH=... lake build Poincare4DModern.Core.<Mod>`. Successful exit 0 for both modules, zero target warnings, zero banned-token occurrences in either source (word-boundary check). Dependency replay warnings were not target diagnostics. No source outside the two owned files and this report was changed by this lane.

| Module suffix (prefix BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_) | Lines | SHA256 | Build |
|---|---:|---|---|
| 66_WideSeamCoincidence4D | 273 | bbadcc0981288b0f3c911ca1ee84f472f57b30521a6cbbb914cc77684114a14f | exit 0; 4393 jobs |
| 67_BBPositiveGenusWideEscape4D | 62 | b10ea938c841f86299d2bcdff1e6d333aaa3b1cf8591ecc6e734a15065bd2081 | exit 0; 4397 jobs |

Verbatim target `#print axioms` lines:

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D.lean:268:0: 'Poincare4DModern.Core.cdxUltra25B_wideA_ne_oldB' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D.lean:269:0: 'Poincare4DModern.Core.cdxUltra25B_wide_end_not_all_changed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D.lean:270:0: 'Poincare4DModern.Core.cdxUltra25B_wide_end_coincides_at_some_parameter' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D.lean:271:0: 'Poincare4DModern.Core.cdxUltra25B_wide_B_forces_coordinate_escape' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_66_WideSeamCoincidence4D.lean:272:0: 'Poincare4DModern.Core.cdxUltra25B_wide_B_radius_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_67_BBPositiveGenusWideEscape4D.lean:61:0: 'Poincare4DModern.Core.cdxUltra25B_BB_hit_on_same_positive_genus_wide_body' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Independent transitive audit (six roots)

Existing read-only `coord_lead/tools/walk_root.lean.part` sent to the mandatory queue as a single `lake env lean --stdin` replay. Exit 0. Verbatim output:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_wideA_ne_oldB visited=33387
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_wide_end_not_all_changed visited=54061
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_wide_end_coincides_at_some_parameter visited=54064
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_wide_B_forces_coordinate_escape visited=54084
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_wide_B_radius_lower_bound visited=54120
WALK axioms=[Classical.choice, propext, Quot.sound]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_BB_hit_on_same_positive_genus_wide_body visited=54110
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

**Next decisive test (not a promoted theorem):** on a genuine selected B/B hit, construct the actual Stage-2 body by the Fig. 16.12 operation, not by replacing only the angular A end map of W. It must push the hit across the Stage-1 attachment (temporarily allowing intersection with the Stage-1 body), excise that intersection and tube to a fresh embedded transverse body, and preserve the literal framed attaching seam, pairwise Stage-2 body separation and frozen full-`b_B` clearance. The cap-family interfaces of the carrier-only assembler then permit the top-cap intersections that Prop. 16.2 actually allows, but still require the individual V3 top-cap goodness certificates. The joint _39 witness route additionally needs restoration, and a genuine B-side geometry compatible with the existing W/GN restriction or an all-Case-A selection. No full closure or globally instantiated positive-genus witness has been inferred from these six audited results.


## 2026-12-07T22:11Z — Prop. 16.2 actual distinct-sheet transfer into Stage 1 (68–73)

**Status: the joint endpoint is not inhabited.** No closure count is promoted; no new root reduction, no change to Inv2, the frozen V0 interfaces, any Frontier or Pillar B file, or a sibling-lane file. Six new compiled modules make a concrete geometric advance: a genuine ambient diffeomorphism carries a marked selected distinct-sheet cap/cap intersection into the receiving Stage-1 **thickening**, removes exactly that crossing from the two cap cores, and preserves the other parallel-core intersections, the original framed boundary, and main-cap clearance.

### Classification, keeper resource, and obstruction audit

- Three independent read-only audits were made against the literal current interfaces and the locally available BKKPR book. Prop. 16.2, Fig. 16.10–16.13 (PDF pp. 252–256; printed pp. 233–237), distinguishes original transverse caps C_l from the parallel Stage-1 caps C'_n. It separates C_l versus C'_n; it transfers the internal C'_n intersections and self-intersections into the Stage-1 base, then tubes into fresh parallel copies of embedded transverse surfaces. New top caps C''_p may still intersect. The A/B bit does not determine this stage classification. The must-separate pairs are already absent by sep.hCpar_disj_M1 and by G.core_disj. Module 69 certifies the latter including the exact B-dual carrier. A/A, A/B, B/B and self-hits of the generic parallel family are transfer candidates. This is why collective B-cap injectivity is stronger than the geometric conclusion of the book's procedure.
- The full-width donor copy contains original cap attaching walls. Module 68 constructs half-normal-width punctured donors instead, using genuine lifted torus maps. Its proof of wall avoidance uses both full original cap-boundary walls, not just the core of b_B. It retains arbitrary finite per-label demand and reserve selection *before* any subsequent separator; every subsequent legal sep still has exact B-dual clearance to the very same selected copies. This does not furnish all-parameters legal restoration itself. NoPar does not supply hCoreDisjPar: it is not an absence-of-parallel-branches predicate.
- The independent endpoint audit found the sibling source-level CaseASep_07_V15AndGPTJointAudit4D.caseASep_wideGlobalPlan_forces_all_caseA, with an opposite-collar Brouwer argument independently reconstructed by the reviewer. It would strengthen the chart restriction of modules 66–67 to an all-Case-A restriction on W itself. At the time of this audit _07 did not have an olean, so this lane does not count it as compiled. The already verified theorem 39 cannot be declared inhabited by merely permitting B/B transfer in its existing W interface. Direct carrier-only V3 construction remains the relevant route for a genuine transfer. Existing conditional wall/self-plumbing obstruction results do not instantiate a complete legal closed-local counterexample to the joint endpoint.
- No use was made of the retired universal Body/Child factories or SpecV2. The newest same-body ChildA and ChildB sources were inspected read-only. Actual joint ChildA+ChildB on one selected body still requires the complete ChildB two-seam continuation and restoration/selection construction. Audited positive-genus results in other lanes preserve a supplied puncture, rather than independently instantiate arbitrary frozen legal input. Module 73 starts from an actual selected puncture (not a formal genus-zero factory); it proves a local construction for every such distinct-sheet hit. No fully instantiated legal frozen positive-genus S1/NoPar/body object or joint choice was constructed; the non-vacuity gate for endpoint closure remains open.

### New constructive results

1. **68 ThinTransverseReserve4D.** cdxUltra25B_reserve_halfNormal_copies_before_separator constructs a simultaneous family of compact normal-half-width positive-thickness punctured torus donors, with arbitrary finite demand at each Stage-0 label, before separator selection. The donor torus maps are injective on the entire smaller model and retain their original regular ambient chart. They are pairwise disjoint, clear both full original A/B cap attaching walls and every crescent, avoid the Whitney obstacle, satisfy the piece control diameter, and avoid the full raw lifted Stage-1 parallel bands. For **every later legal separator**, all these same donors avoid its exact B-dual union using validMB1.hCoreDisjPar and the fixed collar identity. No claim of separation from the actual modified/glued Stage-1 necks, main A cores, or all later generic parallel cores is made. The donor's new thinner seam requires new compatible child attaching collars; the old full-width seam cannot simply be reused.

2. **69 Prop162PushDownRays4D.** cdxUltra25B_exists_pushDownRays constructs one smooth planar diffeomorphism (with smooth inverse, identity outside the unit disk) per target cap, routing every selected incoming partner parameter along mutually disjoint rays to the actual unit-disk attaching circle. For times strictly after the initial hit and through the endpoint, CdxUltra25BPushDownRays.core_unique_after_start proves the point is globally unique among all cap core parameters, not just among the retained branches. The proof handles incoming self-hit parameters as well. It uses the selector's finite partner set, avoiding discarded punctures, injective ray directions, and the exact off-P/unique-partner conditions. cdxUltra25B_prop162_ray_reaches_stage1 certifies the literal attaching point on S1.T and that the open cap-side ray avoids all Stage-1 thickenings; the whole cap-side ray retains main/parallel cross-family separation.

3. **70 ActualDistinctHitPushDown4D.** cdxUltra25B_pushDown_actual_distinct_hit applies the existing flat-fibre ambient slide to an actual selected crossing between two distinct generic sheets, not just a hypothesized Whitney disk or a perturbation restricted to the original cap image. The protected union consists of the Stage-3 obstacle, the target's stage-aware Zcore (including all main A/exact B carriers), the complete framed attaching region of the moving cap, and every third generic cap core. Local finiteness supplies finitely many forbidden parameters along any target disc; the selector's unique-partner field isolates the marked hit. The result transports the hit outside the fixed target disk and deletes exactly that point from their intersection, preserving intersections with every third core. This first version does not force the exit into an actual Stage-1 thickening.

4. **71 ActualStage1RadialEntry4D.** cdxUltra25B_actual_target_radial_entry constructs a positive radial interval in which the extended zero-sheet of a real target cap, beyond radius 1, enters its actual receiving Stage-1 torus. This uses the exact signed radial derivative in S2BCollarTransition at the framed attaching circle, the strictly positive angular distance from the puncture, and the inverse coordinate representation. The transition is obtained unconditionally from the actual generic family and the Stage-1 Voronoi charts; no A-side assumption. Both A and B targets work.

5. **72 GivenArcTransfer4D.** cdxUltra25B_pushDown_core_along_given_arc adapts the existing verified cap-arc slide to a prescribed regular embedded guide having an actual destination set on its positive continuation. The compact pre-exit arc gets a regular injective zero-sheet chart and a positive tube width. The support stays in the allowed open set, exactly one crossing is removed, and the slide's exit lies in the prescribed destination. This local geometric lemma is used immediately in 73; it is not a new conditional root reduction.

6. **73 ActualHitIntoStage1_4D — decisive new local transfer.** cdxUltra25B_transfer_actual_distinct_hit_into_stage1 constructs C', Φ, and u_exit on the exact selected generic family:
   - 1 < ‖u_exit‖, and (G.C y).zeroSheetPush u_exit ∈ (S1.T y.1).stage.toThickened.thickening;
   - that point is outside the original target core and is the image under Φ of the exact selected initial crossing, and lies on the new moving cap core;
   - C' retains the full literal framed attaching region of the moving cap;
   - the intersection of the new moving cap core with the original target core is exactly the old ambient intersection set minus the selected point;
   - every third generic-cap core retains precisely its old intersection set with the moving cap;
   - the new moving cap core remains disjoint from all M_A1 cores and all exact B-dual carriers.
   Its proof joins the simultaneous ray of 69 to the actual radial continuation of 71 and uses the destination-controlled slide of 72. It applies to distinct B/B hits as well as mixed or A/A hits; **it neither assumes hB_core nor constructs it**. The result is intentionally not an Extra05EGenericCapFamily or V0Round1WitnessV3: its new marked point belongs to Stage 1. The literal transfer into the Stage-1 4D thickening is proved; a unique transverse intersection with the Stage-1 2D base core is not yet certified. Self-hit surgery requires domain-local sheet replacement, since an ambient diffeomorphism applied to the entire immersed cap cannot separate its self-hit. No control diameter or donor tubing is yet claimed for the intermediate cap.

### Remaining genuine construction

The next operation must move/resolve the marked Stage-1 intersection on the actual receiving base, excise the appropriate local disk in the moving sheet, and tube to a fresh transverse surface copy from a retained reserve. It must provide a smooth framed seam and a full controlled branch carrier, with clearance from the **actual** Stage-1 thickenings and full b_B, including own and foreign necks, and with mutually disjoint stage-two bodies. Genus and both individual V3 top-cap goodness certificates must follow on the same body (new top caps are allowed to intersect). Existing raw Stage-1 model-band clearance cannot be substituted for actual body-level clearance. The need for a genuine local self-hit construction, a controlled globally locally-finite family of transfers, and legal joint separator restoration remains. None of 68–73 establishes CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred, V0D03StageAwareCaseAChoice_ClosedLoc, V0Sub2_Round1BranchHandoffV3_ClosedLoc, or unconditional hP1A_v3.

### Build and source manifest

Every Lean build was run through the prescribed zsh ../tmp/lean_slot_exec.sh env PATH=... lake build Poincare4DModern.Core.<Mod> queue. Final successful builds/rebuilds: 68 (4191 jobs), 69–72 (4160 jobs in the dependency build), 73 (4161 jobs). All six source files are below 600 lines, contain zero word-boundary banned-token occurrences, and have an existing compiled olean. Final build outputs had zero target warnings. Failed intermediate elaboration attempts were repaired; no failed build is counted.

| Exact module (Poincare4DModern.Core.) | Lines | SHA256 |
|---|---:|---|
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D | 163 | 4517001d1c7ad20861374f109893ef573f2c0b1c232290861f185d21c8ddf448 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D | 295 | 786250eaf927fa144aa20fd286600631b87d36dddb06d76bfc4b7d785aa0f78c |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D | 247 | d9c7f1fd1c3dbc37ce23683c64d00a03484bca3527f00390c90a46409ba18e17 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_71_ActualStage1RadialEntry4D | 175 | 74463f6537cbdfe757280e80595e86ee32ec8ec9d67396be8f44ea26d6485ccc |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_72_GivenArcTransfer4D | 213 | 0d5306cd710cbb1957b39d0720abeaa4dd0fee3b5b6140de6473922bd0e7756f |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_73_ActualHitIntoStage1_4D | 235 | e2700741fb51539c12ae1d33a00551ebcef7e4fd7452f8f290d89d26b0f30468 |

Verbatim final target #print axioms diagnostics (source locations preserved):

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:156:0: 'Poincare4DModern.Core.cdxUltra25B_halfNormalPuncturedModel' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:157:0: 'Poincare4DModern.Core.cdxUltra25B_halfNormalPuncturedModel_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:158:0: 'Poincare4DModern.Core.cdxUltra25B_halfNormalPuncturedModel_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:159:0: 'Poincare4DModern.Core.cdxUltra25B_halfNormal_avoids_both_walls' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:160:0: 'Poincare4DModern.Core.cdxUltra25B_lift_halfNormal_clear_fullCapBdy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_68_ThinTransverseReserve4D.lean:161:0: 'Poincare4DModern.Core.cdxUltra25B_reserve_halfNormal_copies_before_separator' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:284:0: 'Poincare4DModern.Core.cdxUltra25B_incomingTargetSet' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:285:0: 'Poincare4DModern.Core.cdxUltra25B_incomingTargetSet_disj_P' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:286:0: 'Poincare4DModern.Core.cdxUltra25B_core_unique_off_selected_and_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:287:0: 'Poincare4DModern.Core.cdxUltra25B_exists_pushDownRays' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:288:0: 'Poincare4DModern.Core.CdxUltra25BPushDownRays.param' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:289:0: 'Poincare4DModern.Core.CdxUltra25BPushDownRays.param_continuous' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:290:0: 'Poincare4DModern.Core.CdxUltra25BPushDownRays.param_injective' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:291:0: 'Poincare4DModern.Core.CdxUltra25BPushDownRays.core_unique_after_start' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:292:0: 'Poincare4DModern.Core.cdxUltra25B_prop162_mustSeparate_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_69_Prop162PushDownRays4D.lean:293:0: 'Poincare4DModern.Core.cdxUltra25B_prop162_ray_reaches_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D.lean:243:0: 'Poincare4DModern.Core.cdxUltra25B_genericCore_clear_other_attaching' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D.lean:244:0: 'Poincare4DModern.Core.cdxUltra25B_otherCoreParameters_finite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_70_ActualDistinctHitPushDown4D.lean:245:0: 'Poincare4DModern.Core.cdxUltra25B_pushDown_actual_distinct_hit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_71_ActualStage1RadialEntry4D.lean:173:0: 'Poincare4DModern.Core.cdxUltra25B_radial_zeroSheet_enters_torus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_71_ActualStage1RadialEntry4D.lean:174:0: 'Poincare4DModern.Core.cdxUltra25B_actual_target_radial_entry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_72_GivenArcTransfer4D.lean:212:0: 'Poincare4DModern.Core.cdxUltra25B_pushDown_core_along_given_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_73_ActualHitIntoStage1_4D.lean:234:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_into_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Independent transitive dependency audit

Existing read-only coord_lead/tools/walk_root.lean.part was replayed for seven roots through a single mandatory queued lake env lean --stdin invocation. Exit 0. Verbatim root-walk diagnostics:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_reserve_halfNormal_copies_before_separator visited=54120
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_pushDownRays visited=38318
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_prop162_ray_reaches_stage1 visited=53892
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_pushDown_actual_distinct_hit visited=54306
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_actual_target_radial_entry visited=54044
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_pushDown_core_along_given_arc visited=38522
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_into_stage1 visited=54509
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

**Final gate:** six clean compiled modules, 1,328 source lines in total (each below 600 lines), 23 printed declarations and seven successful root walks. The main transfer root visits 54,509 declarations. It proves the intermediate distinct-sheet transfer as stated, not the final joint closure. The frozen invariant is unchanged.

## 2026-12-07T22:36Z — Prop. 16.2 reserve, exact point-transfer, and localized self-hit sprint (74–80)

**Status: substantial verified intermediate geometry; the joint endpoint remains OPEN.** No conditional theorem is promoted to a closed atomic item. In particular, the fact that a theorem's dependency walk uses only the standard foundations does not imply that its geometric hypotheses are inhabited. No frozen invariant or Pillar B source, sibling source, or lake configuration was edited. All new sources are in the exclusive `CdxUltra25B_*` namespace. No new root-reduction chain was added.

### Precise endpoint and stage classification

Independent read-only audits rechecked `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` in _39: it takes a **fixed arbitrary** legal closed-local S1 and mere existence of its NoPar output, and must return a **legal exact** sep plus either no punctures or one same positive-width body with both core-entry children. NoPar does not mean no parallel branches. In particular the new pre-Stage-1 reservation construction changes the *chosen upstream* witness; it is not a proof for every fixed arbitrary S1 in _39.

The compiled source-level theorem `caseASep_wideGlobalPlan_forces_all_caseA` (_07A) rules out a wide plan with a B/B-selected puncture. Thus the previous wide-body escape statement cannot supply a non-vacuous B/B instance over that same wide-plan interface. Prop. 16.2 transfer cannot be inserted into the old wide data as though the old wide data allowed B/B. It needs the carrier-only assembly route.

The book's distinction is the stage label, not the A/B bit: older transverse caps C_l against parallel caps C'_n are **must-separate** (already excluded by `sep.hCpar_disj_M1` and `G.core_disj`, and also by _69); internal C'_n hits (AA, AB, BB, self) are **transferable**; base-versus-base hits can remain paired. The read-only compiled ChildALead_02A tagging theorems identify the transferable set with actual selected puncture images and the BB stratum with the exact double-point set. New top-cap intersections are allowed by the intended procedure. This sprint implements the transfer itself rather than attempting to perturb away all B-side intersections. None of the new transfer theorems assumes all Case A.

### Constructive advances

- **74 Stage1InteriorGuide4D:** strengthen _71/_73 to genuinely land in the strict angular and normal interior of the particular receiving Stage-1 torus, not merely the closed 4D thickening. The cap-arc slide deletes the specific distinct-sheet intersection, keeps the original attaching frame and the other generic-core intersection sets, and respects the exact main carriers. The original marked parameter is carried to the endpoint.
- **75 DonorPoleExactTransfer4D:** in the safe part of the actual Stage-1 carrier, excluding the generic cores and main carriers, continue the move to **any specified retained Whitney-sheet point at the partner base other than its private neck point**. The cap obtained has its original marked source parameter equal to that point, with original attaching framing, the exact target deletion, every third-core intersection set unchanged, and main/exact-B-dual clearance. The two-stage motion is important: an arbitrary point push along a path without the first exact crossing-deletion slide would not certify that no new target intersection is created.
- **75 SelfHitDomainTransfer4D:** the self-hit case is not treated by applying one ambient diffeomorphism to the whole cap (which would preserve the self-hit). Construct a trimmed injective zero-sheet chart excluding the moving parameter patch, use a relative flat-fibre slide, thin a boundary annulus, and glue only inside one source ball using the already verified regular domain-localized disc engine. The original marked parameter lands in the actual strict receiving torus interior; the retained/moving core-image intersection loses exactly the selected physical point, the original attaching frame and full derivative regularity survive, and every *other* generic-core intersection set and main/exact B clearance survive. The output is correctly a CInfFramedDisc, not an asserted legal SmoothCap4D: the moved sheet can cross its own attaching wall and Stage 1. This is actual self-hit transfer, not a solution of the resulting surgery debt.
- **76 UniformPrestageDonors4D:** choose finite demand at every receiver BEFORE Stage-1 selection. Use the maximal excision disks and the true transverse-hit stability cutoffs, choose mutually disjoint offset bands above the later Stage-1 bands, and make the closed union of literal half-normal donors an admissible extra obstacle. For every closed-local S1 made with these inputs, the same donors clear the *whole actual* Stage-1 thickening, not only the raw model bands. Their omitted poles remain genuine transverse retained-Whitney hits. The donor bodies clear the full original cap boundary walls, and are regular injective positive-width models. Every later legal sep retains exact B-dual clearance.
- **77 CountablePrestageDonors4D:** remove the circular finite-demand assumption of _76. Generalize the sibling's angular-reserve shell by dropping the fixed radial lower bound, preserving compactness and avoidance of every Whitney core and outer collar. For each label, scale a countable disjoint sequence of offsets/widths below that label's actual transverse-hit and maximal-excision cutoff, with a strictly positive lower offset floor for that label. The shell—not the infinite pairwise disjoint family itself—is closed; no erroneous local finiteness of infinitely many accumulating copies is asserted. The returned individual donor maps are half-normal-thinned, clear both complete original cap attaching walls, retain their chart regularity, body/disc injectivity, native piece budget, and exact B clearance for every future legal separator. The physical donor bodies clear all actual selected Stage-1 thickenings. The removed pole is a strict retained, nonprivate transverse hit. For **any subsequently chosen finite-per-label allocation** the body family is locally finite. This is a pre-demand donor bank.
- **78 ActualDistinctDonorAssignment4D:** on actual G/Sel, assign fresh parallel copies with their genuine transverse partner-base intersections; transport each distinct hit to the actual pole, carrying the original parameter and preserving literal framing, exact target-deletion, other core intersections, and exact main clearance. This version is based on the fixed-S1 fresh-below-band reserve; it does not assert the punctured donor body clears all actual glued Stage-1 pieces.
- **79 LocalizedDistinctTransfer4D:** for any prescribed positive source radius d, protect the closed original moving core outside that radius. Since the ray start has precisely its two incident preimages and the subsequent ray is unique, the exact slide also fixes those retained moving-core points. This yields pointwise agreement of the new core with the old core outside d and the same strict interior marked destination, frame, exact crossing deletion and protected-core data. In particular no newly created open-core Stage-1 intersections lie outside the specified source patch, by the original G.open_disj there.
- **79 PrestageExactDonorAssignment4D:** strongest distinct-hit construction on the new reserve. Choose the countable bank and S1 *before* any later legal sep/G/Sel; then the finite partner-base fibers give an injective slot assignment, concurrently pairwise disjoint and locally finite donor bodies with full actual Stage-1 and exact B clearance and regularity. For each actual distinct-sheet hit the original parameter is mapped to its assigned nonprivate transverse pole, with exact target deletion and all third-core intersection sets preserved. The point-transfer proof is per hit, not yet a simultaneous surgery of the entire cap family; the implication for distinct hits does not claim that self-hits are absent.

### Remaining construction (not a further conditional root)

The Stage-1 interior destination is not a valid final body point. The next proof must remove the moved source patch, connect to the punctured donor rim using an actual framed annular neck *outside the whole Stage-1 thickening*, certify its exact seams, and keep it clear of actual main A carriers, full b_B, original and foreign necks, all protected bodies, and the controller. A narrow tube along an arc lying inside the 4D Stage-1 interior cannot simply serve as a legal annular bypass. The local intersection at the omitted donor pole is transverse for the donor/retained Whitney sheets; no claim that the entire moved disc meets the receiving sheet in just that transverse point is made. Exact marker equality is important but insufficient for that. For a family, transfers must be made compatible when multiple marks lie on the same disc, and local finiteness and disjointness must survive simultaneous body surgery. Self-hit continuation from the strict torus interior to assigned donor pole also has to be done domain-locally. Frame-compatible child top caps, with allowed cap-cap intersections and individual V3 goodness, must then follow on the same completed body. The restore field `validMB1.hCoreDisjPar`, which is absent from NoPar, is still needed.

The explicit Euclidean upstream fixture has positive **Stage-1** genus. Existing same-body mixed-hit sources work from a supplied legal sep, supplied Case-A hypothesis and actual mixed hit; they do not provide the required fully realized positive **Stage-2** genus fixture. In particular, no global positive-genus joint ChildA/ChildB witness is inferred from any local result in 74–79. No proof of `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred`, `V0D03StageAwareCaseAChoice_ClosedLoc`, unconditional `V0Sub2_Round1BranchHandoffV3_ClosedLoc`, or unconditional `hP1A_v3` has been produced.

### Verified target build manifest (74–79)

Final target builds/replays were run only via the mandated zsh ../tmp/lean_slot_exec.sh env PATH=... lake build Poincare4DModern.Core.<Mod> queue. The table refers to the final, strengthened sources, not the first versions of 74 or 75. Each target exited 0, had zero target warnings, and had zero word-boundary banned-token matches. Upstream replay warnings are not new target warnings. Duplicate numerical prefixes 75 and 79 have distinct complete filenames and exclusive edit ownership.

| Exact module (Poincare4DModern.Core.) | Lines | SHA256 | Final build jobs |
|---|---:|---|---:|
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D | 404 | 4501360a497992ba9bf4cc3413d0f41e5f1836d0309f78e1445140043ed1a08c | 4162 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D | 346 | 48854ab9f23ebf7acba3da5350e97b32aba3401d58e463f1d0dcbf5e812fdc1f | 4223 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D | 594 | e81a1185ec9d82a6978c3f22ded40850b6fe6278f5bfaa656c0967514ef36e51 | 4163 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_76_UniformPrestageDonors4D | 287 | 3840f63486c5255c652ea25587cb60e1b24aa92d3400e0f2684f89a3d08e2626 | 4239 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D | 505 | 420dd8604580fbb88ddc0c73cbfdd3c870c25b332a34bc34188bb4116961d471 | 4441 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_78_ActualDistinctDonorAssignment4D | 96 | f9050d62378dd20a25be7d6a846663fe39f72a4afbc0212cd3250d831048f590 | 4224 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_79_LocalizedDistinctTransfer4D | 255 | b51afd7bd4e175c9679f0b926cc795133c3c15ef42ff0e15a391c05c499c9f09 | 4163 |
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_79_PrestageExactDonorAssignment4D | 131 | bb38e1169f2c125f22138b95740c2c8bd9c46eae16334c8d091bb723147002ea | 4457 |

Verbatim final target #print axioms outputs (source locations preserved for replays):

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D.lean:401:0: 'Poincare4DModern.Core.cdxUltra25B_radial_zeroSheet_enters_torus_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D.lean:402:0: 'Poincare4DModern.Core.cdxUltra25B_actual_target_radial_entry_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_74_Stage1InteriorGuide4D.lean:403:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_into_stage1_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D.lean:344:0: 'Poincare4DModern.Core.cdxUltra25B_originalBase_clear_modelBasis' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_DonorPoleExactTransfer4D.lean:345:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_to_retained_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D.lean:591:0: 'Poincare4DModern.Core.cdxUltra25B_trimmed_zeroSheet_openChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D.lean:592:0: 'Poincare4DModern.Core.cdxUltra25B_pushDown_trimmed_core_along_given_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_75_SelfHitDomainTransfer4D.lean:593:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_into_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_76_UniformPrestageDonors4D.lean:285:0: 'Poincare4DModern.Core.cdxUltra25B_reserve_joint_preStage1_family' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D.lean:499:0: 'Poincare4DModern.Core.cdxUltra25B_angularReserveShell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D.lean:500:0: 'Poincare4DModern.Core.isCompact_cdxUltra25B_angularReserveShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D.lean:501:0: 'Poincare4DModern.Core.cdxUltra25B_parTorus_punctured_sub_angularReserveShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D.lean:502:0: 'Poincare4DModern.Core.cdxUltra25B_angularReserveUnion_admissible' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_77_CountablePrestageDonors4D.lean:503:0: 'Poincare4DModern.Core.cdxUltra25B_reserve_countable_before_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_78_ActualDistinctDonorAssignment4D.lean:95:0: 'Poincare4DModern.Core.cdxUltra25B_actual_distinct_hits_to_assigned_donor_poles' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_79_LocalizedDistinctTransfer4D.lean:254:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_localized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxUltra25B_prestage_reserved_distinct_hit_transfers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Independent final dependency walks (eight main 74–79 roots)

Queued `lake env lean --stdin` replayed the existing read-only `coord_lead/tools/walk_root.lean.part` across all final roots. Exit 0. Verbatim output:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_into_stage1_interior visited=54508
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_to_retained_point visited=55091
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_into_stage1 visited=54491
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_reserve_joint_preStage1_family visited=56965
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_reserve_countable_before_stage1 visited=57014
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_actual_distinct_hits_to_assigned_donor_poles visited=55272
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_localized visited=54508
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_prestage_reserved_distinct_hit_transfers visited=57818
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

### 80 Explicit Euclidean NoPar/positive-Stage-1 reserve fixture (final)

The direct positive fixture is now compiled: `cdxUltra25B_positive_stage1_noPar_countable_reserve` in `BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_80_NoParDonorSelection4D`. It starts from the actual A4 Euclidean two-disc prepared input. It constructs the countable bank and one S1 before the slab-pairing and NoPar step; the new S1 maintains positive genus because the canonical puncture family depends on the same Qv, not the chosen sizes or thinning. The returned witnesses include the actual `Extra05Round1SeparatedCapsV2_NoPar` over that same S1, the tightened legal offset bounds, the actual closed-local clearance with the angular reserve, pairwise disjoint half-normal donors, all actual-Stage-1 and full-boundary-wall clearance, and the transverse retained pole for every donor. This is a genuine explicit **positive Stage-1 genus** test with NoPar and infinitely many reserved copies, not a positive Stage-2 body or a proof that a parallel branch occurs. It does not assert a legal full separator or the required two-child body. The generic packaging attempt was discarded after diagnostics revealed an invalid grouped structure field; the final direct existential proof is the only 80 source and succeeded.

| Exact module (Poincare4DModern.Core.) | Lines | SHA256 | Final build jobs |
|---|---:|---|---:|
| BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_80_NoParDonorSelection4D | 130 | 2d1a766dea40f4f7826b2bb44cf258e7e4a63e8be9b38923ae6248567cb56cf3 | 4449 |

Final queued target build: exit 0, zero target warnings, zero banned-token matches. Verbatim:

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_80_NoParDonorSelection4D.lean:129:0: 'Poincare4DModern.Core.cdxUltra25B_positive_stage1_noPar_countable_reserve' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4449 jobs).
```

Independent queued root walk for 80, exit 0, verbatim:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_positive_stage1_noPar_countable_reserve visited=68568
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

**Final sprint gate:** 9 final compiled exclusive modules, 2,748 total source lines (all <600; max 594), all compiled oleans exist, zero target warnings and banned-token matches, 18 printed declarations, and 9 clean transitive root walks. Strongest distinct transfer root visits 57,818 declarations; the concrete NoPar reserve fixture visits 68,568. The reserve and transfer constructions are certified; the joint restoration/core-entry endpoint remains uninhabited. No closure count is changed.

## 2026-12-07T23Z follow-up: adaptive Prop. 16.2 donor selection and controlled hit transfer

**Status: partial geometric constructions, not F3-Sub2 closure.** No new conditional root-reduction layer is introduced and no frozen definition is changed. The 39 joint restore/core-entry endpoint remains the target. The previous 77/79 fixed-band bank was suitable for preselection with an offset floor, but its offsets bounded below by a positive per-label number cannot in general satisfy a later separator-dependent top-cap cutoff. The new selection reserves the *closed angular shell*, admissible before Stage 1, rather than fixing those offsets. After the actual Stage-1 handoff and legal separator, the finite-per-label demands can use arbitrary smaller positive offsets; the new bands are separated from the actual Stage-1 parallel torus carriers. This also proves full-width **punctured** donor clearance from the actual Stage-1 body (not full-width clearance of the old cap walls). Half-normal thinning and the actual receiving regular annulus handle the latter wall restriction.

### Compiled constructions

- **81**: On the actual legal separator and selector with angular-reserve clearance, constructs fresh, pairwise-disjoint and locally finite transverse copies at the partner bases below any supplied positive per-label offset cutoff, with full punctured-donor Stage-1 clearance, exact-dual clearance, regular half-normal body, strict transverse retained pole and actual regular receiving annulus on the same donor. Receiving annulus and half-normal body clear all actual Stage-1 carriers, the full original attaching walls, exact dual cores and other donor full tori. This does not choose a top-cap cutoff itself or fill the incoming tube.
- **82**: Single-branch self-crossing reaches a prescribed retained donor pole by domain-local modification (not by applying one global move indiscriminately to both sheets). The original crossing is deleted in the cross-partition equation; retained core remains pointwise fixed, other-sheet intersections and Class-I clearance are unchanged; retained open source core clears all Stage 1. The entire moved framing is controlled in 88/89 instead.
- **84**: Arbitrary legal input, positive cutoff and admissible additional closed obstacle. Unconditionally chooses actual E and **one same S1** carrying both the closed-local-fill angular-reserve clearance and the literal NoPar witness. This is a constructive joint Stage-1/NoPar selection; NoPar is not the full frozen separator.
- **85**: Chooses actual G and Sel from a legal full sep (no hB_core), then chooses the adaptive donors and their actual receiving annuli on those exact indices. It produces both distinct-branch and self-branch point transfers to their own assigned retained donor poles. These are individual moves and not a simultaneous body surgery or a nonemptiness statement about Sel.
- **86**: Actual distinct hit can be pushed into the actual receiving Stage-1 torus interior with arbitrarily small source-core support and with the whole moving framing inside a single native V3 body-radius open room. All nonreceiving Stage-1 open-core avoidance, exact deletion, third-branch intersection equality, attaching framing and Class-I clearance survive.
- **88/89**: Self-hit counterpart at the native V3 body radius, first into Stage-1 interior, then into the precise arbitrary nonprivate retained transverse pole. The entire new framing lies in the same controlled room, the source excision radius is bounded by an arbitrarily prescribed positive cut, and exact self cross-partition deletion, all retained open-core Stage-1 clearance, nonreceiving Stage-1 avoidance, other core intersections, boundary and Class-I conditions survive.

### Verification (queued target builds, each exit 0, zero target warnings)

| Exact module (prefix Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_) | Lines | SHA256 | Build jobs |
|---|---:|---|---:|
| CdxUltra25B_81_AdaptiveDonorRims4D | 152 | 86a72a98818e0cfa37f714b08336cdf6b2375de3ece374592211edb90f1522e7 | 4496 |
| CdxUltra25B_82_SelfHitRetainedPole4D | 184 | e10bbe87815102892ae4bb84e2c5e16e3b2e463bdfa52d5787b42e5c3bb2530d | 4225 |
| CdxUltra25B_84_JointAngularNoPar4D | 120 | 7bc449f728a9581dd8bc54e5ef6d4c4ef75f827eeebba62ad8cd6fd4cc60bc4b | 4445 |
| CdxUltra25B_85_AdaptiveActualTransferFamily4D | 164 | 63588fc0f81c978b38ee5c423829f011cd7303558e8373806ba0af96c8afa954 | 4513 |
| CdxUltra25B_86_ControlledLocalizedDistinct4D | 337 | 8ea5683ceafa2aa91e982c60bfc5601bb027872c3edd57f49da2202be5da0844 | 4260 |
| CdxUltra25B_88_ControlledSelfStage1_4D | 383 | 3c04747ee1a76e41632abc4a9d411cd9783bb564b5dc46b5534fa0a44a918bfe | 4262 |
| CdxUltra25B_89_ControlledSelfDonor4D | 214 | a169a5bd388b41710ec41906ea0fe583dba62861554953c0f85467323613f1ae | 4263 |

All seven actual target oleans exist and all seven sources pass the banned-token word scan and line cap. Verbatim printed declarations:

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_81_AdaptiveDonorRims4D.lean:151:0: 'Poincare4DModern.Core.cdxUltra25B_adaptive_donor_copies_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_82_SelfHitRetainedPole4D.lean:183:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_to_retained_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_84_JointAngularNoPar4D.lean:119:0: 'Poincare4DModern.Core.cdxUltra25B_exists_joint_angular_noPar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_85_AdaptiveActualTransferFamily4D.lean:163:0: 'Poincare4DModern.Core.cdxUltra25B_adaptive_actual_selected_hit_transfers' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_86_ControlledLocalizedDistinct4D.lean:336:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_controlled_localized' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_88_ControlledSelfStage1_4D.lean:382:0: 'Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_controlled_into_stage1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_89_ControlledSelfDonor4D.lean:213:0: 'Poincare4DModern.Core.cdxUltra25B_controlled_localized_self_hit_to_retained_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Independent mathematical audit

1. Must-separate old main cap vs parallel cap **already clears** on the actual G by existing Class-I clearance. Distinct-sheet and single-branch self-crossings are the transferable class, including B–B; neither arbitrary perturbation nor hB_core is assumed in the new constructions.
2. **Do not identify the marked receiving pole with a legal final rim.** It is inside the actual retained Stage-1 body (strict transversality and retained-pole margin). The half-normal donor body and positive-radius receiving annulus clear Stage 1; the marked pole does not. One must construct the actual framed exterior connecting tube and excision matching, then globally compatible simultaneous branch bodies and both top-cap families. Neither relocation alone nor a path of points establishes that assertion.
3. **Positive-genus nonvacuity boundary:** the compiled 80 is a genuine positive Stage-1 genus + same-S1 NoPar reserve fixture but does not witness a Stage-2 puncture or even a parallel branch. ChildALead_04 establishes that the actual Stage-1 puncture-plan construction has a parallel branch precisely when there is an actual Whitney-core collision. The concrete earlier F' two-disc intersection does not provide the required Whitney-core collision. At inspection, CdxUltra25_69C and 70C only supplied a certificate/repacking interface and local kink draft, and ChildALead_05's actual replacement attempt was not yet a clean compiled inhabitant. No positive Stage-2 case is claimed.
4. **Exact separator gap:** restoration from NoPar still needs the frozen global `validMB1.hCoreDisjPar` field. The same-S1 selection in 84 is not that restoration. The existing legal full separator yields actual G and Sel in 85, but this is not a proof of its existence from every legal upstream input.
5. **Root quantifier:** 39 takes every legal closed-local-clear S1 provided to the restore interface. The frozen Sub2 handoff allows predeclaring the admissible closed angular reserve in the existential obstacle before S1. Do not pretend that the existence theorem 84 inhabits the stronger restore predicate of 39 by itself. No new endpoint reduction is claimed. At the V15 same-witness endgame, the compiled ChildA slot does not provide the remaining ChildB middle connector.

### Controlled distinct-hit continuation and literal retained source rim

**87** continues the controlled 86 move all the way to a prescribed nonprivate retained donor pole. The whole framed disc stays at the frozen V3 body radius. For any positive proposed source cut d, it keeps the original core pointwise fixed outside d; this retained open core clears all Stage 1 (including its own body). The entire open core clears every nonreceiving Stage-1 body. The selected distinct crossing is exactly deleted and all third-branch and old main-core intersection conditions survive.

**90** now constructs an actual regular source annulus for a sufficiently small source disc cut on that very controlled transferred cap, not merely a boundary loop or a regularity assumption. On the complete thick framed annulus `A.F = C.disc.extMap ∘ affDisc4D u d ∘ scaleV4D q` the positive normal width is chosen by compactness and local injectivity. Its regular chart and full-frame injectivity are established, and its full image avoids the actual open and core obstacle sets (including all Stage-1 bodies, old A/B walls, exact neck/slab, crescents and main exact dual cores). Thus the retained source annulus is a genuine legal exterior frame. The distinct-crossing deletion, exact prescribed pole, and full moving-cap control radius are preserved on the same C. The receiving positive-radius annulus of 81 is another genuine exterior frame; no statement that they have been connected or that the corresponding meridians are isotopic in the required exterior has been made.

| Exact module (prefix Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_) | Lines | SHA256 | Build jobs |
|---|---:|---|---:|
| CdxUltra25B_87_ControlledDistinctDonor4D | 197 | 54ef7ff047639de3c2efbf09100d264ac0dfd8e6d095078f2eaac9371e362be8 | 4261 |
| CdxUltra25B_90_ActualDistinctSourceRim4D | 239 | ba0bca6cb6efa25af3e6ea16f08bd523a98287933b0a80fa16842e5ed6b23970 | 4274 |

Both final queued target builds exit 0, zero target warnings. The failed first 90 invocation was a source-formatting error in the set-difference token, fixed before the final successful build. Verbatim final declarations:

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_87_ControlledDistinctDonor4D.lean:196:0: 'Poincare4DModern.Core.cdxUltra25B_controlled_localized_distinct_hit_to_retained_point' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_CdxUltra25B_90_ActualDistinctSourceRim4D.lean:238:0: 'Poincare4DModern.Core.cdxUltra25B_actual_distinct_transfer_source_rim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

### Root-walk audit (first four)

Queued replay of existing `coord_lead/tools/walk_root.lean.part` with the real compiled declarations, exit 0:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_adaptive_donor_copies_actual visited=54395
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_to_retained_point visited=55087
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_exists_joint_angular_noPar visited=61482
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_distinct_hit_controlled_localized visited=54537
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

### Root-walk audit (remaining five)

Queued replay exit 0, verbatim:

```text
WALK root=Poincare4DModern.Core.cdxUltra25B_adaptive_actual_selected_hit_transfers visited=56163
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_controlled_localized_distinct_hit_to_retained_point visited=55122
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_transfer_actual_self_hit_controlled_into_stage1 visited=54520
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_controlled_localized_self_hit_to_retained_point visited=55118
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
WALK root=Poincare4DModern.Core.cdxUltra25B_actual_distinct_transfer_source_rim visited=55189
WALK axioms=[propext, Quot.sound, Classical.choice]
WALK sorryAx_reached=false unknown=0 [] unsafe_or_partial=0 []
```

**Follow-up gate:** 9 new exclusive source modules (81, 82, 84–90), 1,990 lines total, largest 383 lines; all final target builds exit 0, zero target warnings, all oleans exist, and all sources have zero banned-token matches. All nine printed theorem declarations depend exactly on the three permitted principles, and nine full transitive walks are clean. Only the exclusive module prefix and this coordination record were edited. No Pillar B, frozen Inv2, root, sibling lane or source reference file was edited.

**No closure counter changed.** The actual distinct and self transfers now meet the frozen body diameter and exact point-move/source-retention conditions separately. The actual distinct transfer additionally has its legal full-width (positive, thinned normal) framed source annulus, and the assigned donor has its legal receiving annulus. The missing geometric operation is the relative exterior meridian-tube/annulus connecting these frames, not the existence of two points or the existence of two disjoint individual rims. It must produce one globally compatible family of punctured bodies (including the self-hit case), preserve all Stage-2/sub3 conditions and supply both child cap families. The exact full separator restoration/global parallel clearance and positive-Stage-2 nonvacuity also remain open; no claim is made that the 39 endpoint, hB_core, V0CanonicalInv2V3 Round-1 handoff, or hP1A_v3 is inhabited unconditionally.
