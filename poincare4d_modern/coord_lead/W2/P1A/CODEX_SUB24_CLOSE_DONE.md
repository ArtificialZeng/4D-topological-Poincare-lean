# CODEX_SUB24_CLOSE — native guarded Step-D sweep and sequential Step-C corridor surgery (PARTIAL; universal frozen leaf OPEN)

**Latest verified snapshot:** 2026-12-08T06:23:43+08:00.

**Strict gate status: OPEN.** Neither `cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` nor `cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3` is proved. The ClosedLoc / joint selected leaf is also open. Current independent V15 baseline remains 22/24 cells, not 23/24. The Sub2.5 auto-chain is not triggered. Inv2, all frozen files, the V15 root, GPTLead*, R2B_09D3, and other lanes have not been edited. The retired full restoration interface was not used.

## 1. New compiled construction, modules 95–102

**Previously unused native engine found:** `v6attack_single_step_finWhitney_4d` (V6Attack_03D2D2) already accepts a closed guard `K_bB` and a closed hit set `K_MB`, and transports a continuous vertical-corridor criterion to smooth finite Whitney intersections. The original S24C_04B2 sweep passed both sets as empty. This lane now passes the *actual union of original B-cap cores* as the hit set (not a guessed finite set) and admits the exact closed torus guard.

- **95–98:** `cdx24_stepD_finWhitney_corridor_sweep` replays the full native countable Step-D sweep with a new persistent route field. The actual B-core union is closed by local finiteness; its intersections with each local compact control shell are covered by the same finite base-cap list used by the original transversality proof. Stage-0 Whitney surfaces are disjoint from that B-core union. Newly inserted discs carry guard-clear admissible guiding slopes at every real interior B hit; all original finite/self/cross-intersection, framing, no-triple and size conditions are preserved. The state stabilizes without replacing already constructed discs. **This is an executable family construction**, not an assumed Step-D selector. The only additional input is a continuous vertical-route condition on the already-cleared Step-C family.
- **99:** `cdx24_exists_E1_guarded_of_stepC_vertical` combines 98 with 93–94, preserving guard contacts and B-hit parameters through the native E.1 annulus pull-in. `cdx24_exact_sep_of_stepC_vertical` then uses 77 and 62 to deliver the exact `Extra05Round1SeparatedCapsV2` (including literal all-parameter `hCoreDisjPar`), not NoPar. This is a local theorem conditioned on actual Step-C routes, not a new Frontier version.
- **100:** `cdx24_select_stepC_reuse_raw_clear` selects an actual family by *reusing the original body-clear raw fill on every disc that already avoids the concrete strict-5/16-neck/retained-base/local-ball residual* (35); on the remaining discs it retains the supplied cleared family. Hence no guard-route proof is needed on the already-clear discs. `cdx24_select_stepC_vertical_of_residual_routes` establishes the precise remaining per-disc condition only on the bad raw discs. `cdx24_raw_vertical_mem_lens` treats even closed-lens boundary points.
- **101:** `cdx24_exact_sep_of_empty_raw_pairs` proves the genuine exact local output without a route premise when the raw pair index is empty. `cdx24_exact_sep_of_allLocal_raw` constructs the actual Step-B family from any legal Stage-0 input on the all-local-fill branch; its actual par-cap index forces the raw pair index empty, **including positive genus with local punctures**. `cdx24_exact_sep_of_basePar_core_disjoint` allows actual parallel tori too if the Stage-0 base and parallel cores are disjoint. Neither is a universal proof or an assertion that the positive-genus inputs of the other branch are realizable.
- **102:** `cdx24_patch_preserve_existing_corridors` generalizes the native `v0_parabLens_sq_cut_and_cap_vert_corridor` to **successive** finite square surgeries. The old map may meet the guard away from existing B-hit routes. Maintain those old routes; ensure no B hits strictly above a new square in its column; inside a new cap require the vertical clearance; for newly B-hitting caps require only the exterior continuation *below* that square to be guard-clear. The proof uses disjoint x-strips to separate successive patch geometry and gives continuous boundary-fixed output with the exact image containment. If a replacement cap has no B hits, the new continuation condition is vacuous. This is weaker than the original engine's requirement that every outside-square point be guard-clear.

## 2. Exact remaining geometric work (no new gate credit)

For the actual problematic raw discs, construct `SC : S24CStepCClearedFills ... ∅` with the following property (module 99), at *all* closed-lens parameters, since the raw map is only continuous:

```lean
∀ i p, p ∈ parabLens2D →
  SC.f_core i p ∈ (⋃ k : Qv.Q.S.κ, Set.range (sub24_baseCap0 oc (k,true)).disc.core) →
  ∀ τ ∈ Icc (0 : ℝ) 1,
    SC.f_core i (parabGuidingArcDiffeo (p 0) (p 1) 0
      (WithLp.toLp 2 ![(0 : ℝ),τ])) ∉ cdx24ExactClosedParGuardUnion Qv
```

This is automatic for the raw fills by their body-and-neck-slab avoidance, **before** clearing Stage 1. It is not automatic after the existing unguarded sweep. Module 100 eliminates the raw discs already clear of the actual residual. Module 102 gives a real way to propagate the condition under finite local replacements, even when prior replacements have already entered the guard. The native one-pass corridor engines (V0_03A, R2B_06B3, BdyV2_06B2) are relevant: after resmoothing and selecting distinct x-coordinates, fill core-hit meridian squares with B-hit-free annular traces, guard-clear outer caps and one clear downward corridor. However these upstream whole-stage drivers demand open Stage-1 thickening versus guard disjointness, which is unavailable globally here (Obstruction 19); do **not** claim their premises automatically hold. The actual Round-1 square/cap geometry for strict-neck and retained-base/local-ball contacts, keeping the above corridor condition, remains to be supplied. The native geometric repair and route selection are not interchangeable with merely assuming compact contact sets.

The joint `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` still needs a **single** legal sep with Ready/core-entry data. The exact-separation result under local assumptions is not that joint choice. No independently gated count increment, no arbitrary-sep handoff to Sub2.5.

## 3. Build and source evidence

Successful final dependency-closure build, using precisely the prescribed single-target limiter:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_102_SequentialCorridorPatch4D
```

- **exit 0**, `Build completed successfully (4347 jobs).`
- 102/102 Cdx24 modules have compiled artifacts; 271 total lane audit commands; 13 new audits below, every one exactly `[propext, Classical.choice, Quot.sound]`. No proof-admission warnings in the final successful build; no prohibited source tokens. Ordinary lints in 95/98 do not indicate admissions.
- All authored Lean files strictly under Cdx24_*; max 698 lines across the entire lane. No git commit/push/reset/clean or global lake build/clean/update. Only prescribed single-target builds.

| Compiled file (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_95_GuardedStepDState4D.lean` | 182 | `51aa57de914b636c21a0f37975bcef261ff61be253a8909a9bd0bd03928b0dcf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_96_GuardedStepDPreparation4D.lean` | 469 | `9c080a7a467195de1b29933870d179e98cdf71536cf4133b429c82cfc4d3d9ed` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_97_GuardedStepDInsert4D.lean` | 303 | `d807bd8cff3997f97eca438f223cebb707492cb0d61fae859aedd712332975ad` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_98_GuardedStepDCorridorSweep4D.lean` | 206 | `2608eceb7bca23bb4f6ce451f7d77ebffbe2e45c6655ae378ca4251d66971713` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_99_StepCGuardedCorridor4D.lean` | 77 | `01fd51f80d1f80ae2efe9eebb6cc672bd91363bf974d29bbadd7895918546b4b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_100_RawCorridorSelection4D.lean` | 121 | `58915f75e8aeacb25c610467c4c34eca95193d8ab102863de98ba86d7ff1a46c` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_101_EmptyRawPairBranch4D.lean` | 76 | `536fb5516e5ff655b2206e44af0c84d74acbb3a3091be384987bcf1d906c8392` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_102_SequentialCorridorPatch4D.lean` | 224 | `83414f6be265a0094bde9c86d9a3eb142a5782638c6b83421af3bf607344ebea` |

### Verbatim new axiom output (from successful final target 102)

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_95_GuardedStepDState4D.lean:179:0: 'Poincare4DModern.Core.cdx24_sd_s24c_tr_symm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_95_GuardedStepDState4D.lean:180:0: 'Poincare4DModern.Core.cdx24_sd_s24c_parabSheetF_arc_mem_th' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_95_GuardedStepDState4D.lean:181:0: 'Poincare4DModern.Core.cdx24_sd_s24c_parabSheetG_arc_mem_th' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_98_GuardedStepDCorridorSweep4D.lean:205:0: 'Poincare4DModern.Core.cdx24_stepD_finWhitney_corridor_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_99_StepCGuardedCorridor4D.lean:75:0: 'Poincare4DModern.Core.cdx24_exists_E1_guarded_of_stepC_vertical' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_99_StepCGuardedCorridor4D.lean:76:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_stepC_vertical' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_100_RawCorridorSelection4D.lean:118:0: 'Poincare4DModern.Core.cdx24_raw_vertical_mem_lens' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_100_RawCorridorSelection4D.lean:119:0: 'Poincare4DModern.Core.cdx24_select_stepC_reuse_raw_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_100_RawCorridorSelection4D.lean:120:0: 'Poincare4DModern.Core.cdx24_select_stepC_vertical_of_residual_routes' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_101_EmptyRawPairBranch4D.lean:73:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_empty_raw_pairs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_101_EmptyRawPairBranch4D.lean:74:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_allLocal_raw' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_101_EmptyRawPairBranch4D.lean:75:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_basePar_core_disjoint' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_102_SequentialCorridorPatch4D.lean:223:0: 'Poincare4DModern.Core.cdx24_patch_preserve_existing_corridors' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4347 jobs).
```

**Handoff (GPT29-SAMEBODY / GPT30-235 / GPT31-STEREO observed read-only):** native Step D, E.1, E.2, F now execute from a continuous Step-C corridor property; actual B-hit route responsibility remains this lane, while the other authors' body-preserving narrow-shell and local radial patch work can supply compatible geometric inputs. All compiled results here are local or special-branch results. Do not claim closure of the universal leaf or increment the official cell count.

---

# Historical snapshot (retained for provenance)

# CODEX_SUB24_CLOSE — actual guarded E.2 transition and E.1 family invariance (PARTIAL; frozen leaf OPEN)

**Latest verified snapshot:** 2026-12-08T05:59:45+08:00.

**Gate status:** OPEN. Neither literal `Sub24Piece1_StepCOracle` nor `V0Sub2_4_Round1CapSeparation_V3`, nor the selected ClosedLoc leaf, nor `CdxUltra25BClosedLocRestoreChoice CdxUltra25BNoPuncturesOrCoreEntryPred` is discharged. The actual V15 lead state records 22/24 gated cells, with only Sub2.4 and Sub2.5 remaining. No new gate credit and no Sub2.5 auto-chain. No use of the retired restoration premise and no new Frontier version.

## Executed geometric construction

- **81–83:** Native single-hit state transition replay using the previously compiled arc-local Fig.15.9 disc move. Modules 81 and 82 are bounded proof-script fragments; 83 elaborates the actual theorem `cdx24_e2p_push_step_at_reference_guard`. The native radius estimates, protected strip, pair/transversality classification, opposite-sign pairs, filling loops, all Sub24E2PState fields, unchanged-other-cap and old-support preservation are retained. ONLY the extra B-hit guard is new: use any admissible reference guiding arc that misses the exact closed guard. A hits use the empty extra guard. The last output contains the actual compact new B-push support disjoint from the literal full torus family. This is the missing local transition implementation identified in the prior snapshot, now fully compiled.
- **84:** `cdx24_guardedBhitStep_of_reference_clear`, `cdx24_guardedBhitStep_of_vertical_clear`, `cdx24_guardedBhitStep_of_shadow_clear` produce the actual transition interface of module 77. These are local results, not new conditional root theorems.
- **85–86:** `cdx24_guidingSlope_geometry` proves the ENTIRE strict endpoint interval |p0+c|<1 is lens-admissible, using convexity of the square (not just small slopes). `cdx24_exists_guarded_guiding_slope_of_reference` perturbs ANY clear reference slope off finitely many bad parameters by compactness. `cdx24_fig159_arc_of_reference_guard` gives the full original local arc certificate.
- **87–89:** `cdx24_actualWhitney_lowerBand_guardClear` gives an unconditional positive lower band on EVERY actual E.1 Whitney disc where ALL admissible slopes miss the exact closed guard. It does NOT assert every B hit lies in this band. `cdx24BlockedGuidingSlopes` is compact by `cdx24_blockedGuidingSlopes_compact`. `cdx24_exists_strictSlope_of_corner_clear` also allows either limiting corner route as a reference; a strict neighboring route follows. `cdx24_actualBhit_reference_iff_proper_shadow` proves the exact admissible-reference condition on actual E.1 data iff the compact slope shadow fails to cover the entire closed slope interval. `cdx24_guardedBhitStep_of_proper_slope_shadow` executes the full native transition under that precise geometric condition.
- **90:** `cdx24_baseCap0_framing_guardContact_wall` and `cdx24_cleanParCap_framing_guardContact_wall` prove that all contacts of either original or cleaned parallel cap framings with the EXACT CLOSED guard are in the native Stage4 boundary obstacle. Consequently `cdx24_e1_native_support_disj_guard` proves every support meeting the actual native E.1 support bounds (hCd_range and hCd_Ud in Sub24_05A) is guard-disjoint. `cdx24_e1_native_postcompose_guardContact_iff` proves such a pasted E.1 diffeomorphism preserves guard membership. The native proof also fixes every B-core point; guard contact status and B-hit identities therefore survive that specific annulus pull-in. This is a constructive localization of what E.1 can and cannot change, not a claim that Step-D choices have the necessary clear routes.

- **91–93:** Full native E.1 replay (original finite radius estimates, disjoint support paste, and all original family fields). `cdx24_pullIn_outerAnnulus_hits_guard_invariant` **unconditionally** selects an actual E.1 witness from any legal Step-D witness, preserving at EVERY Whitney parameter both exact closed guard membership and each B-cap hit equality (same p and v). This exports the actual existential family, rather than only the support calculation of 90. No extra guard hypothesis.
- **94:** `cdx24_exists_E1_guarded_transition_of_stepD_reference` takes a legal Step-D family and a guard-clear admissible slope at each original B-hit parameter; supplies an actual E.1 family and its full `Cdx24GuardedBhitStep`. The native `sub24_innerHits_to_s24c` conversion preserves W exactly. This uses both newly compiled engines and demonstrates that E.1 adds no new guard or B-hit burden to the Step-D choice.

## Exact open geometric input

Select an actual Step-D Whitney family so that for every interior B hit p, the compact slope shadow of its contact set fails to exhaust {c : |p0+c| ≤ 1}. Equivalently, obtain one admissible reference arc with actual guard clearance. The native Step E.2 transition and module 77 stabilization now execute from this condition, and module 62 gives the exact Step F fields. The abstract circle obstruction 76 still precludes obtaining this solely from compact interior contacts and hit/boundary clearance; it is not a realizable actual counterexample. Seek a selected Step-D repair, or a genuine body-preserving narrow-shell Step-C proof. The joint Ready/core-entry requirement of CdxUltra25B_39 remains separately unresolved and no arbitrary-sep handoff is claimed.

## Build evidence

All four prescribed single-target builds returned **exit 0**. The final target 94 covers all new proof-bearing declarations:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_89_ActualSlopeTransition4D
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_93_E1GuardInvariantFamily4D
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_94_StepDGuardedTransition4D
```

All 18 new theorem axiom audits from these targets have exactly the three standard dependencies. 94/94 Cdx24 modules have compiled artifacts; 258 total lane audit commands. No proof-admission warnings in the successful outputs. All Cdx24 sources remain <700 lines (max 698); prohibited source token matches: 0. Ordinary lint warnings (e.g. deprecated syntax) do not indicate admissions. Only Cdx24-prefixed Lean files and this report authored; no forbidden git/lake operation, frozen or other-lane edit.

| Compiled file (Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_81_GuardedLocalStepPreparation4D.lean` | 470 | `fca2d357ab30497bf733af93d891444c5caa55c17175842d27f9ae5ee28e7589` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_82_GuardedLocalStepPairing4D.lean` | 584 | `385e0487df183ac0e31bd60e08d901d161b69226c75312322b8ae77880b42ff7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_83_GuardedVerticalTransition4D.lean` | 391 | `30a34d16812d514bb3966c9a603b525ab1ab2298f2f30e64c04ac2042bd0579e` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_84_ActualShadowTransition4D.lean` | 80 | `f5d8a73b6ebf5b53c5b1366cd865d94a05391981a4a8611b664018a2f9922d1d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_85_FullSlopeGeometry4D.lean` | 169 | `9dd918f43324d8cb1a73657c5e79597961c6923579ec4c26cfe456b2adcb8e07` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_86_ReferenceArcCertificate4D.lean` | 69 | `6e1db69650671e02a184a96296422b858ad2c9e363e5e7a88d4684fb796b7442` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_87_LowerBandGuard4D.lean` | 70 | `694811b2f56067bc9206f24819e5fed3a41e7ad7288e64ef3c55a7c6904555dc` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_88_CompactSlopeShadow4D.lean` | 82 | `20814f6f7552f8c7aea8d700ed2904c69b500c0edaee69811f2796a715bd21b5` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_89_ActualSlopeTransition4D.lean` | 69 | `369c68d08f1d1541f1396c9ddb41f1fcb6c808157fb1e0ca10159004f96a9f8a` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D.lean` | 121 | `b9b96f8054a807b4a20f33fdecf17a526a55f1fea8ed8afa221ffedc0665c27c` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_91_E1GuardPreservingRadii4D.lean` | 412 | `ce51c2889a411a555023f16c110292bb3c68496b00a06607f8959ba15a49c067` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_92_E1GuardPreservingPaste4D.lean` | 500 | `8bd6f984325890cf37978f47d17353e136a85d69d372244c5a79414e1c1dba71` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_93_E1GuardInvariantFamily4D.lean` | 361 | `ab185fb1bd7531689159eb37145f0facdf292e98dda504cd4c57836960c15aad` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_94_StepDGuardedTransition4D.lean` | 53 | `ced51bcf5b143685bc1366ad4422591416afe7ad4bd3ab9bb169f565d242f4b4` |

### Verbatim new axiom output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_85_FullSlopeGeometry4D.lean:167:0: 'Poincare4DModern.Core.cdx24_guidingSlope_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_85_FullSlopeGeometry4D.lean:168:0: 'Poincare4DModern.Core.cdx24_exists_guarded_guiding_slope_of_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_86_ReferenceArcCertificate4D.lean:68:0: 'Poincare4DModern.Core.cdx24_fig159_arc_of_reference_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_87_LowerBandGuard4D.lean:69:0: 'Poincare4DModern.Core.cdx24_actualWhitney_lowerBand_guardClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_88_CompactSlopeShadow4D.lean:80:0: 'Poincare4DModern.Core.cdx24_blockedGuidingSlopes_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_88_CompactSlopeShadow4D.lean:81:0: 'Poincare4DModern.Core.cdx24_exists_strictSlope_of_corner_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_83_GuardedVerticalTransition4D.lean:389:0: 'Poincare4DModern.Core.cdx24_e2p_push_step_at_reference_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_84_ActualShadowTransition4D.lean:77:0: 'Poincare4DModern.Core.cdx24_guardedBhitStep_of_reference_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_84_ActualShadowTransition4D.lean:78:0: 'Poincare4DModern.Core.cdx24_guardedBhitStep_of_vertical_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_84_ActualShadowTransition4D.lean:79:0: 'Poincare4DModern.Core.cdx24_guardedBhitStep_of_shadow_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_89_ActualSlopeTransition4D.lean:67:0: 'Poincare4DModern.Core.cdx24_actualBhit_reference_iff_proper_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_89_ActualSlopeTransition4D.lean:68:0: 'Poincare4DModern.Core.cdx24_guardedBhitStep_of_proper_slope_shadow' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4334 jobs).
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D.lean:117:0: 'Poincare4DModern.Core.cdx24_baseCap0_framing_guardContact_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D.lean:118:0: 'Poincare4DModern.Core.cdx24_cleanParCap_framing_guardContact_wall' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D.lean:119:0: 'Poincare4DModern.Core.cdx24_e1_native_support_disj_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_90_E1GuardInvariant4D.lean:120:0: 'Poincare4DModern.Core.cdx24_e1_native_postcompose_guardContact_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4330 jobs).
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_93_E1GuardInvariantFamily4D.lean:360:0: 'Poincare4DModern.Core.cdx24_pullIn_outerAnnulus_hits_guard_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4333 jobs).
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_94_StepDGuardedTransition4D.lean:52:0: 'Poincare4DModern.Core.cdx24_exists_E1_guarded_transition_of_stepD_reference' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4339 jobs).
```

**Handoff (GPT29-SAMEBODY / GPT30-235 observed read-only):** actual Step-D selected route existence is the remaining geometric input for this lane. All code here compiles; no claim of joint choice or positive-genus same-body witness. Keep the V15 root and Inv2 unchanged.

---

# Historical snapshot (retained for provenance)

# CODEX_SUB24_CLOSE — guard-local Fig.15.9 and exact E.2 transitions (PARTIAL; frozen leaf OPEN)

**Latest snapshot:** 2026-12-08T05:31:05+08:00. Supersedes the earlier snapshots.

**Strict status:** Neither literal `Sub24Piece1_StepCOracle` nor `V0Sub2_4_Round1CapSeparation_V3` is discharged. `Cdx24RestoreSeparatedCaps` remains neither proved nor refuted. The latest SWARM_STATE baseline now records V15, independently recompiled, with **22/24** gated cells and both Sub2.4/Sub2.5 open. No increment is attributable to these results. Sub2.5 auto-chain is not triggered; no V16/frozen/root file was authored.

## Genuine new proof engine, modules 69–74

The full Whitney core need not miss the exact compact guard to carry out one paired Fig.15.9 move. The upstream filled-model setup actually uses the ambient clearance only along the selected guiding arc. The new `Cdx24Fig159Arc` asks for such an arc with the original strict lower-sheet endpoint, lens containment, local injectivity relative to the entire Whitney core, interior bottom-sheet clearance and ambient clearance. This replaces the global avoidance premise in the local construction, not the frozen statement.

- **69**, `cdx24_exists_guarded_guiding_slope`: if the vertical reference arc misses a closed contact set in parameter space, compactness yields an open interval of nearby clear slopes. The finite bad-slope argument chooses one avoiding an arbitrary finite bad set away from the hit. The result does not assume all lens points clear.
- **70**, `cdx24_exists_fig159_filled_setup_of_arc`: the exact original `S24CFig159FilledModelSetup` from the local arc certificate; adapts the existing proof of S24C_05A1. The chart/straightening, derivative, support and convex-fill constructions are unchanged.
- **71**, `cdx24_fig159_arc_of_vertical_guard`: for an extra closed ambient guard, a guard-clear vertical arc plus the native finite bad-point conditions gives the new arc certificate. All actual Whitney self-double points are added to the finite forbidden set. The extra guard can have infinitely many contacts off the arc.
- **72–74**: `cdx24_fig159_homotopy_fills_of_setup`, `cdx24_exists_fig159_lower_diffeo_with_fill_of_arc`, `cdx24_fig159_push_disc_with_fill_of_arc`: full ambient homotopy, both filling halves, smooth supported diffeomorphism, opposite nonzero sign pair, original support/framing/uniqueness fields, and exact framed disc wrapper. The new local engine is fully compiled, not a conjectural move. It still requires an arc certificate.

## Exact Step E.2 and root-facing bridges, modules 75–80

- **75**, `cdx24_verticalShadow_compact` and `cdx24_vertical_guiding_clear_iff`: the compact vertical shadow of a compact contact set is an exact test for whether the vertical route from a hit to the lower arc is clear.
- **76**, `cdx24_abstract_lens_margin_blocks_all_guiding_arcs`: explicit compact interior contact circle of radius 1/4 about the origin. The isolated hit at the origin is outside it, and it lies strictly inside the lens, yet every guiding slope crosses the circle. This rules out inferring arc existence from compact interior contact and hit/boundary clearance alone. **This is an abstract parameter-space obstruction, NOT a realizability proof for an actual E.1 contact set, and NOT a counterexample to Cdx24RestoreSeparatedCaps.**
- **77**, `cdx24_stepE2_of_guardedBhitStep`: full native countable stabilization for a supplied `Cdx24GuardedBhitStep`. Only the **actual compact push support** for each B hit must avoid `cdx24FullParUnion`; neither the complete Whitney tube nor its separate filling support is required to avoid it. The actual A-hit transition is unrestricted by the guard. All unchanged cap points inherit original clearance, and the final support invariant handles moved B-core points. The full original `Sub24StepE2Param` is returned.
- **78**, `cdx24_sub24_closedLoc_of_selectedGuardedBhitSteps` and `cdx24_hP1A_v3_of_selectedGuardedBhitSteps_sub25`: exact original separated caps from actual selected ClosedLoc input and the guarded-step premise; no global restoration premise.
- **79**, `cdx24_sub24_v3_of_actualGuardedBhitSteps : Cdx24ActualGuardedBhitSteps → V0Sub2_4_Round1CapSeparation_V3`: literal original universally quantified V3 leaf, including full `hCoreDisjPar` and every original field, with the stated conditional actual transition premise. Neither native quantifier nor Inv2 changed.
- **80**, `cdx24_guardedBhitStep_of_tubes`: the old selective whole-tube premise implies the new transition by ordinary native E.2, verifying its connection to the earlier sufficient route. `cdx24_actualHit_verticalGuard_of_shadow_clear` gives the actual E.1 compact-shadow and vertical-clearance criterion.

## Exact remaining gap and recommended next discriminating test

For actual E.1 data, choose the guarded hit transition (in particular establish a lower-arc route for each B hit, potentially after rechoosing the E.1 family). The arc-local move in 74 is now available for that geometric route, and the exact countable stabilization and Step F are available in 77–79. The old step proof in Sub24_05D1A must be replayed using 74 with a guard-clear chosen arc in its local support construction, preserving the native state conclusions; this replay itself is not yet done for crossing tubes. The difficult existence claim remains that a suitable guarded route and compatible E.1 choice always exist. The actual contact margins proved in 66–67 do not force this: 76 gives a formal abstract obstruction. Do not report the abstract circle as an actual counterexample or claim a new closed cell. No new conditional Frontier version is proposed.

## Reproducible verification

Final single-target replay:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_80_GuardedTransitionAudit4D
```

- Exit **0**; **80/80** Cdx24 modules have compiled artifacts; maximum source length **698**.
- **15 new theorem axiom audits**, **240** Cdx24 audit commands total; every new output exactly `[propext, Classical.choice, Quot.sound]`, ignoring line wrapping. No placeholder warnings, no prohibited token matches anywhere in Cdx24 source. The final replay reports 30 ordinary new-lane lint warnings (unused variables/simp arguments, deprecated spellings, unnecessary combinators), not proof-admission warnings.
- Only modules 69–80 and this authorized report written; all frozen, source-sync and other-lane files unchanged by this lane. Every compilation used the prescribed single-target slot wrapper; no prohibited Git/Lake operations.

| Source under Poincare4DModern/Core/ | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_69_GuardedGuidingSlope4D.lean` | 166 | `464885a2626649b0e6861563a439d791762f3b6721a7a9f1e90b18ff697994c0` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_70_GuardedFig159Setup4D.lean` | 695 | `631d88be64fe5cb58685715094d2fcc5af08815799c750d6db158d2b8ee831f9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_71_GuardedArcCertificate4D.lean` | 68 | `ab0656b66e50860af036e60558b2fea07c5ab6feb9237f5182d50f21c5bef5e9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_72_GuardedFig159Homotopy4D.lean` | 188 | `54abc1e3a0736e0bf73661b123c0e4a6103e77f3ee12f0784042aa26b987ef42` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_73_GuardedFig159Diffeo4D.lean` | 698 | `c8016ded8830d35c89a1d5bb22b8925ab485a86d2661c16ef5a130a9835c6ba3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_74_GuardedFig159Disc4D.lean` | 256 | `1cae9e6d56e3b6f5bfe7645fee0a09500d47c313d18636b8840572fefa50719e` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_75_VerticalGuardAudit4D.lean` | 67 | `ecc591ade6f7bbbdf3f650992b7745b5b2ab9b3a6f196985691ee2702a5fc936` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_76_ArcMarginObstruction4D.lean` | 50 | `47fad4e3698f59de6f6e41f4dba5a0943b81762f6e7f13c8e3c66c4dd778c63d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_77_GuardedE2Driver4D.lean` | 439 | `31d4a1780c403a9bc37507a0de37b93b089617ef4ac7f33be4593496af510836` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_78_GuardedStepRoot4D.lean` | 117 | `ae574fa8f69a79cca88508c4313a6ae220bc850eb201d877525b506abc541702` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_79_GuardedStepExactLeaf4D.lean` | 92 | `76c7d3dae4285e62161fbb3ecab62a66cbbbbe910b7d2c0777278b6c3e966d23` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_80_GuardedTransitionAudit4D.lean` | 69 | `b9c83423b60cc9fa52de7d98cf197c33168f922e61d2a0fa157e0cc28d2b6f5d` |

### Verbatim new axiom output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_69_GuardedGuidingSlope4D.lean:165:0: 'Poincare4DModern.Core.cdx24_exists_guarded_guiding_slope' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_70_GuardedFig159Setup4D.lean:694:0: 'Poincare4DModern.Core.cdx24_exists_fig159_filled_setup_of_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_71_GuardedArcCertificate4D.lean:67:0: 'Poincare4DModern.Core.cdx24_fig159_arc_of_vertical_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_72_GuardedFig159Homotopy4D.lean:187:0: 'Poincare4DModern.Core.cdx24_fig159_homotopy_fills_of_setup' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_73_GuardedFig159Diffeo4D.lean:697:0: 'Poincare4DModern.Core.cdx24_exists_fig159_lower_diffeo_with_fill_of_arc' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_74_GuardedFig159Disc4D.lean:255:0: 'Poincare4DModern.Core.cdx24_fig159_push_disc_with_fill_of_arc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_75_VerticalGuardAudit4D.lean:65:0: 'Poincare4DModern.Core.cdx24_verticalShadow_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_75_VerticalGuardAudit4D.lean:66:0: 'Poincare4DModern.Core.cdx24_vertical_guiding_clear_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_76_ArcMarginObstruction4D.lean:49:0: 'Poincare4DModern.Core.cdx24_abstract_lens_margin_blocks_all_guiding_arcs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_77_GuardedE2Driver4D.lean:438:0: 'Poincare4DModern.Core.cdx24_stepE2_of_guardedBhitStep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_78_GuardedStepRoot4D.lean:115:0: 'Poincare4DModern.Core.cdx24_sub24_closedLoc_of_selectedGuardedBhitSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_78_GuardedStepRoot4D.lean:116:0: 'Poincare4DModern.Core.cdx24_hP1A_v3_of_selectedGuardedBhitSteps_sub25' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_79_GuardedStepExactLeaf4D.lean:91:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_actualGuardedBhitSteps' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_80_GuardedTransitionAudit4D.lean:67:0: 'Poincare4DModern.Core.cdx24_guardedBhitStep_of_tubes' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_80_GuardedTransitionAudit4D.lean:68:0: 'Poincare4DModern.Core.cdx24_actualHit_verticalGuard_of_shadow_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4325 jobs).
PLACEHOLDER_WARNINGS 0
Cdx24_NEW_LINT_WARNINGS 30
```

---

# Historical snapshot (retained for provenance)

# CODEX_SUB24_CLOSE — selective B-hit support continuation (PARTIAL; frozen leaf OPEN)

**Latest snapshot:** 2026-12-08T05:12:04+08:00. Supersedes the earlier sections.

**Strict status:** Neither the literal `Sub24Piece1_StepCOracle` nor `V0Sub2_4_Round1CapSeparation_V3` is discharged. `Cdx24RestoreSeparatedCaps` remains neither proved nor refuted. Latest independently gated V13 baseline in SWARM_STATE is **22/24**, with only F3-Sub2 remaining; this lane adds no gate-count increment. The Sub2.5 auto-chain is not triggered.

## New proof progress (61–68)

- **61 — actual hit-indexed support.** `cdx24_stepE2_with_hitSupport` reuses the existing countable Step-E.2 stabilization and exports a witness E2 plus its actual support containment: the framing of each M1 alpha is in original M0 alpha framing or a Whitney tube corresponding to an original interior hit on that very alpha. This is information retained from the inductive state, not an extra premise.
- **62–63 — exact Step F with selective protection.** `cdx24_stepF_exact_of_MB_clear` accepts the actual E2 B-core clearance instead of global full-torus cover. `cdx24_oldB_framing_parContact_wall` proves every original B-framing/full-torus contact is on the already excluded cap boundary (all open framing is body/puncture clear). Hence `cdx24_exact_sep_of_Bhit_tube_clear` returns the literal original separated-cap bundle if only tubes for interior B-hit indices are guard-clear. `cdx24_exact_sep_of_no_Bhit` closes the no-B-interior-hit branch even when parallel punctures and A hits occur; it does **not** claim that branch exhausts all inputs.
- **64 — no extra normal-width burden.** `cdx24_exists_narrow_tube_clear` selects a narrower regular Whitney tube whenever its compact core is clear of a closed guard, maintaining the original core and collar identities. `cdx24_exact_sep_of_Bhit_core_clear` implements the narrowed selective guard on only the actual Whitney discs with B hits. Other discs need not avoid the guard.
- **65 — literal V3 endpoint.** `cdx24_sub24_v3_of_selectiveWhitneyProtection : Cdx24ActualSelectiveWhitneyProtection → V0Sub2_4_Round1CapSeparation_V3` uses the untouched universal native-clearance input and exact output. `cdx24_selectiveWhitneyProtection_of_leastGuard` verifies the earlier full least-guard proof would imply this new sufficient premise.
- **66–67 — unconditional anchor margins.** The exact closed guard is a subset of the original body-and-neck slab obstacle. Every final E.1 Whitney boundary and every original interior base-cap hit (in particular each B hit) avoid it. On every actual Whitney lens, its guard contact set is compact, is contained strictly in the interior, misses the finite set of actual B-hit parameters, and admits a single positive thickening still in that interior and disjoint from those parameters. These are genuine geometric consequences of the existing native data; they do not establish a connecting path.
- **68 — selected-handoff root route.** `cdx24_sub24_closedLoc_of_selectedBhitRepair : Cdx24SelectedBhitCoreRepair → V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` constructs C0, B and actual empty-guard D with the compiled two-wall/noPar engine; it then requires only a repair D' of the actual E.1 family relative to the same raw collars. `cdx24_hP1A_v3_of_selectedBhitRepair_sub25 : Cdx24SelectedBhitCoreRepair → V0Sub2_5_Stage2GropeResolution_V3 → hP1A_v3` uses the native selected ClosedLoc handoff and **no** separate global restore or universal normal-face-force premise. The first premise is still open.

## Precise remaining gap

For an actual E.1 Whitney family with mixed guard contacts, construct the B-hit core repairs or a support-localized Fig.15.9 move following a guard-clear path from each B-hit point to the lower attaching arc. The new compact-contact/anchor margins are not enough: a compact interior guard preimage can separate a hit point from the boundary, so a path construction needs additional actual geometry. The existing Fig.15.9 theorem requires avoidance of the lower lens except a finite bad set. Neither the existence of these paths in the actual data nor the necessary guarded relative repair is established. No assertion of a counterexample to the full unrestricted restore statement is made; no vacuity is used. In particular, the universal literal V3 input still cannot be replaced by the selected ClosedLoc input when claiming an exact leaf closure.

## Reproducible verification

Final single-target replay:
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D
```

- Exit **0**; compiled Cdx24 sources **68/68**; max source length **550**.
- **225** lane audits, **17** new; every audit exactly `[propext, Classical.choice, Quot.sound]`, ignoring line wrapping. Zero prohibited source token matches, zero placeholder build warnings, zero lane warnings. Any upstream unrelated replay lint is not a closure of the target.
- Only new modules 61–68 and this authorized report written; no frozen/other-lane/synced source/configuration changes or forbidden Git/Lake operations. Builds all run through the prescribed single-target slot wrapper.

| Source under Poincare4DModern/Core/ | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_61_HitSupportStabilization4D.lean` | 388 | `58875dc73b21d5392683460023be85cf667378c9eaa625d8061b32c949d97dcd` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_62_SelectiveExactStepF4D.lean` | 284 | `cbf9fbb02894584e6e2f6383b9dc0c606b04537c9ccb53e76e5321fe2262c896` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_63_SelectiveHitProtection4D.lean` | 102 | `c4e8970729b5cab8c75f3fb521563579786c09eb13689f083ed367a656c6c146` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_64_SelectiveCoreProtection4D.lean` | 103 | `e6ca087a920200468afe19b20f0258030dfb3b42bf065ea23a4a7822adb78ae9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_65_SelectiveExactLeaf4D.lean` | 108 | `884eb7a3ddc82598b70bc2a71125bc732bbed256b1b6b1fa546e20e9a985c8cf` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_66_SelectiveAnchorClearance4D.lean` | 82 | `86a744228608cffc10e277a0d681f33c17a17ec519e8a0321a50b469d9971788` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_67_SelectiveContactMargins4D.lean` | 92 | `be10b7c936f5b281a0d76b348f1fec03b3e621655073d171ff5fe126325dae7c` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D.lean` | 109 | `23cb3f5c44c13bdd46a0d75c3a7fe627505d9991ba96b79d97d71496d02331a3` |

### Verbatim new axiom output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_61_HitSupportStabilization4D.lean:387:0: 'Poincare4DModern.Core.cdx24_stepE2_with_hitSupport' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_62_SelectiveExactStepF4D.lean:283:0: 'Poincare4DModern.Core.cdx24_stepF_exact_of_MB_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_63_SelectiveHitProtection4D.lean:99:0: 'Poincare4DModern.Core.cdx24_oldB_framing_parContact_wall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_63_SelectiveHitProtection4D.lean:100:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_Bhit_tube_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_63_SelectiveHitProtection4D.lean:101:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_no_Bhit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_64_SelectiveCoreProtection4D.lean:101:0: 'Poincare4DModern.Core.cdx24_exists_narrow_tube_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_64_SelectiveCoreProtection4D.lean:102:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_Bhit_core_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_65_SelectiveExactLeaf4D.lean:106:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_selectiveWhitneyProtection' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_65_SelectiveExactLeaf4D.lean:107:0: 'Poincare4DModern.Core.cdx24_selectiveWhitneyProtection_of_leastGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_66_SelectiveAnchorClearance4D.lean:79:0: 'Poincare4DModern.Core.cdx24_exactGuard_sub_bodyAndNeckSlab' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_66_SelectiveAnchorClearance4D.lean:80:0: 'Poincare4DModern.Core.cdx24_innerWhitney_bdry_clear_exactGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_66_SelectiveAnchorClearance4D.lean:81:0: 'Poincare4DModern.Core.cdx24_innerWhitney_hit_clear_exactGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_67_SelectiveContactMargins4D.lean:89:0: 'Poincare4DModern.Core.cdx24_whitneyBHitParams_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_67_SelectiveContactMargins4D.lean:90:0: 'Poincare4DModern.Core.cdx24_whitneyGuardContacts_compact_interior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_67_SelectiveContactMargins4D.lean:91:0: 'Poincare4DModern.Core.cdx24_whitneyGuardContacts_positive_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D.lean:107:0: 'Poincare4DModern.Core.cdx24_sub24_closedLoc_of_selectedBhitRepair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_68_SelectedBhitRepairRoot4D.lean:108:0: 'Poincare4DModern.Core.cdx24_hP1A_v3_of_selectedBhitRepair_sub25' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4313 jobs).
```

---

# Historical snapshot (retained for provenance)

# CODEX_SUB24_CLOSE — exact minimal-guard continuation (PARTIAL; frozen leaf OPEN)

**Latest snapshot:** 2026-12-08T04:57:01+08:00. Supersedes earlier snapshots below.

**Strict status:** Sub2.4 is NOT CLOSED. Neither `cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` nor `cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3` is established. Nor is `Cdx24RestoreSeparatedCaps` proved or refuted. The latest Msg 27 externally gated baseline is 22/24, with Sub2.4 and Sub2.5 remaining; this lane does not increment that count. Sub2.5 auto-chain not triggered.

## New compiled progress (52–60)

1. **Exact model geometry (52–55).** `cdx24_fullParTor_eq_radial_image` proves the full parallel copy image is exactly the normal-strip radial image times two complete unit circles, independent of sign/angle pinching. `cdx24_modelExactClosedParGuard_eq_closure` identifies the minimal closed model guard explicitly as a compact parameter image with zero-offset/zero-width boundary values. `cdx24_modelFullParUnion_eq_exactClosed_pos` proves the positive radial part of that compactification is exactly the actual permitted full-torus union; zero-width positive offsets are already achieved by positive-width copies. `cdx24_positive_radial_band_sub_actual` proves the *entire* band `cliffRhoSq z ≤ cliffR0^2`, `0 < ‖fst z‖ - ‖snd z‖ ≤ sin(1/200)/32` is contained in the actual full-torus family. `cdx24_connected_body_clear_radial_dichotomy` is a genuine barrier theorem: a connected body-contained set avoiding actual full tori cannot span both radial sides. No claim of obstruction to unrestricted restoration.
2. **Exact least closed postguard (56).** `cdx24_fullTorProtected_iff_exactClosedGuard` characterizes literal full-torus protection of a closed Step-C obstacle. Define `cdx24LeastPostGuard S1 := closure (cdx24ExactClosedParGuardUnion Qv \ s24cStage1Obs Qv hLift S1 ∅)`. `cdx24_leastPostGuard_spec` proves it is closed, covered by the exact compactified family, protects every allowed full torus unconditionally, and is a subset of every closed protecting guard. `cdx24_leastPostGuard_obstacle_eq` identifies the whole obstacle as the old empty-guard obstacle union the exact compactified family. No further narrowing of a **closed** guard can improve this obstacle.
3. **Static postguard feasibility audit (57–59).** Imports current compiled Cdx24P2_13 (read-only). That lane's `Cdx24P2PostGuard` plus separate `Cdx24FullTorProtected` is equivalent, under native KindClear/NeckSplit516, to three exact disjointness tests on `cdx24LeastStaticPostGuard` (least guard enlarged by actual exterior, then closed). `cdx24_no_staticPostGuard_of_connected_crossing` proves a connected subset of the exact closed family, disjoint from the base obstacle and actual exterior, cannot cross from covered Stage-1 points to uncovered points under that static full-protecting guard API. `cdx24_no_staticFullGuard_allLocal` proves the static full-protecting guard does not exist on any all-local handoff with a corner label and native V3 clearance containing the punctured shell. This is conditional on that actual handoff, not a claim that every input admits such a handoff; the all-local leaf itself is already solved by the existing hit-free route. The result rules out uniform static disjointness as a solution to Step C; it is **not** a counterexample to `Cdx24RestoreSeparatedCaps`, whose output can rebuild caps.
4. **Literal exact leaf reduction (60).** `Cdx24ActualLeastGuardStepC` uses the original V3 input quantifiers and native clearance, and asks for actual C0/B/fills at the unique least closed guard. `cdx24_actualLeastGuardStepC_iff_protected` establishes an exact equivalence to the earlier existential protected-fill interface. `cdx24_sub24_v3_of_actualLeastGuardStepC : Cdx24ActualLeastGuardStepC → V0Sub2_4_Round1CapSeparation_V3` is compiled and returns the untouched literal frozen leaf, but its premise remains open. This seam avoids both separate closed-local-force and NoPar-restoration premises without silently dropping original validMB1 fields.

## Remaining decisive mathematical gap

Construct actual controlled relative fillings at the least guard (or a genuinely different output-side repair). The minimality theorem means choosing another closed all-parameter guard cannot simplify the full protected obstacle. The static disjoint guard interface is provably invalid uniformly on the specified all-local branch, so it must be bypassed on hit-free inputs and not assumed on arbitrary S1. On nontrivial-hit inputs the local/retained/neck clearing needs support adapted to the actual closed obstacle, or a proof that moved B-cap cores never enter the exact positive guard. The all-local obstruction does not settle feasibility on all nontrivial-hit inputs. The result does not establish universal existence of the required relative fillings, and does not prove a genuine obstruction to the full arbitrary-output restore proposition. Keep Inv2 frozen.

## Build and audit

Final single-target replay:
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_60_LeastGuardExactLeaf4D
```

- Exit **0**; compiled Cdx24 sources **60/60**; max source lines **550**.
- **208** lane audit outputs in the final replay, **37** new; all exactly `[propext, Classical.choice, Quot.sound]`. Zero prohibited source tokens, zero placeholder warnings, zero lane warnings in this replay. All authored files under authorized Cdx24 prefix and this report only; no frozen/other-lane/source/configuration edits or forbidden Git/Lake actions.

| New source (Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean` | 128 | `8c131cf7df521e519719c644c9c4cb65b5a83794b9da0e4505db4cd4809f60ed` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean` | 132 | `504e39f7f0f27d9656f4f92a8a6e2f35ae60949f25dc73c5632b6e98bc034064` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D.lean` | 104 | `bcabf02a81cd14836f5dd8f76ce13fadf0bb5bfe1158c01cf413f130e5393cac` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_55_RadialBarrier4D.lean` | 109 | `205cbdadc9f4df66694ee7a049ff72941f9fd6fd4b8dced2152e90c4e8bc7abb` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean` | 152 | `4bb4938077a03ce5482f403c54bf817923c454d0496b5141e8a1903b1993d975` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D.lean` | 120 | `a3ae90042efeccdfb62adbb08398bca64b3eab177a7b883869296219753157d5` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_58_StaticGuardConnectedObstruction4D.lean` | 103 | `bc35a64e4915db962649e9016448ed1a89ba415d6317719c0f8ae243a33b5d0b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_59_StaticGuardAllLocalObstruction4D.lean` | 152 | `38d2209d734fbf0d488d06aa17632cac13dd0b36a5bb975d77dcfc9c04c242eb` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_60_LeastGuardExactLeaf4D.lean` | 102 | `0b544790149cc1ff4c96f7ebcca69433cfa0fb176c62d59e5f090d72c556ac74` |

### Verbatim new axiom output

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean:123:0: 'Poincare4DModern.Core.cdx24_pinch_rotAnti' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean:124:0: 'Poincare4DModern.Core.cdx24_narrowPinch_surj_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean:125:0: 'Poincare4DModern.Core.cdx24_angularTransport_surj_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean:126:0: 'Poincare4DModern.Core.cdx24_fullParTor_radial_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_52_ExactRadialSlices4D.lean:127:0: 'Poincare4DModern.Core.cdx24_fullParTor_eq_radial_image' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:125:0: 'Poincare4DModern.Core.cdx24_radialDataDomain_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:126:0: 'Poincare4DModern.Core.cdx24_radialDataMap_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:127:0: 'Poincare4DModern.Core.cdx24_modelExactClosedParGuard_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:128:0: 'Poincare4DModern.Core.cdx24_modelFullParUnion_subset_exactClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:129:0: 'Poincare4DModern.Core.cdx24_radialDataMap_mem_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:130:0: 'Poincare4DModern.Core.cdx24_modelExactClosedParGuard_eq_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_53_MinimalClosedParGuard4D.lean:131:0: 'Poincare4DModern.Core.cdx24_modelExactClosedParGuard_sub_narrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D.lean:101:0: 'Poincare4DModern.Core.cdx24_radialDataMap_zeroWidth_mem_actual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D.lean:102:0: 'Poincare4DModern.Core.cdx24_modelFullParUnion_eq_exactClosed_pos' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_54_ExactPositiveGuard4D.lean:103:0: 'Poincare4DModern.Core.cdx24_fullParUnion_contains_horizontal_band' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_55_RadialBarrier4D.lean:106:0: 'Poincare4DModern.Core.cdx24_radialBarrierWidth_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_55_RadialBarrier4D.lean:107:0: 'Poincare4DModern.Core.cdx24_positive_radial_band_sub_actual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_55_RadialBarrier4D.lean:108:0: 'Poincare4DModern.Core.cdx24_connected_body_clear_radial_dichotomy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:144:0: 'Poincare4DModern.Core.cdx24_exactClosedParGuardUnion_sub_narrow' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:145:0: 'Poincare4DModern.Core.cdx24_fullParUnion_sub_exactClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:146:0: 'Poincare4DModern.Core.cdx24_exactClosedParGuardUnion_isClosed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:147:0: 'Poincare4DModern.Core.cdx24_exactClosedParGuardUnion_eq_closure' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:148:0: 'Poincare4DModern.Core.cdx24_fullTorProtected_iff_exactClosedGuard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:149:0: 'Poincare4DModern.Core.cdx24_stage1Obs_eq_empty_union' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:150:0: 'Poincare4DModern.Core.cdx24_leastPostGuard_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_56_MinimalPostGuard4D.lean:151:0: 'Poincare4DModern.Core.cdx24_leastPostGuard_obstacle_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D.lean:116:0: 'Poincare4DModern.Core.cdx24_parallelExteriorUnion_sub_fullPar' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D.lean:117:0: 'Poincare4DModern.Core.cdx24_leastStaticPostGuard_spec' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D.lean:118:0: 'Poincare4DModern.Core.cdx24_staticPostGuard_exists_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_57_PostGuardExistenceAudit4D.lean:119:0: 'Poincare4DModern.Core.cdx24_no_staticPostGuard_of_retained_contact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_58_StaticGuardConnectedObstruction4D.lean:100:0: 'Poincare4DModern.Core.cdx24_emptyObs_eq_base_residual_exterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_58_StaticGuardConnectedObstruction4D.lean:101:0: 'Poincare4DModern.Core.cdx24_staticPostGuard_disj_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_58_StaticGuardConnectedObstruction4D.lean:102:0: 'Poincare4DModern.Core.cdx24_no_staticPostGuard_of_connected_crossing' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_59_StaticGuardAllLocalObstruction4D.lean:150:0: 'Poincare4DModern.Core.cdx24_whitney_sub_emptyObs_of_allLocal' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_59_StaticGuardAllLocalObstruction4D.lean:151:0: 'Poincare4DModern.Core.cdx24_no_staticFullGuard_allLocal' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_60_LeastGuardExactLeaf4D.lean:100:0: 'Poincare4DModern.Core.cdx24_actualLeastGuardStepC_iff_protected' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_60_LeastGuardExactLeaf4D.lean:101:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_actualLeastGuardStepC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4305 jobs).
```

---

# Earlier snapshots (retained for provenance)

# CODEX_SUB24_CLOSE — smooth-trim continuation handoff (PARTIAL; frozen leaf OPEN)

**Latest snapshot:** 2026-12-08T04:37:29+08:00. Supersedes the earlier snapshots retained below.

## Strict closure status

**NOT CLOSED.** Neither `cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` nor `cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3` has been established. No frozen statement was changed. Do not increment the gated 21/24 count from this lane. The prerequisite for chaining into Sub2.5 was not satisfied.

## New progress, modules 41–51

- **41 — Quarter coverage.** `cdx24_core_mem_interior_obs_of_offParPunctures` covers strict retained cores, seams and local puncture interiors under the kept-base probe. The entire zero-defect shell reduces to strict parallel-puncture interiors; the outer collar cannot occur there. `cdx24_exists_trim_protecting_fullTor_of_offParPunctures` is a sufficient post-handoff guard criterion, not a proof of the off-parallel-puncture premise.
- **42–45 — Genuine smooth normal-face repair.** Instead of assuming contact-free original closed local balls, construct smaller balls containing every actual local torus and its entire seam. The model radial trim keeps the protected trace, excluding contacts at unit normal norm. The smooth version uses a compactly supported smooth cutoff positive away from the closed protected trace, then a uniformly small normal-only derivative perturbation of the identity. `cdx24_exists_smooth_normal_trim` is a regular bijection, fixes the zero section and protected trace, and avoids even a nonclosed set of boundary contacts. `cdx24_exists_smoothTrimmedLocalBall_chart` supplies an open injective regular smooth chart of the trimmed ball and preserves the original puncture center. It does **not** assert clearance of the original untrimmed ball.
- **46–48 — Complete first pass for actual trimmed local balls.** The family `Cdx24TrimmedLocalFamily` is compact per label and globally closed. Its union avoids every current parallel torus; its retained-base intersection is supported only at its own label and seam. The original generic local radial push-off is reused on the new charts. `cdx24_stepC_rawFamily_trimmedPass1_of_extra` clears every actual Step-B raw collar against one shared smoothly trimmed family with the literal 3/10 control bound, preserving any admissible predeclared guard included in the original extra obstacle. This needs no `V0Stage1ClosedLocalFillClear` or original double-normal-face force.
- **49–50 — Strict retained-base avoidance and exact empty-shell parallel step.** `cdx24_round1_strict_base_avoid_trimmed` proves the strict retained-interior test for a nonempty predeclared guard and trimmed balls. `cdx24_trimmed_sweep_obstacle_split` and `cdx24_parTorSweepStep_trimmed_empty` close the single accumulated parallel-torus step at the empty shell with native V3 clearance and the imported unconditional two-wall engine, no closed-local-face bundle. The new obstacle `cdx24Stage1ObsTrim` is smaller than (not identical to) the original obstacle.
- **51 — Incorporation of newly compiled upstream results.** Imported `S24C_06C4_ParShellObstructionAndPostGuard4D` and `Sub24_06A_NarrowShellAndAudit4D` read-only. The former proves an actual connectedness obstruction to the predeclared Whitney-clear full-torus guard route (and existence of an admissible bad S1 for every predeclared guard, under the stated assumptions). `cdx24_trimmed_predeclared_guard_obstruction` transfers this impossibility to the smaller trimmed obstacle. The latter supplies the uniform closed narrow shell containing every permitted full lifted torus. `cdx24_trimmed_narrowShell_eq_residual` proves **exact set equality**: the trimmed Stage-1 obstacle at that narrow shell equals the base obstacle at the narrow shell union the trimmed local balls, retained bases and strict chord-radius <5/16 necks, using native KindClear/NeckSplit516. `cdx24_narrowClosedShell_protects_trimmed` proves literal all-parameter coverage. This isolates a post-S1 narrow-shell residual engine; it does not clear that residual or establish the original target.

## Remaining mathematical work

1. Generalize the retained-base one-step pushdown (Sub24_05C1) and finite pass-2 driver so they consume the new smooth trimmed local balls/seams rather than the original full local union. The strict-interior geometric avoidance and the empty-shell parallel step are now checked.
2. Prove actual **post-S1 narrow-shell** residual clearing with the required control budget, preserving the chosen full-torus guard. The predeclared Whitney-clear guard contained in Z_extra cannot solve full-torus coverage in general: the compiled upstream obstruction is not merely an absence of a theorem.
3. Generalize the D/E/F actual-fill path to the smaller obstacle, while proving all literal original output fields and full-torus protection; alternatively prove actual full-shell fills with the original untrimmed local union. The frozen V3 output is not obtained by simply substituting the trimmed obstacle in the old SC/SD types.
4. The literal older Piece1 still requires the original specific UF and full-shell clearance of the **untrimmed** closed local balls. Smooth trim solves a different, genuinely useful geometric subproblem; it is not an unconditional instance of Piece1. No assertion that the frozen V3 leaf is false is made.

## Verification

Final required single-target replay:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D
```

- Exit **0**; **51/51** Cdx24 sources have build products; maximum source length 550 lines.
- **171/171** lane named audit outputs exactly `[propext, Classical.choice, Quot.sound]` after ignoring wrapping; **40** new named audits, plus 4 selected upstream audits reproduced below.
- Zero forbidden source token matches, zero placeholder build warnings, zero lane warnings. Only new modules 41–51 and this authorized report were written in this continuation. No frozen/other-lane/synced source/configuration edits and no forbidden Git/Lake operations.

| New source (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D.lean` | 146 | `fcade708a50db08b3360ac88c5d65bac251822c88c8d7265b00c74d92c33005b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean` | 149 | `588273d7446709e6f88f1889d0c8e3cb3405144072a311118c462c810cf4a97a` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D.lean` | 170 | `6711a2bfb2e12d02f896426fc31ce57e55d04a2678145ef237ebcbbf1d3bb731` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_44_SmoothNormalTrim4D.lean` | 145 | `870eb72a32d8dd15170f8b9d1d0445bbfe22d334bae5fa03df921f6959fda77d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_45_SmoothLocalBallChart4D.lean` | 169 | `c7371c49176514b549d0f7cee373941d57bf8802644052dc12bb2451b207787c` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean` | 164 | `531c357299f7da4560761b72305b6c5a3226d3c6782a36492de20802036f5e91` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_47_TrimmedPass1_4D.lean` | 249 | `0c3f1ebd401e4ce367036fbb7c2da9f771db130410eda89e05d0f2a291910230` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_48_TrimmedRawFamily4D.lean` | 78 | `9ebe14b903228699eb25fb16da4a0bf8e56363d4b5670dbf3c6751a68b66d5c0` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_49_TrimmedStrictBase4D.lean` | 121 | `bd9addbebc738a099bdfa4cc11336c6d72595932c3316a450960ae4747cafc52` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_50_TrimmedParTorEmpty4D.lean` | 250 | `9b2edb6eff44d385e7050097e6f14c680e5f53b08f58d99c6c2e0e298876c2ec` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D.lean` | 121 | `71aa49651e29296d532e1531767ff5f6384ec74c33de532f0153ddee81c3d83b` |

## Verbatim final replay output (new lane declarations and selected upstream results)

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D.lean:142:0: 'Poincare4DModern.Core.cdx24_localProduct_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D.lean:143:0: 'Poincare4DModern.Core.cdx24_core_mem_interior_obs_of_offParPunctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D.lean:144:0: 'Poincare4DModern.Core.cdx24_quarter_coverage_of_offParPunctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_41_QuarterCoverage4D.lean:145:0: 'Poincare4DModern.Core.cdx24_exists_trim_protecting_fullTor_of_offParPunctures' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:141:0: 'Poincare4DModern.Core.cdx24_normalCeiling_bounds' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:142:0: 'Poincare4DModern.Core.cdx24_normalCeiling_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:143:0: 'Poincare4DModern.Core.cdx24_normalCeiling_eq_one_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:144:0: 'Poincare4DModern.Core.cdx24_radialTrim_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:145:0: 'Poincare4DModern.Core.cdx24_radialTrim_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:146:0: 'Poincare4DModern.Core.cdx24_radialTrim_contains' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:147:0: 'Poincare4DModern.Core.cdx24_radialTrim_normalFace_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_42_RadialTrim4D.lean:148:0: 'Poincare4DModern.Core.cdx24_exists_radialTrim_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D.lean:166:0: 'Poincare4DModern.Core.cdx24_closedLocalBall_eq_prod_image' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D.lean:167:0: 'Poincare4DModern.Core.cdx24_ownTor_disj_localTrimBlockers' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D.lean:168:0: 'Poincare4DModern.Core.cdx24_localTrim_contact_normalBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_43_LocalTorusTrim4D.lean:169:0: 'Poincare4DModern.Core.cdx24_exists_trimmedLocalBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_44_SmoothNormalTrim4D.lean:144:0: 'Poincare4DModern.Core.cdx24_exists_smooth_normal_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_45_SmoothLocalBallChart4D.lean:167:0: 'Poincare4DModern.Core.cdx24_exists_smoothTrimmedLocalBall_prod' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_45_SmoothLocalBallChart4D.lean:168:0: 'Poincare4DModern.Core.cdx24_exists_smoothTrimmedLocalBall_chart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:154:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.atLabel_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:155:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.union_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:156:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.atLabel_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:157:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.union_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:158:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.atLabel_disj_foreign' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:159:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.union_disj_parallel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:160:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.union_inter_ret_sub' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:161:0: 'Poincare4DModern.Core.Cdx24TrimmedLocalFamily.torus_sub_union' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:162:0: 'Poincare4DModern.Core.cdx24_exists_trimmedLocalFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_46_TrimmedLocalFamily4D.lean:163:0: 'Poincare4DModern.Core.cdx24_clear_trimmedLocalBall_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_47_TrimmedPass1_4D.lean:248:0: 'Poincare4DModern.Core.cdx24_stepC_pass1_of_trimmedLocalFamily' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_48_TrimmedRawFamily4D.lean:77:0: 'Poincare4DModern.Core.cdx24_stepC_rawFamily_trimmedPass1_of_extra' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_49_TrimmedStrictBase4D.lean:119:0: 'Poincare4DModern.Core.cdx24_strictRetained_not_mem_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_49_TrimmedStrictBase4D.lean:120:0: 'Poincare4DModern.Core.cdx24_round1_strict_base_avoid_trimmed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_50_TrimmedParTorEmpty4D.lean:109:0: 'Poincare4DModern.Core.cdx24_stage1ObsTrim_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_50_TrimmedParTorEmpty4D.lean:110:0: 'Poincare4DModern.Core.cdx24_trimmed_sweep_obstacle_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_50_TrimmedParTorEmpty4D.lean:249:0: 'Poincare4DModern.Core.cdx24_parTorSweepStep_trimmed_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D.lean:117:0: 'Poincare4DModern.Core.cdx24_trimmedFullTorProtected_imp_original' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D.lean:118:0: 'Poincare4DModern.Core.cdx24_trimmed_predeclared_guard_obstruction' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D.lean:119:0: 'Poincare4DModern.Core.cdx24_narrowClosedShell_protects_trimmed' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_51_NarrowTrimmedResidual4D.lean:120:0: 'Poincare4DModern.Core.cdx24_trimmed_narrowShell_eq_residual' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D.lean:866:0: 'Poincare4DModern.Core.s24c_06c4_not_fullTorProtected_of_predeclared_punctured' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D.lean:867:0: 'Poincare4DModern.Core.s24c_06c4_exists_S1_not_fullTorProtected_of_predeclared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S24C_06C4_ParShellObstructionAndPostGuard4D.lean:870:0: 'Poincare4DModern.Core.s24c_06c4_whitneyBad_disj_open_parShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Sub24_06A_NarrowShellAndAudit4D.lean:481:0: 'Poincare4DModern.Core.sub24_fullTorProtected_narrowClosedShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4283 jobs).
CDX24_AXIOM_AUDITS 171
NEW_CDX24_AXIOM_AUDITS 40
PLACEHOLDER_BUILD_WARNINGS 0
CDX24_WARNINGS 0
```

---

# Historical previous continuation (retained for provenance)

# CODEX_SUB24_CLOSE — continuation handoff (PARTIAL; frozen leaf OPEN)

**Latest snapshot:** 2026-12-08T04:12:37+08:00. This supersedes the 03:45 handoff below.

## Closure status (strict)

- **NOT CLOSED:** neither `cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` nor `cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3` has been established.
- The literal V3 leaf and the original oracle are untouched. The independently compiled `cdx24_sub24_v3_closedLoc_noPar_uncond` has a different interface and cannot be counted as literal closure. No cell-count increment or independent Claude gate is claimed by this lane.
- The auto-chain into Sub2.5 was not triggered, because its explicit prerequisite was not established.

## New compiled results (modules 29–40)

1. **Actual nonempty-guard first pass, with no whole-Step-C oracle or closed-local-face premise.** Modules 29–30 factor the earlier induction over local balls to require only their smooth injective charts, pairwise disjointness, and disjointness from the base obstacle. The native V3 clearance with the predeclared kept-base and admissible punctured-shell probes supplies all of these hypotheses. `cdx24_stepC_rawFamily_pass1_of_extra` applies the result to every actual Step-B raw collar with the tight 3/10 control bound. It preserves any closed shell subset included in the predeclared extra obstacle; a nonempty punctured-shell guard is allowed. No retained-base or parallel-torus sweep is claimed by the first pass.
2. **Exact hit-free closure and a new direct route to the frozen leaf.** Modules 31–32 show that B.Idx is nonempty iff there is a true clean-parallel-cap/base-cap hit. In the no-hit case the full-shell Step C and original D/E/F packaging succeed, without any additional UF or closed-normal-face assumption. In particular `cdx24_sub24_v3_allLocalFill_uncond` returns the original separated-cap structure on the explicit all-local-fill restriction. The stronger general result remains open. `cdx24_sub24_v3_of_actualFullShellStepC` requires only existence of actual C0, B and full-shell SC data, not the stronger original universal single-step oracle.
3. **Both sides of every unresolved closed-local-face collision are now normal boundary points.** Modules 33–34 and 39 prove that strict retained and strict angular/normal torus points are interior to their actual bodies; radial seams with open normal coordinate have open neighborhoods in the retained-plus-torus union. The kept-base chart excludes a same-local-ball strict-radial normal face meeting its own seam, even at unit normal. Outer radial boundary contacts are ruled out by the fixed outer collar. All retained and parallel-torus contact tests, including seam cases, reduce to norm = 1 on the second normal coordinate. `cdx24_stage1LowAngleForce_iff_doubleFaceForce` gives the exact global equivalence with `Cdx24Stage1DoubleFaceForce`. This does not rule out tangential boundary-to-boundary contact for an arbitrary S1.
4. **Body-preserving clearing bypasses the full-shell restoration problem, and only the strict 5/16 neck remains on parallel tori.** Module 35 proves that, for a set X avoiding the body-and-neck/slab obstacle, native V3 neck split implies its full-shell Step-C clearance is equivalent to avoiding `cdx24BodyClearResidual S1`: closed local balls, retained bases, and the strict chord-radius <5/16 parallel neck region. The complementary parallel-torus sector is already in the body. This is exactly valid for every raw fill B.f_raw i by the literal Step-B field. `cdx24_stepC_fullShell_of_bodyClearResidual_repair` reuses the original discs when clear, requiring a new body-clear filling ONLY for actually obstructed raw collars. A body-preserving repair for all such obstructed collars is still missing.
5. **Exact parametric Step F: separate NoPar-output restoration no longer required if the guarded Step C has combined protection.** Modules 36–38 import the per-cap Whitney move read-only and reproduce the packaging proof with the original V0ValidCapBV2.hCoreDisjPar. Moved B-cap points already avoid s24cStage1Obs Qv hLift S1 K_par by the parametric E2 invariant; unchanged points retain original validity. Thus `cdx24_stepF_exact_of_fullTor_cover` and `cdx24_exact_sep_of_protected_stepC` return the exact original output whenever the existing Stage-1 obstacle together with K_par covers all allowed full parallel tori. K_par itself need not cover them. A post-S1 positive-defect trim with that coverage exists if every zero-defect shell point lies in the interior of the existing obstacle (`cdx24_exists_trim_protecting_fullTor`); that coverage hypothesis is not yet verified generally. The private hit q is unconditionally interior to the retained base (`cdx24_privateHit_interior_retained`), not a proof for the whole quarter.
6. **Full guarded assembly.** Module 40 connects the actual-sweep driver to arbitrary closed shell subsets included in the initial Z_extra, supplying all non-parallel single-step clauses from the closed-local-face bundle and the existing base-step lemma. If the protected shell subset has combined full-torus coverage and the remaining guarded parallel move is established, `cdx24_exact_sep_of_guardedParStep` directly returns the literal separated-cap structure.

## Shortest exact-leaf endpoint now available

```lean
Poincare4DModern.Core.cdx24_sub24_v3_of_actualProtectedStepC :
  Cdx24ActualProtectedStepC → V0Sub2_4_Round1CapSeparation_V3
```

This sufficient premise keeps the exact original V3 quantifier order for the predeclared obstacle and allows choosing a closed K_par **after** the actual S1/C0/B data. It requests the actual cleared filling family with combined full-torus protection; it does not require proving the old full-shell universal oracle or a global arbitrary-NoPar-output restoration theorem.

**Remaining mathematical obligations (not compilation errors):**
- Prove the actual guarded Step-C filling construction, including the double-normal-face contacts (or a sweep which tolerates them) and the parallel neck/torus push-down preserving a nonempty K_par.
- Establish combined full-torus coverage by a suitable K_par with compatible sweep clearance, OR directly produce body-preserving repairs for the actual obstructed raw collars in module 35. The predeclared punctured-shell guard alone does not cover the omitted full-torus puncture. The post-S1 margin cannot be substituted for a predeclared extra obstacle without checking disjointness.
- The literal older Piece1 also still asks for the specific classical-choice UF inclusion and full-shell local-ball clearance. The new constructions do not assert these.
- Do not count the hit-free special case, the closedLoc/NoPar result, or any conditional assembly as unconditional V3 closure.

## Verification

Final single-target replay (all Cdx24 modules imported by the dependency closure):

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D
```

- Exit code **0**, 40/40 matching Cdx24 build products; all files <700 lines.
- **131/131** Cdx24 dependency audits exactly `[propext, Classical.choice, Quot.sound]`; **39** new named audits.
- Zero forbidden source tokens, zero placeholder/admission build warnings, zero Cdx24 lint warnings. Only modules 29–40 and this allowed report were written in this continuation. No frozen files, source references, other lane sources or root configuration were edited. No forbidden Git/Lake operations were used.

| New file (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_29_NonemptyGuardPass1_4D.lean` | 282 | `584369dc914495b76e04f0ccff3a087b6b70ded73516f310d38406aab1b47209` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_30_RawFamilyGuardPass1_4D.lean` | 94 | `4ab1741a3a552bd39877f24cd6e65af1424de0fe74643c0ef1698152d031bb63` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_31_HitFreeExactLeaf4D.lean` | 78 | `80f72479c61bc8b0f8a7a7d495cac4947b46c4aa4556a42bbc932d7626e56380` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_32_ActualFillExactBridge4D.lean` | 154 | `fa595ba425344809b0170cdac9c79e17d42e31d5a4745a625ecc74ff578f557a` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean` | 220 | `466e60be66ce00ad47451594a3c653500601ebf8d505bcb6423370d4f8fbb4c1` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean` | 146 | `b2a00fcb7c71228d6b96d4b4c5b80c601baf189c9df465d0877501f34f121fa0` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean` | 164 | `80eadfdff18ea1b326122d84ca1ba91dbf557ffafd579eea5537c058ced7b424` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_36_ExactParamStepF4D.lean` | 288 | `84b7398777fb12fb5a82d616e7a71af5a56c7a7131e10a5fd77d1c9d663671e5` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_37_TrimmedExactAssembly4D.lean` | 139 | `81b682bd94684bb969ed87d0ff6b2a9f9732aab0e4f3cc4da2673991782626d9` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_38_ProtectedActualLeafBridge4D.lean` | 95 | `454f2ed743bd84f9857430301750cde4b72de02403d5c138e8bde56bcb3f0138` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_39_DoubleFaceExactBridge4D.lean` | 169 | `0a7735fff2db2d638862ea49a5e16d9149708c4e6c5f3a707bdeb0b0d22a0e7a` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D.lean` | 136 | `2e499df2cd8097101d51f93591e43c5d326596b7395811a58c06308f88bed5b7` |

## Verbatim final replay for new modules

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_29_NonemptyGuardPass1_4D.lean:281:0: 'Poincare4DModern.Core.cdx24_stepC_pass1_of_localData' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_30_RawFamilyGuardPass1_4D.lean:92:0: 'Poincare4DModern.Core.cdx24_stepC_rawFamily_pass1_of_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_30_RawFamilyGuardPass1_4D.lean:93:0: 'Poincare4DModern.Core.cdx24_exists_guard_for_rawFamily_pass1' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_31_HitFreeExactLeaf4D.lean:75:0: 'Poincare4DModern.Core.cdx24_rawIdx_nonempty_iff_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_31_HitFreeExactLeaf4D.lean:76:0: 'Poincare4DModern.Core.cdx24_stepC_fullShell_of_no_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_31_HitFreeExactLeaf4D.lean:77:0: 'Poincare4DModern.Core.cdx24_exact_separatedCaps_of_no_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_32_ActualFillExactBridge4D.lean:152:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_actualFullShellStepC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_32_ActualFillExactBridge4D.lean:153:0: 'Poincare4DModern.Core.cdx24_sub24_v3_allLocalFill_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:212:0: 'Poincare4DModern.Core.cdx24_modelTorusInt_isOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:213:0: 'Poincare4DModern.Core.cdx24_modelTorusInt_sub' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:214:0: 'Poincare4DModern.Core.cdx24_strictRetained_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:215:0: 'Poincare4DModern.Core.cdx24_privateHit_interior_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:216:0: 'Poincare4DModern.Core.cdx24_strictTorus_mem_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:217:0: 'Poincare4DModern.Core.cdx24_localBall_disj_strictTorusInterior' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:218:0: 'Poincare4DModern.Core.cdx24_localBall_contact_parallel_strictAngle_normalBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_33_DoubleNormalFace4D.lean:219:0: 'Poincare4DModern.Core.cdx24_localBall_contact_strictRetained_normalBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean:141:0: 'Poincare4DModern.Core.cdx24_seam_mem_interior_retTor' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean:142:0: 'Poincare4DModern.Core.cdx24_retained_outer_mem_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean:143:0: 'Poincare4DModern.Core.cdx24_localOpen_disj_retTor' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean:144:0: 'Poincare4DModern.Core.cdx24_normalFace_disj_ownSeam' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_34_SeamContactReduction4D.lean:145:0: 'Poincare4DModern.Core.cdx24_localFace_retContact_normalBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean:159:0: 'Poincare4DModern.Core.cdx24_lifted_fullTor_sub_bodyNeck' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean:160:0: 'Poincare4DModern.Core.cdx24_bodyClear_parContact_neck516' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean:161:0: 'Poincare4DModern.Core.cdx24_bodyClearResidual_sub_stage1Obs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean:162:0: 'Poincare4DModern.Core.cdx24_bodyClear_fullShell_iff_residual' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_35_BodyClearNeckReduction4D.lean:163:0: 'Poincare4DModern.Core.cdx24_stepC_fullShell_of_bodyClearResidual_repair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_36_ExactParamStepF4D.lean:287:0: 'Poincare4DModern.Core.cdx24_stepF_exact_of_fullTor_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_37_TrimmedExactAssembly4D.lean:135:0: 'Poincare4DModern.Core.cdx24_shell_covered_by_interior_and_trim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_37_TrimmedExactAssembly4D.lean:136:0: 'Poincare4DModern.Core.cdx24_fullTorProtected_of_shell_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_37_TrimmedExactAssembly4D.lean:137:0: 'Poincare4DModern.Core.cdx24_exists_trim_protecting_fullTor' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_37_TrimmedExactAssembly4D.lean:138:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_protected_stepC' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_38_ProtectedActualLeafBridge4D.lean:93:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_actualProtectedStepC' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_38_ProtectedActualLeafBridge4D.lean:94:0: 'Poincare4DModern.Core.cdx24_actualProtectedStepC_of_fullShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_39_DoubleFaceExactBridge4D.lean:165:0: 'Poincare4DModern.Core.cdx24_torus_seam_retained_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_39_DoubleFaceExactBridge4D.lean:166:0: 'Poincare4DModern.Core.cdx24_localFace_parContact_normalBoundary' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_39_DoubleFaceExactBridge4D.lean:167:0: 'Poincare4DModern.Core.cdx24_lowAngleFaceClear_iff_doubleFaceClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_39_DoubleFaceExactBridge4D.lean:168:0: 'Poincare4DModern.Core.cdx24_stage1LowAngleForce_iff_doubleFaceForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D.lean:134:0: 'Poincare4DModern.Core.cdx24_stepC_oracle_of_guardedParStep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_40_GuardedSweepExactAssembly4D.lean:135:0: 'Poincare4DModern.Core.cdx24_exact_sep_of_guardedParStep' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4266 jobs).
CDX24_AXIOM_AUDITS 131
CDX24_NEW_AXIOM_AUDITS 39
PLACEHOLDER_BUILD_WARNINGS 0
CDX24_WARNINGS 0
```

---

# Previous handoff (historical; superseded by the latest snapshot above)

# CODEX_SUB24_CLOSE — continuation handoff (PARTIAL; original frozen leaf OPEN)

**Latest snapshot:** 2026-12-08 03:45+08. This supersedes the prior 03:25+08 handoff below.

## Strict closure status

- **OPEN:** `Sub24Piece1_StepCOracle` and `V0Sub2_4_Round1CapSeparation_V3`. Neither requested unconditional theorem `cdx24_sub24Piece1_stepCOracle_uncond` nor `cdx24_sub24_v3_uncond` is present in this lane.
- The earlier unconditional `cdx24_sub24_v3_closedLoc_noPar_uncond` remains a verified result on its different interface; it is not the literal V3 leaf. No increment of the 21/24 count and no new Claude gate are asserted.
- The Sub2.5 auto-chain is not triggered because its explicit prerequisite did not compile. No Sub2.5 source was touched.

## New proved progress (modules 23–28)

1. **A truly predeclared admissible shell covering all punctured model parallel tori.** `cdx24_uniform_punctured_par_margin` proves one positive model-space quarter-defect margin independent of sign, positive offset alpha, positive normal scale rho and point in the model punctured torus under the original numeric bounds. This requires handling the degenerating pinch scale, not invoking compactness on an open parameter interval. Module 25 proves the narrow pinch is monotone at scale zero, and the puncture angle has no extra preimages there because it lies strictly outside the active pinch arc. Compactifying the angular scale in [0,1] gives the uniform positive angular margin. Module 26 transports that margin to the exact model formula. Consequently `cdx24_exists_admissible_punctured_shell` supplies a closed Whitney/collar-clear subset of the shell containing the lifted **punctured** parallel tori for ALL allowed offsets, with the correct pre-Stage-1 quantifier order. This does not contradict modules 15 and 18: the full tori include the removed puncture, and their centers meet Whitney cores.
2. **Native input clearance, not a selected handoff.** `cdx24_native_clear_punctured_shell` ensures every retained base and closed local-fill ball avoids this predeclared guard using only the original V3 clearance. `cdx24_stage1_exact_exterior_sub_puncturedShell` uses the literal exterior equality from V3 to place the actual high-angle parallel-torus chart in the guard. `cdx24_localFill_parContact_lowAngle` excludes ALL closed-local-fill/actual-parallel-torus contacts with angular square greater than (7/16)^2. The V3 neck split alone does not provide equality in its intermediate band; this result makes no such inference. Separately, `cdx24_foreign_shell_clear_of_probe` proves every retained base and every closed puncture ball is clear of every *foreign* corner shell.
3. **Exact localized input repair.** Module 28 proves `cdx24_normalFaceForce_iff_lowAngleForce : Cdx24Stage1NormalFaceForce ↔ Cdx24Stage1LowAngleFaceForce`. The kept-base probe removes other local-fill torus contacts, and the admissible punctured-shell guard removes the high-angle actual parallel exteriors. Only own/foreign retained-base normal-face contacts and parallel neck/transition contacts with angular square in [1/16,(7/16)^2] remain to be excluded. The global existential obstacle is assembled before the arbitrary Stage-1 handoff; no universal clearance is inferred from existence of one strengthened handoff.
4. **Uniform post-selection output margin for the entire B-cap family.** Module 23 shows every closed Whitney-clear set intersects the shell only in a positive-defect trim (per corner). Module 24 proves the full union of NoPar B-cap cores is closed by proper-radius/local-finiteness control and disjoint from every original Whitney core. Thus `cdx24_noPar_MB_shell_margin` provides a single margin for *all* B-cap cores at each corner. `cdx24_noPar_MB_exact_iff_trimmed` gives an equivalence for the original all-parameter validity field by intersecting the *actual* full tori with the trim. `cdx24_restore_sep_uniform_trim` packages the exact output if moved points avoid the selected trim; unchanged points retain the original clearance. The margin depends on the selected cap family: it cannot be moved before Stage-1/sweep construction without additional proof.
5. **Puncture-only output repair conditional on protecting the predeclared guard.** `cdx24_restore_sep_of_puncture_clear` packages literal `Extra05Round1SeparatedCapsV2` when moved B-cap points avoid the admissible punctured-shell guard AND the image of `swarmFullThickTorus4D \ modelPuncturedTorus4D` for all allowed parameters. This isolates the omitted puncture rather than claiming full protection from the punctured model.

## Shortest current exact-leaf bridge

```lean
Poincare4DModern.Core.cdx24_sub24_v3_of_lowAngleFaces_and_restore :
  Cdx24Stage1LowAngleFaceForce →
  Cdx24RestoreSeparatedCaps →
  V0Sub2_4_Round1CapSeparation_V3
```

Both premises remain genuine mathematical obligations:
- **Input:** exclude radial-interior normal-boundary contacts with retained bases and the low-angle neck/transition sector, or construct a sweep that tolerates those contacts. The predeclared punctured-shell guard has resolved the high-angle exterior but not these remaining contacts.
- **Output:** complete a Step-C clearing sweep preserving the admissible nonempty punctured-shell guard, then establish the omitted puncture clearance for moved B-cap points (or another exact-output repair). The compactness margin established AFTER selection is not a uniform predeclared margin for outputs of a sweep. The existing empty-shell driver does not prove this nonempty-guard sweep.
- **Literal Piece1:** additionally has the original actual chosen UF and full shell requirements documented in module 10. No refutation or unconditional proof of the whole frozen target is asserted.

## Verification

Final replay used the required single-target slot command:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D
```

- Exit code **0**, 28/28 matching Cdx24 build products. Every source is <700 lines.
- **92/92** Cdx24 printed dependency audits exactly `[propext, Classical.choice, Quot.sound]`; **35** new named audits. Zero forbidden source tokens, zero placeholder build warnings, zero Cdx24 lint warnings.
- Earlier modules 01–22 were not edited. Only six new Cdx24 files and this permitted handoff were written. No frozen target, Inv2, other lane, root configuration or synced sources were altered; no forbidden Git/Lake operations were performed.

| New file (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean` | 114 | `7f077f0a8155f6e168c0866aa60890380b383242abbd20139f56719ac259d9f3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D.lean` | 131 | `e8cdcd3d1ff5590301bca3714cf2e32a70c57d96b9a04056fbe6c62415a39f64` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean` | 187 | `bcd4f8875ee7a5a0ee3b5a4512c706f619bbc2b1810ba2d56f63a328b2c2bc9d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean` | 150 | `700af202384daf15f40c1e7a085fd2e78cec0f3f42d39d44dba2ad2e79862b20` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D.lean` | 132 | `64a5555f289c968f9ac8d1f0f42874f4c68b1d05aa386bb9245d6e5b982a0ab0` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean` | 162 | `978906187f084ea561b82645e8472d9cb110bd5528ccba870a88259446693087` |

## Verbatim replay output for modules 23–28

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean:109:0: 'Poincare4DModern.Core.cdx24QuarterDefect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean:110:0: 'Poincare4DModern.Core.cdx24QuarterDefect_eq_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean:111:0: 'Poincare4DModern.Core.cdx24_closed_whitney_clear_has_shell_margin' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean:112:0: 'Poincare4DModern.Core.cdx24_closed_whitney_clear_shell_inter_sub_trim' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_23_UniformShellMargin4D.lean:113:0: 'Poincare4DModern.Core.cdx24_foreign_shell_clear_of_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D.lean:127:0: 'Poincare4DModern.Core.cdx24_noPar_MB_coreUnion_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D.lean:128:0: 'Poincare4DModern.Core.cdx24_noPar_MB_shell_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D.lean:129:0: 'Poincare4DModern.Core.cdx24_noPar_MB_exact_iff_trimmed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_24_UniformCapRestore4D.lean:130:0: 'Poincare4DModern.Core.cdx24_restore_sep_uniform_trim' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:176:0: 'Poincare4DModern.Core.cdx24_narrowPinchAngle_monotone' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:177:0: 'Poincare4DModern.Core.cdx24_narrowPinch_active_snd_le' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:178:0: 'Poincare4DModern.Core.cdx24_puncture_base_outside_pinch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:179:0: 'Poincare4DModern.Core.cdx24_narrowPinch_preimage_puncture' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:180:0: 'Poincare4DModern.Core.cdx24AngularTransport_preimage_base' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:181:0: 'Poincare4DModern.Core.cdx24_uniform_angular_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:182:0: 'Poincare4DModern.Core.cdx24AngularTransport_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:183:0: 'Poincare4DModern.Core.cdx24AngularTransport_base' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:184:0: 'Poincare4DModern.Core.cdx24HalfDefect_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:185:0: 'Poincare4DModern.Core.cdx24HalfDefect_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_25_PuncturedAngularMargin4D.lean:186:0: 'Poincare4DModern.Core.cdx24HalfDefect_zero_of_unit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean:145:0: 'Poincare4DModern.Core.cdx24_parTorusMap_angular_formula' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean:146:0: 'Poincare4DModern.Core.cdx24_uniform_punctured_par_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean:147:0: 'Poincare4DModern.Core.cdx24_exists_admissible_punctured_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean:148:0: 'Poincare4DModern.Core.cdx24HalfDefect_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_26_PredeclaredPuncturedShell4D.lean:149:0: 'Poincare4DModern.Core.cdx24QuarterDefect_prod' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D.lean:128:0: 'Poincare4DModern.Core.cdx24_native_clear_punctured_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D.lean:129:0: 'Poincare4DModern.Core.cdx24_stage1_exact_exterior_sub_puncturedShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D.lean:130:0: 'Poincare4DModern.Core.cdx24_localFill_parContact_lowAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_27_ExteriorAndPunctureClear4D.lean:131:0: 'Poincare4DModern.Core.cdx24_restore_sep_of_puncture_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:156:0: 'Poincare4DModern.Core.cdx24_normalFace_sub_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:157:0: 'Poincare4DModern.Core.cdx24_localFill_torus_sub_closedBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:158:0: 'Poincare4DModern.Core.cdx24_lowAngleFaceClear_of_normalFaceClear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:159:0: 'Poincare4DModern.Core.cdx24_normalFaceClear_of_lowAngle' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:160:0: 'Poincare4DModern.Core.cdx24_normalFaceForce_iff_lowAngleForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_28_LowAngleNormalFaceBridge4D.lean:161:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_lowAngleFaces_and_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4253 jobs).
CDX24_AXIOM_AUDITS 92
CDX24_NEW_AXIOM_AUDITS 35
PLACEHOLDER_BUILD_WARNINGS 0
CDX24_WARNINGS 0
```

---

# Previous handoff (historical; superseded by the latest snapshot above)

# CODEX_SUB24_CLOSE — verified continuation handoff (PARTIAL; original frozen leaf OPEN)

**Latest snapshot:** 2026-12-08 03:25+08. This section supersedes the historical 03:03 snapshot below.

## Exact closure status

- **NOT CLOSED:** `Poincare4DModern.Core.cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` and `Poincare4DModern.Core.cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3` were not established. Do not increment the 21/24 count on the strength of this lane; no new independent Claude gate is asserted. The automatic Sub2.5 continuation is not triggered.
- **CLOSED with the explicitly different, strengthened-input/NoPar-output interface:** `Poincare4DModern.Core.cdx24_sub24_v3_closedLoc_noPar_uncond : V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`. It is *not* the frozen exact V3 leaf.
- **Major dependency discharged:** `Poincare4DModern.Core.cdx24_twoWallPreclear_uncond : Cdx24TwoWallPreclear`. Imported the newly compiled `S32C_08A1_Sub24TwoWallClear4D.s32c_sub24_clear_twoWalls_bAbB_free` directly, read-only. It has exactly the needed type. The previous three-premise conditional assembly now has only two sufficient repair premises.

## New verified mathematical results

1. **Closed-local-fill input gap narrowed exactly.** `Cdx24_14_NormalFaceReduction4D`, `Cdx24_16_BoundaryContact4D`, and `Cdx24_17_NormalFaceExactBridge4D` prove that the radial seam, even at the outer normal boundary, is in the retained base and disjoint from other same-index tori. The full closed puncture ball is the closure of the open one. Closed balls cannot meet the interior of an obstacle that the open balls avoid. Thus the only unresolved contacts are the strict radial interior's outer normal face, on the obstacle boundary. The native chart and pairwise-disjointness properties follow from the kept-base probe. The precise global equivalence is
   `cdx24_closedLocForce_iff_normalFaceForce : Cdx24Stage1ClosedLocForce ↔ Cdx24Stage1NormalFaceForce`.
   This is an equivalence of two repair specifications, not a proof of either. No inference from open disjointness to closed disjointness was made.
2. **Output radial guard narrowed.** `Cdx24_15_ExactParRadialGuard4D` proves all allowed full torus points lie in the model shell with radial difference
   `0 < ‖euc4FstCLM z‖ - ‖euc4SndCLM z‖ ≤ 1 / 5120`.
   `cdx24_restore_sep_of_moved_MB_off_narrowShell` restores the exact original separated-cap bundle if only MOVED B-cap points avoid this strictly positive narrow strip. Unchanged B-cap points retain their original `validB.hCoreDisjPar`. This is a sufficient pointwise guard, not established for the constructed caps.
3. **Actual obstruction to the naive full-shell predeclared protection.** `cdx24_fullParTorus_meets_own_whitney` proves that EACH permitted full parallel torus, at genuine positive parameters, meets its own original Whitney core. `cdx24_whitney_clear_Z_cannot_cover_fullParTorus` prohibits inclusion of that torus in a Whitney-clear obstacle. More strongly, `cdx24_closed_whitney_clear_Z_cannot_cover_parTorus_minus_whitney` (module 18) proves that deleting just the Whitney core does not repair closedness: the torus puncture center is a limit of its remainder. These are exact geometric obstructions, **not** refutations of the universal Piece1 or exact V3 leaf.
4. **Constructive alternative trimmed shell.** Module 19 defines the continuous quarter-plane defect `max 0 (-z 0) + |z 1| + max 0 (-z 2) + |z 3|`. For any strictly positive per-corner margin, `cdx24_parFarQuarter_admissible` proves the positive-margin shell trim is closed and disjoint from every Whitney core and collar. Native Stage-1 clearance then forces every closed local-fill ball and retained base to avoid that trim. Module 20 generalizes the original empty-shell `hLoc_disj_baseObs` and `hBase_step` proofs to *any* parallel-obstacle portion included in the predeclared `Z_extra` (the latter still has its stated radially-open-local-ball clearance premise). This is genuine progress for the nonempty admissible-trim route; it does not yet prove the parallel clearing step with the trim retained, nor protect the omitted near-quarter region.
5. **Fastest frozen top-level bypass available.** Module 22 exports
   `cdx24_sub24_v3_closedLoc_of_restore : Cdx24RestoreSeparatedCaps → V0Sub2_4_Round1CapSeparation_V3_ClosedLoc` and
   `cdx24_hP1A_v3_of_restore_and_sub25 : Cdx24RestoreSeparatedCaps → V0Sub2_5_Stage2GropeResolution_V3 → Poincare4DModern.Core.hP1A_v3`.
   The latter uses the unconditionally compiled *existential* stronger Stage-1 constructor in V0_03D_02B, so it bypasses the universal normal-face-force issue at the top-level endpoint without weakening Inv2 or the exact Sub2.5 type. It is conditional on exact output repair and the existing Sub2.5 leaf. This does not close the exact h24 leaf requested in this mission. No Sub2.5 files were altered.

## Remaining obligations for exact h24

```lean
Poincare4DModern.Core.cdx24_sub24_v3_of_normalFaces_and_restore
  : Cdx24Stage1NormalFaceForce →
    Cdx24RestoreSeparatedCaps →
    V0Sub2_4_Round1CapSeparation_V3
```

- Input: universal `Cdx24Stage1NormalFaceForce`. The stronger handoff existence theorem does not imply this. Need to exclude the actual boundary-to-boundary normal-face contacts by new geometric estimates, or redesign the actual sweep to tolerate them.
- Output: `Cdx24RestoreSeparatedCaps`, including `validMB1.hCoreDisjPar` for ALL allowed offsets. Module 15 gives a sufficient narrow radial guard; modules 18–20 show that choosing a single admissible closed obstacle containing every full torus, even minus the Whitney core, is impossible; positive-margin trim avoids this obstruction but leaves genuine near-quarter protection. A new relative clearing / cap repair construction is necessary. Do not treat the NoPar result as the original output.
- Literal Piece 1 still additionally requires the actual classically chosen `UF` and the full shell. The earlier scope audit remains applicable.

## Reproducible verification

Final single target (both lane branches, importing modules 01–22):
```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D
```

- Final replay **exit 0**; **22/22** Cdx24 sources have matching build products; all <700 lines.
- **57/57** named lane axiom audits exactly `[propext, Classical.choice, Quot.sound]` after ignoring line wrapping. **0** prohibited source tokens, **0** placeholder build warnings, **0** lane warnings; unrelated pre-existing upstream lint warnings do not constitute a lane closure.
- All original Cdx24_01..13 sources have identical SHA-256 to the historical snapshot. New modules 14..22 only; no frozen source/Inv2/other-lane edits, nor forbidden Git/Lake operations. All Lean builds ran via the required slot script with single targets.

| New file (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_14_NormalFaceReduction4D.lean` | 168 | `07f2b5860ac2d33fd4c6d6de712bcf15ac2a175a29dabd71c448ce4502d30c94` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D.lean` | 114 | `85c9bcedf5d0760dbc7fee6cba5ab28a192b725eca3f41e6fa228eab07e59869` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_16_BoundaryContact4D.lean` | 103 | `3cc5eb1cee74c7282e19c83e4a1813fa7e055b8f1e18d0de018d0972455ca25f` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D.lean` | 102 | `baa980fd17ea59b44867dd7b9d7b60fd4376f80e347be75682829a9063e8aaa6` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_18_ClosedParObstacleObstruction4D.lean` | 93 | `893e4f741f47a82e40302b1a5790b70ce6e2c98fa5f95054cfb522187341a693` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean` | 131 | `a8af1c2c15c49a8f35efa02f3c9f059f3cdfd47f68e2b7ca38b7bd8ebdcd71b3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_20_AdmissibleStepCBase4D.lean` | 114 | `5b2ef74ca267e4cc3beb1526e005aa178ffe7318e78533145793efe7e0afb323` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D.lean` | 32 | `7da5e427fd6eb3d962e77bb27300cc694ffbf3a0c62ae1195cfe0c9d77ee50f6` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D.lean` | 36 | `e011e80efb6054455efe0018b2b91d3e91f1c72cac8ad9215fc52be7c5d290ea` |

## Verbatim final replay output for modules 14–22 and reused two-wall theorem

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_14_NormalFaceReduction4D.lean:165:0: 'Poincare4DModern.Core.cdx24_local_seam_sub_retained' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_14_NormalFaceReduction4D.lean:166:0: 'Poincare4DModern.Core.cdx24_local_seam_disj_other_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_14_NormalFaceReduction4D.lean:167:0: 'Poincare4DModern.Core.cdx24_closedLocalFill_of_normalFace' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D.lean:110:0: 'Poincare4DModern.Core.cdx24_parTorus_subset_narrowShell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D.lean:111:0: 'Poincare4DModern.Core.cdx24_fullParTorus_meets_own_whitney' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D.lean:112:0: 'Poincare4DModern.Core.cdx24_whitney_clear_Z_cannot_cover_fullParTorus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_15_ExactParRadialGuard4D.lean:113:0: 'Poincare4DModern.Core.cdx24_restore_sep_of_moved_MB_off_narrowShell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_16_BoundaryContact4D.lean:100:0: 'Poincare4DModern.Core.cdx24_closure_localOpenBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_16_BoundaryContact4D.lean:101:0: 'Poincare4DModern.Core.cdx24_closedLocal_disj_interior_of_open_disj' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_16_BoundaryContact4D.lean:102:0: 'Poincare4DModern.Core.cdx24_localFill_disj_foreign_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D.lean:98:0: 'Poincare4DModern.Core.cdx24_normalFaceClear_of_closedLoc' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D.lean:99:0: 'Poincare4DModern.Core.cdx24_closedLoc_iff_normalFace_of_probe' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D.lean:100:0: 'Poincare4DModern.Core.cdx24_closedLocForce_iff_normalFaceForce' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_17_NormalFaceExactBridge4D.lean:101:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_wallPreclear_normalFaces_and_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_18_ClosedParObstacleObstruction4D.lean:92:0: 'Poincare4DModern.Core.cdx24_closed_whitney_clear_Z_cannot_cover_parTorus_minus_whitney' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:124:0: 'Poincare4DModern.Core.cdx24QuarterDefect_continuous' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:125:0: 'Poincare4DModern.Core.cdx24QuarterDefect_eq_zero_of_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:126:0: 'Poincare4DModern.Core.cdx24ModelParFarQuarter_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:127:0: 'Poincare4DModern.Core.cdx24_parFarQuarter_sub_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:128:0: 'Poincare4DModern.Core.cdx24_parFarQuarter_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:129:0: 'Poincare4DModern.Core.cdx24_localFill_disj_farQuarter_of_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_19_AdmissibleParShellTrim4D.lean:130:0: 'Poincare4DModern.Core.cdx24_retainedBase_disj_farQuarter_of_clear' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_20_AdmissibleStepCBase4D.lean:112:0: 'Poincare4DModern.Core.cdx24_hLoc_disj_baseObs_of_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_20_AdmissibleStepCBase4D.lean:113:0: 'Poincare4DModern.Core.cdx24_hBase_step_of_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D.lean:2654:0: 'Poincare4DModern.Core.s32c_sub24_resmooth_miss_1d_curve' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D.lean:2655:0: 'Poincare4DModern.Core.s32c_sub24_clear_twoWalls_bAbB_free' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D.lean:29:0: 'Poincare4DModern.Core.cdx24_twoWallPreclear_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D.lean:30:0: 'Poincare4DModern.Core.cdx24_sub24_v3_closedLoc_noPar_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_21_TwoWallClosedLocSeal4D.lean:31:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_normalFaces_and_restore' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D.lean:34:0: 'Poincare4DModern.Core.cdx24_sub24_v3_closedLoc_of_restore' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_22_SelectedHandoffExactOutput4D.lean:35:0: 'Poincare4DModern.Core.cdx24_hP1A_v3_of_restore_and_sub25' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4244 jobs).
CDX24_AXIOM_AUDITS 57
PLACEHOLDER_BUILD_WARNINGS 0
CDX24_WARNINGS 0
```

---

# Historical 03:03 snapshot (retained for provenance; see latest section above)

# CODEX_SUB24_CLOSE — verified handoff (PARTIAL; original leaf OPEN)

**Timestamp:** 2026-12-08T03:03:39+08:00

**Strict closure status:** NOT CLOSED. Neither requested unconditional theorem was established: `cdx24_sub24Piece1_stepCOracle_uncond : Sub24Piece1_StepCOracle` nor `cdx24_sub24_v3_uncond : V0Sub2_4_Round1CapSeparation_V3`. Do not increment the independently gated 21/24 count based on this handoff. The original Sub2.4 named hypothesis remains. The automatic Sub2.5 continuation is not triggered.

## 1. Verified progress

The new modular lane proves the geometric Round-1 torus push-down **after two wall bands are cleared**, then provides a full actual-sweep driver and Step E/F assembly for the ClosedLoc/NoPar variant. It also proves conditional bridges to the **literal frozen** V3 leaf, explicitly retaining all missing premises. The original target types and Inv2 were not altered.

- `cdx24_stage1_torus_static_noWalls`: global closed non-wall static obstacle, disjoint from EVERY Stage-1 torus, including its neck; both cap-boundary walls isolated.
- `cdx24_round1_str_torus_cap_path`: Round-1 contraction sphere path-to-seam meridian caps, with no Stage-2 witness required; `cdx24_round1_strict_base_avoid_noOwn` provides its strict-base clearance even with already processed tori.
- `cdx24_round1_torus_finish_after_walls`: completes re-smoothing, two-wall guarded transverse trimming and meridian push-down inside the exact 2/5 budget.
- `cdx24_exact_sweep_obstacle_split`: exact closed decomposition of the actual accumulated obstacle at K_par = ∅ (not merely a set difference by cap walls).
- `Cdx24StepCOracleSweep` and `Cdx24ParTorSweepStepEmpty`: separate local oracle specifications. The only changed guard is the *new* oracle's K_ext subset of the actual s24cStage1Obs Qv hLift S1 K_par. The original oracle has not been edited. The actual finite sweep meets this guard, and modules 07–08 compile the whole driver through inner hits.
- `cdx24_closedLoc_noPar_of_wallPreclear : Cdx24TwoWallPreclear → V0Sub2_4_Round1CapSeparation_V3_ClosedLoc_NoPar`: complete conditional end-to-end assembly using compiled Sub24_05D2.
- `cdx24_sub24_v3_of_wallPreclear_and_repairs : Cdx24TwoWallPreclear → Cdx24Stage1ClosedLocForce → Cdx24RestoreSeparatedCaps → V0Sub2_4_Round1CapSeparation_V3`: exact original conclusion, with three explicit **sufficient** (not discharged) premises.
- `cdx24_restore_sep_of_moved_MB_off_shell` / `cdx24_restore_sep_of_moved_MB_off_carrier`: exact original separated-caps output if only the newly moved B-cap core points satisfy the stated protection. Unchanged points inherit the original cap clearance. This localizes the final output-side repair; it does not establish protection.

## 2. Remaining proof gaps (do not confuse conditional assembly with closure)

1. **Two-wall preclear:** The precise `Cdx24TwoWallPreclear` statement mirrors `s24c_parTorus_clear_bothWalls_capBdy_free`. Once that theorem is compiled, it can be connected directly to module 11. At the final snapshot the following upstream module build artifacts were observed (read-only):
   - `BKKPR15_16Stage4_SwarmP1AF3_S24C_06A2A_CornerClearCapBdyFree4D`: not present
   - `BKKPR15_16Stage4_SwarmP1AF3_S24C_06A2B_TwoWallStripClear4D`: not present
   - `BKKPR15_16Stage4_SwarmP1AF3_S24C_06B2_ParTorusStepCEmpty4D`: not present
   - `BKKPR15_16Stage4_SwarmP1AF3_S32C_08A1_Sub24TwoWallClear4D`: not present
2. **Original V3 input quantifier:** `V0Sub2_4_Round1CapSeparation_V3` accepts *every* S1 with V0Stage1ClearV3, not just a specially constructed handoff with V0Stage1ClosedLocalFillClear. The unconditional existence of one strengthened S1 from V0_03D_02B is not the needed implication. R2B_07A plus module 10 supplies an extra closed admissible probe and the chart/pairwise clauses; the radially-open-vs-retained, closed-vs-foreign-Stage1, and closed-vs-own-parallel-torus clauses have not been forced for arbitrary S1. The missing sufficient interface is `Cdx24Stage1ClosedLocForce`.
3. **Literal output:** Sub24_05D2 produces the NoPar bundle when K_par = ∅. The frozen `Extra05Round1SeparatedCapsV2` still requires `validMB1.hCoreDisjPar` for **all** allowed parallel-torus parameters, not just actual S1.tori. It cannot be inferred solely from NoPar or from clearing the actual Stage-1 tori. The new moved-point restoration lemmas isolate a concrete sufficient guard, but this must be proved for the constructed caps (or another genuine repair must be provided). This is the missing `Cdx24RestoreSeparatedCaps` interface.

### Original Piece 1 hazard

The exact old oracle requires hLoc_sub into the chosen UF, and hLoc_disj_baseObs for the **full** shell. R2B_07A demonstrates an alternative admissible chartOK witness omitting the puncture center; that audit is not a global refutation of the actual classical-choice UF. Module 10 proves the conditional necessary condition `cdx24_piece1_forces_localFill_center_off_shell`: for actual inputs, a local-fill center in its lifted shell contradicts literal Piece 1. Existence of such an input is not claimed. Consequently neither the no-UF construction nor the K_par = ∅ route alone proves the old oracle.

## 3. Build and source evidence

Final single-target command (all imported Cdx24 modules checked in dependency closure):

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D
```

- exit code: **0**
- Cdx24 compiled modules: **13/13**; every source below 700 lines.
- named theorem axiom audits: **28/28**, all exactly the three permitted standard dependencies.
- prohibited source token matches: **0**; placeholder/admission build warnings: **0**; current lane warnings in final replay: **0**.
- No commit/push/reset/clean/update/global build; no frozen source edit. All authored Lean files are within Cdx24 prefix. (Ordinary Lake-generated build products are not source edits.)

| File (under Poincare4DModern/Core/) | Lines | SHA-256 |
|---|---:|---|
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D.lean` | 119 | `0cb683fa5b7c1de001d0e01379479f77b1a5a22631a8eb7212e537350a60e86b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D.lean` | 184 | `01682946e3737b2ed4abec919d9f31d45fd59666de5c2f15d171ef752b4fc9a2` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_03_Round1TorusPathCaps4D.lean` | 231 | `98684bcfb215eece40f187b0e590e29372c22fc1b464d37be8fdc13c9e99cc58` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_04_Round1StrictBaseAvoid4D.lean` | 123 | `44c4d1a33e69ff04de4bc53879cbbb8da4c7d81ad8f3c5aa532378e86fa2448d` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_05_FinishTwoWallPushdown4D.lean` | 550 | `5344669c9680051f1e828bc1f3778f57e19f5b5df6607467394d2159aecd1ae7` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_06_ExactSweepSplit4D.lean` | 93 | `f8e907f26823ca9a590fed6c2f420504b0567ebe7b3312eba1a25d16ec30c1ed` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_07_SweepOraclePass1_4D.lean` | 373 | `0b11927b648363f81f2f37f6961a35c931e04bfd17c58266216d15e5c6ea9618` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean` | 526 | `ad9b09ad657a89fdb4252e90fb0e5d31af23abf6e78bf5d60000290e6ef3f6e3` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_09_ClosedLocNoParAssembly4D.lean` | 91 | `5612c6c8c3c03b59d1a90c571ff3a2276ccb2854b3dbe88e232082b3a454cefb` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_10_FrozenInterfaceAudit4D.lean` | 72 | `7d190a35ea50f364e90824997287dafab3bce8511b03ab7ecdd0dfe824196d7b` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D.lean` | 174 | `20b642ae2ceea10c3030d9ba6fad1102afd484fcd9c29c750b237f9c902dfacc` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_12_ExactV3Bridge4D.lean` | 76 | `5f704de8fe2e6a1ce98df09fd2151eff83b21675d3e04933281234ecf51a1580` |
| `BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D.lean` | 71 | `8db6f5cfd3c0ff3e249b18656356ff204b9269939ad1af5bbe805fce10dea797` |

## 4. Verbatim axiom output (from successful final Lake build)

```text
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D.lean:114:0: 'Poincare4DModern.Core.cdx24_liftParTorus_disj_crescentUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D.lean:115:0: 'Poincare4DModern.Core.cdx24_stage1_torus_disj_crescentUnion' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D.lean:116:0: 'Poincare4DModern.Core.cdx24_baseObs_empty_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_01_StaticObstacleSplit4D.lean:117:0: 'Poincare4DModern.Core.cdx24_stage1_torus_static_noWalls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D.lean:179:0: 'Poincare4DModern.Core.cdx24_torus_strictQ_disj_retainedBase' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D.lean:180:0: 'Poincare4DModern.Core.cdx24_torus_seam_in_retainedBase' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D.lean:181:0: 'Poincare4DModern.Core.cdx24_accumulated_obstacle_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_02_SeamAndSweepObstacle4D.lean:182:0: 'Poincare4DModern.Core.cdx24_parallelTorus_disj_sweep_other' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_03_Round1TorusPathCaps4D.lean:230:0: 'Poincare4DModern.Core.cdx24_round1_str_torus_cap_path' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_04_Round1StrictBaseAvoid4D.lean:122:0: 'Poincare4DModern.Core.cdx24_round1_strict_base_avoid_noOwn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_05_FinishTwoWallPushdown4D.lean:549:0: 'Poincare4DModern.Core.cdx24_round1_torus_finish_after_walls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_06_ExactSweepSplit4D.lean:92:0: 'Poincare4DModern.Core.cdx24_exact_sweep_obstacle_split' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_07_SweepOraclePass1_4D.lean:372:0: 'Poincare4DModern.Core.cdx24_stepC_pass1_clear_localFill_sweep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean:521:0: 'Poincare4DModern.Core.cdx24_stepC_pass2_clear_stage1_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean:522:0: 'Poincare4DModern.Core.cdx24_stepC_clear_all_sweep' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean:523:0: 'Poincare4DModern.Core.cdx24_stepC_oracle_empty_of_parTorSweepStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean:524:0: 'Poincare4DModern.Core.cdx24_stepC_clear_all_empty_of_parTorSweepStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_08_SweepPass2AndInnerHits4D.lean:525:0: 'Poincare4DModern.Core.cdx24_stepE1_innerHits_empty_of_parTorSweepStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_09_ClosedLocNoParAssembly4D.lean:90:0: 'Poincare4DModern.Core.cdx24_v3_closedLoc_noPar_of_parTorSweepStep' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_10_FrozenInterfaceAudit4D.lean:69:0: 'Poincare4DModern.Core.cdx24_piece1_forces_localFill_center_off_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_10_FrozenInterfaceAudit4D.lean:70:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_original_piece1' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_10_FrozenInterfaceAudit4D.lean:71:0: 'Poincare4DModern.Core.cdx24_exists_ang_and_kept_probe' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D.lean:172:0: 'Poincare4DModern.Core.cdx24_parTorSweepStep_of_wallPreclear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_11_ParTorSweepAssembly4D.lean:173:0: 'Poincare4DModern.Core.cdx24_closedLoc_noPar_of_wallPreclear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_12_ExactV3Bridge4D.lean:74:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_noPar_and_repairs' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_12_ExactV3Bridge4D.lean:75:0: 'Poincare4DModern.Core.cdx24_sub24_v3_of_wallPreclear_and_repairs' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D.lean:69:0: 'Poincare4DModern.Core.cdx24_restore_sep_of_moved_MB_off_shell' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx24_13_MovedCapProtection4D.lean:70:0: 'Poincare4DModern.Core.cdx24_restore_sep_of_moved_MB_off_carrier' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

## 5. Handoff

Other lane's S24C_06B2 source was observed to import Cdx24 modules 01–04. Module 11 is a compact alternative assembly using modules 05–06 and exactly the actual-sweep guard; modules 07–09 connect that guard to E/F. This report establishes no Claude gate pass or unconditional frozen leaf. Continue genuine proof of the remaining input/output repairs; do not weaken Inv2 or count NoPar as the exact V3 leaf.

ATOMIC_CLOSED (superseded by verified Sub24Prot_03B_CloseHP1A_4D / ChildALead_03_CloseV15Slot3_4D)
