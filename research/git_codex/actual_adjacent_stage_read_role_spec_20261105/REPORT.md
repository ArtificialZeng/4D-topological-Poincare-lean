# Adjacent original stage-pair read and role consumer

Read-only consumer specification complete. Goal ACTIVE; full original theorem UNPROVED. This task wrote only its REPORT.md/SPEC.json, with no Lean edits, compile, Git, model, network or environment/shared changes. All new targets below are uncompiled designs.

The executable next result is a genuine read on the WHOLE transported lower3 and the actual source3 LES class evaluation. Then couple two complete original stage witnesses with eta2=eta3=(c3-c2)/8 to supply the real band, SAME B and true deep native3 identity internally. The native count role/normal-orientation comparison and a full relative C2 matrix remain separate frontiers.

## First bounded raw: true transported lower read

```lean
-- UNCOMPILED FIRST RAW, same P/U/manifold/T2 context as actual_native_three_boundary.
∀ (F : JointFamily U g f₀ f₁ u v N) (c₃ rho₃ : ℝ)
  (A₃ : JointRoundings F c₃ rho₃)
  (a₃ : A₃.cut.adjunction ≃ₜ upperCarrier F A₃)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (hdeep : ∀x : A₃.cut.lowerSet, g x.val≤c₃-A₃.b →
       (a₃ (A₃.cut.lowerCopy x)).val=x.val)
  (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃)
  (hk₃ : F.interior.k p₃.val=3)
  (lo hi : ℝ) (Rband : RegularBand U g lo hi)
  (hOld₃ : g p₃.val.val-handleHeight (indexThreeChart (F.interior.D p₃.val) hk₃)∈Icc lo hi)
  (B : SmoothTransportFamily U g hg lo hi Rband)
  (t : ℝ) (ht : t∈Icc lo hi) (htDeep : t≤c₃-A₃.b)
  (Q : C(A₃.cut.lowerSet,OnePoint OpenCore)),
    lowerNativeThreeReadProperty F A₃ a₃ hg p₃ hk₃ Rband hOld₃ B t ht Q
-- No class value, homotopy, basis, desired read, global gap or role symmetry is input.
-- hdeep is an honest old constructor equation; the original consumer supplies it internally.
```

```text
T₃ := A₃.cut
Y₃ := upperCarrier F A₃
L₃ := ActualOriginalThreeCoreConnecting.transportedCutLower F T₃ a₃
beta₃ := c₃-T₃.δ
J₃ : T₃.lowerSet ≃ₜ ActualOriginalCommonDeepPair.literalLowerCut F A₃
  is the literal nested-subtype reordering, with unchanged physical point;
  use A₃.cut_eq to identify c₃-T₃.δ with c₃-A₃.b/4.
H₃ := J₃.trans
  (ActualOriginalCommonDeepPair.actualLowerTransport F A₃ a₃ hg.continuous)
  : T₃.lowerSet ≃ₜ L₃
Rtilde₃ := Q.comp H₃.symm.toContinuousMap : C(L₃,OnePoint OpenCore)

Outputs retain all of:
(∀x,(H₃ x).val=a₃(T₃.lowerCopy x))
(∀x,g x.val≤c₃-A₃.b → (H₃ x).val.val=x.val)
(∀y : L₃,g y.val.val≤c₃-A₃.b → (H₃.symm y).val=y.val.val)
(∀x,Rtilde₃(H₃ x)=Q x)

K₃ : C(CoreDisk,Y₃), hK₃ : MapsTo K₃ coreBoundary L₃,
  with the SAME original normalizedThreeCore point formula;
n₃ : C(CoreSphere,T₃.lowerSet),
  (n₃ z).val=(originalAttachingFamily D₃ hOld₃ B t ht z).val,
  g(n₃ z).val=t;
bNative₃ := H₃.toContinuousMap.comp n₃ : C(CoreSphere,L₃),
  (bNative₃ z).val.val=(originalAttachingFamily D₃ hOld₃ B t ht z).val
  -- THIS physical identity uses htDeep and the genuine deep fixed equation.
kappa₃ := integralRelativeHomologyMap 3 K₃ hK₃ coreFundamentalClass

integralRelativeConnecting 2 L₃ kappa₃
  = integralSingularHomologyMap 2 bNative₃ integralCanonicalSphereClass

(integralSingularHomologyMap 2 Rtilde₃)
  (integralRelativeConnecting 2 L₃ kappa₃)
  = integralSingularHomologyMap 2 (Q.comp n₃) integralCanonicalSphereClass

Eval₃₂ := (integralSingularHomologyMap 2 Rtilde₃).comp
            (integralRelativeConnecting 2 L₃)
 : integralRelativeHomology 3 L₃ →ₗ[ℤ]
     integralSingularHomology 2 (OnePoint OpenCore)
-- This is an actual class-valued linear evaluation, not an already normalized integer matrix.
```

1. Reuse the genuine existing common-deep homeomorphism; construct only the point-preserving J3 nested-subtype reorder. The unrelated compact_lower_normal_extension.lowerHomeomorph is not the stage attachment map.

2. Qualify both namespaces: ActualOriginalCommonDeepPair.actualLowerTransport is a Homeomorph. ActualOriginalThreeCoreConnecting.actualLowerTransport is C(T.lowerSet,L). Their point formulas make H3.toContinuousMap equal to the latter; obtain equality by extensionality, not by assuming entire lower sets equal.

3. H3.forward fixes each genuine deep lower point by the old halowerdeep field. Its inverse fixes any transported-lower point satisfying the same physical deep inequality by applying forward fixation and H3.symm_apply_apply. Do not assert inverse underlying point is globally y.

4. Derive t≤c3-A3.cut.delta from htDeep, A3.positive and A3.cut_eq. Invoke actual_native_three_boundary internally, using the real SAME F/T3/a3/D3/B. Align its returned lower map with H3 by its full point formula and its K with normalizedThreeCore by its full point formula.

5. The native map n3 is literal and has g=t. htDeep gives H3(n3 z) the SAME actual physical point. Algebraically Rtilde3(H3(n3 z))=Q(n3 z) follows from the homeomorphism inverse law even without deep; deep is separately necessary for the claimed physical identification with the counted native3 sphere.

6. Apply H2(Rtilde3) to the actual existing LES equality; use integralSingularHomologyMap_comp and the exact Rtilde3.comp bNative3=Q.comp n3 map identity. No new relative boundary theorem, geometry homotopy or supplied class equality is needed.

The common-deep module already proves the whole homeomorphism; do not reprove the adjunction or confuse it with the unrelated lower-cone homeomorphism. Only the literal nested subtype reorder is new. The two namespaces also define different objects with the same short name `actualLowerTransport`: qualify them. Algebraic pullback evaluation on H3(n3 z) uses the inverse law regardless of deep; identifying that transported image with the very SAME physical native3 point additionally uses the genuine deep equation. No equality of entire literal and transported lower sets is asserted.

## Preserve both complete original stage witnesses

```lean
-- UNCOMPILED RECORD DESIGN; StageFacts is the exact current tuple body below,
-- with only its rho/A/S/E/e/a/C existential data binders removed.
structure StageWitness (F : JointFamily U g f₀ f₁ u v N)
    (c eta : ℝ) (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g) where
  rho : ℝ
  A : JointRoundings F c rho
  S : GeneralComparisonSuspension U (normalizedFamily A) (A.b/200)
  E : CappedCylinder (U:Set P) ≃ₜ CappedCylinder (U:Set P)
  e : (A.cut.lowerSet ∪ range A.cut.allCellMap : Set (CappedCylinder (U:Set P))) ≃ₜ
       ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _)
  a : A.cut.adjunction ≃ₜ ({x : CappedCylinder (U:Set P) | g x≤c+A.b/4} : Set _)
  C : ReadGeometry F A a
  facts : StageFacts F c eta hg rho A S E e a C
-- StageWitness is CONSTRUCTED INTERNALLY from actual_original_same_band_small_native_belt.
-- The ORIGINAL stage-pair theorem does not accept such a record as a success input.
```

SPEC.json contains the exact latest original payload verbatim and its exact StageFacts body. Only the seven data binders rho/A/S/E/e/a/C are removed for the proposed record fields; the chosen R stays existential with its full branch. Every conjunct remains, including both inverse/deep/end laws, same construction equations, common pair, ReadGeometry, normalized cell reads, trace, canonical/selected product, all-band SAME-B read extension, retained-S sphere, whole sameB native sphere family, three connecting and native-three fields. Build this record internally by destructuring `actual_original_same_band_small_native_belt`; never accept it as original success input.

```text
-- UNCOMPILED FULL ORIGINAL STAGE-PAIR DESIGN.
∀ (P : Type) [TopologicalSpace P] [ChartedSpace Euclidean4 P]
  [IsManifold 𝓘(ℝ,Euclidean4) ∞ P] [T2Space P]
  (U : Opens P) (g : CappedCylinder (U:Set P)→ℝ) (f₀ : P→ℝ) (f₁ : U→ℝ)
  (A₀ : OriginalMorseData U g f₀ f₁)
  (hg : ContMDiff nativeModel 𝓘(ℝ,ℝ) ∞ g)
  (u v : ℝ) (N : Set (CappedCylinder (U:Set P)))
  (F₀ : JointFamily U g f₀ f₁ u v N)
  (hends : RegularEndpoints (U:=U) (g:=g) (f₀:=f₀) (f₁:=f₁) (u:=u) (v:=v)),
  let F := refinedJointFamily A₀ F₀
  ∀ (i j : valueIndex F) (hadj : i.val+1=j.val),
  let c₂ := value F i; let c₃ := value F j
  let d := c₃-c₂; let eta := d/8
  ∀ (p₂ : InteriorAt (g:=g) (u:=u) (v:=v) c₂) (hk₂ : F.interior.k p₂.val=2)
    (p₃ : InteriorAt (g:=g) (u:=u) (v:=v) c₃) (hk₃ : F.interior.k p₃.val=3),
  ∃ W₂ : StageWitness F c₂ eta hg,
  ∃ W₃ : StageWitness F c₃ eta hg,
  ∃ packet : AdjacentStageReadPacket F hg W₂ W₃ p₂ hk₂ p₃ hk₃,
    packet retains both entire stage tuples, the actual chosen R₂,
    the produced SAME Rband/B, the entire S13 extension packet,
    H₃/Rtilde₃, the exact source3/core/native3 maps and the class-read equality.
-- StageWitness and AdjacentStageReadPacket are OUTPUT DATA, never original success premises.
```

## Actual stage-pair DAG

- **P0 (EXISTING)**: Select F=refinedJointFamily A0 F0 FIRST. Use value_strictMono/hadj and value_mem to obtain c2<c3 and both original critical memberships. No arbitrary current F/a is replaced.

- **P1 (NEW_OUTPUT_PACKAGING_OF_EXISTING_SUPPLIER)**: Set eta2=eta3=(c3-c2)/8>0. Apply actual_original_same_band_small_native_belt at c2 and c3 with A0.sublevels and actual bottom/top identities. Internally build W2/W3 retaining every raw field from the exact source payload.

- **P2 (EXISTING_RAW_ALREADY_AUTHOR_PROVED)**: Invoke actual_refined_adjacent_count_band with these SAME A2/A3 and actual p2/p3. Keep produced real band [alpha2,beta3], SAME B, all old sphere/working-level memberships and order outputs.

- **P3 (NEW_ARITHMETIC_STRENGTHENING)**: W3.A.small, W3.rho_le_eta give A3.b≤d/8. Since t=c3-d/2, t<c3-A3.b. This is stronger than the existing t≤c3-A3.cut.delta; every point with g≤t is deep in stage3.

- **P4 (NEW_CONSUMER_OF_EXISTING_S13)**: Select R2 from W2.facts actual chosen-read branch, with its whole specification/deep infinity/product. Instantiate THAT SAME branch at beta3 and SAME B. Retain Sret:StrongSublevelRetraction, its full sameBandRetractionSpecification, readBeta=R2.comp Sret.retract, all original read squares/deep/all-n pair facts. Beta3 equals T3.lowerSet cutoff.

- **P5 (NEW_WHOLE_LOWER_READ_AND_CLASS_CONSUMER)**: Apply the first raw to SAME A3/a3/halowerdeep, SAME B/ht, deep inequality and Q=readBeta. Return genuine H3 and Rtilde3 over whole transported lower3; actual native3 deep physical identity and Eval32(kappa3)=H2(readBeta.comp n3)[Sphere].

- **P6 (NEW_INTERNAL_WORKING_READ_RESTRICTION)**: Let Rt be readBeta restricted to literal FullLevel t. Sret exact physical formula gives Rt(x)=R2 of B-flow x (t-alpha2), because alpha2≤t. B.inverse_flow identifies this with the SAME inverse B.maps alpha2→t. Hence Rt(B.maps alpha2→t x)=R2(x) and the source3 class-read is H2(Rt.comp originalAttachingFamily)[Sphere].

- **P7 (EXISTING_SAME_B_SPHERE_FAMILY_REUSE)**: Consume W2.sameBandSmallNativeBeltProperty with THIS B/t. Its whole current2→small2→oldbelt2→all selected parallel2 homotopies remain available and can be postcomposed with continuous maps. They are not a homotopy from the native3 sphere to that 2-sphere and do not force the source3 read value to zero.

- **P8 (GENUINE_SEPARATE_FRONTIER)**: Compare this selected2-read-of-native3 class with old native degree(source2,collapse attaching3), using a real normal/Thom dictionary and signed role-swap theorem. Keep canonical/relative basis and all orientation units explicit. Do not assume those conclusions in P0-P7.

Write d=c3-c2>0. Original supplier smallness gives A3.b≤rho3≤d/8. The midpoint t=c3-d/2 therefore satisfies **t<c3-A3.b**. This is the needed deep statement; t≤c3-A3.cut.delta alone would not suffice. Select the actual refined family FIRST, then call the full stage supplier at its two distinct adjacent all-strata critical values. No current arbitrary F/a is replaced by a refined family.

Select R2 from the SAME returned stage2 chosen-read branch. Instantiate its S13 extension at beta3 and the actual produced B. Retain the entire extension packet: actual strong retraction Sret, full sameBandRetractionSpecification, readBeta=R2.comp Sret.retract, all read squares/deep facts and all-n actual relative pair equivalences. Since beta3=c3-A3.cut.delta, its sublevel is literally T3.lowerSet. Pull this WHOLE continuous map back by H3.symm.

The restriction Rt of readBeta to FullLevel(t) has the whole-function inverse transport formula: Sret.retract has physical value `B.flow x (max 0(g x-alpha2))`; alpha2≤t reduces this to B.flow x(t-alpha2), which is the underlying point of `(B.maps alpha2→t).symm x` by B.inverse_flow. Thus Rt(B.maps alpha2→t x)=R2(x) at every original level point. This derives the working read from actual source data; it does not rely on a separately chosen unrelated read at t.

Define the honest linear evaluation Eval32=H2(Rtilde3)∘connecting3 on the actual pair (Y3,L3). Its value on the SAME source3 disk class is exactly H2(readBeta∘n3)[Sphere], or H2(Rt∘originalAttachingFamily)[Sphere]. Existing coreFundamentalClass_boundary/primitive normalize the source disk. This is a class-valued evaluation; it does not alone assert a full relative C2 basis, a global cellular differential matrix, or any zero/unit normalization. Existing normalizedReadFamily gives individual same-core bijections and cross-core zero maps, not full generation/free independence of the relative group.

## Role and orientation frontier

The actual old degree is `tubeIncidenceDegree Q3 T3normal e3 f2nu`, with f2nu the transported selected parallel BELT-TWO sphere and Q3/T3normal the smooth ATTACHING-THREE tube. These are different from stage3 transportedCutLower. The new original read evaluates the ATTACHING-THREE sphere against the selected-TWO read. Comparing them requires an actual normal/Thom generator dictionary followed by a signed role-swap/intersection pairing theorem. The current zero-section homotopies do not identify full normal products, normal coorientations or the two degree maps.

- Existing: HomologicalIncidenceCore.tube_incidence_generator: genuine reduced H2 generator action for the SAME collapse map.

- Existing: tube_incidence_coordinate_independence and sphereTargetChange_degree_unit: one true ±unit for changing target compactification of SAME tube/map. This does not establish role symmetry or fix +1.

- Existing: tube_incidence_parallel / OriginalBandParallelHomotopyTarget: actual normal-value homotopy, so selected parallel2 can be compared with old zero2 without changing the target collapse tube.

- Existing: OriginalSphereSource actual vector/tangent/canonical normal dictionary; NativeOutwardIndex and native count give same ordered-pair local-degree/outward/native signed readings.

- Existing: MetricGlobalOrientationTarget and original_band_metric_global_coefficient_consumer: real endpoint sign conversion for SAME ordered tube pair, with actual ManifoldOrientation oX, TubeArcData, OpenTwoMatchedEdges and OpenWholeCollar inputs. These are genuine extra geometric inputs, not an unconditional arbitrary pair swap.

- Existing: PairedDerivativeEquiv constructs (Ax-By) as a continuous linear equivalence from transverse derivatives. It contains no signed swapping/degree sum identity.

- Missing in the bounded relevant primary lookup: No applicable current producer was found that identifies the selected2 read normal/local pair generator with the actual native belt2 Thom/normal generator on the working4level. Zero-section sphere homotopy does not determine this dictionary.

- Missing in the bounded relevant primary lookup: No applicable current theorem was found equating degree(read/collapse belt2 composed with attaching3) to degree(collapse attaching3 composed with parallel belt2) with actual compatible orientations and source conventions. The even formal dimension sign is not by itself a Lean theorem or an orientation producer.

- Missing in the bounded relevant primary lookup: The checked PoincareDualityTwoOnePairing/NoncompactPoincareDualityFrontier files concern 3-dimensional H2/H1-dual frontiers and sphere/puncture consequences. They do not give a working4level H2×H2 signed intersection/Thom pairing for these maps.

- Missing in the bounded relevant primary lookup: Existing normalizedReadFamilyProperty proves same-cell read/core composite bijective and cross-cell composites zero; it does not prove the full relative C2 group is generated freely by all selected cells, or identify a full integer matrix.

Existing coordinate-change theorem justifies ±1 ONLY for the SAME established geometric collapse map. A future role/Thom comparison may retain an actually produced common ±unit; its existence for CURRENT read versus native count is not yet proved. Do not state even ± proportionality of the two current quantities as established.

Separate actual_suspension_choice_isotopy author handles SAME-H S/T ambient comparison. Treat its eventual raw as a new explicit dependency with exact source binding. Do not duplicate its ODE/homeotopy proof or silently replace current S/a by radial T.

In particular the checked duality-frontier files concern H2/H1 in dimension three and sphere punctures; they do not supply the oriented four-level H2×H2 pairing needed here. PairedDerivativeEquiv is real transverse linear algebra, not signed role interchange. Metric-global endpoint APIs remain useful later but honestly require oX and the real tube/arc/whole-collar data; do not fabricate a compatible frame or force +1.

## Exact current dependencies and provenance limits

Both actual author environments and every selected first-object hash are recorded in SPEC.json. CountBand currently lacks OriginalSameBandSmallNativeBeltMain; the full sameB original parent currently lacks RefinedAdjacentCountBandMain. The next combined consumer must explicitly append the owned band scope nonshadowingly to the full original parent and preserve the metric OriginalSphereIdentification first providers. Nothing was added here. Source/object/receipt/snapshot/log/environment comparisons for the selected actual completed leaves passed; existing terminal binder files are recorded when present, without inferring a running audit passed. These observations are not a fresh independent compile or a whole dependency-chain rebuild.

| Direct primary | Source SHA256 | Exact API lines |
|---|---|---|

| stage_target | `c2df9cd418e191f884880236a64132649091f21b0d64598e380894a45b5f02aa` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_band_small_native_belt/source/OriginalSameBandSmallNativeBeltTarget.lean` — sameBandSmallNativeBeltProperty @ 45; originalSmallNativeBeltTransportTarget @ 126 |

| stage_main | `d201381901b1ff174166b4913a53b2e59401dc2dfc404241bfe418ded3da08cc` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_same_band_small_native_belt/source/OriginalSameBandSmallNativeBeltMain.lean` — actual_original_same_band_small_native_belt @ 46 |

| band_target | `5b74079554542706bd2adc8ea502850653054521736cbde6d06b30dbd825ba0d` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_refined_adjacent_count_band/source/RefinedAdjacentCountBandTarget.lean` — refinedAdjacentCountBandTarget @ 27 |

| band_main | `a0ef73eb0a1eedd95c559457f9141ceb481c83b4889114790de9e671ddfa76ad` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_refined_adjacent_count_band/source/RefinedAdjacentCountBandMain.lean` — actual_refined_adjacent_count_band @ 26 |

| lower_homeo | `d79f182c35be3f0b125ec6c7a53d3f92d2bd0a187e8c57a1a359dea6cc4d1fef` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_deep_pair_homology/source/ActualLowerTransportHomeomorph.lean` — literalLowerToCut @ 22; actualLowerTransport @ 54; actualLowerTransport_value @ 91; actualLowerTransport_fixed_deep @ 98 |

| lower_sets | `d829954300a37ba4b2a15653f308bad2a519b6577b17cf102a30fc842ddea762` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_common_deep_pair_homology/source/CommonDeepPairTarget.lean` — deepCut @ 25; literalLowerCut @ 28; transportedLowerCut @ 31 |

| connecting_target | `d725a8c3107258f712e08041d29dffa8dfc6975e091ab0a6ee2f7a24a768008b` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_three_core_connecting/source/ThreeCoreConnectingTarget.lean` — transportedCutLower @ 33; threeCoreConnectingProperty @ 41 |

| connecting_core | `0530c45b7888d6293950801517ec1d6a650575cfcfbf23e44a8b015525622a15` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_three_core_connecting/source/ThreeCoreConnectingCore.lean` — normalizedThreeCore @ 21; actualLowerTransport @ 30; normalizedThreeCore_connecting @ 96 |

| native3_target | `c2ac175efed7eecdb0c973338b0e3fad2bdf2566ac2691bdff7a23e20f57d070` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_three_boundary/source/OriginalNativeThreeBoundaryTarget.lean` — nativeThreeBoundaryProperty @ 40; nativeThreeBoundaryTarget @ 98 |

| native3_core | `7c660652bd4790c6035311599cef7ef72b1971289bcdc7297f0bc955f3113032` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_three_boundary/source/OriginalNativeThreeBoundaryCore.lean` — nativeThreeBoundaryProperty_holds @ 53 |

| extension | `59c9201012020ec95752c769240090608ec0137db3990b9d5a0f110c2c13ce8c` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_same_band_read_extension/source/SameBandReadExtensionTarget.lean` — sameBandRetractionSpecification @ 33; sameBandReadExtensionProperty @ 79 |

| source3_class | `1dccbd23b7687130303107f84841ef93549e6b07383309c2f775d5a15fcfa778` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_handle_boundary/source/SourceDiskClass.lean` — coreFundamentalClass @ 31; coreFundamentalClass_boundary @ 34; coreFundamentalClass_primitive @ 38 |

| read_normalization | `e1fba571c638bcdec10178b980658a1b975c19eec9184a833b877b5e782f5db2` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_cellular_read_normalization/source/CellularReadNormalizationTarget.lean` — ReadGeometry @ 24; literalTransportEquiv @ 35; MarkedSourceCore @ 49; normalizedReadFamilyProperty @ 78 |

| integral_maps | `4272a8cc362ef319ad471a5f5ac857333fc8e0db895326c8fe314a3bd417b275` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/Integral.lean` — integralSingularHomologyMap_comp @ 50 |

| relative_maps | `d8b0cb7aaaa18bef19f6cd299aee048406bf2b6cdf1966c574ad25e4818c8712` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/External/CanonicalTopology/Topology/Homology/RelativeMaps.lean` — integralRelativeConnecting_natural @ 69; integralRelativeHomologyMap @ 52 |

| native_count_target | `7737e68a31d9765d68c90a88455c1cc1f3c266049cf72ace79ec650f04c4d9f5` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_outward_count/source/OriginalBandNativeCountTarget.lean` — originalBandNativeCountTarget @ 33 |

| native_count_main | `83a73159e6042c65cf8c8524921dc4bd8feaf2402eee90c570c682f0cfddec66` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_native_outward_count/source/OriginalBandNativeCountMain.lean` — actual_original_band_native_count_literal @ 32 |

| degree_definition | `1ce89479deeedc0da857932ec31d7e4979120437b902b19c4ffd86a4683bec57` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_homological_incidence/source/HomologicalIncidenceTarget.lean` — tubeIncidenceDegree @ 24 |

| degree_comparisons | `ed044386108ce9e4ab0d1348c79bafbb561b5ab59b9e2a40b5aed65e0d9b6661` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_original_homological_incidence/source/HomologicalIncidenceCore.lean` — tube_incidence_generator @ 22; tube_incidence_coordinate_independence @ 68; tube_incidence_parallel @ 84 |

| metric_orientation | `785306d82a2aa3dd28a3f0699d7bee01b11a92a63e0f35f8c1f4e59ea41c4259` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_metric_global_orientation/source/MetricGlobalOrientationTarget.lean` — metricGlobalOrientationTarget @ 64 |

| metric_consumer | `16b0ba783d42e6a32bdccd688c3269e5d0dd3f902f741b98cfa17b3c679ea082` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_whitney_metric_global_orientation/source/OriginalBandMetricGlobalConsumer.lean` — original_band_metric_global_coefficient_consumer @ 34 |

| paired_derivative | `31390021f84e62678f611d491ccb6380a1e467de51a1a1f6543c4ee020b40b3c` | `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/transverse_sphere_intersections_peer/PairedDerivativeEquiv.lean` — pairedDerivativeEquiv @ 77 |

| PD_3_pairing | `a807e355ef929f4e968f50c4013d20e092e38076d6c86177a9a6c2703bc8f29e` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Homology/PoincareDualityTwoOnePairing.lean` — poincareDualityTwoOne_iff_nonempty_linearEquiv_homologyOneDual @ 18 |

| PD_noncompact_frontier | `75fae6315702b81e1a857d48548a435b13749165b6ca0f6e156b965fd8817a77` | `/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/stable435/differential-geometry/DifferentialGeometry/Topology/Homology/NoncompactPoincareDualityFrontier.lean` — noncompactPoincareDualityTwoOne @ 22 |


Only the new report files were written. All old source/WIP/checkpoint/history and the separate suspension-choice author scope remain unchanged.
