# CODEX_STEP2_SUB25_CHILDB — certified continuation (not unconditional ChildB closure)

**Date:** 2026-12-08. **Verified:** 34 lane modules, 66 audited declarations. The requested handoff filename is not an assertion of unconditional ChildB closure. This continuation writes only the exclusive Cdx25B2 lane and this report; no frozen source, lake configuration, or other lane source was modified.

## 1. Priority A — actual localized dual sphere and ambient puncture construction

### Certified output: the ambient construction is discharged given a purely 2D stereographic profile

The headline theorem is

```lean
cdx25B2_dualSpherePieceV2_of_profile
    (hProfile : Cdx25B2StereoProfilePiece) :
    S31CSub25DualSpherePieceV2
```

Crucially, this theorem no longer assumes a localized ambient sphere or a framed punctured cap. It constructs them from the frozen inputs, using the one remaining purely two-dimensional profile statement.

- **Actual unpunctured sphere:** module 31, `cdx25B2_rawSphere_exists`, imports the now-compiled `s31s_build_locRawSphere`, constructs the regular localized raw sphere with its actual finite polarized intersections and straightened corner chart, and copies its 51 fields without changing the chosen threshold. Both adapter and existence theorem pass the audit.
- Modules 03, 04, 06, 07, 11, 12, 15–17 prove finite ordered self-double-point transport, the inner-half localization, exact two-ball core and derivative germs, the signed filled-pairing transfer, the regular lift of arbitrary immersed spherical coordinates, exact vertical boundary construction, cap globalization, and V2 collar/arrival refinement.
- Modules 18–21 and 25 supply a **relative exact neck-frame construction**. For a smooth rank-four transition `τ` fixing `(u,0)`, contract its base argument using a smooth cutoff `χ`. The explicit product-coordinate map is
  `(u,w) ↦ (u + χ(u)·(fst(τ(χ(u)·u,w)) − χ(u)·u), snd(τ(χ(u)·u,w)))`.
  Its tangent derivative is identity and the normal block is injective; thus its contracted derivative is rank four along the whole zero section, with no assumed interpolation between arbitrary invertible matrices. The actual chart transition, compact uniform positive width, raw-frame image containment, exact inner neck frame `Fstr(x+w,v)`, and outer constant normal reparametrization (smooth and regular near zero) are all proved.
- Module 22 excludes the entire punctured open core from the closed retained shell, including equality at the puncture radius; module 26 upgrades this to full framed clearance with boundary and core fixed.
- Module 27 glues the actual relative neck patch into the raw spherical complement on an open overlap, proving regularity and uniform width. Module 28, `cdx25B2_exact_puncture_cap`, constructs the genuine `SmoothCap4D b_punc` with exact attaching-region map, full open-framing shell clearance, and whole-framing clearance of the retained base. The cap boundary-disjointness is proved before packaging; it is not assumed circularly.
- Modules 29–30 combine those results with the actual two-ball certificate into a literal V2 sphere. In particular `cdx25B2_v2_from_raw_and_stereo` takes only the unpunctured raw sphere and the two-dimensional chart data, builds the entire cap and the V2 geometry, and invokes the actual filled-pairing engine. No ambient cap, full-frame alignment, full-shell clearance, or V2 cylinder is assumed in its stereographic input.
- Module 32, `cdx25B2_stereo_charts_of_profile`, derives the exact open collar overlap and the bijective radial parameter derivative from the master stereographic profile. Module 33 composes the existing actual raw-sphere builder, profile transport, and ambient cap construction to obtain the frozen V2 proposition from `Cdx25B2StereoProfilePiece` alone.

**Exact remaining Priority A obligation:** prove `Cdx25B2StereoProfilePiece`, a purely 2D statement about the complement of the embedded equatorial disk in the unit sphere, its smooth puncture parametrization, radial collar profile, and two convex cap balls. The corresponding read-only prospective master `s31s_exists_sphere_stereo_puncture` in `S31S_00E3_MasterStereoPuncture4D` is not yet available as a compiled declaration. I ran the mandatory queued build of this module; its dependency `S31S_00E2_TinyStereoPuncture4D` failed (exit 1), including unresolved `uniqueDiffOn_closedBall` and `ContinuousLinearMap.opNorm_smulRight_le`, derivative and scalar-normalization proof errors. The earlier read-only ChildBWire_03 build also failed at the time of testing; the raw-sphere dependency subsequently compiled, which is why module 31 is now unconditional. No source-only candidate is counted as a proof, and no S31S or ChildBWire source was edited.

## 2. Priority B — framing turn and shell exit

### ClosedLoc quarter-turn achieved on the original module-36 route

Modules 08–10 and 14 retain the explicit local full-frame turn and the horizontally framed arrival cap. The new module 24 uses the compiled Euclidean framing-bridge model in the **actual** ClosedLoc relative chart of Cdx25B_36/42/43, not an unrelated displaced chart.

- `cdx25B2_closedLoc_base_turn_exists`: from the precise turn-ready chart, constructs a regular injective 4D annulus with the literal puncture boundary, complete horizontal framed endpoint, image in the certified base room plus corner ball, and exact core/Stage-1/body clearance. Its entire shell-facing collar has the explicit map
  `A.Frel (euc2ProdToEuc4 (Ψ_adj (−1/4−c_end(s−3/2), A.y+δ_w q.1.2.1 1), (A.R−δ_w q.1.2.1 0) • q.1.1.1))`.
- `cdx25B2_closedLoc_segment_turn`: consumes the original inputs of `cdx25B_exactCore_clear_base_annulus_closedLoc` (module 36), constructs the relative chart, chooses a narrower actual V2 puncture, **preserves its entire core and smooth core map**, and builds the complete quarter-turn annulus above. No assumed turn model or endpoint equality is left in its hypotheses. The result is conditional on the actual V2 sphere and the original ClosedLoc room/clearance inputs.

The existing exact seam-glue engine (modules 01, 02, 05, 13) uses the actual selected shell-exit map including the correct sign and literal bB boundary. It produces a regular injective joined annulus from the full attaching-region seam equality, image separation and certified smoothing room.

**Remaining for whole meridian tube:** the *actual* exterior torus-to-retained-base corridor from the selected positive Case-A wide shell exit into the new base endpoint, with full framed seam equality, separation, and room conditions. Neither a radial core match nor a generic seam lemma proves existence of this segment. The neighboring read-only lane has certified a number of base-side and positive-exit pieces, but this lane does not claim an unconditional `S31CSub25MeridianTubePieceV2` or final ChildB closure.

## 3. Build and source audit

Final queued target:

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D
```

- Exit **0**; final integration target **built**, not merely a source scan.
- Target-lane warnings **0**; target errors **0**.
- Banned standalone token scan **0 matches** in all 34 lane Lean sources.
- Every lane file **< 600 lines**, largest 272 lines.
- All 66 audited declarations have exactly `[propext, Classical.choice, Quot.sound]`.
- Imported dependency replay output may include unrelated warnings; the warning count here is for this lane only.
- The external build failures above are explicitly separate from the successful lane integration target.

All module names below are in `Poincare4DModern.Core`, with shared prefix `BKKPR15_16Stage4_SwarmP1AF3_` omitted.

| Module | Lines | SHA256 |
|---|---:|---|
| `Cdx25B2_01_AnnulusReparam4D` | 90 | `d49437af4ed49a152866e5d63159c1ff3e6809790c1b3f980c8871444c43c616` |
| `Cdx25B2_02_AnnulusSeam4D` | 246 | `bded5085eef88e2e5b25dcc1a88c91dd1efcc65671f9760db0f5cf3a57c6e14b` |
| `Cdx25B2_03_TwoSheetDoublePoints4D` | 139 | `2aea49b809ad42ffc9603d1012978c5e4cffc54ffb0ec15d9dca0c1eb5e08f0b` |
| `Cdx25B2_04_CollarThinAndArrivalRoom4D` | 106 | `91a2423fb22a2eb08165ea7a924f90dcfe5654b7018ae27d61e29b934725a8c0` |
| `Cdx25B2_05_WideExitJoin4D` | 93 | `17b54809d62765edcc0bfdd77a6e567133b35bcf2825dc6be9b133df8790cf10` |
| `Cdx25B2_06_UniformSphereCapThin4D` | 115 | `e86ed3fe73e6fecdff4e3d2a7644f807fea4d63354adde581251fba24aa5dbb7` |
| `Cdx25B2_07_SphereV2Refinement4D` | 196 | `6b92071efbf9b938765e841a5f76e6a73f9bdd7688b345dfe78acf59894be6a1` |
| `Cdx25B2_08_LocalQuarterTurn4D` | 206 | `bc1c92da9ffa2cb4aa1fb53d03720dfdd22c86e65143da80b3134a81998fdfe7` |
| `Cdx25B2_09_ActualSphereTurn4D` | 165 | `d8e6b8abbc911a911f4ab82793a6f93259e89531a20eeed2f722dab1ac1b7e7a` |
| `Cdx25B2_10_HorizontalArrivalCap4D` | 197 | `51a85f8a150cf8e79311787edb494540a91fd93200f6b80f868af10c371d665c` |
| `Cdx25B2_11_NeckCenterline4D` | 70 | `eb920b410470734560b708e8fe4ec45be493ff0039482c181d198d293d30d3c9` |
| `Cdx25B2_12_PunctureGeometryReduction4D` | 106 | `c12e41b5a1017c389350eeced8eaf7d6b0b60e5d670eb5dc4719943c345d698c` |
| `Cdx25B2_13_SelectedWideExitSeam4D` | 68 | `2d58c114fe08e29e45ad7badc5dc449ad8b326404a9b025b31ac8eec8ecbe842` |
| `Cdx25B2_14_StandardHorizontalFrame4D` | 120 | `67dcc19f98c09298975492370e5bc849c77f9a8c5e2d83894e5c529f390df481` |
| `Cdx25B2_15_RegularSphereParam4D` | 163 | `a41d7494db8cdb65e707642dae236680df2857ceaecab4391132146974541439` |
| `Cdx25B2_16_PunctureSheetTransport4D` | 138 | `9630070ab5be9d839c09a917642d102595f650c4824af92b82a92c65540c70c2` |
| `Cdx25B2_17_ExactPunctureBoundary4D` | 113 | `981735d9412a417b4986e002c3cc7cd21293d9bdffa517cb6eeb30a7fd6daea3` |
| `Cdx25B2_18_RelativeFrameContraction4D` | 163 | `1aef2cbcd90d57c1d412a39c38e50ccf8578e52a501f110dc5144eceeac21f1d` |
| `Cdx25B2_19_ActualFrameTransition4D` | 101 | `dcf8dad2fcf39637c42474607374bd978dcd6cba04175498819080771f739e2e` |
| `Cdx25B2_20_RelativeFramePatch4D` | 198 | `d9a297703e05d0d7dfde5657fe58b61a95b3b7521a5e99c161ce5148d9735aa4` |
| `Cdx25B2_21_ActualNeckFrame4D` | 112 | `1b1b9111ff820f1cf924a3237ec8c57eb008ecea06a904ad35021c6b2b0abdd8` |
| `Cdx25B2_22_PunctureInteriorClear4D` | 64 | `945b8253e7100d8485b137d80d9c350431d07e0ef05fdef67b098af24c43c3d0` |
| `Cdx25B2_23_ThresholdHandoff4D` | 84 | `bdbb37b38f70af6f769c881122c86b230fdd0b5937373cd19a0e9d7ba34b0703` |
| `Cdx25B2_24_ClosedLocBaseTurn4D` | 171 | `0668915566faf3e7704aac1d181e7b03bc501e8de3036633b28884d8168f8751` |
| `Cdx25B2_25_NeckFrameExactPatch4D` | 141 | `80e53819eca3eebead3dc510f52b4882267de2b7b50eae7b97c2da97b4fec910` |
| `Cdx25B2_26_FullPunctureShellClear4D` | 93 | `d757815bc0c3d495cd50576aa9d42d93fa13b6cbf6c9517c90a1c7e07d7d3945` |
| `Cdx25B2_27_PunctureFrameGluing4D` | 272 | `19638daf7ec5514ec4d6f8fc7d2986f0879d60d830e1ef6523b6fbfc479574bc` |
| `Cdx25B2_28_ExactPunctureCap4D` | 216 | `ba4303ef65708c3323fd791476b154978c65c335e41f5158bf73151e68b069fd` |
| `Cdx25B2_29_RawStereoInputs4D` | 165 | `7e811c650f84c7290dc90f7bf6be85237f48ae954c2c48309176936b224d7098` |
| `Cdx25B2_30_RawToV2Sphere4D` | 221 | `a167fb02f847cd296eb289456abd310bf06f4a707c27e50fed8a75ce51f8fcb0` |
| `Cdx25B2_31_ActualRawSphere4D` | 104 | `836d17e8ea3fcdc87ae1c9005e5a7b655139f82591d6ea558e7bab5706cc633e` |
| `Cdx25B2_32_StereoProfileCharts4D` | 192 | `b2741b0f6b018734cf2b8b51e151fd036666841a431e26317d6d67c96c247682` |
| `Cdx25B2_33_OnlyStereoResidual4D` | 36 | `0a9bc5fed154cd3d86dfa9b51959ac4c7bf350b03189e13bf9df4aee451da8ff` |
| `Cdx25B2_CloseDualSphereAndTurn4D` | 112 | `7b27adbea9ea147ba5572d22039090bc488a5dc680a76fc5a271b727556c5898` |

## 4. Exact audited declaration names, by defining module

### Cdx25B2_01_AnnulusReparam4D

- `Poincare4DModern.Core.cdx25B2_radScale_eq`
- `Poincare4DModern.Core.cdx25B2_radScale_bij`
- `Poincare4DModern.Core.cdx25B2_radAffineDom_open`
- `Poincare4DModern.Core.cdx25B2_radAffine_norm`
- `Poincare4DModern.Core.cdx25B2_radAffine_snd`
- `Poincare4DModern.Core.cdx25B2_radAffine_regular`
- `Poincare4DModern.Core.cdx25B2_radAffine_boundary`

### Cdx25B2_02_AnnulusSeam4D

- `Poincare4DModern.Core.cdx25B2_precomp_regular`
- `Poincare4DModern.Core.cdx25B2_at_radius`
- `Poincare4DModern.Core.cdx25B2_param_mem`
- `Poincare4DModern.Core.cdx25B2_join_annuli`

### Cdx25B2_03_TwoSheetDoublePoints4D

- `Poincare4DModern.Core.cdx25B2_twoSheet_finDP_half_disj`
- `Poincare4DModern.Core.cdx25B2_twoSheet_half_core_inj`
- `Poincare4DModern.Core.cdx25B2_twoSheet_core_fields`

### Cdx25B2_04_CollarThinAndArrivalRoom4D

- `Poincare4DModern.Core.cdx25B2_exists_thin_half_inj`
- `Poincare4DModern.Core.cdx25B2_arrival_room`

### Cdx25B2_05_WideExitJoin4D

- `Poincare4DModern.Core.cdx25B2_join_wide_exit`

### Cdx25B2_06_UniformSphereCapThin4D

- `Poincare4DModern.Core.cdx25B2_thin_sphere_cap`

### Cdx25B2_07_SphereV2Refinement4D

- `Poincare4DModern.Core.cdx25B2_exactDualCore_eq`
- `Poincare4DModern.Core.cdx25B2_sphereArrivalObs_closed`
- `Poincare4DModern.Core.cdx25B2_sphereV2_of_centerline`

### Cdx25B2_08_LocalQuarterTurn4D

- `Poincare4DModern.Core.cdx25B2_local_quarter_turn`

### Cdx25B2_09_ActualSphereTurn4D

- `Poincare4DModern.Core.cdx25B2_actual_sphere_turn`

### Cdx25B2_10_HorizontalArrivalCap4D

- `Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap`

### Cdx25B2_11_NeckCenterline4D

- `Poincare4DModern.Core.cdx25B2_neck_centerline_clear`

### Cdx25B2_12_PunctureGeometryReduction4D

- `Poincare4DModern.Core.cdx25B2_sphereV2_of_geometry`
- `Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_geometry`

### Cdx25B2_13_SelectedWideExitSeam4D

- `Poincare4DModern.Core.cdx25B2_join_selected_wide_exit`

### Cdx25B2_14_StandardHorizontalFrame4D

- `Poincare4DModern.Core.cdx25B2_rotated_cap_coreMap`
- `Poincare4DModern.Core.cdx25B2_rotated_att_coords`
- `Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap_standard_frame`

### Cdx25B2_15_RegularSphereParam4D

- `Poincare4DModern.Core.cdx25B2_local_sphere_coordinates`
- `Poincare4DModern.Core.cdx25B2_lift_sphere_param_regular`

### Cdx25B2_16_PunctureSheetTransport4D

- `Poincare4DModern.Core.cdx25B2_puncture_finDP`
- `Poincare4DModern.Core.cdx25B2_puncture_dp_in_balls`
- `Poincare4DModern.Core.cdx25B2_puncture_twoBall`

### Cdx25B2_17_ExactPunctureBoundary4D

- `Poincare4DModern.Core.cdx25B2_exact_puncture_boundary`
- `Poincare4DModern.Core.cdx25B2_cap_of_puncture_map`

### Cdx25B2_18_RelativeFrameContraction4D

- `Poincare4DModern.Core.cdx25B2_contractFrame_one`
- `Poincare4DModern.Core.cdx25B2_contractFrame_zero`
- `Poincare4DModern.Core.cdx25B2_contractFrame_core`
- `Poincare4DModern.Core.cdx25B2_transition_tangent`
- `Poincare4DModern.Core.cdx25B2_transition_normal_inj`
- `Poincare4DModern.Core.cdx25B2_contractFrame_regular`

### Cdx25B2_19_ActualFrameTransition4D

- `Poincare4DModern.Core.cdx25B2_actual_frame_transition`

### Cdx25B2_20_RelativeFramePatch4D

- `Poincare4DModern.Core.cdx25B2_relative_frame_patch`

### Cdx25B2_21_ActualNeckFrame4D

- `Poincare4DModern.Core.cdx25B2_actual_neck_chart`
- `Poincare4DModern.Core.cdx25B2_swapArrival_regular`

### Cdx25B2_22_PunctureInteriorClear4D

- `Poincare4DModern.Core.cdx25B2_puncture_interior_avoids_closed_patch`
- `Poincare4DModern.Core.cdx25B2_punctured_core_clear_shell`

### Cdx25B2_23_ThresholdHandoff4D

- `Poincare4DModern.Core.cdx25B2_threshold_to_s32`
- `Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_chosen_geometry`

### Cdx25B2_24_ClosedLocBaseTurn4D

- `Poincare4DModern.Core.cdx25B2_closedLoc_base_turn_exists`
- `Poincare4DModern.Core.cdx25B2_closedLoc_segment_turn`

### Cdx25B2_25_NeckFrameExactPatch4D

- `Poincare4DModern.Core.cdx25B2_radial_frame_cutoff`
- `Poincare4DModern.Core.cdx25B2_neck_exact_frame_patch`

### Cdx25B2_26_FullPunctureShellClear4D

- `Poincare4DModern.Core.cdx25B2_full_puncture_shell_clear`

### Cdx25B2_27_PunctureFrameGluing4D

- `Poincare4DModern.Core.cdx25B2_product_param_regular`
- `Poincare4DModern.Core.cdx25B2_glue_puncture_frame`

### Cdx25B2_28_ExactPunctureCap4D

- `Poincare4DModern.Core.cdx25B2_exact_puncture_cap`

### Cdx25B2_29_RawStereoInputs4D

Input structures only; no separate proof declaration.

### Cdx25B2_30_RawToV2Sphere4D

- `Poincare4DModern.Core.cdx25B2_v2_from_raw_and_stereo`
- `Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_raw_stereo`

### Cdx25B2_31_ActualRawSphere4D

- `Poincare4DModern.Core.cdx25B2_rawSphere_of_s31s`
- `Poincare4DModern.Core.cdx25B2_rawSphere_exists`

### Cdx25B2_32_StereoProfileCharts4D

- `Poincare4DModern.Core.cdx25B2_stereo_charts_of_profile`

### Cdx25B2_33_OnlyStereoResidual4D

- `Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_profile`

## 5. Verbatim final integration and proof-dependency output

```text
ℹ [4349/4349] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D (5.6s)
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:46:0: 'Poincare4DModern.Core.cdx25B2_radScale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:47:0: 'Poincare4DModern.Core.cdx25B2_radScale_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:48:0: 'Poincare4DModern.Core.cdx25B2_radAffineDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:49:0: 'Poincare4DModern.Core.cdx25B2_radAffine_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:50:0: 'Poincare4DModern.Core.cdx25B2_radAffine_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:51:0: 'Poincare4DModern.Core.cdx25B2_radAffine_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:52:0: 'Poincare4DModern.Core.cdx25B2_radAffine_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:53:0: 'Poincare4DModern.Core.cdx25B2_precomp_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:54:0: 'Poincare4DModern.Core.cdx25B2_at_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:55:0: 'Poincare4DModern.Core.cdx25B2_param_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:56:0: 'Poincare4DModern.Core.cdx25B2_join_annuli' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:57:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_finDP_half_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:58:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_half_core_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:59:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_core_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:60:0: 'Poincare4DModern.Core.cdx25B2_exists_thin_half_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:61:0: 'Poincare4DModern.Core.cdx25B2_arrival_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:62:0: 'Poincare4DModern.Core.cdx25B2_join_wide_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:63:0: 'Poincare4DModern.Core.cdx25B2_thin_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:64:0: 'Poincare4DModern.Core.cdx25B2_exactDualCore_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:65:0: 'Poincare4DModern.Core.cdx25B2_sphereArrivalObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:66:0: 'Poincare4DModern.Core.cdx25B2_sphereV2_of_centerline' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:67:0: 'Poincare4DModern.Core.cdx25B2_local_quarter_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:68:0: 'Poincare4DModern.Core.cdx25B2_actual_sphere_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:69:0: 'Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:70:0: 'Poincare4DModern.Core.cdx25B2_neck_centerline_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:71:0: 'Poincare4DModern.Core.cdx25B2_sphereV2_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:72:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:73:0: 'Poincare4DModern.Core.cdx25B2_join_selected_wide_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:74:0: 'Poincare4DModern.Core.cdx25B2_rotated_cap_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:75:0: 'Poincare4DModern.Core.cdx25B2_rotated_att_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:76:0: 'Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap_standard_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:77:0: 'Poincare4DModern.Core.cdx25B2_local_sphere_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:78:0: 'Poincare4DModern.Core.cdx25B2_lift_sphere_param_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:79:0: 'Poincare4DModern.Core.cdx25B2_puncture_finDP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:80:0: 'Poincare4DModern.Core.cdx25B2_puncture_dp_in_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:81:0: 'Poincare4DModern.Core.cdx25B2_puncture_twoBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:82:0: 'Poincare4DModern.Core.cdx25B2_exact_puncture_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:83:0: 'Poincare4DModern.Core.cdx25B2_cap_of_puncture_map' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:84:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:85:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:86:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:87:0: 'Poincare4DModern.Core.cdx25B2_transition_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:88:0: 'Poincare4DModern.Core.cdx25B2_transition_normal_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:89:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:90:0: 'Poincare4DModern.Core.cdx25B2_actual_frame_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:91:0: 'Poincare4DModern.Core.cdx25B2_relative_frame_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:92:0: 'Poincare4DModern.Core.cdx25B2_actual_neck_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:93:0: 'Poincare4DModern.Core.cdx25B2_swapArrival_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:94:0: 'Poincare4DModern.Core.cdx25B2_puncture_interior_avoids_closed_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:95:0: 'Poincare4DModern.Core.cdx25B2_punctured_core_clear_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:96:0: 'Poincare4DModern.Core.cdx25B2_threshold_to_s32' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:97:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_chosen_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:98:0: 'Poincare4DModern.Core.cdx25B2_closedLoc_base_turn_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:99:0: 'Poincare4DModern.Core.cdx25B2_closedLoc_segment_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:100:0: 'Poincare4DModern.Core.cdx25B2_radial_frame_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:101:0: 'Poincare4DModern.Core.cdx25B2_neck_exact_frame_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:102:0: 'Poincare4DModern.Core.cdx25B2_full_puncture_shell_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:103:0: 'Poincare4DModern.Core.cdx25B2_product_param_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:104:0: 'Poincare4DModern.Core.cdx25B2_glue_puncture_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:105:0: 'Poincare4DModern.Core.cdx25B2_exact_puncture_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:106:0: 'Poincare4DModern.Core.cdx25B2_v2_from_raw_and_stereo' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:107:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_raw_stereo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:108:0: 'Poincare4DModern.Core.cdx25B2_rawSphere_of_s31s' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:109:0: 'Poincare4DModern.Core.cdx25B2_rawSphere_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:110:0: 'Poincare4DModern.Core.cdx25B2_stereo_charts_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:111:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (4349 jobs).
```


## Lead Msg 30 continuation — 2026-12-07T22:26:02Z — **Priority A CLOSED; native endpoints and exact three-piece final join verified**

**Status:** The frozen `S31CSub25DualSpherePieceV2` is now proved unconditionally, with the actual localized raw sphere, exact full framed puncture, finite double points, transverse signed pairings, and V2 arrival clearances. This is a closure of Blocker #1, not a closure of Sub2.5 ChildB or of the root. No frontier count change is asserted. Blocker #2's base-side quarter-turn and actual shell-side departure have been constructed on a single selected positive-genus body; the smooth middle torus leg and native seam connector are still geometric obligations.

### A. Exact closure

```lean
theorem cdx25B2_stereo_profile_piece : Cdx25B2StereoProfilePiece
theorem cdx25B2_dualSpherePieceV2 : S31CSub25DualSpherePieceV2
```

Module 34 invokes the now-compiled read-only `s31s_exists_sphere_stereo_puncture` in S31S_00E3 and transfers every stereographic profile field to the independent Cdx25B2_32/33 construction. The first queued attempts failed in the external S31S_00E2/00E3 targets; the lane owner subsequently corrected these read-only dependencies. The final queued build of module 34 exited 0, including S31S_00E3, and the two declarations have exactly the three allowed standard dependencies. No inputs asserting an existing punctured sphere, geometry piece, stereo profile, ChildA SpecV2, or an independent body factory remain in the closed proposition.

### B. Same-body realization and seam continuation

| Module | Verified contribution |
|---|---|
| 34 | Unconditional frozen DualSpherePieceV2 and stereo-profile construction. |
| 35 | Explicit strictly positive descending radial intervals, equal-width budgets, arbitrarily small terminal disk, and strict unit-radius clearance from the Taylor estimates. |
| 36 | Given an actual mixed hit on **fixed D**, identifies its original puncture and constructs the two endpoint geometries (stereo profile input explicit in this earlier theorem). |
| 37 | Full core-entry assembly with a normal-fiber flip at the sphere end. Core and core-map equality preserve transversality, signed pairing, and finite double points; the actual outer bB parameter stays unchanged. |
| 38 | Disc-wide native transition in the same base chart, positive product box extending beyond unit radius, exact full seam identification and Jacobian, plus native radial separation of the open base annulus from the closed connector. |
| 39–40 | Entire closed native seam disk and a uniform positive product box clear the *whole* selected body union, exact A/B cores and neck/slabs, local fills, collar obligations, foreign Stage-1 and the whole sphere framing, in the given native control room. Own Stage-1 is intentionally not claimed disjoint at the seam disk itself (it contains that disk). |
| 41 | Removes the profile premise of 36/77: on one fixed D and given mixed hit, selects the actual partner Case-A seam point, obtains actual V2 sphere, regular native base turn with radial separator and exact full attaching-region parameterization, and actual sphere-clear wide departure on the identical x and j. |
| 42 | Given an actual original p, existentially chooses one positive-genus D via the already verified closed ChildA corridor reservation; preserves original p transport, body certificate, whole reservation clearance, and constructs both actual meridian endpoints on D.B at D.f p.1 i, without a sphere/profile assumption. It does **not** assert unconditional habitation of p, nor that the reserved longitudinal corridor is already the full ChildA cap. |
| 43 | Actual disc-wide C² seam estimate bundle and smooth cutoff derivative bound, plus selectable determinant orientation correction. |
| 44 | Orientation-aware smooth join to the actual wide departure; proves the exact target core-entry type from one concrete compatible incoming annulus, not from a universally quantified provider. |
| 45 | Far angular low-torus foot avoids every literal selected body piece, using the full A/B attaching regions (not merely central circles). Compactness yields a positive exterior margin on that same body. |
| 46 | Reflects the entire normal parameter of a regular annulus while preserving both closed and open carrier images exactly. |
| 47 | Exact three-piece incoming assembly plus native wide departure, giving the actual `CdxUltra25WideCoreEntryCap B x ((B.branch x).bB j)` **conditional on the remaining two regular middle pieces**, their actual full seam equalities, separation, clearance and controlled common room. |

**Residual/next dependency:** The full smooth torus leg from the selected wide departure to a low positive-radius torus seam, and the regular native seam connector between that leg and the certified base-turn annulus, must be instantiated on the same D.B/x/j. In particular the middle images need the actual closed body-union/exact-core clearance, their joint open/closed separation, and exact *all q* frame equalities. The whole torus leg cannot be inferred from the far angular foot alone; the route near the small-angle departure needs its own proof. The external ChildBAnn_02A0 and 02A1 are compiled read-only; at this audit no 02A2/02A3 oleans were present. Neither draft is imported as a proved full seam model. The existing compiled Cdx25B_76/77, 82, 85–89 strengthen the native radial, room and budget data. No assumption of a retired ChildA shell spec, no V15 Slot-3 adapter, no assertion of positive-genus existence without actual input p, and no final positive-genus ChildB cap or generalization to all legal upstream inputs is made.

### C. Queue, ownership and audit

Final command (all Lean work performed via the prescribed queue):

```zsh
zsh ../tmp/lean_slot_exec.sh env PATH="/Users/zeng/.codex/.chatgpt-projects/g-p-6ad1415d97d4819196422fe58fd19182/toolchains/lean-4.35.0-darwin_aarch64/bin:$PATH" lake build Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D
```

**exit 0; Build completed successfully (4563 jobs).** 48 owned modules (47 numbered modules + aggregate), 14 new numbered modules, 23 new audited public proofs, 89 distinct aggregate proof-dependency reports; all exactly `[propext, Classical.choice, Quot.sound]`. All 48 owned module traces contain zero target warnings/errors, all have oleans, all are under 600 lines (maximum 272), and all pass the raw forbidden-word scan. Unrelated imported-project replay warnings are not counted as target warnings. Only Cdx25B2 sources and this designated report were written; no frozen files, Inv2, Pillar B, Frontier_Swarm, S31S, ChildBAnn, Cdx25B, CdxUltra25, Cdx25P1, GPTLead29 or R2B source modifications.

#### Complete current owned-module SHA256 and proof list

| Module suffix after `BKKPR15_16Stage4_SwarmP1AF3_` | SHA256 | Lines | Target warnings |
|---|---|---:|---:|
| `Cdx25B2_01_AnnulusReparam4D.lean` | `d49437af4ed49a152866e5d63159c1ff3e6809790c1b3f980c8871444c43c616` | 90 | 0 |
| `Cdx25B2_02_AnnulusSeam4D.lean` | `bded5085eef88e2e5b25dcc1a88c91dd1efcc65671f9760db0f5cf3a57c6e14b` | 246 | 0 |
| `Cdx25B2_03_TwoSheetDoublePoints4D.lean` | `2aea49b809ad42ffc9603d1012978c5e4cffc54ffb0ec15d9dca0c1eb5e08f0b` | 139 | 0 |
| `Cdx25B2_04_CollarThinAndArrivalRoom4D.lean` | `91a2423fb22a2eb08165ea7a924f90dcfe5654b7018ae27d61e29b934725a8c0` | 106 | 0 |
| `Cdx25B2_05_WideExitJoin4D.lean` | `17b54809d62765edcc0bfdd77a6e567133b35bcf2825dc6be9b133df8790cf10` | 93 | 0 |
| `Cdx25B2_06_UniformSphereCapThin4D.lean` | `e86ed3fe73e6fecdff4e3d2a7644f807fea4d63354adde581251fba24aa5dbb7` | 115 | 0 |
| `Cdx25B2_07_SphereV2Refinement4D.lean` | `6b92071efbf9b938765e841a5f76e6a73f9bdd7688b345dfe78acf59894be6a1` | 196 | 0 |
| `Cdx25B2_08_LocalQuarterTurn4D.lean` | `bc1c92da9ffa2cb4aa1fb53d03720dfdd22c86e65143da80b3134a81998fdfe7` | 206 | 0 |
| `Cdx25B2_09_ActualSphereTurn4D.lean` | `d8e6b8abbc911a911f4ab82793a6f93259e89531a20eeed2f722dab1ac1b7e7a` | 165 | 0 |
| `Cdx25B2_10_HorizontalArrivalCap4D.lean` | `51a85f8a150cf8e79311787edb494540a91fd93200f6b80f868af10c371d665c` | 197 | 0 |
| `Cdx25B2_11_NeckCenterline4D.lean` | `eb920b410470734560b708e8fe4ec45be493ff0039482c181d198d293d30d3c9` | 70 | 0 |
| `Cdx25B2_12_PunctureGeometryReduction4D.lean` | `c12e41b5a1017c389350eeced8eaf7d6b0b60e5d670eb5dc4719943c345d698c` | 106 | 0 |
| `Cdx25B2_13_SelectedWideExitSeam4D.lean` | `2d58c114fe08e29e45ad7badc5dc449ad8b326404a9b025b31ac8eec8ecbe842` | 68 | 0 |
| `Cdx25B2_14_StandardHorizontalFrame4D.lean` | `67dcc19f98c09298975492370e5bc849c77f9a8c5e2d83894e5c529f390df481` | 120 | 0 |
| `Cdx25B2_15_RegularSphereParam4D.lean` | `a41d7494db8cdb65e707642dae236680df2857ceaecab4391132146974541439` | 163 | 0 |
| `Cdx25B2_16_PunctureSheetTransport4D.lean` | `9630070ab5be9d839c09a917642d102595f650c4824af92b82a92c65540c70c2` | 138 | 0 |
| `Cdx25B2_17_ExactPunctureBoundary4D.lean` | `981735d9412a417b4986e002c3cc7cd21293d9bdffa517cb6eeb30a7fd6daea3` | 113 | 0 |
| `Cdx25B2_18_RelativeFrameContraction4D.lean` | `1aef2cbcd90d57c1d412a39c38e50ccf8578e52a501f110dc5144eceeac21f1d` | 163 | 0 |
| `Cdx25B2_19_ActualFrameTransition4D.lean` | `dcf8dad2fcf39637c42474607374bd978dcd6cba04175498819080771f739e2e` | 101 | 0 |
| `Cdx25B2_20_RelativeFramePatch4D.lean` | `d9a297703e05d0d7dfde5657fe58b61a95b3b7521a5e99c161ce5148d9735aa4` | 198 | 0 |
| `Cdx25B2_21_ActualNeckFrame4D.lean` | `1b1b9111ff820f1cf924a3237ec8c57eb008ecea06a904ad35021c6b2b0abdd8` | 112 | 0 |
| `Cdx25B2_22_PunctureInteriorClear4D.lean` | `945b8253e7100d8485b137d80d9c350431d07e0ef05fdef67b098af24c43c3d0` | 64 | 0 |
| `Cdx25B2_23_ThresholdHandoff4D.lean` | `bdbb37b38f70af6f769c881122c86b230fdd0b5937373cd19a0e9d7ba34b0703` | 84 | 0 |
| `Cdx25B2_24_ClosedLocBaseTurn4D.lean` | `0668915566faf3e7704aac1d181e7b03bc501e8de3036633b28884d8168f8751` | 171 | 0 |
| `Cdx25B2_25_NeckFrameExactPatch4D.lean` | `80e53819eca3eebead3dc510f52b4882267de2b7b50eae7b97c2da97b4fec910` | 141 | 0 |
| `Cdx25B2_26_FullPunctureShellClear4D.lean` | `d757815bc0c3d495cd50576aa9d42d93fa13b6cbf6c9517c90a1c7e07d7d3945` | 93 | 0 |
| `Cdx25B2_27_PunctureFrameGluing4D.lean` | `19638daf7ec5514ec4d6f8fc7d2986f0879d60d830e1ef6523b6fbfc479574bc` | 272 | 0 |
| `Cdx25B2_28_ExactPunctureCap4D.lean` | `ba4303ef65708c3323fd791476b154978c65c335e41f5158bf73151e68b069fd` | 216 | 0 |
| `Cdx25B2_29_RawStereoInputs4D.lean` | `7e811c650f84c7290dc90f7bf6be85237f48ae954c2c48309176936b224d7098` | 165 | 0 |
| `Cdx25B2_30_RawToV2Sphere4D.lean` | `a167fb02f847cd296eb289456abd310bf06f4a707c27e50fed8a75ce51f8fcb0` | 221 | 0 |
| `Cdx25B2_31_ActualRawSphere4D.lean` | `836d17e8ea3fcdc87ae1c9005e5a7b655139f82591d6ea558e7bab5706cc633e` | 104 | 0 |
| `Cdx25B2_32_StereoProfileCharts4D.lean` | `b2741b0f6b018734cf2b8b51e151fd036666841a431e26317d6d67c96c247682` | 192 | 0 |
| `Cdx25B2_33_OnlyStereoResidual4D.lean` | `0a9bc5fed154cd3d86dfa9b51959ac4c7bf350b03189e13bf9df4aee451da8ff` | 36 | 0 |
| `Cdx25B2_34_DualSphereClosure4D.lean` | `b54739b6294b3b886927b9f5c92a6f8e1d8b27bf887d4f1d8bc4c7f272887e6d` | 62 | 0 |
| `Cdx25B2_35_SeamBudget4D.lean` | `0c81d4cfc18b12d9a990a03fd07f8438d3763beabbb4173c2300c1315b30cf59` | 144 | 0 |
| `Cdx25B2_36_SelectedMixedGeometry4D.lean` | `c608ad2fadd3aa6be50f81018ea46c667b62214f7c51120597d9124f4e1e9b2e` | 80 | 0 |
| `Cdx25B2_37_FlippedCoreEntry4D.lean` | `6ae69bc2754aba57061d2526546d91ff541fd497d2572ee8d6ea0ee0ed1d8ee3` | 135 | 0 |
| `Cdx25B2_38_NativeSeamTransition4D.lean` | `f7cf2f59e8f49113852ef87ed305b08fbd2bec81f759f15245486568c58a9dd5` | 131 | 0 |
| `Cdx25B2_39_SeamObstacleReserve4D.lean` | `4bbfff9d26fe3e66ead0238fdb82823c65f915ed898325e6c659eb914d7b39df` | 143 | 0 |
| `Cdx25B2_40_NativeSeamBox4D.lean` | `b7ff349a0fa6cc5247868c8fa0a4f01f82714fcd687f8ab6d51b5f5b0fe3ae36` | 137 | 0 |
| `Cdx25B2_41_ActualMixedNativeEndpoints4D.lean` | `ffc1f741a6455f6d8a0d9048649e9c67c8788f02b7ab5fe1723646b042b4abb9` | 92 | 0 |
| `Cdx25B2_42_ReservedPositiveNativeEndpoints4D.lean` | `5c44851d376af84ef59dde607f6f50a6bcc7db9be05cb654c5f3a3be6ccd1a6e` | 101 | 0 |
| `Cdx25B2_43_SeamModelParameters4D.lean` | `b4dbba96bafaf5d2c0184731f48a975c89f35828046f1b1d8ded98e9161170ef` | 96 | 0 |
| `Cdx25B2_44_FlippedWideIncoming4D.lean` | `a24af1b33ec279641ccc126dbb591de07c195de64cd769f57a5bfdea379ace5f` | 187 | 0 |
| `Cdx25B2_45_FarTorusBodyClear4D.lean` | `c9282583905cfab7fda194f49c12c6270e2ec8e43607724d3fb3149429733b23` | 153 | 0 |
| `Cdx25B2_46_FullFrameAnnulusFlip4D.lean` | `dcf474391d9a5c1ad9d58339fcf619f89d6a26e0da0af0a3218217e2e79f9a9a` | 72 | 0 |
| `Cdx25B2_47_ThreePieceCoreEntry4D.lean` | `db91359ddc7b58e095e6b94b6f2c891e4eef03de252b1aad768a902bf14ce44d` | 109 | 0 |
| `Cdx25B2_CloseDualSphereAndTurn4D.lean` | `81ce7f11639dd5c7f9c004b2f962ab32ad81d62d6ca70f1edcb532fe8fd368ff` | 152 | 0 |

The exact public declarations audited in the aggregate are listed verbatim below, including the old declarations and all 23 new proof declarations.

#### Verbatim final aggregate dependency output

```text
ℹ [4563/4563] Built Poincare4DModern.Core.BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D (8.4s)
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:62:0: 'Poincare4DModern.Core.cdx25B2_radScale_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:63:0: 'Poincare4DModern.Core.cdx25B2_radScale_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:64:0: 'Poincare4DModern.Core.cdx25B2_radAffineDom_open' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:65:0: 'Poincare4DModern.Core.cdx25B2_radAffine_norm' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:66:0: 'Poincare4DModern.Core.cdx25B2_radAffine_snd' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:67:0: 'Poincare4DModern.Core.cdx25B2_radAffine_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:68:0: 'Poincare4DModern.Core.cdx25B2_radAffine_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:69:0: 'Poincare4DModern.Core.cdx25B2_precomp_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:70:0: 'Poincare4DModern.Core.cdx25B2_at_radius' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:71:0: 'Poincare4DModern.Core.cdx25B2_param_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:72:0: 'Poincare4DModern.Core.cdx25B2_join_annuli' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:73:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_finDP_half_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:74:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_half_core_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:75:0: 'Poincare4DModern.Core.cdx25B2_twoSheet_core_fields' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:76:0: 'Poincare4DModern.Core.cdx25B2_exists_thin_half_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:77:0: 'Poincare4DModern.Core.cdx25B2_arrival_room' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:78:0: 'Poincare4DModern.Core.cdx25B2_join_wide_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:79:0: 'Poincare4DModern.Core.cdx25B2_thin_sphere_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:80:0: 'Poincare4DModern.Core.cdx25B2_exactDualCore_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:81:0: 'Poincare4DModern.Core.cdx25B2_sphereArrivalObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:82:0: 'Poincare4DModern.Core.cdx25B2_sphereV2_of_centerline' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:83:0: 'Poincare4DModern.Core.cdx25B2_local_quarter_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:84:0: 'Poincare4DModern.Core.cdx25B2_actual_sphere_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:85:0: 'Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:86:0: 'Poincare4DModern.Core.cdx25B2_neck_centerline_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:87:0: 'Poincare4DModern.Core.cdx25B2_sphereV2_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:88:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_geometry' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:89:0: 'Poincare4DModern.Core.cdx25B2_join_selected_wide_exit' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:90:0: 'Poincare4DModern.Core.cdx25B2_rotated_cap_coreMap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:91:0: 'Poincare4DModern.Core.cdx25B2_rotated_att_coords' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:92:0: 'Poincare4DModern.Core.cdx25B2_horizontal_arrival_cap_standard_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:93:0: 'Poincare4DModern.Core.cdx25B2_local_sphere_coordinates' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:94:0: 'Poincare4DModern.Core.cdx25B2_lift_sphere_param_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:95:0: 'Poincare4DModern.Core.cdx25B2_puncture_finDP' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:96:0: 'Poincare4DModern.Core.cdx25B2_puncture_dp_in_balls' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:97:0: 'Poincare4DModern.Core.cdx25B2_puncture_twoBall' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:98:0: 'Poincare4DModern.Core.cdx25B2_exact_puncture_boundary' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:99:0: 'Poincare4DModern.Core.cdx25B2_cap_of_puncture_map' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:100:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_one' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:101:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:102:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_core' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:103:0: 'Poincare4DModern.Core.cdx25B2_transition_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:104:0: 'Poincare4DModern.Core.cdx25B2_transition_normal_inj' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:105:0: 'Poincare4DModern.Core.cdx25B2_contractFrame_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:106:0: 'Poincare4DModern.Core.cdx25B2_actual_frame_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:107:0: 'Poincare4DModern.Core.cdx25B2_relative_frame_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:108:0: 'Poincare4DModern.Core.cdx25B2_actual_neck_chart' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:109:0: 'Poincare4DModern.Core.cdx25B2_swapArrival_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:110:0: 'Poincare4DModern.Core.cdx25B2_puncture_interior_avoids_closed_patch' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:111:0: 'Poincare4DModern.Core.cdx25B2_punctured_core_clear_shell' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:112:0: 'Poincare4DModern.Core.cdx25B2_threshold_to_s32' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:113:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_chosen_geometry' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:114:0: 'Poincare4DModern.Core.cdx25B2_closedLoc_base_turn_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:115:0: 'Poincare4DModern.Core.cdx25B2_closedLoc_segment_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:116:0: 'Poincare4DModern.Core.cdx25B2_radial_frame_cutoff' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:117:0: 'Poincare4DModern.Core.cdx25B2_neck_exact_frame_patch' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:118:0: 'Poincare4DModern.Core.cdx25B2_full_puncture_shell_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:119:0: 'Poincare4DModern.Core.cdx25B2_product_param_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:120:0: 'Poincare4DModern.Core.cdx25B2_glue_puncture_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:121:0: 'Poincare4DModern.Core.cdx25B2_exact_puncture_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:122:0: 'Poincare4DModern.Core.cdx25B2_v2_from_raw_and_stereo' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:123:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_raw_stereo' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:124:0: 'Poincare4DModern.Core.cdx25B2_rawSphere_of_s31s' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:125:0: 'Poincare4DModern.Core.cdx25B2_rawSphere_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:126:0: 'Poincare4DModern.Core.cdx25B2_stereo_charts_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:127:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2_of_profile' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:129:0: 'Poincare4DModern.Core.cdx25B2_stereo_profile_piece' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:130:0: 'Poincare4DModern.Core.cdx25B2_dualSpherePieceV2' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:131:0: 'Poincare4DModern.Core.cdx25B2_seam_radii_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:132:0: 'Poincare4DModern.Core.cdx25B2_seam_thin_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:133:0: 'Poincare4DModern.Core.cdx25B2_seam_radial_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:134:0: 'Poincare4DModern.Core.cdx25B2_mixed_hit_sphere_and_turn' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:135:0: 'Poincare4DModern.Core.cdx25B2_wide_coreEntry_of_flipped_annulus' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:136:0: 'Poincare4DModern.Core.cdx25B2_native_seam_transition' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:137:0: 'Poincare4DModern.Core.cdx25B2_native_seam_radial_separation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:138:0: 'Poincare4DModern.Core.cdx25B2_seamFixedObs_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:139:0: 'Poincare4DModern.Core.cdx25B2_native_seam_disk_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:140:0: 'Poincare4DModern.Core.cdx25B2_prod_box_subset_open' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:141:0: 'Poincare4DModern.Core.cdx25B2_native_seam_clear_box' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:142:0: 'Poincare4DModern.Core.cdx25B2_fixed_mixed_native_endpoints' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:143:0: 'Poincare4DModern.Core.cdx25B2_reserved_positive_native_endpoints' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:144:0: 'Poincare4DModern.Core.cdx25B2_seam_flip_orientation' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:145:0: 'Poincare4DModern.Core.cdx25B2_seam_estimate_data' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:146:0: 'Poincare4DModern.Core.cdx25B2_wide_join_flipped_incoming_at' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:147:0: 'Poincare4DModern.Core.cdx25B2_wide_coreEntry_of_flipped_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:148:0: 'Poincare4DModern.Core.cdx25B2_far_torus_foot_clear_body' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:149:0: 'Poincare4DModern.Core.cdx25B2_far_torus_foot_body_margin' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:150:0: 'Poincare4DModern.Core.cdx25B2_regular_annulus_flip' depends on axioms: [propext, Classical.choice, Quot.sound]
info: Poincare4DModern/Core/BKKPR15_16Stage4_SwarmP1AF3_Cdx25B2_CloseDualSphereAndTurn4D.lean:151:0: 'Poincare4DModern.Core.cdx25B2_coreEntry_of_three_piece_incoming' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
Build completed successfully (4563 jobs).
```
