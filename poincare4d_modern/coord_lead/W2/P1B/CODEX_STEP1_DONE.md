# CODEX_STEP1_CLOSE — CLOSED: literal rich P1, unconditional Step 1, frozen hP1B_v3

**2026-12-08 GMT+8 — Rich Step 1 k = 2 → 1 → 0.** The final exact
literal rich P1 is unconditional over the **arbitrary originally supplied P0**,
not a fresh replacement witness. Rich P3-pre (13) and rich P2 (34, via the
independently compiled Ultra 56 theorem) are also unconditional.
The immutable defective old P1_v2 interface is neither modified nor used
as a premise. All three actual rich pieces are assembled by the frozen
`p1bStep3_p181s3_step1_of_rich_pieces` and
`p1bStep3_p181s3_hP1B_v3_of_rich_pieces`.

## Exact certified final theorems

```lean
Poincare4DModern.Core.cdxS1_graftEnvOfReady_uncond :
    CdxUltra3AGraftEnvOfReady
Poincare4DModern.Core.cdxS1_piece1Rich_uncond :
    P1BStep3P181S3_S1_Piece1Rich
Poincare4DModern.Core.cdxS1_piece2Rich_uncond :
    P1BStep3P181S3_S1_Piece2Rich
Poincare4DModern.Core.cdxS1_clearSrawRich_uncond :
    P1BStep3P181S3_S1_ClearSrawRich
Poincare4DModern.Core.cdxS1_step1_uncond :
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus
Poincare4DModern.Core.cdxS1_hP1B_v3_uncond :
    Poincare4DModern.Core.hP1B_v3
```

## Closure mechanism

* 26–32 implement the arbitrary raw-sphere equator slide: exact
  two-factor meridian scaling, common normal shrinking, punctured-meridian
  annulus transfer to the balanced complementary cap, a fresh precompact
  seam wholly contained in the old internal MVF, and an exact bijection
  of scaled central double points with preservation of signs and balance.
  The resulting raw carrier and MVF are both subsets of the originals.
* 32 feeds the compact virtual-parent obstacle to this construction,
  eliminating the arbitrary-input source guard completely.
* 33 independently certifies an actual simultaneous negative Stage-6
  graft on that arbitrary-input thinned packet.
* 34 imports the verified full rich P2 and proves the endpoint with only
  the live-graft environment premise left.
* 35 constructs this remaining environment using the now-compiled
  P1Graft single-handle resolution and post-graft transport. It follows
  the paired Ultra lane's per-tower adapter: the same actual local
  replacements and meridians are passed to the simultaneous graft,
  including exact chart preservation for the compact pullbacks. The
  per-tower environment is assembled globally, and 24's carrier-monotone
  rebasing yields literal rich P1 over the original input. The frozen
  rich assembly closes Step 1 and hP1B_v3 with no residual premises.

## Final build

```zsh
zsh ../tmp/lean_slot_exec.sh zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/OAI_SwarmP1BDirect_Step3_CdxS1_35_CloseRichStep1_4D.lean
```

**Exit 0, zero warnings.** Exact verbatim final output:

```text
'Poincare4DModern.Core.cdxS1_piece1Rich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_readyEnv_of_resolvedFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_graftEnvOfReady_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Fresh acceptance recheck (2026-12-08 04:24:46 MYT)

The existing final closure was independently revalidated against the current
workspace. The prescribed queued single-target command was run serially
for `13_CloseRichP3_4D.lean`, `34_RichP2ReadyEnvEndpoint4D.lean`, and
`35_CloseRichStep1_4D.lean`, with **exit 0 for all three and zero warnings**.
Every one of their 13 printed declarations depends only on
`[propext, Classical.choice, Quot.sound]`. The final five verbatim output
lines reproduced the final-build block above exactly. The other two
unconditional rich-piece lines (verbatim) were:

```text
'Poincare4DModern.Core.cdxS1_clearSrawRich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece2Rich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
```

All 36 exclusive-prefix Lean sources (including the two 06 modules)
are below 700 lines, have no banned whole-word tokens, and have current
`.direct` objects. All 36 source/object SHA-256 pairs match the existing
manifest entries, including after the fresh rebuilds. All eight recorded
read-only paired-lane source/object SHA-256 pairs also match.

The frozen wiring was inspected: `p1bStep3_p181s3_hP1B_v3_of_rich_pieces`
calls `p1bStep3_p181s3_hP1B_v3_of_step1_only`, which feeds the already
closed Steps 0, 2, 3 and the exact Step 1 into
`p1bStep3_prop181_hP1B_v3_of_steps0123`. No frozen Lean source needed
changes. The literal old Piece1V2 interface remains obstructed; closure
is via the requested rich interface, not that obsolete target.
This is a Lean acceptance result, not a claim that the independent
Claude lead gate has been performed.

### Revalidation of the completed retargeted mission (2026-12-08 04:26:44 MYT)

On the subsequent CODEX_STEP1_CLOSE request, the existing completed proof
was located and rechecked rather than duplicated. The same three queued
single-target builds (13, 34, 35) again returned exit 0, zero warnings, and
the same 13 axiom lines as above. Exact **named** source/object pairs
were verified against the manifest for 36/36 exclusive-prefix modules,
with maximum source length 413 lines and zero forbidden whole-word tokens.
The eight listed paired-lane source/object pairs also match. No Lean
source was changed in this revalidation. The final status remains
**rich Step 1 k = 0**, with the unconditional frozen endpoint
`cdxS1_hP1B_v3_uncond`; the old obstructed interface is superseded
only by the explicitly requested rich interface.

### Current continuation file manifest (26–35)

All ten source files: fewer than 700 lines, current direct objects, strict
whole-file banned-token scan clean. Each individually passed the required
single-target queue with exit 0, zero warnings. Only exclusive-prefix
sources and this report were written.

| Source suffix | Lines | Source SHA-256 | Direct .olean SHA-256 |
|---|---:|---|---|
| `26_EquatorSlideCollarPrep4D.lean` | 79 | `3358119cede3141cd9f1c63ffcfe6fd0d4b505c5a4aba7003a32412dea8df888` | `e5d515a3572fd6aee785c055529f3fa77c5dc08341b4d59d99e0da8da66f964f` |
| `27_MeridianSlideFit4D.lean` | 106 | `462865d65ef54d15f8c9364eb5da5ebe2ebda9589b1b1034c27908b637ca50e7` | `880dc27ddcbb75a87ff3ab22f783664767d24d126ce9b1fcc3ac47a5e06fd082` |
| `28_EmbeddedMeridianSubcap4D.lean` | 121 | `8e594c57e007319d88b0484f46934954698cbf02b354732cba7b19533ef8fe5a` | `faac5c88f697a36f6f85a909696784b547736cf6217ff50d3b2f67bae1d6b827` |
| `29_ScaledCentralIntersections4D.lean` | 139 | `7b7195fa2b7dbd126bab4350c6ca51bca8744411c4ff97fdb72a23c721bc50d9` | `79b12ebb65532333805627cc908151249c47ef0b88a344b7693e0ab6c528537d` |
| `30_LocalSlideCap4D.lean` | 125 | `1bcfc61dd9ca87f2db1de300bec0ae84d34bbc99488a0c4670a72076b0905f6e` | `a15bf5b55442e7f397394f7e79cbcf066bd1669bde8862802b49c64cba31c24e` |
| `31_PuncturedMeridianTransfer4D.lean` | 284 | `6b78df353fac6e03b5654c9022ea60f16b9d8d5070b05453154e922014822f2a` | `482339ebe243e8416531d44f6d6e40034d242b449613454aa0ea4b8e4d444774` |
| `32_CloseEquatorSlide4D.lean` | 240 | `c541dc565c81142f68063be14da63107c16cce7cd5f32dc106305ee43f608efa` | `f10be891d48ee9f55d15b483372693fb340a31a77fe7043e63df8e35062d9003` |
| `33_ArbitraryInputGraft4D.lean` | 60 | `260eab196ec7b23dabbe72ea5d8ff9ce97f67846818d0be4b766e0f05edebbf0` | `77553fb7eb2f80d5439af58413d51d55ee4e548eb961bcf00765358cc924520d` |
| `34_RichP2ReadyEnvEndpoint4D.lean` | 29 | `56c3b1218aff727819816491284f412bb4bd2d04a331d8993158a1c1cd64e439` | `d07d9ed81ad27fc5cbe5a9318f7f95cf8ba38dd68a462a693a7e55a43e05175a` |
| `35_CloseRichStep1_4D.lean` | 88 | `a178002b1b2e9672fef852ca58eea1c794acd04406212ac95c8d4bf587aa8f46` | `6a8b08d0ec130137a456f3bb387b50abe53e8536dda1be47e62fe596640b50ba` |


### Read-only paired-lane closing dependencies (source/object hashes)

| Source suffix | Source SHA-256 | Direct .olean SHA-256 |
|---|---|---|
| `P1Graft_01A_Body5AndProjClear4D.lean` | `cf71c838f80312e67a5a81519b90e269600b46f83965133cdf2d85d863795d8c` | `18b091173c9d3245257adc5f261746e5fad0f1b2a238309ffbedc0afda437888` |
| `P1Graft_01B_SubGropeFactory4D.lean` | `2b20f7d4e18a22c634d5e857184d7786962822cf33057f440758ed339a93be3b` | `08b25f8a866a3146d5fdab35bbe9741f7a2b69866eca6bab78186ae685bbf1db` |
| `P1Graft_02_ResolveSingleHandle4D.lean` | `c12479fa5c2aa26005f7f1a4d56d901e8d4a8c77640766d382e2be708416cfcb` | `60467225b780b6bad9a41e72640dcfb7f646de445f488b97a2dafc905a01bda8` |
| `P1Graft_03_PostGraftEnvTransport4D.lean` | `67c76032035a4666fbdbfab7fd8a2a5a54bd34a48982a37bb4450d0e54d78689` | `23fa6d153145b70065edcde516529eceef85bda9899db6a196e44d9406845498` |
| `CdxUltra3A_65_ForeignGraftRoom4D.lean` | `996c648604087ff36b7e383fe0fdc2bec481e6481a4ce104c125de20753d4792` | `21a17f1bc9312f561cbccfb73e5a165e285bc2452a23aba8b4a5f7bff122b77e` |
| `CdxUltra3A_66_P1GraftResolvedFamily4D.lean` | `159eb87686423d8c07f88470a219341f58863350eb6f9fe58fc21d93dea8ecc5` | `ef8467f1716c1c2479dcc21f3ed7cc2b3894bf85d57889f68682ae3a8f8220ba` |
| `CdxUltra3A_68_PerTowerEnvAssembly4D.lean` | `ee90559a73aa96832bf2200c13962c8d3ddf9fad145ac10dfdc3a65e9323d411` | `a217598b85b927c3225393d6c1faecfd2c4f2bb543b4fb6bc51c65d575723486` |
| `CdxUltra3A_56_RichPiece2Endpoint4D.lean` | `39d84b65e3878e0f61900c289998754be130087ccff199f083ba57c16a560245` | `d9fd71af5c2edc04afaf329c8cda0a45c6a66517ba841b91428205060ee2d0f4` |


**Handoff:** Lean closure for the retargeted rich interface is complete.
Final certification is the output above, not the existence of a source
draft. Claude lead may now perform its external gate on the exact
unconditional frozen theorem. Historical checkpoints below are retained
for provenance; their open-status statements are superseded by this
final closure.

---

# CODEX_STEP1_CLOSE — rich Step 1 k = 1 (one linked environment remains), 2026-12-08

**Genuine progress:** rich P3 is closed (13), the arbitrary-input
equator slide and guarded parent thinning are closed (32), and rich P2
is unconditionally closed through the independently compiled 56 endpoint
(verified locally by 34). The remaining rich P1 premise is precisely
`CdxUltra3AGraftEnvOfReady`; there is no remaining arbitrary-P0
source-guard hypothesis. The original frozen defective P1_v2 statement
has not been altered.

Module 33 also establishes genuine simultaneous Stage-6 replacement
charts and rebuilt towers over **any supplied P0**, with clean-room
equality and both raw-carrier monotonicity statements. This is stronger
than the prior fresh-witness-only graft and is not yet the linked
exterior-dual theorem.

Exact compiled endpoint signatures:

```lean
cdxS1_piece2Rich_uncond : P1BStep3P181S3_S1_Piece2Rich
cdxS1_step1_of_piece1Rich_only :
  P1BStep3P181S3_S1_Piece1Rich → P1BStep3Prop181_Step1_Half1Height2AndR6Minus
cdxS1_piece1Rich_of_readyEnv_only :
  CdxUltra3AGraftEnvOfReady → P1BStep3P181S3_S1_Piece1Rich
cdxS1_step1_of_readyEnv_only :
  CdxUltra3AGraftEnvOfReady → P1BStep3Prop181_Step1_Half1Height2AndR6Minus
cdxS1_hP1B_v3_of_readyEnv_only :
  CdxUltra3AGraftEnvOfReady → Poincare4DModern.Core.hP1B_v3
```

The rich assembly now has **k = 1**, not k = 0. No unconditional Step 1
or frozen `hP1B_v3` is claimed at this checkpoint.

| Source suffix | Lines | SHA-256 (source) | SHA-256 (direct .olean) |
|---|---:|---|---|
| `33_ArbitraryInputGraft4D.lean` | 60 | `260eab196ec7b23dabbe72ea5d8ff9ce97f67846818d0be4b766e0f05edebbf0` | `77553fb7eb2f80d5439af58413d51d55ee4e548eb961bcf00765358cc924520d` |
| `34_RichP2ReadyEnvEndpoint4D.lean` | 29 | `56c3b1218aff727819816491284f412bb4bd2d04a331d8993158a1c1cd64e439` | `d07d9ed81ad27fc5cbe5a9318f7f95cf8ba38dd68a462a693a7e55a43e05175a` |

Read-only rich-P2 dependency: `OAI_SwarmP1BDirect_Step3_CdxUltra3A_56_RichPiece2Endpoint4D.lean`, source SHA-256 `39d84b65e3878e0f61900c289998754be130087ccff199f083ba57c16a560245`, direct .olean SHA-256 `d9fd71af5c2edc04afaf329c8cda0a45c6a66517ba841b91428205060ee2d0f4`.


Both modules 33–34 passed the required queued single-target build with
exit 0, zero warnings, and clean banned-token scan.

Verbatim final output:

```text
'Poincare4DModern.Core.cdxS1_arbitrary_input_guarded_stage6_graft' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_readyEnv_and_piece2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_of_readyEnv_and_piece2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece2Rich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_piece1Rich_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_readyEnv_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_of_readyEnv_only' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

# CODEX_STEP1_CLOSE — arbitrary-input equator slide CLOSED (2026-12-08 GMT+8)

**New unconditional closure:** the exact `CdxS1EquatorSlide` and
`CdxS1GuardedParentThinning` are both proved. This removes the
arbitrary-input source-domain gate for literal rich P1. The theorem
`cdxS1_piece1Rich_of_readyEnv_only` now has just ONE hypothesis:
`CdxUltra3AGraftEnvOfReady`. It does not use a fresh substitute for the
supplied P0. The still-required environment construction is not claimed
closed by this milestone.

Module `OAI_SwarmP1BDirect_Step3_CdxS1_32_CloseEquatorSlide4D.lean` constructs the actual balanced transferred annulus,
embedded small meridian, precompact seam contained in the old internal
carrier, full carrier monotonicity, exact Stage-2 hit uniqueness and
transversality, plus the simultaneous normal thinning of the planar patch.
The new internal MVF misses the arbitrary closed guard.

Build: required queued single target, exit 0, zero warnings, banned-token
scan clean. 240 lines.
Source SHA-256: `c541dc565c81142f68063be14da63107c16cce7cd5f32dc106305ee43f608efa`.
Direct .olean SHA-256: `f10be891d48ee9f55d15b483372693fb340a31a77fe7043e63df8e35062d9003`.

Verbatim:

```text
'Poincare4DModern.Core.cdxS1_equator_slide_local' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_equatorSlide_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_guardedParentThinning_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1Rich_of_readyEnv_only' depends on axioms: [propext, Classical.choice, Quot.sound]
```

The independently compiled `CdxUltra3A_56_RichPiece2Endpoint4D` is now
also present and exports `cdxUltra3A_piece2Rich_uncond` with the allowed
axioms. Local endpoint wiring is in progress.

---

# CODEX_STEP1_CLOSE — modular equator-slide continuation (2026-12-08 GMT+8)

The literal rich P1, not the obsolete vacuous factory, remains the target. Modules
26–31 are independently compiled geometric advances toward unconditional
carrier-monotone parent-guard thinning. They reuse the verified
`exists_punctured_merid_contr_cap_ST` rather than reconstructing its long
seam gluing proof.

* **26**: radial zoom preserves both raw carriers exactly and makes the
  complementary collar injective against the entire immersed cap, keeping signs and balance.
* **27**: the meridian core meets the tower only at its central hit; the
  small central box and whole exterior annulus admit a common positive
  normal-width bound, clearing a closed obstacle and the tower respectively.
* **28**: exact independent base/normal rescaling of an embedded cap,
  including the normal reversal needed by the circle-inversion gluing.
* **29**: an explicit scaling equivalence of ordered double points
  proves finiteness, transversality, triple-freeness, and equality of
  algebraic self-intersection sums for the actual new cap.
* **30**: local-map-to-smooth-cap extension retains every handle germ;
  arbitrary common normal thinning retains the old common boundary and
  all balanced intersection properties.
* **31**: actual punctured-meridian transfer: constructs the balanced
  complementary cap with the new small-meridian boundary. Its whole
  framing misses the protected tower, and its open framing misses the
  whole small meridian. The full carrier is contained in the two old
  cap carriers and the old seam. This is not just a conditional
  assertion of a new geometric gluing kernel: the existing verified
  punctured-meridian theorem supplies the gluing.

## Verified continuation audit

Each listed file was compiled through the mandated single-target queue,
exit 0, zero warnings. The direct object is current. No frozen or other
lane source was edited. The modular final carrier/seam assembly is not
yet counted in this interim audit.

| Source suffix | Lines | Source SHA-256 | Direct .olean SHA-256 |
|---|---:|---|---|
| `26_EquatorSlideCollarPrep4D.lean` | 79 | `3358119cede3141cd9f1c63ffcfe6fd0d4b505c5a4aba7003a32412dea8df888` | `e5d515a3572fd6aee785c055529f3fa77c5dc08341b4d59d99e0da8da66f964f` |
| `27_MeridianSlideFit4D.lean` | 106 | `462865d65ef54d15f8c9364eb5da5ebe2ebda9589b1b1034c27908b637ca50e7` | `880dc27ddcbb75a87ff3ab22f783664767d24d126ce9b1fcc3ac47a5e06fd082` |
| `28_EmbeddedMeridianSubcap4D.lean` | 121 | `8e594c57e007319d88b0484f46934954698cbf02b354732cba7b19533ef8fe5a` | `faac5c88f697a36f6f85a909696784b547736cf6217ff50d3b2f67bae1d6b827` |
| `29_ScaledCentralIntersections4D.lean` | 139 | `7b7195fa2b7dbd126bab4350c6ca51bca8744411c4ff97fdb72a23c721bc50d9` | `79b12ebb65532333805627cc908151249c47ef0b88a344b7693e0ab6c528537d` |
| `30_LocalSlideCap4D.lean` | 125 | `1bcfc61dd9ca87f2db1de300bec0ae84d34bbc99488a0c4670a72076b0905f6e` | `a15bf5b55442e7f397394f7e79cbcf066bd1669bde8862802b49c64cba31c24e` |
| `31_PuncturedMeridianTransfer4D.lean` | 284 | `6b78df353fac6e03b5654c9022ea60f16b9d8d5070b05453154e922014822f2a` | `482339ebe243e8416531d44f6d6e40034d242b449613454aa0ea4b8e4d444774` |


Verbatim final `#print axioms` output (26–31):

```text
'Poincare4DModern.Core.cdxS1_zoom_raw_external_collar' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_meridian_core_hit_only' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_meridian_center_avoids' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_meridian_slide_fit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_scaleBox_bij' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_embedded_subcap' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_scaled_central_intersections' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_cap_of_local_regular_map' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_normal_shrink_pair' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_transfer_punctured_meridian' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

# CODEX_STEP1_CLOSE — continuation: actual guarded Stage-6 graft, literal rich P1 still OPEN

**Status (2026-12-07 UTC / Dec 8 GMT+8):** Rich P3-pre remains unconditionally
closed by `cdxS1_clearSrawRich_uncond` (module 13). The continuation now
constructs **actual localized negative Stage-6 replacement charts and
rebuilt towers**, not just the identity base witness, over a fresh
guarded Step-0 packet. This is NOT yet the linked exterior-dual
environment and does not establish the literal arbitrary-input rich
Piece 1 or unconditional Step 1. Rich Step 1 still has two open pieces;
no atomic closure or decrement is claimed. The old P1_v2 obstruction is
unchanged.

## New compiled advances (18–25)

* **18_ThinProtectedMVF4D:** `cdxS1_thin_meridian_and_seam` shrinks the
  two caps by the SAME normal factor on their common boundary, retains
  their core maps and exact self-intersection balance, and replaces
  the seam by a precompact subroom. It clears the meridian framing and
  seam off a closed set missing the meridian core. With planar-patch
  thinning, `cdxS1_thin_MVF_of_core_clear` clears the entire internal
  MVF while keeping carrier monotonicity. The external cap is not
  required to miss this source-chart guard.
* **19_ParentCoreGuard4D:** forms the compact **ambient** parent-disk
  guard from the intersection of the virtual closed parent disks and
  the old compact chart-domain MVF. No use is made of the chart map
  outside its legitimate domain. This guard unconditionally misses
  the entire Stage-2 surface and F-patch core. The exact
  `cdxS1_thin_step0_parent_guard` supplies private source domains
  retaining all parent disks once the old meridian cores miss the
  guard, with the original clean and pi1 rooms and both required
  carrier inclusions.
* **20_KeptBodyClear4D:** proves the exact global kept-body decomposition
  by handle. `cdxS1_ambient_keep_of_local` upgrades the local 3–5
  body and surface clearances to clearance from **every** kept
  Stage 1–5 body, every positive Stage-6 support, and the collar.
* **21_ResolveGuardedOutlets4D:** calls the real compiled
  `routeB07C1_resolve_outlets` on every guarded prepared Stage-2
  lift, without additional per-outlet assumptions. Proves clearance
  of all other negative Stage-3 branches by the pairwise cone-room
  separation. `cdxS1_guarded_graftAt` fills the complete local
  Stage-6 graft packet, including ambient and protected-source fields.
* **22_GlobalGuardedGraft4D:** uses the canonical positive-handle to
  negative-Stage-5 equivalence to assemble the actual global replacement
  family, then the compiled Stage-6 graft chart assembly. In particular,
  `cdxS1_fresh_guarded_stage6_graft` is unconditional and returns a
  fresh Step-0 packet, a genuine `CdxS1GraftInput` on every tower,
  the rebuilt decomposition with exact replacement-stage family,
  and pointwise chart agreement on each replacement support.
  It imports the independently compiled fresh guarded Step-0
  constructor in `CdxUltra3A_30`. It does not claim that the
  arbitrary original P0's MVF is contained in those new chart images.
* **23_RebaseRichP1_4D:** `cdxS1_rebase_rich_piece1` transports the
  full literal rich Piece-1 witness from a carrier-monotone thinned
  P0 to the ORIGINAL P0, with the same clean rooms. The equality of
  those rooms and both carrier inclusions are used in the five
  dependent fields. Thus the conditional guarded-parent reduction
  respects the arbitrary supplied P0 rather than silently replacing it.
* **24_LiteralRichReduction4D:** exact conditional reduction from two
  precisely stated geometric kernels, the carrier-monotone guarded
  parent thinning and the live post-graft environment over guarded
  ready lifts:
  ```lean
  cdxS1_piece1Rich_of_guarded_kernels :
    CdxS1GuardedParentThinning →
    CdxUltra3AGraftEnvOfReady →
    P1BStep3P181S3_S1_Piece1Rich
  ```
  The conditional full Step 1 and frozen `hP1B_v3` wiring also compiles,
  using the already-proved rich P3 and the remaining rich P2 premise.

* **25_EquatorSlideReduction4D:** proves that the exact local equator
  slide, on every raw sphere and every closed obstacle missing the
  F-patch core, gives the arbitrary-input guarded parent thinning with
  unchanged clean rooms and both carrier inclusions. The compact
  parent guard from 19 is the actual obstacle supplied to that kernel.
  The final literal reduction is
  ```lean
  cdxS1_piece1Rich_of_equatorSlide_and_readyEnv :
    CdxS1EquatorSlide →
    CdxUltra3AGraftEnvOfReady →
    P1BStep3P181S3_S1_Piece1Rich
  ```
  Both hypotheses are genuine remaining geometric inputs, not
  discharged merely by their declarations.

## Precise outstanding obligations

The fixed-core normal shrink in 18 cannot by itself move an old meridian
core that intersects a virtual model disk. The appropriate independent
geometric move is an **equator slide**: shorten the meridian about the
unique Stage-2 transverse hit and transfer its exterior annulus to the
balanced complementary cap, retaining the original full carrier. The
other lane's `UniDual_P181_S1_02A_ShrinkSrawM04D.lean` contains a
draft of this exact construction, but had no compiled direct object at
this audit. It is not counted as a theorem in this report. A fresh
guarded Step-0 packet is sufficient for the frozen Step-1 conclusion
because that conclusion is independent of the supplied P0; it is
**not** a substitute for the arbitrary-input literal rich Piece 1.

The full ready-lift environment must use the same replacement charts
as the linked height-three exterior grope and meridian, with its
compact chart pullback retained through the graft. The newly compiled
22 proof only supplies the replacements; it does not silently assert
that the exterior duals avoid them. At this audit the full
`RouteB_07C2_ResolveSingleHandle4D` and
`P181S3_R3_02_GraftEnvAndSlotR3_4D` objects were not present.
Their read-only drafts and the other lane's ready-environment adapter
are therefore not taken as verified dependencies. The rich P2
auto-chain trigger has not been met.

## Continuation build audit (18–25)

Every module below was compiled with the required single-target queued
command, exit 0, zero warnings, fewer than 700 lines. A nested-comment
stripped source scan found no banned code construct; the matching
direct .olean files were checked current. No frozen or other lane
source was changed.

| Source suffix | Lines | Source SHA-256 | Direct .olean SHA-256 |
|---|---:|---|---|
| `18_ThinProtectedMVF4D.lean` | 229 | `adfe7c4325f1fb71873e99243e38cc7a14edb3bb965fdd34e1ac8cf220f64530` | `edbbda0e9f4bf19e3180433b8511c2f7d3405765291d9dc5eee87571e9f1a06a` |
| `19_ParentCoreGuard4D.lean` | 137 | `ffdd32b883b888f6cc648713f5319d89e6df3b0351a8172c24255dac6076978f` | `e683b8743277dcd12c6aff93aa5fc79e9416b3718935d21c08c9a859c55d1fc1` |
| `20_KeptBodyClear4D.lean` | 181 | `9fe0566947f3c3118bdfc6ed6314442af60558159e686e1ab785d8250f39e37a` | `b9012d31c34e9573b99dcb11f43f797b9ee801493d5a0f52c08acddaa2aab1de` |
| `21_ResolveGuardedOutlets4D.lean` | 178 | `f48824bb2aa13bd2896b93de169762b7520d17f848dc06ca6f23fac656e6c313` | `ee62d18f3f798bba77d6d2dfbb913af0f16d9c691225b697f1cdf0054d8767aa` |
| `22_GlobalGuardedGraft4D.lean` | 95 | `e11540e51bea2c8ba217487cf71b88ebee879f5d34558cf2030c26ba15819043` | `896d3284e2bf62deb241c2d31dd2777dafec8f43c911b55fad4a4773af9297f6` |
| `23_RebaseRichP1_4D.lean` | 69 | `ab93e408cbcf6fc3ccd234b38b17c4ca6b3ff06c837f478f918f13308c98cd86` | `4cc64cbf2409efbff5651768ce59bd62ab71912b7ded7a786c89b262d3323464` |
| `24_LiteralRichReduction4D.lean` | 89 | `f0627b780b7cbf2a218ae1fd15de700e8847b828a555f1c91ad118f5ce4aedfc` | `10946a6321440eb58c750caa8a9a122b7e2528d78e9621346a075158a0934eca` |
| `25_EquatorSlideReduction4D.lean` | 75 | `cd3d5bbb3332f1e0824f84001396e842bf5a85b55b78518f2aba01b8922c23a3` | `136e1cf07e03820ce226c4c0509c5b4f92b8a5e4ea91b909dbf562e44711e8e3` |

### Verbatim final axiom output (18–25)

**`18_ThinProtectedMVF4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_thin_meridian_and_seam' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_thin_MVF_of_core_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`19_ParentCoreGuard4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_parentDisks_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_parentGuard_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_parentGuard_disj_r2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_parentGuard_disj_patchCore' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_thin_step0_parent_guard' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`20_KeptBodyClear4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_routeBody5_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_body5_nested' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_routeBody5_sub_h2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_body5_ambient_split' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_ambient_keep_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`21_ResolveGuardedOutlets4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_resolve_guarded_outlets' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_resolved_outlet_body_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_guarded_graftAt' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_guarded_graftAt_room' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`22_GlobalGuardedGraft4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_graftInput_from_outletPkgs' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_actual_graft_of_guarded_lifts' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_fresh_guarded_stage6_graft' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`23_RebaseRichP1_4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_rebase_rich_piece1' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_piece1Data_of_parentCore_guard' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**`24_LiteralRichReduction4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_piece1Rich_of_guarded_kernels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_guarded_kernels' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_of_guarded_kernels' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`25_EquatorSlideReduction4D.lean`**

```text
'Poincare4DModern.Core.cdxS1_guardedParentThinning_of_equatorSlide' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1Rich_of_equatorSlide_and_readyEnv' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

---

# CODEX_STEP1_CLOSE — Rich P3 CLOSED; two rich pieces remain

**2026-12-07, retargeted rich interface:** The exact frozen
`P1BStep3P181S3_S1_ClearSrawRich` is now unconditionally proved, with
actual live slots and the compiled guard-ball surgery (not the obstructed
old factory).

```lean
Poincare4DModern.Core.cdxS1_clearSrawRich_uncond :
    P1BStep3P181S3_S1_ClearSrawRich
Poincare4DModern.Core.cdxS1_step1_of_two_rich_pieces :
    P1BStep3P181S3_S1_Piece1Rich →
    P1BStep3P181S3_S1_Piece2Rich →
    P1BStep3Prop181_Step1_Half1Height2AndR6Minus
Poincare4DModern.Core.cdxS1_hP1B_v3_of_two_rich_pieces :
    P1BStep3P181S3_S1_Piece1Rich →
    P1BStep3P181S3_S1_Piece2Rich →
    Poincare4DModern.Core.hP1B_v3
```

**Build:** `OAI_SwarmP1BDirect_Step3_CdxS1_13_CloseRichP3_4D.lean`, exit 0,
zero warnings, all permitted axioms only. Rich assembly `k = 3 → 2`.
The old frozen P1_v2 obstruction below remains valid; no unconditional
Step 1 or hP1B_v3 is yet claimed.

```
'Poincare4DModern.Core.cdxS1_rich_oneHandleClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_clearSrawRich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_two_rich_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_of_two_rich_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Method

* `06_CloseClearSrawRich`: exact transported Stage-2 sphere assembly,
  raw MVF/room/disc/slot clearances and zero-hit specialization.
* `07_RichCoreToFraming`: globally closed protection and final normal
  thinning; the full attaching framing is already protected.
* `08_RichThinRawFamily`: global thinned family missing every original
  Stage-2 torus core, including other branches and foreign towers.
* `09_RichSlotGuard`: the reserved disc meets its Stage-3 surface at
  exactly one regular-planar point, with live-slot split avoiding it.
* `10_SlotSubroom`: proves the base minus its regular root surface is
  closed, builds a precompact open slot subroom, and proves splitting
  into that smaller room using the actual slot. No arbitrary obstacle
  avoiding only a room disjoint from the surface is asserted.
* `11_RichGuardHandleClear`: chooses an actual positive-radius guard ball
  around the reserved disc hit disjoint from the slot, and plugs the
  restricted factory into compiled `FillTwist_04A2b`.
* `12_RichHandleProtection`: proves global kept-family closedness,
  finite cap preimages, foreign-base clearance, and the single guard
  point bound on its intersection with the current positive subtree.
* `13_CloseRichP3`: cuts the global kept family down to the compact
  closure of a control neighborhood, runs the local kernel and proves
  the exact invariant `CdxUltra3ARichOneHandleClear`. The compiled
  `CdxUltra3A_34` finite driver then yields exact rich P3, including the
  required (4,6) control bounds, and the two-piece assembly theorems.

### Rich P1 — compiled progress and outstanding geometric kernel

The following are genuinely compiled, reusable parts of the literal rich
interface (not unconditional proofs of rich P1).

* `08_RichThinRawFamily4D`: `cdxS1_rich_thin_raw_family` constructs the
  global required thinning, with carrier/MVF monotonicity and avoidance of
  all original Stage-2 torus cores.
* `14_GraftWithExtra4D`: `cdxS1_graft_base_with_extra` preserves an additional
  compact chart-domain set (e.g. the pullback of the linked exterior dual's
  chart-dependent data); returns the exact rebuilt decomposition, equality
  on the kept source set, its pointwise germs, and the new-stage chart
  equalities. Its premises include a genuine `CdxS1GraftInput` and disjointness
  from the two private-region families. It does not assert the premises.
* `15_GraftHandleIndex4D`: `cdxS1_posHandleStage5Equiv` identifies all
  negative Stage-5 replacements with the dependent family over positive
  handles and their dual Stage-5 tails; supplies the exact rebuilt negative
  support formula.
* `16_RebuiltHandleImage4D`: exact grafted negative subtree image equals
  the old Stage-3–5 body image union the new Stage-6 images; exact Stage-2
  and Stage-3 surface images are retained.
* `17_HandlewiseGraftInput4D`: assembles the literal global graft input from
  per-replacement packets in pairwise disjoint handle rooms; local finite
  separation inside each handle is enough to prove the global pairwise
  ambient separation. The source-subdomain theorem states precisely when
  shrinking fixed private domains while retaining prescribed parent model
  disks gives a domain avoiding the original protected source compactum.

**Remaining issue:** The actual linked geometric input to the graft/room
assembly has not been constructed unconditionally. In particular, the
proofs that the fixed virtual parent model disks (and replacement outlet
model disks) fit in the private model domains while missing the protected
source compactum are not supplied by disjointness of old physical subtree
supports. `cdxS1_source_guard_subdomains` makes this distinct obligation
explicit; it is an equivalence, not a proof that its left-hand side fails.
A guarded local Stage-6 replacement construction (or an appropriate new
source chart construction) and the corresponding ambient kept-body/collar
clearances must be supplied. The compiled local Stage-2 lifts and linked
slot assembly are not alone a proof of that kernel.

Relevant read-only dependencies at the final check:

* `CdxUltra3A_15_PrivateDomainPreparation4D` supplies compact private-domain
  preparation avoiding Stage-2 surfaces; that is not the full protected
  MVF avoidance statement.
* `RouteB_07A_LinkedP1InterfaceAndSplit4D`,
  `P181S3_R3_01_BuildSlotR3_4D`, and
  `CdxUltra3A_16_LinkedEndgame4D` supply conditional assembly from the
  required actual linked environments / tube geometry; their compiled
  status does not close those premises.
* No current direct overlay object for
  `UniDual_P181_S1_01_ResolveHandle4D`,
  `UniEng_P181_04A2C2_*`, or `RouteB_07C1_*` was present at the
  dependency audit. Their source drafts were read-only, not imported as if
  compiled. No other lane's build or source was modified.

P1_rich and P2_rich therefore remain open as of this report. No unconditional
P1, P2, Step 1 or hP1B_v3 is exported by this lane; the P2 auto-chain trigger
requires unconditional P1, and has not been met. The frozen old-interface
impossibility is independent of the rich interface, whose inconsistency
is **not** asserted. The rich P3 theorem above is unconditional at its
specified type and genuinely supplies the P3 argument to the rich assembly.

### Final compiled-file audit (all CdxS1 modules)

Every row is a final source version that passed the mandated single-target
queued build, with no warnings. The direct objects were checked present
and no older than the matching source. All sources are below 700 lines;
a comment-stripped token scan found none of the banned code constructs.
SHA-256 values are for the exact local source and .olean object at audit
time; later independent builds may change object hashes.

| Source suffix | Lines | Build exit | Warnings | Axiom checks |
|---|---:|---:|---:|---:|
| `01_ProtectedStage2_4D.lean` | 163 | 0 | 0 | 5 |
| `02_GraftAndRetag4D.lean` | 413 | 0 | 0 | 4 |
| `03_DualFactoryObstruction4D.lean` | 285 | 0 | 0 | 3 |
| `04_NormalTubeObstacle4D.lean` | 238 | 0 | 0 | 1 |
| `05_AuditFrozenFactory4D.lean` | 235 | 0 | 0 | 5 |
| `06_CloseClearSrawRich4D.lean` | 209 | 0 | 0 | 9 |
| `06_PreparedInputObstruction4D.lean` | 78 | 0 | 0 | 3 |
| `07_RichCoreToFraming4D.lean` | 207 | 0 | 0 | 5 |
| `08_RichThinRawFamily4D.lean` | 170 | 0 | 0 | 5 |
| `09_RichSlotGuard4D.lean` | 188 | 0 | 0 | 8 |
| `10_SlotSubroom4D.lean` | 206 | 0 | 0 | 4 |
| `11_RichGuardHandleClear4D.lean` | 210 | 0 | 0 | 2 |
| `12_RichHandleProtection4D.lean` | 212 | 0 | 0 | 7 |
| `13_CloseRichP3_4D.lean` | 208 | 0 | 0 | 4 |
| `14_GraftWithExtra4D.lean` | 185 | 0 | 0 | 1 |
| `15_GraftHandleIndex4D.lean` | 113 | 0 | 0 | 4 |
| `16_RebuiltHandleImage4D.lean` | 72 | 0 | 0 | 3 |
| `17_HandlewiseGraftInput4D.lean` | 158 | 0 | 0 | 3 |

#### SHA-256 manifest

Source paths are relative to `Poincare4DModern/Core/` with the prefix
`OAI_SwarmP1BDirect_Step3_CdxS1_`. Object paths use the same stems under
`Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`.

```text
01_ProtectedStage2_4D.lean
source  9f1e20888cfaf0a7553e67eb85653184de17199f2e76c2033a6dff736598552d
olean   4ea65de050599e82d9c8e230bfd6faaa38505d4adf52ee4e5ab8cfdbda99b377
```
```text
02_GraftAndRetag4D.lean
source  17744a871bcea074ed28b7bf27362ff896e5aedeb26b4ba196a4c829e1967b73
olean   d1f7b529e75df276ce64e1311283bb178f0ce1eafc848b6d94dda3e2cf96ce63
```
```text
03_DualFactoryObstruction4D.lean
source  4b9bc9b997b8c203d7513aa5bfa52cb5907168c4d80a0a2f129e2df6e4ff5898
olean   fc58bf735a3e8b80065cb0c5b18eab60fec212c52fc045c76529998164e768a8
```
```text
04_NormalTubeObstacle4D.lean
source  d0e86aad4ac98249fbcb29547cf4ee32ab044b4ac1ca0b36f566dfd3cde94e6f
olean   e9821ce93bdc5684e999144e952356860edfc0dd1fbb3a5e5db20f04e64a2b2c
```
```text
05_AuditFrozenFactory4D.lean
source  facb10f5205d174c28889a82bc7690ffb181bcea5cc42cf63de6124214bb9fcc
olean   0edc32b1a3386ab026c0f5e881367f0ad7992fb05adcc5cd74f8b3f12bc217b3
```
```text
06_CloseClearSrawRich4D.lean
source  7bbe78c0858ca942e50ca0b022212b950732498de34434ab9311c6e115338e92
olean   4241d3f2bade650bce46095dabcd2be22c3a2278cd92ff2da917d55b037d0805
```
```text
06_PreparedInputObstruction4D.lean
source  b167771a173818c9a492f7886725d7862dd4843154052d734453feb62ae55090
olean   182021533de3fc1fc9c633e2cf8afd3e243979eb0a2da155e02489c5c57f5d73
```
```text
07_RichCoreToFraming4D.lean
source  01e47b70b934c4a9c4379a713420b86b7676c4351ef70d73a542d986328fb8d7
olean   7b8e0fac9f283decd02b6ba1d099258cc1dfe9c63d090d29df81a8a25c3aa656
```
```text
08_RichThinRawFamily4D.lean
source  25e6506e426d8eaede0f49a75fb1d262d5d38bc34c36d0f6a42e5412cf650be5
olean   a4a50052ab4b4591ad1f84f2a4fbe7b3ccd9b210fad39e39626bd726cd13a73b
```
```text
09_RichSlotGuard4D.lean
source  b071cdeb5c8fef4ed37f01df8aed38f59f9634e802ba48ffff9c600792790ae3
olean   667fe59131044609bbe5cc8e19be395222182441905273a9fc389e8a6ae42685
```
```text
10_SlotSubroom4D.lean
source  e7e326aecd4cdeed4b58deddbb12962c82bd9da38a0f3bc6c4a26f667462d4a0
olean   0bb97aeed67a021d9466af2c77a59797efa11a7477e0b0fd200aa26774ae8655
```
```text
11_RichGuardHandleClear4D.lean
source  c6270b4974102419e673cbbde5539588a8378188aa9bafcbbc0a4d2b8231f233
olean   6dd2a60f59a6915e3700875f0a25a9ce7934cc46ab4553a4a61fd0a72166dabd
```
```text
12_RichHandleProtection4D.lean
source  b95d11e7fc3496af1dd57888d571cbd6d6fd138e2fa34fd0b42d1bc40c6ac6ec
olean   0aa719d2b8269ff0349a363260155cc3a6f3d1eba964a4d1108655f4ac967103
```
```text
13_CloseRichP3_4D.lean
source  a84ebb1686e1e3fe80bb361b5e23d4e3010ef240b34043f60fea33db8fd93c65
olean   a696b8ad09164d4f21140b2a876126906fd2568364ccd663f551ee0f607b477c
```
```text
14_GraftWithExtra4D.lean
source  ecb182975341305eadd4b26a4c68deadcefbd56820b149aeca4717ce77c28c62
olean   f14d2c02745c7c79ba4d956f2a6339ac2d90fd39907acd640d325d4c640884aa
```
```text
15_GraftHandleIndex4D.lean
source  02b58402e9fcdc1d9103d61a4e67492c8b7313f9a145abc455551651224729e8
olean   2611cfbbeaa170f406ae422610f034eaf8b52a68e1464be5f0167c1937e5f2fd
```
```text
16_RebuiltHandleImage4D.lean
source  69e555f77deacd1db91483b98543528b54526197f8c40f22c4925f8ad1a5fb86
olean   3b5d9aafec79ecef9b14524b8b7779b0ae19ddbfd91e648b88356c97c808295a
```
```text
17_HandlewiseGraftInput4D.lean
source  9ae23485196b3ae52c498f50fc8bf0ff37e2b3329d23ee1fb7d4213a6ce206e8
olean   8828659664afedd1a24637fe276e2871a20f363581ce04974b53cee3d03dddc9
```

#### Verbatim axiom checks (retargeted modules 06–17)

Output from the successful final builds; historical 01–05 checks follow
in the earlier obstruction report.

**`06_CloseClearSrawRich4D.lean`**

```
'Poincare4DModern.Core.cdxS1_rich_raw_disj_cleanRoom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_raw_disj_posDisc' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_raw_disj_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_mvf_disj_cap7' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_raw_disj_foreign' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_rawDelta_disj_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richTransport_carrier' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_clear_of_caps' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_cleanCap_of_no_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`06_PreparedInputObstruction4D.lean`**

```
'Poincare4DModern.Core.cdxS1_piece1V2_index_isEmpty_of_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_iff_all_prepared_indices_empty' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_refuted_on_nonempty_prepared' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```

**`07_RichCoreToFraming4D.lean`**

```
'Poincare4DModern.Core.cdxS1_richCap7_core_mixed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richCapProtect_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richCap_bdy_clear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_cleanCap_of_core' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_cleanCap_of_no_core_hits' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`08_RichThinRawFamily4D.lean`**

```
'Poincare4DModern.Core.cdxS1_stage2TorusCore_sub_surface' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_stage2TorusCore_sub_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_stage2TorusCore_disj_other_surface' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_stage2Sphere_disj_other_torus' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_thin_raw_family' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`09_RichSlotGuard4D.lean`**

```
'Poincare4DModern.Core.cdxS1_richPosGuard_mem' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richPosGuard_hit' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_patchCore_sub_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_r3_sub_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richPosDisc_inter_r3' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richPosDisc_disj_base_nonReg' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richSlot_disj_foreignSlot' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_slot_split_for_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`10_SlotSubroom4D.lean`**

```
'Poincare4DModern.Core.cdxS1_slot_split_in_subroom' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_base_nonReg_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_grafted_col' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_slot_subroom' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`11_RichGuardHandleClear4D.lean`**

```
'Poincare4DModern.Core.cdxS1_richGuardBall_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_clear_handle_with_slot' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`12_RichHandleProtection4D.lean`**

```
'Poincare4DModern.Core.cdxS1_richH2_sub_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richCap7_disj_otherH2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rich_room_disj_foreign_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richKeep_closed' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richKeep_slot_disj' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richKeep_h2_inter' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_richKeep_cap_preimage_finite' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`13_CloseRichP3_4D.lean`**

```
'Poincare4DModern.Core.cdxS1_rich_oneHandleClear' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_clearSrawRich_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_step1_of_two_rich_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_hP1B_v3_of_two_rich_pieces' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`14_GraftWithExtra4D.lean`**

```
'Poincare4DModern.Core.cdxS1_graft_base_with_extra' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`15_GraftHandleIndex4D.lean`**

```
'Poincare4DModern.Core.cdxS1_posHandleStage5Equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_posHandleStage5Equiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_h2Body5_sub_body5' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rebuilt_h2_support' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`16_RebuiltHandleImage4D.lean`**

```
'Poincare4DModern.Core.cdxS1_rebuilt_minus_h2_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rebuilt_r3_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_rebuilt_r2_image_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
```

**`17_HandlewiseGraftInput4D.lean`**

```
'Poincare4DModern.Core.cdxS1_source_guard_subdomains' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_handlewise_private_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_graftInput_of_handlewise' depends on axioms: [propext, Classical.choice, Quot.sound]
```

---

# CODEX_STEP1_CLOSE — certified frozen-interface obstruction (NOT CLOSED)

**Status:** Exact P1_v2 is uninhabitable on every nonempty admissible Step-0 instance.
The stronger pointwise characterization is machine checked:
```lean
Poincare4DModern.Core.cdxS1_piece1V2_data_iff_isEmpty
    (P0 : P1BStep3Prop181Step0Data C1 S0) :
    Nonempty (P1BStep3Step1Piece1V2Data C1 S0 P0) ↔ IsEmpty OG.κ
```
This is an obstruction to the *literal frozen interface*, not a counterexample to
Proposition 18.1 itself or to the intended geometric construction. The universal
P1_v2 proposition is refuted whenever an admissible nonempty instance is supplied;
this work does not claim a standalone nonvacuity witness for the entire quantifier
chain. No closure/tick is earned: Step 1 remains **k = 2**. Neither
`cdxS1_step1_piece1V2_uncond` nor `cdxS1_step1_of_piece2V2_only` is exported.
The requested P2 auto-chain trigger has not been met.

## Precise source of failure

Frozen `OAI_SwarmP1BDirect_Step3_Close3A_04A3_CloseP3AndAssemblyK2_4D.lean`,
`P1BStep3Step1Piece1V2Data` (lines 110–134), combines:

* `hUA2_cl_sub`: the closure of U_A2 is disjoint from the entire grafted
  T6₁.baseCarrier, hence from the Stage-3 surface;
* `hDS_r3`: **every** closed K_avoid disjoint from U_A2 and meeting the
  regular Stage-3 surface in a finite set must support arbitrarily many
  balanced transverse dual spheres in U_A2 ∪ T6₁.Φ '' T6₁.W.

The two demands are incompatible at any positive handle. The certified
counter-obstacle works for any framed Stage-3 surface S in T6.W and any
open U with closure disjoint from T6.Φ '' S.image:

1. Extend S.chart from its compact zero section to an open diffeomorphism
   domain and use T6's smooth inverse. Construct an open normal-tube region V
   containing *every* embedded regular-interior point of S and disjoint from
   U. Restrict the source to regular-interior base coordinates; remove closure U.
2. On U ∪ V define a continuous normal projection ν into Euc2, constant
   nonzero on U and the actual normal coordinate on V. Its zero set there
   equals the surface, and on V at surface points it is a smooth submersion.
   The submersion property is proved by an explicit normal-direction local
   right inverse and the derivative chain rule.
3. Take Z = (U ∪ V)ᶜ. Then Z is closed, disjoint from U, and **disjoint**
   from the entire image of the regular interior (so the finite-intersection
   hypothesis holds with the empty set).
4. If N=1 dual packet existed for this Z, compose its meridian M0 and
   complementary cap Δ0 with ν. They lie in U ∪ V, have the same boundary map,
   and the Δ0 normal map misses zero. The M0 normal map has exactly one zero
   at the origin. The packet's transverse sign and the submersion property
   make that zero regular (the derivative along F_patch vanishes, and the
   two transverse tangent planes span the ambient space).
5. Glue the two normal-coordinate disks along their common boundary.
   Stereographically compactifying the resulting map S² → Euc2 gives
   a map S² → S² with one regular preimage of the north pole, hence degree
   ±1, but omitting the south pole, hence degree 0. Contradiction.
   This uses the existing OAI local-degree formula directly.
6. The positive-genus Stage-1 and Stage-2 decomposition fields ensure a
   positive handle at every k. Thus existence of the frozen P1 data forces
   `IsEmpty OG.κ`. Conversely the data are vacuously inhabitable if OG.κ
   is empty, proving the displayed exact characterization.

## Compiled work

All files are under `Poincare4DModern/Core/` with prefix
`OAI_SwarmP1BDirect_Step3_CdxS1_`. Corresponding .olean/.ilean artifacts
are under `Poincare4DModern/Accept/.direct/Poincare4DModern/Core/`.

| File suffix | Lines | Scope | Final build |
|---|---:|---|---|
| `01_ProtectedStage2_4D.lean` | 163 | Compact chart-domain K_extra, S_raw MVF clearance and preservation | exit 0 |
| `02_GraftAndRetag4D.lean` | 413 | Actual Stage-6 graft via 04A0, canonical plus-terminal correspondence, exact retag, support and localization fields | exit 0 |
| `03_DualFactoryObstruction4D.lean` | 285 | Exact two-disk normal-coordinate degree contradiction; packet obstruction and transverse regularity | exit 0 |
| `04_NormalTubeObstacle4D.lean` | 238 | Construction of the open normal tube + continuous normal projection + submersion | exit 0 |
| `05_AuditFrozenFactory4D.lean` | 235 | Adversarial closed obstacle meeting regular Stage-3 surface in the empty set, pointwise impossibility, sharp emptiness equivalence and conditional universal refutation | exit 0 |

The graft bridge is genuine progress but is **conditional** on the local surgery
charts `CdxS1GraftInput`; `cdxS1_graft_base` supplies the exact tower/positive-cap
portion of the P1 data once those charts are given. No claim of having built those
charts unconditionally is made. The obstruction work is independent of their
construction and applies even to any hypothetical successful graft.

All modules are below 700 lines. Final builds have zero warnings. A lexical scan
of the five Lean sources found none of the prohibited code tokens. All files
were compiled using only the required queued single-target .direct command:

```zsh
zsh ../tmp/lean_slot_exec.sh zsh coord_lead/W2/P1B/build-direct.sh Poincare4DModern/Core/<Mod>.lean
```

No frozen sources, lakefile, or other agents' sources were edited. A serial
rebuild of all five files passed; the final additional exact emptiness
equivalence was subsequently rebuilt in file 05, also clean.

### Verbatim #print axioms output

```
'Poincare4DModern.Core.cdxS1_protectedDomain_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_protectedDomain_image' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_protected_disj_clean' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_protected_disj_h2' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_preserved_mvf' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_positiveSigmaEquiv' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_plus_h2_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_posTerm_support' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_graft_base' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_no_single_normal_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_dualPacket_normal_obstruction' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_normal_transverse_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_exists_normalTube_obstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_adversarial_closed_obstacle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_no_positive_handle' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_index_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_refuted_on_nonempty_instance' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Poincare4DModern.Core.cdxS1_piece1V2_data_iff_isEmpty' depends on axioms: [propext, Classical.choice, Quot.sound]
```

### Source SHA-256 (final)

```
9f1e20888cfaf0a7553e67eb85653184de17199f2e76c2033a6dff736598552d  01_ProtectedStage2_4D.lean
17744a871bcea074ed28b7bf27362ff896e5aedeb26b4ba196a4c829e1967b73  02_GraftAndRetag4D.lean
4b9bc9b997b8c203d7513aa5bfa52cb5907168c4d80a0a2f129e2df6e4ff5898  03_DualFactoryObstruction4D.lean
d0e86aad4ac98249fbcb29547cf4ee32ab044b4ac1ca0b36f566dfd3cde94e6f  04_NormalTubeObstacle4D.lean
facb10f5205d174c28889a82bc7690ffb181bcea5cc42cf63de6124214bb9fcc  05_AuditFrozenFactory4D.lean
```

## Required next interface decision (not silently applied)

The unqualified closed-obstacle factory must be weakened to the actual
geometric obligations. A promising repair is to restrict its obstacle
quantifier to obstacles with an explicitly protected exterior-to-meridian
routing corridor/slot; alternatively specialize it to the structured
obstacles actually generated by the P3 clearing argument, proving their
required corridor clearance. The current P3 caller is in
`Close3A_04A2_ClearOneCap7Pos4D.lean` around lines 2271–2288 and constructs
`K_avoid_DS := K_keep_r3 ∪ range b.map ∪ range C_m.disc.core`.
The counter-obstacle shows why finite regular-surface intersection and
disjointness from the exterior room alone are insufficient. A repaired
contract would need a new proof of the caller-specific factory conditions
and reassembly; simply asserting a new contract would not establish
Prop. 18.1. The frozen interface and its caller were not modified.

Do not count this obstruction as a closure of P1_v2 or P2_v2, and do not
wire an unconditional Step 1 or hP1B_v3 through it.
