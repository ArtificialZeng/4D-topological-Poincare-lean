# LEAD-CX-ANNULAR-PROOF — DONE

Proved `Poincare4D.IdealHandleModel.annularMajorant_holds : annularMajorantTarget`, with exactly the frozen type from module `AnnularMajorantTarget`. The endpoint is in [source/AnnularMajorant.lean](source/AnnularMajorant.lean). The original theorem remains **INCOMPLETE**. Neither `idealTheorem81Target` nor `idealTheorem81ReductionR2Target` is proved by this package.

## Proved route

All claims in this section are **COMPILED**, in official modules.

1. G1: `LayerPasting.paste_closed` pastes compatible homeomorphisms along locally finite closed source and target covers, with the required cross-piece injectivity condition.
2. G4: `majorant_comp` composes relative source-majorant approximations, using `continuous_error_control` from the supplied `MajorantTransport`. This does not require local compactness.
3. G2: `countableNull_open` localizes a compact countable-null star-like quotient by compact bands whose walls avoid all nontrivial fibre values. `countable_nontrivial`, `scalarBandCover_exists`, and `compact_layer_approx` supply the countability, locally finite cover, inherited subtype charts/nullity, and compact relative approximants. The layer homeomorphisms fix the walls and the prescribed closed set. Their errors are bounded by positive minima of the source majorant. G1 pastes them.
4. G3: `paste_compact_pieces` pastes compact approximations on a locally finite disjoint saturated family, retaining the quotient exactly on the complement of the interiors. Properness transfers local finiteness to the target.
5. Actual Step 1: `stepOne_annular`. First-change words have explicitly computed padded cells, pairwise disjoint and locally finite on interior heights. Their word supports are saturated and compact. Successor stages miss their frontiers. `restrict_piece_of_approximants` proves image preservation before restricting the existing compact Step-1 approximants. The quotient is injective outside these support interiors. G3 supplies the annular majorant statement relative to `coreFixed`.
6. Actual Steps 2 and 3: `stepTwo_annular`, `stepThree_annular`. Disk/hole fibre classifications and the supplied nullity and chart results instantiate G2. The image sets used are open by the full annular saturation and factor saturation. The core collar images are closed and miss all nontrivial fibres. Step 3 is an explicit hypothesis throughout.
7. `coreComposite_annular` composes the three restricted maps. `ambientCore_annular` compares its proper quotient with the restriction of the specified metric realization `qa`, using exactly matching fibres and `quotient_comparison`. Fine postcomposition preserves majorant control.
8. `annular_for_model` and the endpoint paste the annular core and the exterior of `coreU`. Both pieces are closed in the annular domain, cover it, and agree on the norm-3 seam. The exterior map is the quotient itself and is injective there. `majorant_closed_extension` checks agreement and overlap reflection, then applies G1. The final relative set is exactly `Subtype.val ⁻¹' coreUᶜ`.

No general open-restriction/MSP principle, manifold deformation theorem, variable-depth shrinking construction, or noncompact Bing limit is assumed. The new shrinking input is only application of the existing **compact** relative theorem to the constructed layers/pieces; the remaining new results are topology, compact control, and finite-word geometry.

## Adjustments to the guidance

- G2 normalizes its wall function to a value in `[0, 1/2]`, and chooses `a n` in `( (1/2)^(n+1), (1/2)^n )` outside the countable exceptional image. Thus the first upper wall lies above the whole normalized range, including when the open target is the whole compact space.
- Step 1 groups the finitely many path pieces of a fixed first-change word into `wordPiece P e`. This gives the index type `Bool × ℕ`, rather than a dependent sum of finite path sets. It preserves disjointness, saturation, the successor-stage frontier property and the needed exterior injectivity. The compact preservation argument is applied to all words of the same depth.
- G4 and fine postcomposition use the supplied graph-distance continuous control and therefore need no locally compact hypothesis.
- The spatial core is expressed as `Subtype.val ⁻¹' coreK` in the annular domain; `annularCoreSwap` exchanges the two nested subtypes. On the annular domain this is exactly the spatial region `‖w‖ ≤ 3`.

## Exact-type and axiom audit

[source/AuditAnnularMajorant.lean](source/AuditAnnularMajorant.lean) throws unless:

- the endpoint's type is syntactically `mkConst ``Poincare4D.IdealHandleModel.annularMajorantTarget`;
- the target is owned by `AnnularMajorantTarget`, at the expected supplier object path, with the frozen source/object hashes;
- every constant of the 21 proof modules (including generated/private declarations), plus any declarations in the current audit module, is safe, nonpartial, without `implemented_by`, and is not a new axiom;
- every collected axiom belongs to `{propext, Classical.choice, Quot.sound}`;
- the application actually consumes the three factor lemmas, compact-piece pasting, countable-null localization and closed collar extension.

Official audit output: `OWNED_TOTAL 173`; `ANNULAR_MAJORANT_EXACT_TYPE_ORIGIN_HASHES_ALL_OWNED_SAFE_STD3_PASS`. The endpoint's printed axioms are exactly `[propext, Classical.choice, Quot.sound]`. The audit declares no mathematical constants.

## Official receipts and failures

All 22 official builds exited **0**, on their first attempt, under the unchanged 240-second / 8-GiB caps. No watchdog kill occurred. All source hashes match their receipts and saved source snapshots; all object and log hashes match their receipts. Peak official RSS: 4,144,768 KiB. Official source total, including the audit: 1687 lines.

The required worker import probe was `002-Imp` (exit 0); `001-Imp` is the prepared import check. Probes are diagnostic only, not evidence. There were **26 failed probe compiles**, all recorded below; no module reached a strike limit. `FirstChangeWords` probe 029 fully elaborated but failed to create its incorrectly specified output path; its official build passed unchanged. Other failures were corrected elaboration/API/syntax issues, as recorded in the retained progress log in HANDOFF.

| Module | Lines | Official receipt | Exit | Probe runs | Failed probes |
|---|---:|---|---:|---|---:|
| [AmbientCoreAnnular](source/AmbientCoreAnnular.lean) | 39 | [001](build/AmbientCoreAnnular-001.json) | 0 | 047 | 0 |
| [AnnularComposite](source/AnnularComposite.lean) | 51 | [001](build/AnnularComposite-001.json) | 0 | 041, 042, 043, 044 | 3 |
| [AnnularMajorant](source/AnnularMajorant.lean) | 102 | [001](build/AnnularMajorant-001.json) | 0 | 048, 049 | 1 |
| [AuditAnnularMajorant](source/AuditAnnularMajorant.lean) | 66 | [001](build/AuditAnnularMajorant-001.json) | 0 | 050 | 0 |
| [ClosedExtension](source/ClosedExtension.lean) | 77 | [001](build/ClosedExtension-001.json) | 0 | 045, 046 | 1 |
| [CompactLayers](source/CompactLayers.lean) | 71 | [001](build/CompactLayers-001.json) | 0 | 008, 009, 010 | 2 |
| [CountableNullOpen](source/CountableNullOpen.lean) | 107 | [001](build/CountableNullOpen-001.json) | 0 | 011, 012, 013, 014 | 3 |
| [DisjointPieces](source/DisjointPieces.lean) | 154 | [001](build/DisjointPieces-001.json) | 0 | 015, 016 | 1 |
| [FinitePiecePreservation](source/FinitePiecePreservation.lean) | 95 | [001](build/FinitePiecePreservation-001.json) | 0 | 025, 026, 027 | 2 |
| [FirstChangeCells](source/FirstChangeCells.lean) | 110 | [001](build/FirstChangeCells-001.json) | 0 | 022, 023, 024 | 2 |
| [FirstChangeSupports](source/FirstChangeSupports.lean) | 72 | [001](build/FirstChangeSupports-001.json) | 0 | 037 | 0 |
| [FirstChangeWords](source/FirstChangeWords.lean) | 54 | [001](build/FirstChangeWords-001.json) | 0 | 028, 029 | 2 |
| [IdealAnnularFactors](source/IdealAnnularFactors.lean) | 103 | [001](build/IdealAnnularFactors-001.json) | 0 | 017, 018, 019 | 1 |
| [IdealFirstFactorOpen](source/IdealFirstFactorOpen.lean) | 36 | [001](build/IdealFirstFactorOpen-001.json) | 0 | 038, 039, 040 | 2 |
| [IdealNullFactorData](source/IdealNullFactorData.lean) | 86 | [001](build/IdealNullFactorData-001.json) | 0 | 020 | 0 |
| [IdealNullFactorsOpen](source/IdealNullFactorsOpen.lean) | 46 | [001](build/IdealNullFactorsOpen-001.json) | 0 | 021 | 0 |
| [LayerPasting](source/LayerPasting.lean) | 56 | [001](build/LayerPasting-001.json) | 0 | 003 | 0 |
| [MajorantComposition](source/MajorantComposition.lean) | 28 | [001](build/MajorantComposition-001.json) | 0 | 004, 005 | 1 |
| [RestrictionGeometry](source/RestrictionGeometry.lean) | 55 | [001](build/RestrictionGeometry-001.json) | 0 | 032, 033, 034, 035 | 3 |
| [ScalarLayers](source/ScalarLayers.lean) | 135 | [001](build/ScalarLayers-001.json) | 0 | 006, 007 | 1 |
| [WordCoreApprox](source/WordCoreApprox.lean) | 56 | [001](build/WordCoreApprox-001.json) | 0 | 036 | 0 |
| [WordPieces](source/WordPieces.lean) | 88 | [001](build/WordPieces-001.json) | 0 | 030, 031 | 1 |

## Frozen supplier integrity and scope

The previous scope's `TARGET_FREEZE.sha256` checks passed (exit 0) at completion for both frozen statement sources. `AnnularMajorantTarget.lean` SHA-256 remains `df8dd3ed265f6ab607cc098efedcb197bd39c53e164da4724305bea3e89f57b5`; its supplied object SHA-256 is `f47cea0c76d9015a978334ee365140352bd92f4448f42981a8b44340f92cfa62`.

No reviewed/frozen files were edited. No Git operations/state changes, installs, configuration/environment edits, or subagents were used. All new files and all compiler outputs are inside this scope. No leaf lemmas or mathematical statements remain open for this target. Independent review of the frozen statements is a separate lead task.

The complete scope hash inventory is [FILE_SHA256.sha256](FILE_SHA256.sha256). It includes HANDOFF and this report; the inventory excludes itself to avoid self-reference. HANDOFF also embeds all other file hashes.
