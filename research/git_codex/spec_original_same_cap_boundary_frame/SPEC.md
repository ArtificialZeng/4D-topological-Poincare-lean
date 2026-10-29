# SAME original cap: marked boundary normal comparison — UNPROVED specification

This is a bounded next-obligation specification, not a proof, semantic acceptance of the in-progress canonical package, or full-chain acceptance. Only this directory was written. No Lean compilation, producer rebuild, other model, source modification, push, or checkpoint/queue cleanup was performed.

## Nearest actual obligation

Construct the **actual marked boundary normal section and actual normal-coordinate change on the SAME original cap**, preserving the already selected original ledger, `Pcap`, `Gcap`, normalized `G'`, and SDR open set `U`. Do not select a new cap or a convenient boundary vector from the free frame.

Write `S = closedBall (0 : ℂ) 1`, `c = ieMarkedChart T v hT j`, and retain the original `β`. The existing ledger gives, on the whole open source collar `|‖z‖ - 1| < a/2`,

`cap z = c.toPartialEquiv (z, (β : ℂ))`.

The marked normal map is therefore the literal map `M (z,w) = c.toPartialEquiv (z, β+w)`. Its first prescribed candidate column at `u : Circle` is the derivative of `c` at `(u,β)` applied to `(0,1)`, transported by the displayed equality to `TangentSpace JFour (cap u)`, then projected to `DiskNormalQuotient cap u`. Prove continuity in the **existing native quotient topology** and nonvanishing; package it as `ActualBoundarySection cap S (Homeomorph.refl _)`. Also produce the second column `(0,Complex.I)` and the actual quotient basis. Calling this the *marked-chart section* is justified; calling it the canonical Whitney section still requires the further geometric identification below.

For the SAME normalized `G'`, produce a continuous loop of invertible **real** normal operators, with continuous inverse, whose exact formula is

```
C u w = (fderiv ℝ (fun p : ℂ × ℂ => c.symm.toPartialEquiv (G'.H p))
  ((u : ℂ), 0) (0,w)).2.
```

This direction is **G' normal coordinates → marked normal coordinates**. Thus the marked first vector read in G' coordinates is `C u |>.symm` applied to `1`: the punctured-complex loop is `ell u = (C u).symm 1`, **not** `C u 1`. Require the literal quotient commuting diagram, not just an arbitrary GL₂ loop or homotopic surrogate. `C` need not be complex-linear; determinant sign and winding zero are not inputs or conclusions of the first comparison step.

Produce `IntegerLoopData ell` using the existing integer-loop producer. Complete the actual G'-frame coordinate restriction needed to reuse the existing boundary-extension theorem, obtaining

`HasNonzeroExtension sigmaMarked ↔ integerWinding ell = 0`.

The free normal frame must be the one for the actual `G'.H`: the canonical output explicitly has `G'.jets.free.H = finalMap Z = G'.H`. The older `Gcap.H` and `Gcap.jets.free.H` are separate fields and must not be silently identified. An internally chosen `ActualIntegerFramingData` gives another genuine coordinate loop; it is not definitionally `ell`. If using that factory, prove the actual coordinate comparison/zero-equivalence, or the appropriate signed naturality, instead of asserting equality of signed integers.

`TargetSketch.lean.txt` records the minimal generic output interface to specialize from these original witnesses. It is uncompiled specification text, not a newly checked declaration. Its structural inputs must be supplied internally from the original tree-only consumer; the final original target must not accept a successful section, transition, prescribed extension, standard-block identification, or vanishing integer as an additional input.

## Why the inputs really refer to the same object

The original canonical raw target retains the exact unit-disk cap and marked collar equality at `OriginalSameCapCanonicalTarget.lean:117`. `IncomingMarkedChartConsumer.incoming_marked_chart_annulus` proves actual annulus inclusion in `c.source`, and `incoming_marked_chart_unit` proves the original pointwise torus marking. This supplies chart membership at every `(u,β)`; it is stronger than an abstract reparametrized circle.

The new work must derive a genuinely positive collar/product neighborhood where both the marked inverse and `G'.H` are valid, by openness, continuity, and compactness of the unit circle. Check every native chart domain and the actual inverse identities. Do not differentiate a globally total partial-chart function outside its source/target. On this neighborhood the marked inverse of the cap is literally `(z,β)`, so both full splittings have the same horizontal derivative. `NormalTransition.exact_normal_quotient_transition_consumer` then supplies the actual normal quotient algebra, not the smooth/domain specialization.

The canonical normalization fixes `G'.H (u,w) = Gcap.H (u,w)` for **every** normal `w` at every frontier point. It therefore supports preservation of the boundary vertical derivative after proving the relevant derivative restriction/casts. It does not claim equality of old residual/Jc frames, nor a full derivative identity merely from zero-section equality. This vertical-derivative consequence may be an inexpensive helper; it is not the missing prescribed-framing theorem.

## Missing after that obligation

1. An actual geometric identification of `sigmaMarked` (and ordered second column) with the **prescribed Whitney/attaching** normal data on this original cap, with the exact marking, source orientation, and any required relative homotopy. Ambient orientation alone supplies none of these equalities.
2. The value/vanishing of this actual boundary obstruction, or an allowed relative modification together with its precise integer-change and same-object retention theorem. There is no justification for inserting `twist = 0` for the currently fixed cap.
3. The relative identification of the actual normalized quotient with the literal finite standard kinky block, carrying its corrected attaching mark and this normal data. Canonical/signedSwap equations on the finite branch rooms alone do not provide this global relative map. Enumeration of the actual finite representatives, signs, room/cut rescalings, overlap relations, and the full attaching solid torus must be outputs of that identification.

The older prescribed-zero result concerns a constructed `Z.disk.beta` on `complexLens`, not this tree-selected `cap` on the unit disk. The inspected APIs do not identify those maps by a source homeomorphism and boundary/normal-jet transport. Such a bridge would itself be substantive new work. It cannot be inferred from both sources being disks or both admitting free frames. This is a bounded negative finding about the inspected interfaces, not a claim that no historical file anywhere can contain a bridge.

## Already proved: do not repeat as a new result

| Existing supplier | What is reusable; what it does not settle |
| --- | --- |
| `NormalTransitionTarget.lean`, `NormalTransitionConsumer.lean` | Actual real GL₂ normal change, inverse, cocycle, same quotient diagram for full splittings with the same tangent derivative. Does not specialize the original marked collar. |
| `FrameThickeningTarget.lean`, `FrameThickeningConsumers.lean` | Recovers `FreeImmersion` and literal transported vertical columns from an actual full-rank thickening; canonical assembly reconstructs `G'.jets.free.H = G'.H`. Does not prescribe the marked boundary vector. |
| `BoundaryExtensionConsumer.expanded_actual_boundary_extension_consumer` | Actual independently prescribed quotient section extends iff its genuine coordinate loop is nullhomotopic. Already proved; the old framing-spec target is not a new open theorem. |
| `IntegerFramingConsumers.exact_original_integer_framing_consumer`, `exact_actual_extension_iff_integer_zero` | Constructs coordinates/loop/integer and exact extension iff zero from the same smooth immersed disk and a supplied independent section. The actual section is the missing original specialization. |
| `FramingNaturalityTarget.actualFramingCoordinateNaturalityTarget` | Compares two actual global-coordinate choices for the same section, with the determinant sign at the true disk center. Do not conflate coordinate independence of zero with equality of signed integers. |
| `WholeBoundaryIntegerTarget.wholeBoundaryIntegerTarget` | Whole physical frontier criterion for a `ProtectedGenericDisk B` and `WholeBoundarySection B`; not the current original cap without the missing object/mark bridge. |
| Original annular normal circle/foot loop APIs | Genuine **local** actual GL₂ loops and their closed local consumers. Their existing closure is not the whole boundary Whitney obstruction. |
| `OriginalGlobalPlumbingTarget.nativeSignedPrescribedGlobalPlumbingAssemblyTarget` | Prescribed-zero global assembly for its actual `Z.disk.beta`; retain it unchanged. It does not identify the tree-selected cap with that beta. |
| `KinkyBlockCylinderTarget.kinkyBlockMappingCylinderTarget` | Already produces `BlockMappingCylinderPresentation sign` for every finite sign list: on-core, on-positive-boundary, actual corner, projection-edge, and relative negative face. No need to re-prove the explicit standard block. Its comment describing the raw target as UNPROVED is historical; the downstream Main is proved. Missing is the actual cap-quotient **relative map into this model** with the required mark/framing. |

## Fixed references / scope status

All paths below are read-only mathematical suppliers; the current canonical package is not independently accepted by this specification.

| Role | Frozen Git identifier | Source location |
| --- | --- | --- |
| Original same-cap full ledger / realization | `02817d24b475321ccdda9014755ab3cc171cfbdd` | `codex-desk/research/git_codex/actual_original_same_cap_compatible_realization/source/` |
| Actual original ambient orientation | `5128333c1823e1c2b29ce88513a6148baeb85207` | `codex-desk/research/git_codex/actual_original_incoming_orientation/source/` |
| Current canonical raw freeze | `5349c69a19286a46c53d411bac4f5e4259cbdb3d` | `codex-desk/research/git_codex/actual_original_same_cap_canonical_realization/source/OriginalSameCapCanonicalTarget.lean` |
| Old protected-beta prescribed/global | `3e75e436fa58be9d234a82d2be260f919646261b` | `codex-desk/research/git_codex/actual_original_global_plumbing_assembly/source/OriginalGlobalPlumbingTarget.lean` |
| Explicit finite block mapping cylinder | `dbd9f7237b4abe6dd075ef2f7838fe348f081f9b` | `codex-desk/research/git_codex/actual_kinky_block_mapping_cylinder/source/`, `actual_reembedding_contract/source/ReembeddingCoreTarget.lean` |
| Generic actual normal transition | `5fa6e4db673ca6969bf78d23c7cd44cbd5f652bb` | `codex-desk/research/git_codex/actual_normal_transition/source/` |
| Boundary extension iff | `9bc47cb318e6bb2ccc3d06cbd4073cb86d33bb41` | `codex-desk/research/git_codex/actual_whitney_boundary_extension_obstruction/source/` |
| Integer factory (prior review binding, reused) | `c2daa40f1ed66b272249af0d8fc0156f51ff9ae3` | `codex-3/research/git_codex/actual_integer_framing_obstruction/source/IntegerFramingTarget.lean`, `IntegerFramingConsumers.lean` |
| Whole physical Whitney frontier integer | `91e942098a4504340a14cf39574cdd3a48e10a22` | `codex-desk/research/git_codex/actual_whole_boundary_integer/source/WholeBoundaryIntegerTarget.lean` |

Additional exact read paths: `/Users/zeng/Lean4D-worktrees/integration/coord/resumptions/20261029/CURRENT.md`; `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_incoming_native_cut_next_spec/source/IncomingMarkedChartConsumer.lean`; `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_global_plumbing_compatibility/source/GlobalPlumbingTarget.lean`; `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_frame_from_thickening/source/FrameThickeningConsumers.lean`; `/Users/zeng/Lean4D-worktrees/codex-desk/research/git_codex/actual_framing_coordinate_naturality/source/FramingNaturalityTarget.lean`.

Current canonical Main/Ready cleanliness is parent-reported work in progress; its final Forget/gate and acceptance are outside this task. Nothing here claims prescribed full framing, a standard handle identification, DET, Casson, or the complete theorem.
