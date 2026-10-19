# Actual same-critical-value three-stratum correction — bounded semantic peer review

**Disposition: PASS for the exact bounded milestone.**

Proof SHA: `5f67fa59c305396f125404f65bdc7f16c5acd2b6` (`agent/codex`).
Reviewed mathematics: `ActualJointCorrections.lean`, `ActualJointPatch.lean`, and
`ActualJointPatchProducer.lean`. All three working files were checked byte-for-byte
against that exact Git commit and against their successful official-Lean435 receipts.

## Reviewer scope and independence disclosure

Reviewer: Codex subagent `/root/progress_deepseek`, not the author of these three
sources. This reviewer completed inherited bottom/top derivative-regularity drafts
in separate proof `4c5e40b6`; that related contribution is disclosed rather than
represented as independent third-party authorship. The present three sources do
not import that regularity package. This is a bounded cross-review of the new
assembly and its exact hypotheses, not a new expert certification of all historical
Morse/rounding infrastructure or of Freedman's original theorem.

No mathematical source was changed during review. Author source builds and the
actual all-owned audit were reused; no redundant old-library rebuild was run.

## Interface-by-interface findings

| Interface | Result | Source-level evidence and actual boundary |
|---|---|---|
| Original objects | PASS | All three files use the same `F : JointFamily U g f₀ f₁ u v N`, `A : JointRoundings F c η`, original `CappedCylinder U`, native capped-Icc charted space and original critical-value index `Index F c`. No substitute cobordism or split critical-value family is constructed. |
| Original interior correction | PASS | `correction A (.inl p)` is DS074's literal `interiorCorrection` for `A.DI p`, `A.qI p`; `sameI` and DS074 CP3 identify its compact chart ball with a subset of the original closed-handle range. |
| Original bottom/top corrections | PASS | The definitions apply the already proved `bottomCorrection`/`topCorrection` to `F.bottom`/`F.top` and their original charts/extents, with the actual numerical parameters from `A.qB`/`A.qT`. The original end families have not been replaced by model-only copies. |
| Native-model compatibility | PASS | `fiveModel` is the original native model postcomposed with `fiveCoordinates`, a continuous linear equivalence. `interior_correction_native_smooth` transports smoothness to and from that reindexing on the same charted space; no boundaryless assumption or new atlas appears. |
| Compact supports | PASS | `kernel_isCompact` and `correction_off_kernel` are supplied by DS074's original chart ball and the original end kernels. `kernel_subset_oldMap` is proved, not assumed. Their union is compact because `Index F c` is finite, including empty strata. |
| Separation | PASS | `kernels_pairwise_disjoint` is derived from `oldMaps_separated F c` and the proved support inclusions. The latter theorem explicitly handles all nine interior/bottom/top combinations using the original `F` separation/avoidance fields. No additional `hypK`, disjoint-support or comparison certificate is an input. |
| All-real-time local equality | PASS | `jointFunction_eventually_selected_on_oldMap` proves a single spatial neighborhood of every point in the original closed handle/half-handle range on which the finite sum equals `g + correction i` for every real `s`. Finiteness and closedness exclude all other kernels; the selected point need not lie in its kernel. |
| Derivatives | PASS | `jointFunction_mfderiv_on_oldMap` follows from that actual neighborhood equality in the native capped-Icc model. It is equality of the actual finite sum and selected corrected-function derivatives, not a derivative-regularity assumption. It does not itself prove their nonvanishing. |
| Joint smoothness/end time | PASS | `jointFunction_smooth` sums already proved native-smooth corrections, and `jointFunction_one` uses each literal correction's value zero at `s=1`. The parameter is defined on all real numbers. |
| Compact sublevels | PASS | Baseline `hsub : ∀ a, IsCompact {g≤a}` is an explicit hypothesis. Corrected sublevels are closed subsets of `allKernels A ∪ {g≤a}`. This does not silently infer compact sublevels merely from properness of an arbitrary real-valued map. |
| Joint compact sublevels | PASS | The joint conclusion is restricted to `s ∈ Icc l r`; closedness and inclusion in `(allKernels A ∪ {g≤a}) × Icc l r` are proved. No claim of compactness across an unbounded parameter is made. |
| Actual producer/nonvacuity | PASS | `exists_actual_joint_smooth_compact_perturbation` invokes DeepSeek DS072's proved `joint_roundings_input F c η hη`, then constructs the literal `jointFunction A` and packages the existing conclusions. It does not leave the rounding or desired corrected function as an unproved producer input. |

## Limited dependencies inspected

The review read the exact `JointRoundings` structure and its original-coordinate,
numerical-bound and cut fields; DS074 `correctionBall`, its compactness/outside
formula and original closed-handle inclusion; `AllStrataCells.oldMap`,
`AllStrataCutFamily.indexFintype`, and `AllStrataAdjunction.oldMaps_separated`;
`FiniteJointPatch.patch` and `FinitePatchLocality.patch_eventually_selected_uniform`;
and the definitions of `fiveCoordinates`/`fiveModel` in `MorseHandleCharts`.
The last producer source was read in full after the final proof SHA was provided.

## Kernel evidence reused and checked

The official Lean4.35 author receipts for all three mathematical sources and
`Audit-002` have exit0, zero warnings, and source SHA-256 matching the exact proof
commit. The actual `Audit-002.log` has 27 owned declarations, including generated
proof/match declarations. Every recorded transitive axiom set is a subset of
`{propext, Classical.choice, Quot.sound}`. The source audit rejects owned axioms,
unsafe/partial declarations and `implementedBy` replacements. The review did not
create an axiom, stub, alternative model, or compilation fixture.

## Not proved by this milestone

- A globally noncritical joint family, including outside every selected core.
- A whole-upper crossing/homeomorphism for the original capped cobordism.
- Reordering/cancellation of actual 2/3 handles, an infinite proper assembly or a
  proper h-cobordism product.
- General Whitney disk production, the Disk Embedding Theorem, arbitrary Casson
  standardness, or topological 4D Poincare.

The next mathematical consumer must combine the actual neighborhood equalities
with genuine profile noncriticality and the required global crossing geometry.
No percentage or architecture was changed by this review. Human expert semantic
confirmation of the original theorem remains false.
