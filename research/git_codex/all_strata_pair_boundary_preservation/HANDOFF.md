# Complete three-stratum attachment: original boundary traces

- Task: original bottom/top trace preservation of the actual complete all-strata pair.
- Owner: Codex subagent `/root/progress_deepseek` (not external DeepSeek).
- Proof commit: `2c63c2b6a4bc014341fab1ed8bb574c992e9e868`.
- Actual all-pasting dependency: `f1f93b5474998d1478bea647724b62e8dd160e76`.
- Existing end-only preservation dependency: `04c350f6c937aebcbaccd0baae25b961d491ff4f`.
- Status: AUTHOR_COMPILED, ready for existing successor consumer; not independently integrated by this handoff.

Import `AllStrataBoundaryPreservation`, namespace `Poincare4D.AllStrataPairBoundaryPreservation`.

1. `interior_region_not_original_ends A p x hx`: the actual native interior region has neither original end, derived from native interior membership and the exact capped boundary.
2. `allRegionPair_ends_iff A i x`: each true all-strata local pair preserves original bottom and top membership iff.
3. `allRegionPair_symm_ends_iff A i y`: the genuine inverse has both iff properties.
4. `allStrataPastingHomeomorph_ends_iff A x`: for `x : ActualAllStrataPairPasting.allAttachmentSource A`, the actual complete homeomorphism preserves membership in `range (ProperCobordism.bottom (U : Set P))` and `range (ProperCobordism.top (U : Set P))`.
5. `allStrataPastingHomeomorph_symm_ends_iff A y`: the same for its actual inverse and `y : allAttachmentTarget A`.

The complete source remains the original `A.cut.lowerSet ∪ range A.cut.allCellMap`; target is actual normalized H0 sublevel. All three strata and original maps are retained. Only original F/A, ChartedSpace Euclidean4 P and T2Space P are used. No whole-W Boundaryless, geometry, trace-preservation, or desired-product certificate was introduced. These are setwise trace properties, not pointwise end fixation.

Official Lean 4.35.0 compiled saved mathematical source (5.008s) and Audit (51.658s), both exit 0 and zero warnings. The actual all-owned gate checked six declarations, including its generated congr helper; only propext, Classical.choice and Quot.sound occur transitively. Exact hashes and receipts are in verification.json. Failed first elaboration receipt is retained; no predecessor source changed.

Next consumer: original allCut adjunction homeomorphism composed with actual complete finite pair and actual upper-level transport, retaining both original traces. This result does not itself prove that adjunction conversion, global successive critical-level crossings, Whitney moves, 2/3 cancellation, HC, DET, smoothing or original Poincare.
