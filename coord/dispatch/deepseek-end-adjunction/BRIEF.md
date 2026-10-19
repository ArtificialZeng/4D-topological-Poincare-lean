# DS079 — original end-cell adjunction, coherent module, continue without per-lemma waits

Owner: DeepSeek, existing `/Users/zeng/Lean4D-worktrees/deepseek`, branch `agent/deepseek`. Exclusive new scope `research/git_deepseek/DS-079-end-cell-adjunction/`. Your DS078 proof6343d57f1 is received and immediately reusable. No need to repeat its review or wait for root acceptance.

## Exact dependency and real consumer

Root proof `6b8e18cd7` actually compiles all four mathematical modules under `/Users/zeng/Lean4D-worktrees/codex/research/git_codex/actual_finite_end_pair_pasting/`; all34 owned declarations have standard3 only. `ActualFiniteEndPasting` constructs the actual same-W simultaneous original end-cell union homeomorphism, and `ActualEndCellUpperTransport` actually reaches the original g upper sublevel. Use those objects/environment, not an assumed gluing certificate. Your task gives its actual domain an original attaching-space meaning, needed in the all-stratum Morse crossing and subsequent relative handle accounting.

Keep `A : ActualJointRoundingContract.JointRoundings F c eta`, the SAME original W, complete original cut maps and original attaching face. Interior critical corrections are explicitly retained in `ActualFiniteEndPairPasting.interiorBaseline A`. It is NOT g globally. On every end cell it equals g, proved in the dependency. Do not assume interior critical points absent.

## Fix these definitions once, then prove CP1–CP4 in sequence

Within the original header of root package, abbreviate EIdx := `ActualNativeRegionContainment.EndIndex (f₀:=f₀)(f₁:=f₁)(u:=u)(v:=v)(c:=c)` and define:

```lean
endCells := (i : EIdx) × AllStrataCommonCut.cellSpace F c (.inr i)
endCellMap (q : endCells) := A.cut.cellMap (.inr q.1) q.2
endFace := {q : endCells // AllStrataCommonCut.onFace F c (.inr q.1) q.2}
endLower := {w : CappedCylinder (U : Set P) |
  ActualFiniteEndPairPasting.interiorBaseline A w ≤ c-A.b/4}
endInclusion : endFace → endCells := Subtype.val
```

CP1 target exactly (no caller-supplied face iff):

```lean
endCellMap A q ∈ endLower A ↔ AllStrataCommonCut.onFace F c (.inr q.1) q.2
```

Use `A.cut.cellMap_lower_iff`, `A.cut_eq`, original range/endCell identity and root `interiorBaseline_on_region` / `endCell_subset_region`. This produces `endAttaching A : endFace → endLower A`, with actual underlying point `endCellMap A q.val`. Define `endAdjunction A := AdjunctionSpace (endInclusion A) (endAttaching A)` with the actual lower/cell copies.

CP2 prove actual `Continuous (endCellMap A)` and `Injective (endCellMap A)` and
`range (endCellMap A) = ⋃ i, ActualFiniteEndPairPasting.endCell A i`.
Reuse `A.cut.allCellMap_injective` (restrict original sigma to sum.inr), `A.cut.cellMap_embedding`, existing finite endIndexFintype, and actual original maps. Do not reprove handle parameters geometry.

CP3 primary exact theorem:

```lean
endAdjunctionUnionHomeomorph [T2Space P]
  (hg : ContMDiff NativeComparisonTransport.nativeModel 𝓘(ℝ,ℝ) ∞ g) :
  endAdjunction A ≃ₜ ActualFiniteEndPairPasting.endAttachmentSource A
```

Use existing `DifferentialGeometry.Topology.Attachment.Union.adjunctionHomeomorphUnionImage` following `AllStrataCommonCut.CutFamily.unionHomeomorph`. The lower set is closed because the actual interiorBaseline is smooth/continuous: it is the finite original g plus interior correction slices, whose smoothness is already `ActualThreeStratumJointPatch.correction_native_smooth`; do not add baseline continuity as an unexplained new final premise. Empty end strata must work. Preserve actual lower and cell point value formulas and the exact end/subset trace analogue of existing `unionHomeomorph_trace`.

CP4 compose that concrete quotient map with root `endCellPastingHomeomorph A`, yielding

```lean
endAdjunctionNormalizedHomeomorph ... :
  endAdjunction A ≃ₜ ActualFiniteEndPairPasting.endAttachmentTarget A
```

Retain the whole-original-cell and lower-copy forward point formulas as true compositions (do NOT assert the pasted map fixes every lower point). If ready, use root `exists_actual_end_cell_upper_transport` with its original F/hends/c/eta/hg/hsub/baseline assumptions to give an existential same-A adjunction-to-original-g-upper homeomorphism. This is the authorized queued successor; continue immediately after CP3/CP4 author compilation, no Start/Wait prompt or ordinary review required.

## Boundaries and execution

Small reading allowlist: these root four files, existing `AllStrataAdjunction.lean` and `AllStrataCells.lean`, reference `Topology/Attachment/Union.lean` signatures, and directly compiler-referenced APIs. No whole-repository survey, duplicate top/chart/pasting/flow proof, new overlapping worker, accounts/models/limits/global permissions changes or public push. Codex separately owns interior local pair, relative deep-fixed transport and pasted end-preservation; do not edit their sources.

Use official4.35 and prepend your own objects to root environment. Compile real saved Lean, print terminal axioms, preserve failed logs. After each substantive checkpoint commit only your scope; write short exact-SHA handoff, then proceed to already described successors. Every proof must be sorry/admit/new-axiom free; report any genuinely missing typed premise instead of weakening the target. No claim this proves DET, cancellation, full proper product or the original theorem.
